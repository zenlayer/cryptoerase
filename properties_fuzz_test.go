// SPDX-License-Identifier: Apache-2.0

package cryptoerase

import (
	"fmt"
	"strings"
	"testing"

	"github.com/rayy3535/cryptoerase/perc"
)

// FuzzCompareVersionsTransitive checks transitivity, which
// formal/lean/CryptoErase/CompareVersions.lean proves for the model.
func FuzzCompareVersionsTransitive(f *testing.F) {
	for _, s := range [][3]string{
		{"10", "1a", "9"}, {"01", "1", "001"}, {"VDV1DP23", "VDV1DP25", "VDV10182"},
		{"1.9", "1.10", "1.10a"}, {"a", "", "0"}, {"9", ":", "10"}, {"/", "0", "9"},
	} {
		f.Add(s[0], s[1], s[2])
	}
	f.Fuzz(func(t *testing.T, a, b, c string) {
		ab, bc, ac := CompareVersions(a, b), CompareVersions(b, c), CompareVersions(a, c)
		if ab <= 0 && bc <= 0 && ac > 0 {
			t.Fatalf("not transitive: %q <= %q <= %q but %q > %q", a, b, c, a, c)
		}
		if ab == 0 && bc == 0 && ac != 0 {
			t.Fatalf("equality not transitive: %q = %q = %q but %d", a, b, c, ac)
		}
	})
}

var fuzzResults = []Result{Pass, Fail, Unhandled, Skipped, Planned}

// FuzzVerdict checks the per-drive verdict and the report verdict against
// their specification.
func FuzzVerdict(f *testing.F) {
	f.Add(uint8(16), uint8(16), uint8(0), uint8(0), []byte{0, 0, 3})
	f.Add(uint8(0), uint8(0), uint8(0), uint8(0), []byte{3, 3})
	f.Add(uint8(16), uint8(15), uint8(1), uint8(1), []byte{2, 4, 0})
	f.Fuzz(func(t *testing.T, total, changed, zero, unreadable uint8, drives []byte) {
		v := verifyResult{total: int(total), changed: int(changed), zero: int(zero), unreadable: int(unreadable)}
		if res, _ := verifiedResult(v); (res == Pass) != (v.unreadable == 0 && v.total > 0 && v.changed == v.total) {
			t.Fatalf("verifiedResult(%+v) = %s", v, res)
		}

		rep := &Report{}
		n := map[Result]int{}
		for _, b := range drives {
			res := fuzzResults[int(b)%len(fuzzResults)]
			n[res]++
			rep.Drives = append(rep.Drives, &DriveRecord{Result: res})
		}
		rep.finalize()
		want := "PASS"
		switch {
		case n[Fail] > 0, n[Pass]+n[Planned]+n[Unhandled] == 0:
			want = "FAIL"
		case n[Unhandled] > 0:
			want = "INCOMPLETE"
		}
		if rep.Result != want {
			t.Fatalf("counts %v: result %s, want %s", n, rep.Result, want)
		}
		sum := 0
		for _, c := range rep.Counts {
			sum += c
		}
		if sum != len(drives) {
			t.Fatalf("counts %v do not add up to %d drives", rep.Counts, len(drives))
		}
		if code := rep.ExitCode(); (code == 0) != (rep.Result == "PASS") || (code == 2) != (rep.Result == "INCOMPLETE") {
			t.Fatalf("result %s exit code %d", rep.Result, code)
		}
	})
}

var fuzzDriveStates = []string{"Onln", "UGood", "DHS", "GHS", "JBOD", "Offln", "UBad", "Rbld", "Cpybck"}

// fuzzController decodes a controller configuration from data: virtual
// disks with or without an OS device, and drives in any state.
func fuzzController(data []byte) (perc.Controller, map[string]bool, bool) {
	next := func() int {
		if len(data) == 0 {
			return 0
		}
		b := data[0]
		data = data[1:]
		return int(b)
	}
	c := perc.Controller{Index: 0, Tool: "perccli64"}
	c.JBOD = []string{"", "ON", "OFF"}[next()%3]
	c.JBODSupport = []string{"", "Yes", "No"}[next()%3]
	megaraidInUse := next()%2 == 1
	inUse := map[string]bool{}
	for i := range next() % 4 {
		vd := perc.VirtualDisk{VD: i, DG: next() % 3}
		if b := next(); b%4 != 0 {
			vd.OSDevice = fmt.Sprintf("/dev/sd%c", 'a'+i)
			if b%4 == 3 {
				inUse["sd"+string(rune('a'+i))] = true
			}
		}
		c.VDs = append(c.VDs, vd)
	}
	for i := range next() % 6 {
		d := perc.Drive{Slot: fmt.Sprintf("252:%d", i), State: fuzzDriveStates[next()%len(fuzzDriveStates)], Type: "-"}
		switch b := next() % 5; b {
		case 3:
			d.DG = "F"
		case 4:
			d.DG = "-"
		default:
			d.DG = float64(b)
		}
		if next()%5 == 0 {
			d.Type = "JBOD"
		}
		c.Drives = append(c.Drives, d)
	}
	return c, inUse, megaraidInUse
}

// FuzzPlanRAID checks the safety properties of the RAID reset plan.
func FuzzPlanRAID(f *testing.F) {
	f.Add([]byte{1, 1, 0, 2, 0, 3, 1, 1, 3, 0, 0, 0, 1, 1, 0})
	f.Add([]byte{2, 0, 1, 1, 0, 0, 2, 0, 0, 1, 0, 3, 3, 0})
	f.Fuzz(func(t *testing.T, data []byte) {
		c, inUse, megaraidInUse := fuzzController(data)
		r := &runner{opts: Options{SysfsRoot: t.TempDir(), PERC: &perc.Lister{}}, inUse: inUse}
		rr := r.planRAID(c, megaraidInUse)
		if rr == nil {
			for _, d := range c.Drives {
				if st := strings.ToUpper(d.State); !d.NonRAID() && (st == "UGOOD" || st == "DHS" || st == "GHS") {
					t.Fatalf("no plan, but drive %s in state %s holds data the OS cannot see", d.Slot, d.State)
				}
			}
			return
		}
		// A virtual disk the running OS uses is never deleted.
		for _, vd := range rr.DeleteVDs {
			if inUse[strings.TrimPrefix(vd.OSDevice, "/dev/")] {
				t.Fatalf("plan deletes VD %d, which backs %s, in use", vd.VD, vd.OSDevice)
			}
			if vd.OSDevice == "" && megaraidInUse {
				t.Fatalf("plan deletes VD %d, which cannot be matched to a block device", vd.VD)
			}
		}
		if rr.Skipped != "" {
			if len(rr.Commands) != 0 {
				t.Fatalf("skipped controller still has commands: %v", rr.Commands)
			}
			return
		}
		keepDG := map[int]bool{}
		for _, vd := range rr.KeepVDs {
			keepDG[vd.DG] = true
		}
		exposed := map[string]bool{}
		for _, d := range rr.Expose {
			exposed[d.Slot] = true
			if d.Foreign() || d.NonRAID() {
				t.Fatalf("exposes drive %s (state %s, dg %v)", d.Slot, d.State, d.DG)
			}
			if strings.EqualFold(d.State, "Onln") && keepDG[d.DriveGroup()] {
				t.Fatalf("exposes drive %s of a kept drive group %d", d.Slot, d.DriveGroup())
			}
		}
		for _, d := range c.Drives {
			st := strings.ToUpper(d.State)
			switch {
			case d.Foreign():
				t.Fatalf("plan for a controller with foreign drive %s", d.Slot)
			case d.NonRAID():
			case st == "UGOOD" || st == "DHS" || st == "GHS":
				if !exposed[d.Slot] {
					t.Fatalf("drive %s in state %s not exposed", d.Slot, d.State)
				}
			case st == "ONLN":
				if !keepDG[d.DriveGroup()] && !exposed[d.Slot] {
					t.Fatalf("online drive %s of a deleted drive group not exposed", d.Slot)
				}
			default:
				t.Fatalf("plan for a controller with drive %s in state %s", d.Slot, d.State)
			}
		}
		// Order: hot spares, virtual disks, JBOD mode, drives.
		phase := 0
		for _, cmd := range rr.Commands {
			p := 3
			switch {
			case strings.HasSuffix(cmd, "delete hotsparedrive"):
				p = 0
			case strings.HasSuffix(cmd, "delete force"):
				p = 1
			case strings.HasSuffix(cmd, "set jbod=on"):
				p = 2
			}
			if p < phase {
				t.Fatalf("commands out of order: %v", rr.Commands)
			}
			phase = p
		}
		if want := len(rr.hotSpares) + len(rr.DeleteVDs) + len(rr.Expose) + map[bool]int{true: 1}[rr.EnableJBOD]; len(rr.Commands) != want {
			t.Fatalf("%d commands, want %d: %v", len(rr.Commands), want, rr.Commands)
		}
	})
}
