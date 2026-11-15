// SPDX-License-Identifier: Apache-2.0

package perc

import (
	"fmt"
	"os"
	"strings"
	"testing"
)

func FuzzParse(f *testing.F) {
	if b, err := os.ReadFile("testdata/perccli_2xsata.json"); err == nil {
		f.Add(b)
	}
	f.Add([]byte(`{"Controllers":[{"Command Status":{"Controller":0},"Response Data":{"x":[{"EID:Slt":"64:0"}],"y":[{"EID:Slt":"64:0"}]}}]}`))
	f.Add([]byte(`{`))
	if b, err := os.ReadFile("testdata/synthetic_vall_showall.json"); err == nil {
		f.Add(b)
	}
	f.Fuzz(func(t *testing.T, b []byte) {
		if vds, err := ParseVirtualDisks(b); err == nil {
			for _, v := range vds {
				if v.VD < 0 && v.Controller < 0 {
					t.Fatal("negative identifiers")
				}
			}
		}
		_, _ = ParseConfig(b, b, "storcli64")
		d, err := Parse(b, "storcli64")
		if err != nil {
			return
		}
		// Every physical drive is reported once.
		seen := map[string]bool{}
		for _, x := range d {
			k := "-/" + x.Slot
			if x.Controller != nil {
				k = fmt.Sprintf("%d/%s", *x.Controller, x.Slot)
			}
			if seen[k] {
				t.Fatalf("drive %s reported twice", k)
			}
			seen[k] = true
		}
	})
}

func FuzzParseEvents(f *testing.F) {
	if b, err := os.ReadFile("testdata/events_latest.txt"); err == nil {
		f.Add(string(b))
	}
	f.Add("seqNum: 0x1\nEvent Description: Erase completed on PD 26(e0x44/s0)\nDevice ID: 38\n")
	f.Fuzz(func(t *testing.T, s string) {
		evs, err := ParseEvents(s)
		if err != nil {
			return
		}
		if len(evs) == 0 {
			t.Fatal("no events without error")
		}
		o, ev := EraseOutcome(evs, 0, 38)
		if (o == "") != (ev == nil) {
			t.Fatalf("outcome %q with event %+v", o, ev)
		}
	})
}

// FuzzEraseOutcome checks EraseOutcome against an oracle built with the
// events: the result is the newest erase event for the drive after seq.
func FuzzEraseOutcome(f *testing.F) {
	f.Add([]byte{1, 0, 0, 26, 2, 1, 1, 38, 3, 0, 2, 38}, uint8(1), uint8(38))
	f.Add([]byte{5, 0, 0, 38, 4, 0, 1, 38}, uint8(4), uint8(38))
	f.Fuzz(func(t *testing.T, data []byte, base, did uint8) {
		kinds := []string{"completed", "failed", "aborted", "other"}
		var evs []Event
		var best *Event
		for i := 0; i+4 <= len(data); i += 4 {
			seq, kind, byID, pd := uint32(data[i]), kinds[int(data[i+1])%4], data[i+2]%2 == 1, int(data[i+3])
			e := Event{Seq: seq}
			if kind == "other" {
				e.Description = fmt.Sprintf("Unexpected sense: PD %x(e0x44/s0) Path 5000, CDB: 00", pd)
			} else {
				e.Description = fmt.Sprintf("Erase %s on PD %x(e0x44/s%d)", kind, pd, pd%8)
			}
			if byID {
				id := pd
				e.DeviceID = &id
			}
			evs = append(evs, e)
			if kind != "other" && seq > uint32(base) && pd == int(did) && (best == nil || seq > best.Seq) {
				best = &evs[len(evs)-1]
			}
		}
		o, ev := EraseOutcome(evs, uint32(base), int(did))
		switch {
		case best == nil && ev != nil:
			t.Fatalf("outcome %q from %+v, want none", o, *ev)
		case best != nil && (ev == nil || ev.Seq != best.Seq):
			t.Fatalf("outcome %q from %+v, want seq %d", o, ev, best.Seq)
		case ev != nil && !strings.Contains(ev.Description, "Erase "+o+" "):
			t.Fatalf("outcome %q does not match %q", o, ev.Description)
		}
	})
}
