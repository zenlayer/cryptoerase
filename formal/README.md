# Formal models

Models and proofs of the parts of cryptoerase where interleavings or edge
cases are easy to miss. They check the design, not the Go code itself:
each file names the Go function it models, and a change there needs the
model updated too. The fuzz targets in `properties_fuzz_test.go` and
`perc/fuzz_test.go` check the same properties against the Go code.

## TLA+: controller erase (`tla/PercErase.tla`)

Several drive jobs erase drives behind one PERC/MegaRAID controller
(`percerase.go`): `percMu` around the controller commands, the event log
with a `base` sequence number, `set jbod` without the cancelled context,
the wait for the disk outside the lock with one `rescanSCSI` of the shared
host, a controller that may log `Erase completed` without erasing, and a
cancel at any point.

| Config | What | Result |
|---|---|---|
| `PercErase.cfg` | the code as it is: `waitPERCDrive` rescans holding `percMu` | all properties hold (3 drives, 1.24M states) |
| `PercErase_v082.cfg` | v0.8.2: the rescan ran outside the lock | **`NoHiddenDiskInKernel` violated** |
| `PercErase_nobase.cfg` | `EraseOutcome` without the `base` filter | `OutcomeFromThisRun` violated, as expected |

The v0.8.2 violation: drive A's erase is done, and A waits for its disk
outside the lock. Drive B takes the lock and removes its disk from the
kernel (`detachSCSI`). A's wait reaches `RAIDWait/2` and rescans the host,
which adds B's disk back, since the controller still shows B as JBOD. B is
then set unconfigured good: the kernel has a disk for a drive the
controller hides, which is what `percCryptoErase` removes the disk to
avoid (I/O errors in the kernel log, a udev probe of a vanishing disk). It
did not affect the erase result: `PassImpliesErased` holds in every config.
`TestWaitPERCDriveRescanWaitsForLock` checks the fix in Go.

Run (needs Java, or Docker):

```sh
curl -sSfLO https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar
java -cp tla2tools.jar pcal.trans -nocfg tla/PercErase.tla
java -cp tla2tools.jar tlc2.TLC -workers auto -config tla/PercErase.cfg tla/PercErase.tla
```

## Lean 4: pure functions (`lean/`)

No Mathlib; `lake build` in `lean/` checks everything (Lean 4.35). The main
theorems use only the standard axioms (`propext`, `Quot.sound`,
`Classical.choice`); `native_decide` is used only for concrete examples.

- `SampleOffsets.lean` (`sampleOffsets`, markers.go), for `Samples ≥ 2`:
  exactly `min(n, total)` markers, strictly increasing (so the `seen` map
  never drops one), all inside the device, first and last chunk sampled, no
  int64 overflow below 2^31 MiB.
- `CompareVersions.lean` (`CompareVersions`, policy.go): a total preorder
  on all strings, so `CheckFirmware` is consistent. Not antisymmetric:
  `VDV1.01` equals `VDV1.1` (leading zeros are ignored, unlike `sort -V`).
  Transitivity depends on runs being all digits or all non-digits:
  `run_invariant_needed` shows a cycle without it.
