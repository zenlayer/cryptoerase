---------------------------- MODULE PercErase ----------------------------
(***************************************************************************)
(* Model of the controller-side crypto erase in percerase.go: several      *)
(* drive jobs (run.go) erase drives behind one PERC/MegaRAID controller.   *)
(* percMu serializes the controller commands of percCryptoErase; the wait  *)
(* for the disk to come back (waitPERCDrive) runs outside the lock and     *)
(* rescans the shared SCSI host once, halfway through RAIDWait.            *)
(*                                                                         *)
(* Abstractions: markers are the erased[] flag read back by VF; the        *)
(* controller event log is a sequence of [drive, what]; the kernel's view  *)
(* of a disk is kernel[d]; megaraid_sas announcing a disk set back to JBOD *)
(* is the asynchronous Announce process. detachSCSI always succeeds here   *)
(* (its failure path deliberately accepts a visible hidden disk).          *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Drives,           \* drives behind the controller, all JBOD at start
    StaleEvent,       \* the log already holds "Erase completed" for one drive
    UseBase,          \* EraseOutcome ignores events at or before base
    RescanUnderLock,  \* candidate fix: waitPERCDrive rescans holding percMu
    FirmwareMayLie,   \* controller may log "completed" without erasing
    AllowCancel       \* ctx may be cancelled at any time

Max(S) == CHOOSE x \in S : \A y \in S : y <= x
StaleDrive == CHOOSE d \in Drives : TRUE

(* --algorithm PercErase
variables
    ctrl     = [d \in Drives |-> "JBOD"],   \* "JBOD" visible, "UGOOD" hidden
    kernel   = [d \in Drives |-> TRUE],     \* the kernel has a disk for d
    announce = [d \in Drives |-> FALSE],    \* hotplug pending after set jbod
    erased   = [d \in Drives |-> FALSE],    \* data actually destroyed
    ownEvent = [d \in Drives |-> FALSE],    \* this run logged "completed" for d
    log      = IF StaleEvent
                 THEN << [drive |-> StaleDrive, what |-> "completed"] >>
                 ELSE << >>,
    lock      = "none",                     \* percMu
    cancelled = FALSE,
    result    = [d \in Drives |-> "RUNNING"];

define
    \* rescanSCSI(host): every drive the controller exposes gets a disk.
    Rescan(k) == [d \in Drives |-> k[d] \/ ctrl[d] = "JBOD"]
    AllDone == \A d \in Drives : result[d] # "RUNNING"
end define;

process Cancel = "cancel"
begin
C:  await AllowCancel;
    cancelled := TRUE;
end process;

process Announce = "announce"
begin
A:  while TRUE do
        with d \in {x \in Drives : announce[x]} do
            announce[d] := FALSE;
            if ctrl[d] = "JBOD" then kernel[d] := TRUE end if;
        end with;
    end while;
end process;

fair+ process Drv \in Drives
variables base = 0, outcome = "none", scanned = FALSE;
begin
    \* percErase: ctx checked, markers written (handle kept open).
P0: if cancelled then result[self] := "FAIL"; goto Done; end if;
L:  await lock = "none";
    lock := self;
    \* percCryptoErase, holding percMu.
EV: base := Len(log);
DT: kernel[self] := FALSE;                   \* detachSCSI
SG: if cancelled then                        \* SetGood fails under a dead ctx
        kernel := Rescan(kernel);            \* rescanSCSI(host)
        result[self] := "FAIL";
        lock := "none";
        goto Done;
    else
        ctrl[self] := "UGOOD";
    end if;
ST: if cancelled then
        outcome := "starterr";
        goto JB;
    else
        either
            erased[self] := TRUE;
            ownEvent[self] := TRUE;
            log := Append(log, [drive |-> self, what |-> "completed"]);
        or
            log := Append(log, [drive |-> self, what |-> "failed"]);
        or
            await FirmwareMayLie;
            ownEvent[self] := TRUE;
            log := Append(log, [drive |-> self, what |-> "completed"]);
        or
            skip;                            \* controller logs nothing
        end either;
    end if;
WT: if cancelled then
        outcome := "interrupted";
    else
        \* EraseOutcome(eventsSince(base), base, did)
        with m = {i \in 1..Len(log) : (UseBase => i > base) /\ log[i].drive = self} do
            outcome := IF m = {} THEN "timeout" ELSE log[Max(m)].what;
        end with;
    end if;
JB: ctrl[self] := "JBOD";                    \* SetJBOD(WithoutCancel)
    announce[self] := TRUE;
UL: lock := "none";
    if outcome # "completed" then result[self] := "FAIL"; goto Done; end if;
    \* waitPERCDrive, outside percMu.
WD: either
        await kernel[self];
        goto VF;
    or
        await cancelled;
        result[self] := "FAIL";
        goto Done;
    or
        await ~scanned /\ ~kernel[self];     \* RAIDWait/2 passed
        goto RS;
    or
        result[self] := "FAIL";              \* RAIDWait passed
        goto Done;
    end either;
RS: if RescanUnderLock then
        await lock = "none";
    end if;
    kernel := Rescan(kernel);
    scanned := TRUE;
    goto WD;
VF: result[self] := IF erased[self] THEN "PASS" ELSE "FAIL";
end process;
end algorithm; *)
\* BEGIN TRANSLATION
VARIABLES pc, ctrl, kernel, announce, erased, ownEvent, log, lock, cancelled, 
          result

(* define statement *)
Rescan(k) == [d \in Drives |-> k[d] \/ ctrl[d] = "JBOD"]
AllDone == \A d \in Drives : result[d] # "RUNNING"

VARIABLES base, outcome, scanned

vars == << pc, ctrl, kernel, announce, erased, ownEvent, log, lock, cancelled, 
           result, base, outcome, scanned >>

ProcSet == {"cancel"} \cup {"announce"} \cup (Drives)

Init == (* Global variables *)
        /\ ctrl = [d \in Drives |-> "JBOD"]
        /\ kernel = [d \in Drives |-> TRUE]
        /\ announce = [d \in Drives |-> FALSE]
        /\ erased = [d \in Drives |-> FALSE]
        /\ ownEvent = [d \in Drives |-> FALSE]
        /\ log = IF StaleEvent
                   THEN << [drive |-> StaleDrive, what |-> "completed"] >>
                   ELSE << >>
        /\ lock = "none"
        /\ cancelled = FALSE
        /\ result = [d \in Drives |-> "RUNNING"]
        (* Process Drv *)
        /\ base = [self \in Drives |-> 0]
        /\ outcome = [self \in Drives |-> "none"]
        /\ scanned = [self \in Drives |-> FALSE]
        /\ pc = [self \in ProcSet |-> CASE self = "cancel" -> "C"
                                        [] self = "announce" -> "A"
                                        [] self \in Drives -> "P0"]

C == /\ pc["cancel"] = "C"
     /\ AllowCancel
     /\ cancelled' = TRUE
     /\ pc' = [pc EXCEPT !["cancel"] = "Done"]
     /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, lock, 
                     result, base, outcome, scanned >>

Cancel == C

A == /\ pc["announce"] = "A"
     /\ \E d \in {x \in Drives : announce[x]}:
          /\ announce' = [announce EXCEPT ![d] = FALSE]
          /\ IF ctrl[d] = "JBOD"
                THEN /\ kernel' = [kernel EXCEPT ![d] = TRUE]
                ELSE /\ TRUE
                     /\ UNCHANGED kernel
     /\ pc' = [pc EXCEPT !["announce"] = "A"]
     /\ UNCHANGED << ctrl, erased, ownEvent, log, lock, cancelled, result, 
                     base, outcome, scanned >>

Announce == A

P0(self) == /\ pc[self] = "P0"
            /\ IF cancelled
                  THEN /\ result' = [result EXCEPT ![self] = "FAIL"]
                       /\ pc' = [pc EXCEPT ![self] = "Done"]
                  ELSE /\ pc' = [pc EXCEPT ![self] = "L"]
                       /\ UNCHANGED result
            /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                            lock, cancelled, base, outcome, scanned >>

L(self) == /\ pc[self] = "L"
           /\ lock = "none"
           /\ lock' = self
           /\ pc' = [pc EXCEPT ![self] = "EV"]
           /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                           cancelled, result, base, outcome, scanned >>

EV(self) == /\ pc[self] = "EV"
            /\ base' = [base EXCEPT ![self] = Len(log)]
            /\ pc' = [pc EXCEPT ![self] = "DT"]
            /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                            lock, cancelled, result, outcome, scanned >>

DT(self) == /\ pc[self] = "DT"
            /\ kernel' = [kernel EXCEPT ![self] = FALSE]
            /\ pc' = [pc EXCEPT ![self] = "SG"]
            /\ UNCHANGED << ctrl, announce, erased, ownEvent, log, lock, 
                            cancelled, result, base, outcome, scanned >>

SG(self) == /\ pc[self] = "SG"
            /\ IF cancelled
                  THEN /\ kernel' = Rescan(kernel)
                       /\ result' = [result EXCEPT ![self] = "FAIL"]
                       /\ lock' = "none"
                       /\ pc' = [pc EXCEPT ![self] = "Done"]
                       /\ ctrl' = ctrl
                  ELSE /\ ctrl' = [ctrl EXCEPT ![self] = "UGOOD"]
                       /\ pc' = [pc EXCEPT ![self] = "ST"]
                       /\ UNCHANGED << kernel, lock, result >>
            /\ UNCHANGED << announce, erased, ownEvent, log, cancelled, base, 
                            outcome, scanned >>

ST(self) == /\ pc[self] = "ST"
            /\ IF cancelled
                  THEN /\ outcome' = [outcome EXCEPT ![self] = "starterr"]
                       /\ pc' = [pc EXCEPT ![self] = "JB"]
                       /\ UNCHANGED << erased, ownEvent, log >>
                  ELSE /\ \/ /\ erased' = [erased EXCEPT ![self] = TRUE]
                             /\ ownEvent' = [ownEvent EXCEPT ![self] = TRUE]
                             /\ log' = Append(log, [drive |-> self, what |-> "completed"])
                          \/ /\ log' = Append(log, [drive |-> self, what |-> "failed"])
                             /\ UNCHANGED <<erased, ownEvent>>
                          \/ /\ FirmwareMayLie
                             /\ ownEvent' = [ownEvent EXCEPT ![self] = TRUE]
                             /\ log' = Append(log, [drive |-> self, what |-> "completed"])
                             /\ UNCHANGED erased
                          \/ /\ TRUE
                             /\ UNCHANGED <<erased, ownEvent, log>>
                       /\ pc' = [pc EXCEPT ![self] = "WT"]
                       /\ UNCHANGED outcome
            /\ UNCHANGED << ctrl, kernel, announce, lock, cancelled, result, 
                            base, scanned >>

WT(self) == /\ pc[self] = "WT"
            /\ IF cancelled
                  THEN /\ outcome' = [outcome EXCEPT ![self] = "interrupted"]
                  ELSE /\ LET m == {i \in 1..Len(log) : (UseBase => i > base[self]) /\ log[i].drive = self} IN
                            outcome' = [outcome EXCEPT ![self] = IF m = {} THEN "timeout" ELSE log[Max(m)].what]
            /\ pc' = [pc EXCEPT ![self] = "JB"]
            /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                            lock, cancelled, result, base, scanned >>

JB(self) == /\ pc[self] = "JB"
            /\ ctrl' = [ctrl EXCEPT ![self] = "JBOD"]
            /\ announce' = [announce EXCEPT ![self] = TRUE]
            /\ pc' = [pc EXCEPT ![self] = "UL"]
            /\ UNCHANGED << kernel, erased, ownEvent, log, lock, cancelled, 
                            result, base, outcome, scanned >>

UL(self) == /\ pc[self] = "UL"
            /\ lock' = "none"
            /\ IF outcome[self] # "completed"
                  THEN /\ result' = [result EXCEPT ![self] = "FAIL"]
                       /\ pc' = [pc EXCEPT ![self] = "Done"]
                  ELSE /\ pc' = [pc EXCEPT ![self] = "WD"]
                       /\ UNCHANGED result
            /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                            cancelled, base, outcome, scanned >>

WD(self) == /\ pc[self] = "WD"
            /\ \/ /\ kernel[self]
                  /\ pc' = [pc EXCEPT ![self] = "VF"]
                  /\ UNCHANGED result
               \/ /\ cancelled
                  /\ result' = [result EXCEPT ![self] = "FAIL"]
                  /\ pc' = [pc EXCEPT ![self] = "Done"]
               \/ /\ ~scanned[self] /\ ~kernel[self]
                  /\ pc' = [pc EXCEPT ![self] = "RS"]
                  /\ UNCHANGED result
               \/ /\ result' = [result EXCEPT ![self] = "FAIL"]
                  /\ pc' = [pc EXCEPT ![self] = "Done"]
            /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                            lock, cancelled, base, outcome, scanned >>

RS(self) == /\ pc[self] = "RS"
            /\ IF RescanUnderLock
                  THEN /\ lock = "none"
                  ELSE /\ TRUE
            /\ kernel' = Rescan(kernel)
            /\ scanned' = [scanned EXCEPT ![self] = TRUE]
            /\ pc' = [pc EXCEPT ![self] = "WD"]
            /\ UNCHANGED << ctrl, announce, erased, ownEvent, log, lock, 
                            cancelled, result, base, outcome >>

VF(self) == /\ pc[self] = "VF"
            /\ result' = [result EXCEPT ![self] = IF erased[self] THEN "PASS" ELSE "FAIL"]
            /\ pc' = [pc EXCEPT ![self] = "Done"]
            /\ UNCHANGED << ctrl, kernel, announce, erased, ownEvent, log, 
                            lock, cancelled, base, outcome, scanned >>

Drv(self) == P0(self) \/ L(self) \/ EV(self) \/ DT(self) \/ SG(self)
                \/ ST(self) \/ WT(self) \/ JB(self) \/ UL(self) \/ WD(self)
                \/ RS(self) \/ VF(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == Cancel \/ Announce
           \/ (\E self \in Drives: Drv(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Drives : SF_vars(Drv(self))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION

-----------------------------------------------------------------------------
(* Properties *)

\* While the controller hides a drive, the kernel has no disk for it: any
\* read of such a disk fails and the kernel logs I/O errors (percerase.go).
NoHiddenDiskInKernel == \A d \in Drives : kernel[d] => ctrl[d] = "JBOD"

\* PASS only for data actually destroyed (markers catch a lying controller).
PassImpliesErased == \A d \in Drives : result[d] = "PASS" => erased[d]

\* The outcome came from an event this run caused, not a stale one.
OutcomeFromThisRun == \A d \in Drives : outcome[d] = "completed" => ownEvent[d]

\* The controller commands of two erases never interleave.
OneEraseAtATime ==
    \A d \in Drives : pc[d] \in {"EV", "DT", "SG", "ST", "WT", "JB", "UL"} => lock = d

\* Every drive is left non-RAID, whatever happened, cancel included.
LeftNonRAID == AllDone => \A d \in Drives : ctrl[d] = "JBOD"

EveryDriveFinishes == <>AllDone
=============================================================================
