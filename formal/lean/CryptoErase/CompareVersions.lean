/-!
# `CompareVersions` (policy.go)

```go
func CompareVersions(a, b string) int {
	ra, rb := splitRuns(a), splitRuns(b)
	for i := 0; i < len(ra) && i < len(rb); i++ {
		x, y := ra[i], rb[i]
		xd, yd := isDigits(x), isDigits(y)
		switch {
		case xd && yd:
			xn, yn := strings.TrimLeft(x, "0"), strings.TrimLeft(y, "0")
			if len(xn) != len(yn) { return sign(len(xn) - len(yn)) }
			if c := strings.Compare(xn, yn); c != 0 { return c }
		default:
			if c := strings.Compare(x, y); c != 0 { return c }
		}
	}
	return sign(len(ra) - len(rb))
}
```

Strings are modelled as `List Char`. Go compares and splits bytes; UTF-8
preserves code point order under byte comparison, and every byte of a
multi-byte character is a non-digit, so runs and comparisons agree.

Result: `CompareVersions` is a **total preorder** (reflexive, `cmp b a` is the
reverse of `cmp a b`, transitive). `CheckFirmware` therefore puts every
firmware consistently below, at, or above a floor, whatever the rule order.
It is not antisymmetric: `"01"` and `"1"` compare equal, unlike `sort -V`.

The proof needs the run invariant: a version is split into non-empty runs
that are all digits or all non-digits. Without it the run comparison is
not transitive (`"10" < "1a" < "9" < "10"`), see `run_invariant_needed`.
-/

namespace CryptoErase.CompareVersions

/-! ## Total preorders on a subset -/

/-- `cmp` is a total preorder on the elements satisfying `P`. -/
structure TotalPre {α : Type} (P : α → Prop) (cmp : α → α → Ordering) : Prop where
  swap : ∀ a b, P a → P b → cmp b a = (cmp a b).swap
  trans : ∀ a b c, P a → P b → P c → cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt

namespace TotalPre
variable {α : Type} {P : α → Prop} {cmp : α → α → Ordering}

theorem refl (h : TotalPre P cmp) (a : α) (ha : P a) : cmp a a = .eq := by
  have := h.swap a a ha ha
  cases e : cmp a a <;> simp_all [Ordering.swap]

theorem lt_le (h : TotalPre P cmp) {a b c : α} (ha : P a) (hb : P b) (hc : P c)
    (h1 : cmp a b = .lt) (h2 : cmp b c ≠ .gt) : cmp a c = .lt := by
  have hac := h.trans a b c ha hb hc (by simp [h1]) h2
  cases e : cmp a c
  · rfl
  · exfalso
    have hca : cmp c a ≠ .gt := by rw [h.swap a c ha hc, e]; decide
    have := h.trans b c a hb hc ha h2 hca
    rw [h.swap a b ha hb, h1] at this; exact this rfl
  · exact absurd e hac

theorem le_lt (h : TotalPre P cmp) {a b c : α} (ha : P a) (hb : P b) (hc : P c)
    (h1 : cmp a b ≠ .gt) (h2 : cmp b c = .lt) : cmp a c = .lt := by
  have hac := h.trans a b c ha hb hc h1 (by simp [h2])
  cases e : cmp a c
  · rfl
  · exfalso
    have hca : cmp c a ≠ .gt := by rw [h.swap a c ha hc, e]; decide
    have := h.trans c a b hc ha hb hca h1
    rw [h.swap b c hb hc, h2] at this; exact this rfl
  · exact absurd e hac

theorem eq_eq (h : TotalPre P cmp) {a b c : α} (ha : P a) (hb : P b) (hc : P c)
    (h1 : cmp a b = .eq) (h2 : cmp b c = .eq) : cmp a c = .eq := by
  have hac := h.trans a b c ha hb hc (by simp [h1]) (by simp [h2])
  have hca := h.trans c b a hc hb ha (by rw [h.swap b c hb hc, h2]; decide)
    (by rw [h.swap a b ha hb, h1]; decide)
  rw [h.swap a c ha hc] at hca
  cases e : cmp a c <;> simp_all [Ordering.swap]

/-- Pulling back along a key function. -/
theorem comap {β : Type} {Q : β → Prop} {c : β → β → Ordering} (h : TotalPre Q c)
    (k : α → β) (hk : ∀ a, P a → Q (k a)) : TotalPre P (fun a b => c (k a) (k b)) where
  swap a b ha hb := h.swap _ _ (hk a ha) (hk b hb)
  trans a b d ha hb hd := h.trans _ _ _ (hk a ha) (hk b hb) (hk d hd)

theorem congr {cmp' : α → α → Ordering} (h : TotalPre P cmp)
    (e : ∀ a b, P a → P b → cmp' a b = cmp a b) : TotalPre P cmp' where
  swap a b ha hb := by rw [e a b ha hb, e b a hb ha]; exact h.swap a b ha hb
  trans a b c ha hb hc := by
    rw [e a b ha hb, e b c hb hc, e a c ha hc]; exact h.trans a b c ha hb hc

theorem mono {Q : α → Prop} (h : TotalPre P cmp) (hq : ∀ a, Q a → P a) : TotalPre Q cmp where
  swap a b ha hb := h.swap a b (hq a ha) (hq b hb)
  trans a b c ha hb hc := h.trans a b c (hq a ha) (hq b hb) (hq c hc)

end TotalPre

/-! ## Building blocks -/

def natCmp (a b : Nat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

theorem natCmp_ne_gt (a b : Nat) : natCmp a b ≠ .gt ↔ a ≤ b := by
  unfold natCmp
  by_cases h : a < b
  · simp [h] <;> omega
  · by_cases h' : a = b
    · simp [h, h'] <;> omega
    · simp [h, h'] <;> omega

theorem natCmp_pre : TotalPre (fun _ => True) natCmp where
  swap a b _ _ := by
    unfold natCmp
    by_cases h1 : a < b
    · have : ¬ b < a := by omega
      have : b ≠ a := by omega
      simp [h1, *, Ordering.swap]
    · by_cases h2 : a = b
      · subst h2; simp [Ordering.swap]
      · have : b < a := by omega
        simp [h1, h2, this, Ordering.swap]
  trans a b c _ _ _ := by
    intro h1 h2
    rw [natCmp_ne_gt] at h1 h2 ⊢
    omega

def charCmp (a b : Char) : Ordering := natCmp a.toNat b.toNat

theorem charCmp_pre : TotalPre (fun _ => True) charCmp :=
  natCmp_pre.comap Char.toNat (fun _ _ => trivial)

/-- First difference decides; a proper prefix is smaller. This is both
`strings.Compare` and the loop plus `sign(len(ra) - len(rb))` above. -/
def lexCmp {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmp a b with
    | .eq => lexCmp cmp as bs
    | o => o

theorem lexCmp_cons {α : Type} (cmp : α → α → Ordering) (a b : α) (as bs : List α) :
    lexCmp cmp (a :: as) (b :: bs) =
      (if cmp a b = .eq then lexCmp cmp as bs else cmp a b) := by
  simp only [lexCmp]; cases cmp a b <;> rfl

theorem lexCmp_pre {α : Type} {P : α → Prop} {cmp : α → α → Ordering}
    (h : TotalPre P cmp) : TotalPre (fun l => ∀ x ∈ l, P x) (lexCmp cmp) where
  swap := by
    intro a
    induction a with
    | nil => intro b _ _; cases b <;> rfl
    | cons x xs ih =>
      intro b ha hb
      cases b with
      | nil => rfl
      | cons y ys =>
        have hx := ha x (by simp); have hy := hb y (by simp)
        rw [lexCmp_cons, lexCmp_cons, h.swap x y hx hy]
        cases e : cmp x y <;> simp [Ordering.swap]
        exact ih ys (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz]))
  trans := by
    intro a
    induction a with
    | nil => intro b c _ _ _ _ h2; cases c <;> simp [lexCmp]
    | cons x xs ih =>
      intro b c ha hb hc h1 h2
      cases b with
      | nil => simp [lexCmp] at h1
      | cons y ys =>
        cases c with
        | nil => simp [lexCmp] at h2
        | cons z zs =>
          have hx := ha x (by simp); have hy := hb y (by simp); have hz := hc z (by simp)
          rw [lexCmp_cons] at h1 h2 ⊢
          by_cases exy : cmp x y = .eq <;> by_cases eyz : cmp y z = .eq <;> simp only [exy, eyz, if_true, if_false] at h1 h2
          · rw [if_pos (h.eq_eq hx hy hz exy eyz)]
            exact ih ys zs (fun w hw => ha w (by simp [hw])) (fun w hw => hb w (by simp [hw]))
              (fun w hw => hc w (by simp [hw])) h1 h2
          · have : cmp y z = .lt := by cases e : cmp y z <;> simp_all
            have := h.le_lt hx hy hz (by simp [exy]) this
            simp [this]
          · have : cmp x y = .lt := by cases e : cmp x y <;> simp_all
            have := h.lt_le hx hy hz this (by simp [eyz])
            simp [this]
          · have : cmp x y = .lt := by cases e : cmp x y <;> simp_all
            have := h.lt_le hx hy hz this h2
            simp [this]

/-- Then-combination: compare by `c1`, break ties with `c2`. -/
def thn (o1 o2 : Ordering) : Ordering := if o1 = .eq then o2 else o1

theorem thn_pre {α : Type} {P : α → Prop} {c1 c2 : α → α → Ordering}
    (h1 : TotalPre P c1) (h2 : TotalPre P c2) :
    TotalPre P (fun a b => thn (c1 a b) (c2 a b)) where
  swap a b ha hb := by
    simp only [thn]; rw [h1.swap a b ha hb, h2.swap a b ha hb]
    cases c1 a b <;> simp [Ordering.swap]
  trans a b c ha hb hc := by
    simp only [thn]; intro hab hbc
    by_cases e1 : c1 a b = .eq <;> by_cases e2 : c1 b c = .eq <;> simp only [e1, e2, if_true, if_false] at hab hbc
    · rw [if_pos (h1.eq_eq ha hb hc e1 e2)]; exact h2.trans a b c ha hb hc hab hbc
    · have : c1 b c = .lt := by cases e : c1 b c <;> simp_all
      rw [h1.le_lt ha hb hc (by simp [e1]) this]; simp
    · have : c1 a b = .lt := by cases e : c1 a b <;> simp_all
      rw [h1.lt_le ha hb hc this (by simp [e2])]; simp
    · have : c1 a b = .lt := by cases e : c1 a b <;> simp_all
      rw [h1.lt_le ha hb hc this hbc]; simp

/-! ## The Go function -/

def isDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

theorem length_dropWhile_le {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.dropWhile]; split <;> simp <;> omega

/-- Maximal runs of digits and of non-digits. -/
def splitRuns : List Char → List (List Char)
  | [] => []
  | c :: cs =>
    (c :: cs.takeWhile (fun x => isDigit x == isDigit c)) ::
      splitRuns (cs.dropWhile (fun x => isDigit x == isDigit c))
termination_by l => l.length
decreasing_by
  have := length_dropWhile_le (fun x => isDigit x == isDigit c) cs
  simp only [List.length_cons]; omega

/-- `isDigits`: non-empty and all digits. -/
def isDigits (x : List Char) : Bool := !x.isEmpty && x.all isDigit

def trimZeros (x : List Char) : List Char := x.dropWhile (· == '0')

/-- One iteration of the loop: `0` (`.eq`) means go on to the next run. -/
def runCmp (x y : List Char) : Ordering :=
  if isDigits x && isDigits y then
    thn (natCmp (trimZeros x).length (trimZeros y).length)
      (lexCmp charCmp (trimZeros x) (trimZeros y))
  else lexCmp charCmp x y

def compareVersions (a b : String) : Ordering :=
  lexCmp runCmp (splitRuns a.toList) (splitRuns b.toList)

/-! ## Runs are homogeneous -/

/-- A run: non-empty, and every character has the class of the first. -/
def Run (x : List Char) : Prop :=
  ∃ c cs, x = c :: cs ∧ ∀ y ∈ cs, isDigit y = isDigit c

theorem mem_takeWhile {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.takeWhile] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · simp at h

theorem splitRuns_run (l : List Char) : ∀ x ∈ splitRuns l, Run x := by
  induction l using splitRuns.induct with
  | case1 => simp [splitRuns]
  | case2 c cs ih =>
    intro x hx
    rw [splitRuns] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨c, _, rfl, fun y hy => ?_⟩
      have := mem_takeWhile hy
      simpa using this
    · exact ih x hx

theorem isDigits_run {c : Char} {cs : List Char} (h : ∀ y ∈ cs, isDigit y = isDigit c) :
    isDigits (c :: cs) = isDigit c := by
  unfold isDigits
  cases hc : isDigit c
  · simp [hc]
  · simp only [List.isEmpty_cons, Bool.not_false, List.all_cons, hc, Bool.true_and,
      List.all_eq_true]
    exact fun y hy => (h y hy).trans hc

/-! ## The key: runs order like low < number < high -/

inductive Tok where
  | low (s : List Char)   -- non-digit run starting below '0'
  | num (s : List Char)   -- digit run, leading zeros trimmed
  | high (s : List Char)  -- non-digit run starting above '9'

def numCmp (x y : List Char) : Ordering :=
  thn (natCmp x.length y.length) (lexCmp charCmp x y)

def tokCmp : Tok → Tok → Ordering
  | .low s, .low t => lexCmp charCmp s t
  | .low _, _ => .lt
  | .num _, .low _ => .gt
  | .num s, .num t => numCmp s t
  | .num _, .high _ => .lt
  | .high s, .high t => lexCmp charCmp s t
  | .high _, _ => .gt

theorem lexChar_pre : TotalPre (fun _ => True) (lexCmp charCmp) :=
  (lexCmp_pre charCmp_pre).mono (fun _ _ _ _ => trivial)

theorem numCmp_pre : TotalPre (fun _ => True) numCmp :=
  thn_pre (natCmp_pre.comap List.length (fun _ _ => trivial)) lexChar_pre

theorem tokCmp_pre : TotalPre (fun _ => True) tokCmp where
  swap a b _ _ := by
    cases a <;> cases b <;> simp [tokCmp, Ordering.swap] <;>
      first
      | exact lexChar_pre.swap _ _ trivial trivial
      | exact numCmp_pre.swap _ _ trivial trivial
  trans a b c _ _ _ := by
    cases a <;> cases b <;> cases c <;> simp [tokCmp] <;>
      first
      | exact lexChar_pre.trans _ _ _ trivial trivial trivial
      | exact numCmp_pre.trans _ _ _ trivial trivial trivial

def key (x : List Char) : Tok :=
  match x with
  | [] => .low []
  | c :: _ =>
    if isDigit c then .num (trimZeros x)
    else if c.toNat < 48 then .low x else .high x

theorem runCmp_eq_key {x y : List Char} (hx : Run x) (hy : Run y) :
    runCmp x y = tokCmp (key x) (key y) := by
  obtain ⟨c, cs, rfl, hcs⟩ := hx
  obtain ⟨d, ds, rfl, hds⟩ := hy
  unfold runCmp
  rw [isDigits_run hcs, isDigits_run hds]
  simp only [key, isDigit] at *
  by_cases hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57 <;> by_cases hd : 48 ≤ d.toNat ∧ d.toNat ≤ 57 <;>
    simp only [hc, hd, decide_true, decide_false, Bool.and_self, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, if_true, if_false] <;>
    try rfl
  all_goals
    by_cases hc2 : c.toNat < 48 <;> by_cases hd2 : d.toNat < 48 <;>
      simp only [hc2, hd2, if_true, if_false, tokCmp] <;>
      first
      | rfl
      | (rw [lexCmp_cons]
         have h1 : charCmp c d ≠ .eq := by
           unfold charCmp natCmp
           by_cases e1 : c.toNat < d.toNat <;> by_cases e2 : c.toNat = d.toNat <;>
             simp [e1, e2] <;> omega
         rw [if_neg h1]
         unfold charCmp natCmp
         by_cases e1 : c.toNat < d.toNat <;> by_cases e2 : c.toNat = d.toNat <;>
           simp [e1, e2] <;> omega)

/-! ## Main theorem -/

theorem runCmp_pre : TotalPre Run runCmp :=
  (tokCmp_pre.comap key (fun _ _ => trivial)).congr
    (fun _ _ hx hy => runCmp_eq_key hx hy)

/-- `CompareVersions` is a total preorder on all strings. -/
theorem compareVersions_pre : TotalPre (fun _ => True) compareVersions :=
  ((lexCmp_pre runCmp_pre).comap (fun s : String => splitRuns s.toList)
    (fun s _ => splitRuns_run s.toList))

theorem compareVersions_refl (a : String) : compareVersions a a = .eq :=
  compareVersions_pre.refl a trivial

theorem compareVersions_swap (a b : String) :
    compareVersions b a = (compareVersions a b).swap :=
  compareVersions_pre.swap a b trivial trivial

theorem compareVersions_trans (a b c : String) :
    compareVersions a b ≠ .gt → compareVersions b c ≠ .gt → compareVersions a c ≠ .gt :=
  compareVersions_pre.trans a b c trivial trivial trivial

/-! ## Facts about specific inputs -/

/-- Not antisymmetric: leading zeros are ignored. -/
example : compareVersions "VDV1.01" "VDV1.1" = .eq := by native_decide

/-- The built-in floors order as intended. -/
example : compareVersions "VDV10181" "VDV10182" = .lt := by native_decide
example : compareVersions "VDV10190" "VDV10182" = .gt := by native_decide
example : compareVersions "VDV1DP23" "VDV1DP25" = .lt := by native_decide
example : compareVersions "VDV1DP3" "VDV1DP25" = .lt := by native_decide

/-- Without the run invariant the run comparison is not transitive. -/
theorem run_invariant_needed :
    runCmp "10".toList "1a".toList = .lt ∧ runCmp "1a".toList "9".toList = .lt ∧
    runCmp "9".toList "10".toList = .lt := by native_decide

end CryptoErase.CompareVersions
