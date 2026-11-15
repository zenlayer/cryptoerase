/-!
# `sampleOffsets` (markers.go)

```go
func sampleOffsets(size int64, n int) []int64 {
	total := size / chunk
	if total < 1 { return nil }
	if int64(n) > total { n = int(total) }
	if n == 1 { return []int64{0} }
	var out []int64
	seen := map[int64]bool{}
	for i := range n {
		idx := int64(i) * (total - 1) / int64(n-1)
		if !seen[idx] { seen[idx] = true; out = append(out, idx*chunk) }
	}
	return out
}
```

The model works on chunk indices (`total = size / chunk`); the Go function
returns `idx * chunk`. `Options.withDefaults` enforces `Samples ≥ 2`.

Proved, for `n ≥ 2` and `total ≥ 1`:
* exactly `min n total` markers;
* strictly increasing, so distinct: the `seen` map never drops one;
* every marker lies inside the device (`idx < total`, i.e.
  `(idx+1)*chunk ≤ size`);
* the first chunk and the last chunk are both sampled (when `total ≥ 2`);
* `i * (total-1)` does not overflow int64 for devices under 2^31 MiB (2 PiB).
-/

namespace CryptoErase.SampleOffsets

/-- Index of the `i`-th marker, with `m` markers over `total` chunks. -/
def idx (total m i : Nat) : Nat := i * (total - 1) / (m - 1)

/-- Chunk indices chosen by `sampleOffsets` (before `* chunk`). -/
def sampleIdx (total n : Nat) : List Nat :=
  if total = 0 then []
  else
    let m := min n total
    if m = 1 then [0] else (List.range m).map (idx total m)

theorem idx_succ_gt {total m i : Nat} (hm : 2 ≤ m) (hmt : m ≤ total) :
    idx total m i < idx total m (i + 1) := by
  unfold idx
  have hd : 0 < m - 1 := by omega
  have hT : m - 1 ≤ total - 1 := by omega
  have h1 : i * (total - 1) + (m - 1) ≤ (i + 1) * (total - 1) := by
    rw [Nat.succ_mul]; omega
  have h2 : (i * (total - 1) + (m - 1)) / (m - 1) ≤ (i + 1) * (total - 1) / (m - 1) :=
    Nat.div_le_div_right h1
  rw [Nat.add_div_right _ hd] at h2
  omega

/-- Strictly increasing in `i`. -/
theorem idx_strictMono {total m i j : Nat} (hm : 2 ≤ m) (hmt : m ≤ total) (hij : i < j) :
    idx total m i < idx total m j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact Nat.lt_trans (ih h) (idx_succ_gt hm hmt)
    · subst h; exact idx_succ_gt hm hmt

theorem idx_zero (total m : Nat) : idx total m 0 = 0 := by simp [idx]

theorem idx_last {total m : Nat} (hm : 2 ≤ m) : idx total m (m - 1) = total - 1 := by
  unfold idx
  rw [Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]

theorem idx_lt_total {total m i : Nat} (hm : 2 ≤ m) (ht : 1 ≤ total) (hi : i < m) :
    idx total m i < total := by
  have : idx total m i ≤ idx total m (m - 1) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with h | h
    · unfold idx
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt h))
    · rw [h]; exact Nat.le_refl _
  rw [idx_last hm] at this
  omega

theorem length_sampleIdx {total n : Nat} (ht : 1 ≤ total) :
    (sampleIdx total n).length = min n total := by
  unfold sampleIdx
  simp only [show total ≠ 0 by omega, ite_false]
  split
  · simp_all
  · simp

theorem mem_sampleIdx_lt {total n x : Nat} (hn : 2 ≤ n) (ht : 1 ≤ total)
    (hx : x ∈ sampleIdx total n) : x < total := by
  unfold sampleIdx at hx
  simp only [show total ≠ 0 by omega, ite_false] at hx
  split at hx
  · simp at hx; omega
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact idx_lt_total (by omega) ht hi

/-- Strictly increasing, hence no duplicates: the Go `seen` map is a no-op. -/
theorem sampleIdx_sorted {total n : Nat} (hn : 2 ≤ n) (ht : 1 ≤ total) :
    (sampleIdx total n).Pairwise (· < ·) := by
  unfold sampleIdx
  simp only [show total ≠ 0 by omega, ite_false]
  split
  · simp
  · rename_i hm1
    have hm : 2 ≤ min n total := by omega
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun {a b} _ hb hab => idx_strictMono hm (Nat.min_le_right _ _) hab)
      List.pairwise_lt_range

theorem sampleIdx_nodup {total n : Nat} (hn : 2 ≤ n) (ht : 1 ≤ total) :
    (sampleIdx total n).Nodup :=
  (sampleIdx_sorted hn ht).imp (fun h => Nat.ne_of_lt h)

theorem sampleIdx_first_last {total n : Nat} (hn : 2 ≤ n) (ht : 2 ≤ total) :
    (sampleIdx total n).head? = some 0 ∧
    (sampleIdx total n).getLast? = some (total - 1) := by
  have hm : 2 ≤ min n total := by omega
  unfold sampleIdx
  simp only [show total ≠ 0 by omega, ite_false, show min n total ≠ 1 by omega]
  constructor
  · obtain ⟨k, hk⟩ : ∃ k, min n total = k + 1 := ⟨min n total - 1, by omega⟩
    rw [hk, List.range_succ_eq_map]; simp [idx_zero]
  · rw [List.getLast?_map, List.getLast?_range]
    simp [show min n total ≠ 0 by omega, idx_last hm]

/-- No int64 overflow in `int64(i) * (total - 1)` for devices below 2^31 MiB. -/
theorem no_overflow {total m i : Nat} (hmt : m ≤ total) (hi : i < m)
    (hT : total ≤ 2 ^ 31) : i * (total - 1) < 2 ^ 63 := by
  have h1 : i * (total - 1) ≤ 2 ^ 31 * 2 ^ 31 :=
    Nat.mul_le_mul (by omega) (by omega)
  have : (2 : Nat) ^ 31 * 2 ^ 31 < 2 ^ 63 := by decide
  omega

end CryptoErase.SampleOffsets
