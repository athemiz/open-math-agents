import SomaCrivoLegendre

namespace OMA.S_mo_212985.TinyWeightedTable

open scoped BigOperators

def prefixSum (x : ℕ) := ∑ p ∈ x.primesLE, p

def checked (tbl : ℕ → ℕ) (lo width : ℕ) : Bool :=
  (List.range width).all fun i =>
    let n := lo+i+1
    decide (tbl n = tbl (lo+i) + if n.Prime then n else 0)

theorem extend {tbl : ℕ → ℕ} {lo width : ℕ} (valid : checked tbl lo width = true)
    (start : tbl lo = prefixSum lo) : ∀ i ≤ width, tbl (lo+i) = prefixSum (lo+i) := by
  intro i
  induction i with
  | zero => simpa using fun (_ : 0 ≤ width) => start
  | succ i ih =>
    intro hi
    have his : i < width := by omega
    have step := List.all_eq_true.mp valid i (List.mem_range.mpr his)
    change decide (tbl (lo+i+1) = tbl (lo+i) + if (lo+i+1).Prime then lo+i+1 else 0) = true at step
    change tbl (lo+i+1) = prefixSum (lo+i+1)
    rw [of_decide_eq_true step, ih (by omega)]
    unfold prefixSum
    rw [Nat.primesLE_succ]
    split
    next prime =>
      have fresh : lo+i+1 ∉ (lo+i).primesLE := by simp [Nat.mem_primesLE]
      rw [Finset.sum_insert fresh]
      omega
    next composite => simp

#print axioms extend

def validated (tbl : ℕ → ℕ) (count width : ℕ) : Bool :=
  (List.range count).all fun i => checked tbl (i*width) width

theorem table_correct {tbl : ℕ → ℕ} {count width : ℕ}
    (valid : validated tbl count width = true) (zero : tbl 0 = prefixSum 0)
    (wpos : 0 < width) {x : ℕ} (bound : x < count*width) :
    tbl x = prefixSum x := by
  have part (i : ℕ) (h : i < count) : checked tbl (i*width) width = true :=
    List.all_eq_true.mp valid i (List.mem_range.mpr h)
  have anchors (i : ℕ) (h : i ≤ count) : tbl (i*width) = prefixSum (i*width) := by
    induction i with
    | zero => simpa using zero
    | succ i ih =>
      simpa only [Nat.succ_mul] using extend (part i (by omega)) (ih (by omega)) width le_rfl
  have i_lt : x/width < count := (Nat.div_lt_iff_lt_mul wpos).mpr bound
  have eq := extend (part (x/width) i_lt) (anchors _ i_lt.le)
    (x%width) (Nat.mod_lt x wpos).le
  simpa only [Nat.div_add_mod'] using eq

#print axioms table_correct

end OMA.S_mo_212985.TinyWeightedTable
