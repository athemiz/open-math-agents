import CrivoExecutavelDosQuocientes

namespace OMA.S_mo_212985.LegendreSieve.Executable

open scoped BigOperators

private theorem half_lt {d i : ℕ} (hi : i < 2 ^ (d + 1)) : i / 2 < 2 ^ d := by
  rw [Nat.pow_succ] at hi
  omega

theorem Table.read_build {d i : ℕ} (f : ℕ → ℕ) (hi : i < 2 ^ d) :
    (Table.build d f).read i = f i := by
  induction d generalizing i f with
  | zero =>
    have hz : i = 0 := by simpa using hi
    subst i
    rfl
  | succ d ih =>
    have small := half_lt hi
    simp only [Table.build, Table.read]
    split
    · rw [ih _ small]
      congr 1
      omega
    · rw [ih _ small]
      congr 1
      omega

theorem Table.read_write {d i j value : ℕ} (table : Table d)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (table.write i value).read j = if j = i then value else table.read j := by
  induction table generalizing i j with
  | leaf x =>
    have eq : j = i := by simp at hi hj; omega
    simp [Table.write, Table.read, eq]
  | @fork d l r ihl ihr =>
    have smallI := half_lt hi
    have smallJ := half_lt hj
    by_cases evenI : i % 2 = 0 <;> by_cases evenJ : j % 2 = 0
    · have eq : j / 2 = i / 2 ↔ j = i := by omega
      simp only [Table.write, Table.read, if_pos evenI, if_pos evenJ, ihl smallI smallJ, eq]
    · have ne : j ≠ i := by omega
      simp [Table.write, Table.read, evenI, evenJ, ne]
    · have ne : j ≠ i := by omega
      simp [Table.write, Table.read, evenI, evenJ, ne]
    · have eq : j / 2 = i / 2 ↔ j = i := by omega
      simp only [Table.write, Table.read, if_neg evenI, if_neg evenJ, ihr smallI smallJ, eq]

private theorem depth_fits (r : ℕ) : 2 * r ≤ 2 ^ depth r := (Nat.lt_log2_self (n := 2 * r)).le

private theorem key_mem {n r i : ℕ} (hi : i < 2 * r) : key n r i ∈ tableKeys n r := by
  simp only [key, tableKeys, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
  split
  · exact Or.inr ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩
  · exact Or.inl ⟨by omega, by omega⟩

private theorem small_mem {n r v : ℕ} (v0 : 0 < v) (vr : v ≤ r) : v ∈ tableKeys n r :=
  Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨v0, vr⟩)

private theorem key_positive {n r i : ℕ} (lower : r * r ≤ n) (hi : i < 2 * r) : 0 < key n r i := by
  unfold key
  split
  · apply Nat.div_pos _ (by omega)
    have le := (Nat.le_mul_self r).trans lower
    omega
  · omega

private theorem key_antitone {n r : ℕ} (lower : r * r ≤ n) : Antitone (key n r) := by
  intro i j ij
  unfold key
  by_cases hi : i < r <;> by_cases hj : j < r
  · rw [if_pos hi, if_pos hj]
    exact Nat.div_le_div_left (by omega) (by omega)
  · rw [if_pos hi, if_neg hj]
    have le : r ≤ n / (i + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left r (show i + 1 ≤ r by omega)).trans lower)
    omega
  · omega
  · rw [if_neg hi, if_neg hj]
    omega

/-- Point access recovers the requested quotient key, including the small/large overlap. -/
theorem address_correct {n r v : ℕ} (upper : n < (r + 1) * (r + 1))
    (v0 : 0 < v) (hv : v ∈ tableKeys n r) :
    address n r v < 2 * r ∧ key n r (address n r v) = v := by
  by_cases small : v ≤ r
  · rw [address, if_pos small]
    refine ⟨by omega, ?_⟩
    rw [key, if_neg (by omega)]
    omega
  · have high : ∃ k : ℕ, 0 < k ∧ k ≤ r ∧ n / k = v := by
      simp only [tableKeys, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hv
      rcases hv with low | ⟨k, ⟨p, q⟩, eq⟩
      · exact (small low.2).elim
      · exact ⟨k, p, q, eq⟩
    obtain ⟨k, k0, _, eq⟩ := high
    have vk : v * k ≤ n := (Nat.le_div_iff_mul_le k0).mp eq.ge
    have k_le : k ≤ n / v := (Nat.le_div_iff_mul_le v0).mpr (by simpa only [Nat.mul_comm] using vk)
    have quot0 : 0 < n / v := by omega
    have quot_le : n / v ≤ r := by
      by_contra! large
      have below := (Nat.le_div_iff_mul_le v0).mp (show r + 1 ≤ n / v by omega)
      have above := Nat.mul_le_mul_left (r + 1) (show r + 1 ≤ v by omega)
      omega
    have invert : n / (n / v) = v := by
      apply le_antisymm
      · calc
          n / (n / v) ≤ n / k := Nat.div_le_div_left k_le k0
          _ = v := eq
      · exact (Nat.le_div_iff_mul_le quot0).mpr (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n v)
    rw [address, if_neg small]
    refine ⟨by omega, ?_⟩
    rw [key, if_pos (by omega), show n / v - 1 + 1 = n / v by omega, invert]

private def Correct {d : ℕ} (n r p : ℕ) (table : Table d) : Prop :=
  ∀ i < 2 * r, table.read i = S (key n r i) p

private def Frontier {d : ℕ} (n r p i : ℕ) (table : Table d) : Prop :=
  ∀ j < 2 * r, table.read j = if j < i then S (key n r j) (p + 1) else S (key n r j) p

private theorem initial_correct {n r : ℕ} (lower : r * r ≤ n) : Correct n r 2 (initial n r) := by
  intro i hi
  rw [initial, Table.read_build _ (hi.trans_le (depth_fits r))]
  exact (S_initial_formula (key_positive lower hi)).symm

private theorem lookup_correct {d n r p v : ℕ} {table : Table d}
    (upper : n < (r + 1) * (r + 1)) (table_ok : Correct n r p table)
    (v0 : 0 < v) (hv : v ∈ tableKeys n r) : lookup n r v table = S v p := by
  obtain ⟨it, ik⟩ := address_correct upper v0 hv
  rw [lookup, table_ok _ it, ik]

private theorem update_correct {d n r p base : ℕ}
    (lower : r * r ≤ n) (upper : n < (r + 1) * (r + 1)) (fits : 2 * r ≤ 2 ^ d)
    (prime : p.Prime) (base_ok : base = S (p - 1) p) (fuel i : ℕ) (remaining : i + fuel = 2 * r)
    (table : Table d) (state : Frontier n r p i table) :
    Correct n r (p + 1) (update n r p base fuel i table) := by
  induction fuel generalizing i table with
  | zero =>
    intro j hj
    rw [update, state j hj, if_pos (by omega)]
  | succ fuel ih =>
    have it : i < 2 * r := by omega
    simp only [update]
    split
    next square =>
      have v0 := key_positive lower it
      have pv : p ≤ key n r i := (Nat.le_mul_self p).trans square
      have q0 := Nat.div_pos pv prime.pos
      have qkey := quotient_mem_tableKeys upper (key_mem it) prime.pos pv
      obtain ⟨jt, jk⟩ := address_correct upper q0 qkey
      have later : i < address n r (key n r i / p) := by
        by_contra! early
        have order := key_antitone lower early
        rw [jk] at order
        exact (not_lt_of_ge order) (Nat.div_lt_self v0 prime.two_le)
      have quotient : lookup n r (key n r i / p) table = S (key n r i / p) p := by
        rw [lookup, state _ jt, if_neg (by omega), jk]
      have nextval : table.read i - p * (lookup n r (key n r i / p) table - base) =
          S (key n r i) (p + 1) := by
        rw [state i it, if_neg (by omega), quotient, base_ok, S_step prime square]
      apply ih (i + 1) (by omega)
      intro j hj
      rw [Table.read_write _ (it.trans_le fits) (hj.trans_le fits)]
      by_cases equal : j = i
      · subst j
        rw [if_pos rfl, if_pos (by omega), nextval]
      · rw [if_neg equal, state j hj]
        have same : j < i + 1 ↔ j < i := by omega
        simp only [same]
    next small =>
      intro j hj
      rw [state j hj]
      split
      · rfl
      · have below := (key_antitone lower (show i ≤ j by omega)).trans_lt (by omega : key n r i < p * p)
        exact (S_step_of_lt_square below).symm

private theorem advance_correct {d n r : ℕ}
    (lower : r * r ≤ n) (upper : n < (r + 1) * (r + 1)) (fits : 2 * r ≤ 2 ^ d)
    (fuel p : ℕ) (p2 : 2 ≤ p) (remaining : p + fuel = r + 1)
    (table : Table d) (state : Correct n r p table) :
    Correct n r (p + fuel) (advance n r fuel p table) := by
  induction fuel generalizing p table with
  | zero => simpa [advance] using state
  | succ fuel ih =>
    have base := lookup_correct upper state (show 0 < p - 1 by omega) (small_mem (by omega) (by omega))
    have next := lookup_correct upper state (show 0 < p by omega) (small_mem (by omega) (by omega))
    have detect : lookup n r (p - 1) table < lookup n r p table ↔ p.Prime := by
      rw [base, next, S_detect_prime p2]
      by_cases prime : p.Prime
      · simp only [prime, if_true, iff_true]
        omega
      · simp [prime]
    simp only [advance]
    rw [show p + (fuel + 1) = p + 1 + fuel by omega]
    apply ih (p + 1) (by omega) (by omega)
    by_cases prime : p.Prime
    · rw [if_pos (detect.mpr prime)]
      apply update_correct lower upper fits prime base (2 * r) 0 (by omega)
      intro j hj
      simpa using state j hj
    · rw [if_neg (fun h => prime (detect.mp h))]
      intro j hj
      rw [state j hj, S_step_of_not_prime prime]

/-- The executable quotient sieve returns the weighted prime prefix. -/
theorem primeSum_correct (n : ℕ) : primeSum n = ∑ p ∈ n.primesLE, p := by
  by_cases small : n ≤ 1
  · rw [primeSum, if_pos small]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    have := h.2.two_le
    omega
  · let r := n.sqrt
    have lower : r * r ≤ n := Nat.sqrt_le n
    have upper : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
    have r0 : 0 < r := Nat.sqrt_pos.mpr (by omega)
    have ready := advance_correct lower upper (depth_fits r) (r - 1) 2 (by omega) (by omega)
      (initial n r) (initial_correct lower)
    have key0 : key n r 0 = n := by simp [key, r0]
    have value := ready 0 (by omega)
    rw [key0, show 2 + (r - 1) = r + 1 by omega, S_terminal upper] at value
    simpa only [primeSum, if_neg small] using value

#print axioms Table.read_build
#print axioms Table.read_write
#print axioms address_correct
#print axioms primeSum_correct

end OMA.S_mo_212985.LegendreSieve.Executable
