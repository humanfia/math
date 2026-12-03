import Mathlib

namespace Submission.Obl.hs304_escape_window_topology

variable {G : Type*} [Group G]

/-- In a symmetric set with no nontrivial subgroup, only the identity has all its powers in the set. -/
lemma eq_one_of_forall_pow_mem (K : Set G)
    (hsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    {x : G} (hx : ∀ n : ℕ, x ^ n ∈ K) : x = 1 := by
  have hsub : (Subgroup.zpowers x : Set G) ⊆ K := by
    intro y hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    cases n with
    | ofNat n => simpa using hx n
    | negSucc n =>
      simpa only [zpow_negSucc] using (hsym (x ^ (n + 1))).mp (hx (n + 1))
  have hx' := Subgroup.mem_zpowers x
  rw [hNSS _ hsub] at hx'
  exact Subgroup.mem_bot.mp hx'

/-- The first exit is zero by convention when no power leaves the set. -/
noncomputable def exitTime (K : Set G) (x : G) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, x ^ n ∉ K then Nat.find h else 0

/-- The reciprocal first-exit gauge. -/
noncomputable def gauge (K : Set G) (x : G) : ℝ := 1 / (exitTime K x : ℝ)

lemma exitTime_pos (K : Set G) (h1 : (1 : G) ∈ K) {x : G}
    (hx : ∃ n : ℕ, x ^ n ∉ K) : 0 < exitTime K x := by
  classical
  rw [exitTime, dite_eq_left hx]
  by_contra h
  have heq : Nat.find hx = 0 := by omega
  have := Nat.find_spec hx
  simp [heq, h1] at this

lemma exitTime_inv (K : Set G) (hsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (x : G) : exitTime K x⁻¹ = exitTime K x := by
  classical
  have hp : ∀ n : ℕ, (x⁻¹) ^ n ∉ K ↔ x ^ n ∉ K := by
    intro n
    rw [inv_pow]
    exact not_congr (hsym (x ^ n)).symm
  have he : (∃ n : ℕ, (x⁻¹) ^ n ∉ K) ↔ ∃ n : ℕ, x ^ n ∉ K := exists_congr hp
  by_cases hx : ∃ n : ℕ, x ^ n ∉ K
  · rw [exitTime, dite_eq_left (he.mpr hx), exitTime, dite_eq_left hx]
    exact Nat.find_congr' (fun {n} => hp n)
  · rw [exitTime, dite_eq_right (fun hi => hx (he.mp hi)), exitTime, dite_eq_right hx]

lemma gauge_nonneg (K : Set G) (x : G) : 0 ≤ gauge K x := by
  exact one_div_nonneg.mpr (Nat.cast_nonneg _)

lemma gauge_eq_zero_iff (K : Set G) (h1 : (1 : G) ∈ K)
    (hsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (x : G) : gauge K x = 0 ↔ x = 1 := by
  classical
  constructor
  · intro hx
    by_cases he : ∃ n : ℕ, x ^ n ∉ K
    · have ht : (0 : ℝ) < exitTime K x := by exact_mod_cast exitTime_pos K h1 he
      exact False.elim ((one_div_pos.mpr ht).ne' hx)
    · exact eq_one_of_forall_pow_mem K hsym hNSS (not_exists_not.mp he)
  · rintro rfl
    simp [gauge, exitTime, h1]

lemma gauge_inv (K : Set G) (hsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (x : G) : gauge K x⁻¹ = gauge K x := by
  simp only [gauge, exitTime_inv K hsym]

/-- A finite power string lies in the set exactly up to the first exit. -/
lemma gauge_window (K : Set G) (h1 : (1 : G) ∈ K) (x : G) (n : ℕ) :
    (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * gauge K x ≤ 1 := by
  classical
  by_cases he : ∃ j : ℕ, x ^ j ∉ K
  · have ht : 0 < exitTime K x := exitTime_pos K h1 he
    have hw : (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ n < exitTime K x := by
      rw [exitTime, dite_eq_left he]
      constructor
      · intro h
        by_contra hn
        exact Nat.find_spec he (h _ (by omega))
      · intro hn i hi
        exact not_not.mp (Nat.find_min he (lt_of_le_of_lt hi hn))
    rw [hw, gauge, mul_one_div, div_le_one (by exact_mod_cast ht)]
    rw [← Nat.cast_add_one, Nat.cast_le]
    omega
  · have hall : ∀ i : ℕ, x ^ i ∈ K := not_exists_not.mp he
    simp [hall, gauge, exitTime]

end Submission.Obl.hs304_escape_window_topology
