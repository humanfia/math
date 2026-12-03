import Submission.Obl.hs304_escape_commutators.Gauge

namespace Submission.Obl.hs304_escape_commutators

open Set Filter
open scoped Topology

variable {G : Type*} [Group G] {K V : Set G} {q r : G → ℝ}

/-- Inclusion of a finite `K` window in `V` bounds the `V` gauge by the `K` gauge. -/
theorem gauge_le_mul_of_powerWindow_subset
    (hK : (1 : G) ∈ K) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hr0 : ∀ x : G, 0 ≤ r x)
    (hq : WindowCharacterization K q) (hr : WindowCharacterization V r)
    {N : ℕ} (hN : 1 ≤ N) (hNV : powerWindow K N ⊆ V) (x : G) :
    r x ≤ ((N : ℝ) + 1) * q x := by
  have hV : (1 : G) ∈ V := hNV (one_mem_powerWindow hK N)
  by_cases hx : x = 1
  · simp only [hx, gauge_one hq0 hq hK, gauge_one hr0 hr hV, mul_zero, le_refl]
  obtain ⟨e, he, hpre, hexit⟩ := exists_first_exit hK hsymm hNSS hx
  let m : ℕ := (e - 1) / N
  have hmprod : N * m ≤ e - 1 := Nat.mul_div_le (e - 1) N
  have hpow : x ∈ powerWindow K (N * m) := by
    intro i hi
    exact hpre i (by omega)
  have hbound : ((m : ℝ) + 1) * r x ≤ 1 :=
    (hr x m).mp (pow_mem_powerWindow hNV hpow)
  have hbig : 1 < ((e : ℝ) + 1) * q x := by
    have hfail : ¬ x ∈ powerWindow K e := fun h => hexit (h e le_rfl)
    exact lt_of_not_ge fun h => hfail ((hq x e).mpr h)
  have heprod : e ≤ N * (m + 1) := by
    have hlt := Nat.lt_mul_div_succ (e - 1) (by omega : 0 < N)
    change e - 1 < N * (m + 1) at hlt
    omega
  have hreal : (e : ℝ) + 1 ≤ ((N : ℝ) + 1) * ((m : ℝ) + 1) := by
    have hreal' : (e : ℝ) ≤ (N : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast heprod
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hreal (hq0 x)
  have hcomp : ((m : ℝ) + 1) * r x <
      ((m : ℝ) + 1) * (((N : ℝ) + 1) * q x) := by
    calc
      ((m : ℝ) + 1) * r x ≤ 1 := hbound
      _ < ((e : ℝ) + 1) * q x := hbig
      _ ≤ (((N : ℝ) + 1) * ((m : ℝ) + 1)) * q x := hmul
      _ = ((m : ℝ) + 1) * (((N : ℝ) + 1) * q x) := by ring
  exact (lt_of_mul_lt_mul_left hcomp (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).le

/-- Two gauges for the same symmetric NSS set differ by at most a factor of two. -/
theorem gauge_le_twice
    (hK : (1 : G) ∈ K) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hr0 : ∀ x : G, 0 ≤ r x)
    (hq : WindowCharacterization K q) (hr : WindowCharacterization K r) (x : G) :
    r x ≤ 2 * q x := by
  have h := gauge_le_mul_of_powerWindow_subset hK hsymm hNSS hq0 hr0 hq hr
    (N := 1) le_rfl (powerWindow_subset le_rfl) x
  norm_num at h
  exact h

/-- The window interface entails approximate inversion symmetry even when the chosen gauge
itself is not exactly symmetric. -/
theorem gauge_inv_le_twice
    (hK : (1 : G) ∈ K) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q) (x : G) :
    q x⁻¹ ≤ 2 * q x := by
  apply gauge_le_twice hK hsymm hNSS hq0 (fun x => hq0 x⁻¹) hq
  intro x n
  exact (inv_mem_powerWindow_iff hsymm x n).symm.trans (hq x⁻¹ n)

/-- Quadratic commutator estimates transfer through global multiplicative comparisons. -/
theorem transfer_commutator_estimate
    (hq0 : ∀ x : G, 0 ≤ q x) (hr0 : ∀ x : G, 0 ≤ r x)
    {A B t D : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (ht : 0 < t) (hD : 1 ≤ D)
    (hqr : ∀ x : G, q x ≤ A * r x) (hrq : ∀ x : G, r x ≤ B * q x)
    (hcomm : ∀ x y : G, r x < t → r y < t →
      r (x * y * x⁻¹ * y⁻¹) ≤ D * r x * r y) :
    0 < t / B ∧ 1 ≤ A * D * B * B ∧
      ∀ x y : G, q x < t / B → q y < t / B →
        q (x * y * x⁻¹ * y⁻¹) ≤ (A * D * B * B) * q x * q y := by
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hAB : 1 ≤ A * D := by nlinarith
  have hABB : 1 ≤ A * D * B := by nlinarith
  refine ⟨div_pos ht hB0, by nlinarith, ?_⟩
  intro x y hx hy
  have hx' : r x < t := (hrq x).trans_lt (by
    have h := (lt_div_iff₀ hB0).mp hx
    simpa only [mul_comm] using h)
  have hy' : r y < t := (hrq y).trans_lt (by
    have h := (lt_div_iff₀ hB0).mp hy
    simpa only [mul_comm] using h)
  calc
    q (x * y * x⁻¹ * y⁻¹) ≤ A * r (x * y * x⁻¹ * y⁻¹) := hqr _
    _ ≤ A * (D * r x * r y) := mul_le_mul_of_nonneg_left (hcomm x y hx' hy') hA0
    _ ≤ A * (D * (B * q x) * (B * q y)) := by
      apply mul_le_mul_of_nonneg_left _ hA0
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hrq x) hD0
      · exact hrq y
      · exact hr0 y
      · exact mul_nonneg hD0 (mul_nonneg hB0.le (hq0 x))
    _ = (A * D * B * B) * q x * q y := by ring

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- A quadratic bound for one compact symmetric NSS neighbourhood transfers to
any other such neighbourhood and any gauge satisfying its window interface. -/
theorem transfer_escape_commutator_estimate
    (hKc : IsCompact K) (hK : K ∈ 𝓝 (1 : G))
    (hKsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hKNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hVc : IsCompact V) (hV : V ∈ 𝓝 (1 : G))
    (hVsymm : ∀ x : G, x ∈ V ↔ x⁻¹ ∈ V)
    (hVNSS : ∀ H : Subgroup G, (H : Set G) ⊆ V → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hr0 : ∀ x : G, 0 ≤ r x)
    (hq : WindowCharacterization K q) (hr : WindowCharacterization V r)
    (hcomm : ∃ t D : ℝ, 0 < t ∧ 1 ≤ D ∧
      ∀ x y : G, r x < t → r y < t →
        r (x * y * x⁻¹ * y⁻¹) ≤ D * r x * r y) :
    ∃ t D : ℝ, 0 < t ∧ 1 ≤ D ∧
      ∀ x y : G, q x < t → q y < t →
        q (x * y * x⁻¹ * y⁻¹) ≤ D * q x * q y := by
  obtain ⟨N, hN, hNV⟩ := exists_powerWindow_subset hKc hK hKsymm hKNSS hV
  obtain ⟨M, hM, hMK⟩ := exists_powerWindow_subset hVc hV hVsymm hVNSS hK
  have hqr : ∀ x : G, q x ≤ ((M : ℝ) + 1) * r x :=
    gauge_le_mul_of_powerWindow_subset (mem_of_mem_nhds hV) hVsymm hVNSS hr0 hq0
      hr hq hM hMK
  have hrq : ∀ x : G, r x ≤ ((N : ℝ) + 1) * q x :=
    gauge_le_mul_of_powerWindow_subset (mem_of_mem_nhds hK) hKsymm hKNSS hq0 hr0
      hq hr hN hNV
  obtain ⟨t, D, ht, hD, hbound⟩ := hcomm
  have hA : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hB : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨ht', hD', hbound'⟩ := transfer_commutator_estimate hq0 hr0 hA hB ht hD hqr hrq hbound
  exact ⟨t / ((N : ℝ) + 1), ((M : ℝ) + 1) * D * ((N : ℝ) + 1) * ((N : ℝ) + 1),
    ht', hD', hbound'⟩

end Topology

end Submission.Obl.hs304_escape_commutators
