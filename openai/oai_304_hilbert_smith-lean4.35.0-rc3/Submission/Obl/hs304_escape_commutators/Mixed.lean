import Submission.Obl.hs304_escape_commutators.Conjugation
import Submission.Obl.hs304_escape_commutators.Differences

namespace Submission.Obl.hs304_escape_commutators

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G]

/-- A compact cube contains all basepoints relevant to two small left translations. -/
theorem mem_cube_of_mul_mul_mem {K : Set G}
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    {x y z : G} (hx : x ∈ K) (hy : y ∈ K) (hxyz : x * y * z ∈ K) :
    z ∈ K * K * K := by
  have hz : (y⁻¹ * x⁻¹) * (x * y * z) ∈ K * K * K :=
    mul_mem_mul (mul_mem_mul ((hsymm y).mp hy) ((hsymm x).mp hx)) hxyz
  have heq : (y⁻¹ * x⁻¹) * (x * y * z) = z := by group
  rwa [heq] at hz

/-- A mixed left/right bound becomes a two-left bound after compact conjugation control. -/
theorem second_difference_le_of_mixed_difference {K : Set G} {q : G → ℝ}
    (hK : (1 : G) ∈ K) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    (f : G → ℝ) {C E : ℝ} (hC : 0 ≤ C) (hE : 1 ≤ E)
    (hsupp : ∀ z : G, z ∉ K → f z = 0)
    (hconj : ∀ z ∈ K * K * K, ∀ x : G, q (z⁻¹ * x * z) ≤ E * q x)
    (hmixed : ∀ a b z : G,
      |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * q a * q b)
    (x y z : G) (hx : q x < 1 / 2) (hy : q y < 1 / 2) :
    |f (x * y * z) - f (x * z) - f (y * z) + f z| ≤ (C * E) * q x * q y := by
  have hxK := (mem_iff_gauge_le_half hq hK x).mpr hx.le
  have hyK := (mem_iff_gauge_le_half hq hK y).mpr hy.le
  by_cases hz : z ∈ K * K * K
  · have hmix := hmixed x (z⁻¹ * y * z) z
    have hxyz : x * z * (z⁻¹ * y * z) = x * y * z := by group
    have hyz : z * (z⁻¹ * y * z) = y * z := by group
    rw [hxyz, hyz] at hmix
    calc
      |f (x * y * z) - f (x * z) - f (y * z) + f z| ≤
          C * q x * q (z⁻¹ * y * z) := hmix
      _ ≤ C * q x * (E * q y) :=
        mul_le_mul_of_nonneg_left (hconj z hz y) (mul_nonneg hC (hq0 x))
      _ = (C * E) * q x * q y := by ring
  · have hxyz : x * y * z ∉ K := fun h => hz (mem_cube_of_mul_mul_mem hsymm hxK hyK h)
    have hxz : x * z ∉ K := by
      intro h
      exact hz (mem_cube_of_mul_mul_mem hsymm hxK hK (by simpa using h))
    have hyz : y * z ∉ K := by
      intro h
      exact hz (mem_cube_of_mul_mul_mem hsymm hyK hK (by simpa using h))
    have hzK : z ∉ K := by
      intro h
      exact hz (mem_cube_of_mul_mul_mem hsymm hK hK (by simpa using h))
    rw [hsupp _ hxyz, hsupp _ hxz, hsupp _ hyz, hsupp _ hzK]
    simp only [sub_self, add_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (le_trans zero_le_one hE)) (hq0 x)) (hq0 y)

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The elementary part of the convolution route: a mixed-difference cutoff for an
escape gauge yields its quadratic commutator estimate. -/
theorem commutator_estimate_of_mixed_cutoff {K : Set G} {q : G → ℝ}
    (hKc : IsCompact K) (hK : K ∈ 𝓝 (1 : G))
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    (f : G → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf1 : f 1 = 1)
    (hsupp : ∀ z : G, z ∉ K → f z = 0)
    (hmixed : ∀ a b z : G,
      |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * q a * q b) :
    ∃ t D : ℝ, 0 < t ∧ 1 ≤ D ∧
      ∀ x y : G, q x < t → q y < t →
        q (x * y * x⁻¹ * y⁻¹) ≤ D * q x * q y := by
  obtain ⟨E, hE, hconj⟩ := exists_uniform_conjugation_bound hKc hK hsymm hNSS hq0 hq
    ((hKc.mul hKc).mul hKc)
  apply commutator_estimate_of_cutoff (mem_of_mem_nhds hK) hsymm hNSS hq0 hq f
    (t := 1 / 2) (C := C * E) (c := 1) (by norm_num) (by norm_num)
    (by simp only [hf1, le_refl]) hsupp
  exact second_difference_le_of_mixed_difference (mem_of_mem_nhds hK) hsymm hq0 hq
    f hC hE hsupp hconj hmixed

end Topology

end Submission.Obl.hs304_escape_commutators
