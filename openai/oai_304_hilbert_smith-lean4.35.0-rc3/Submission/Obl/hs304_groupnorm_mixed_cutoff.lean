import Mathlib
import Submission.Obl.hs304_groupnorm_mixed_cutoff.Convolution
import Submission.Obl.hs304_groupnorm_mixed_cutoff.Radial
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.hs304_groupnorm_mixed_cutoff`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_groupnorm_mixed_cutoff`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_groupnorm_mixed_cutoff/`
belong to this obligation.
-/

open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise
namespace Submission.Obl.hs304_groupnorm_mixed_cutoff
lemma exists_mixed_cutoff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (l : GroupNorm G) (hl : Continuous (l : G → ℝ))
    (hcompat : ∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U)
    (K : Set G) (hK : K ∈ nhds (1 : G)) :
    ∃ (f : G → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous f ∧ HasCompactSupport f ∧
      f 1 = 1 ∧ (∀ x, x ∉ K → f x = 0) ∧ ∀ a b z,
      |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * l a * l b := by
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨V, hVc, hVn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨δ, hδ, hball⟩ := hcompat (V ∩ K) (inter_mem hVn hK)
  let ε := δ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : 2 * ε < δ := by dsimp [ε]; linarith
  have hsubV : {u : G | l u ≤ ε} ⊆ V := by
    intro u hu
    exact (hball (show l u < δ by dsimp [ε] at hu; linarith)).1
  let S : Set G := {u | l u ≤ ε}
  have hS : IsCompact S := hVc.of_isClosed_subset (isClosed_le hl continuous_const) hsubV
  have hSS : S * S ⊆ K := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hnorm := map_mul_le_add l a b
    exact (hball (show l (a * b) < δ by change l a ≤ ε at ha; change l b ≤ ε at hb; linarith)).2
  apply cutoff_of_bump (μ := μ) (continuous_radialBump l hl ε)
    (hasCompactSupport_radialBump l hl hε hVc hsubV) hS
    ((support_radialBump_subset l hε).trans fun u hu => show l u ≤ ε from hu.le) hSS
    (radialBump_inv l ε) (radialBump_one l ε) l (L := ε⁻¹) (by positivity)
  · intro a u
    simpa only [div_eq_mul_inv, mul_comm] using abs_radialBump_mul_left_sub_le l hε a u
  · intro u b
    simpa only [div_eq_mul_inv, mul_comm] using abs_radialBump_mul_right_sub_le l hε u b
end Submission.Obl.hs304_groupnorm_mixed_cutoff

theorem Submission.hs304_groupnorm_mixed_cutoff : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (l : GroupNorm G), Continuous (l : G → ℝ) → (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) → ∀ K : Set G, K ∈ nhds (1 : G) → ∃ (f : G → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous f ∧ HasCompactSupport f ∧ f 1 = 1 ∧ (∀ x : G, x ∉ K → f x = 0) ∧ ∀ a b z : G, |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * l a * l b := by
  intro G _ _ _ _ _ _ l hl hcompat K hK
  exact Submission.Obl.hs304_groupnorm_mixed_cutoff.exists_mixed_cutoff l hl hcompat K hK
