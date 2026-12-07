/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedMeshPath.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicChainMinimality
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeGrowth

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set MeasureTheory
open Submission.Lib.BR3RateModel

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- Matching is derived from the supplied finite bounds on the original
critical sequence, by actual cross-time chains and residual localization. -/
theorem aspect_matched (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u := by
  apply P.matched_of_chain_minimality hm
    (show 0 ≤ coherenceVariationConstant γ by unfold coherenceVariationConstant; positivity) Hbelow
  exact P.chain_minimality hγ hγ1 hβ hm.le Hbase Hbelow

/-- The actual matched depth path has a global Lipschitz extension, and
its SAME selected time profile has strictly positive derivative a.e. -/
theorem exists_matched_depth_extension (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    ∃ b : ℝ → ℝ, LipschitzWith (⟨1 + m, by linarith⟩ : NNReal) b ∧
      EqOn P.b b (Ioc 0 1) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m) ∧
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
        0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv R.time u ∧ deriv R.time u ≤ 1) := by
  have hmatch := P.aspect_matched hγ hγ1 hβ hm Hbase Hbelow
  obtain ⟨b, hblip, heq, hbrange, hbderiv⟩ := P.lipschitz_extension_of_match hm.le hmatch
  refine ⟨b, hblip, heq, hmatch, hbrange, ?_⟩
  filter_upwards [R.time_derivative_positive hγ hγ1 hm Hbase Hbelow,
    ae_restrict_mem measurableSet_Ioo] with u hS hu
  exact ⟨(hbderiv u hu).1, (hbderiv u hu).2, hS.1, hS.2⟩

end ScalarShapePath

/-- Construct a coherent matched path and its positive time rate from
one supplied critical input. No path or tangent certificate is an input. -/
theorem exists_matched_mesh_path {γ β m : ℝ} (F : CriticalInput γ β m)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    ∃ (S : CriticalDyadicMeshes F) (R : DyadicShapeTimeLimits S) (P : ScalarShapePath R.shape)
      (b : ℝ → ℝ), LipschitzWith (⟨1 + m, by linarith⟩ : NNReal) b ∧
      EqOn P.b b (Ioc 0 1) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m) ∧
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
        0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv R.time u ∧ deriv R.time u ≤ 1) := by
  obtain ⟨S⟩ := exists_critical_dyadic_meshes F hγ hγ1 hm.le Hbase
  obtain ⟨R⟩ := exists_dyadic_shape_time_limits S
  obtain ⟨P⟩ := exists_scalar_shape_path R.shape
  obtain ⟨b, hb⟩ := P.exists_matched_depth_extension hγ hγ1 hβ hm Hbase Hbelow
  exact ⟨S, R, P, b, hb⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
