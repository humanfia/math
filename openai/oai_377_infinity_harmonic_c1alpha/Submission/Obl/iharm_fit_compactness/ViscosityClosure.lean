import Submission.Obl.iharm_visc_stability
import Submission.Lib.IHarmTransform

namespace Submission.Obl.iharm_fit_compactness

open Filter Set Topology
open Submission.Seed.IHarm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A fixed continuous direction can be used on both sides of viscosity stability. -/
lemma dirSubsolution_limit {ξ : (V →L[ℝ] ℝ) → V} {v : ℕ → V → ℝ} {f : V → ℝ}
    (hξ : Continuous ξ) (hc : ∀ n, Continuous (v n))
    (hl : TendstoLocallyUniformly v f atTop)
    (hs : ∀ n, IsDirSubsolution ξ univ (v n)) :
    IsDirSubsolution ξ univ f := by
  have hξl : TendstoLocallyUniformly (fun _ : ℕ => ξ) ξ atTop := by
    intro u hu x
    refine ⟨univ, univ_mem, Eventually.of_forall ?_⟩
    intro n y hy
    exact refl_mem_uniformity hu
  exact Submission.iharm_visc_stability V univ v f (fun _ => ξ) ξ
    isOpen_univ (fun n => (hc n).continuousOn) hl.tendstoLocallyUniformlyOn
    hξ hξl (Eventually.of_forall hs)

/-- Lower viscosity inequalities pass by applying stability to the negated functions. -/
lemma dirSupersolution_limit {ξ : (V →L[ℝ] ℝ) → V} {v : ℕ → V → ℝ} {f : V → ℝ}
    (hξ : Continuous ξ) (hc : ∀ n, Continuous (v n))
    (hl : TendstoLocallyUniformly v f atTop)
    (hs : ∀ n, ∀ z : V, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = v n z →
      (∀ᶠ y in nhds z, φ y ≤ v n y) →
        fderiv ℝ (fderiv ℝ φ) z (ξ (fderiv ℝ φ z)) (ξ (fderiv ℝ φ z)) ≤ 0) :
    ∀ z : V, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = f z →
      (∀ᶠ y in nhds z, φ y ≤ f y) →
        fderiv ℝ (fderiv ℝ φ) z (ξ (fderiv ℝ φ z)) (ξ (fderiv ℝ φ z)) ≤ 0 := by
  have hn : ∀ n, IsDirSubsolution (fun L => ξ (-L)) univ (fun y => -v n y) := by
    intro n
    apply Submission.Lib.IHarmTransform.dirSubsolution_neg_iff.mpr
    intro z hz
    exact hs n z
  have hl' : TendstoLocallyUniformly (fun n y => -v n y) (fun y => -f y) atTop :=
    uniformContinuous_neg.comp_tendstoLocallyUniformly hl
  have hlim := dirSubsolution_limit (hξ.comp continuous_neg) (fun n => (hc n).neg) hl' hn
  intro z
  exact (Submission.Lib.IHarmTransform.dirSubsolution_neg_iff.mp hlim) z (mem_univ z)

/-- The direction occurring in the limiting equation is continuous. -/
lemma continuous_spaceTime_direction {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ)
    (hd : ∀ L, d L = ((InnerProductSpace.toDual ℝ E).symm
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) : Continuous d := by
  have heq : d = fun L => ((InnerProductSpace.toDual ℝ E).symm
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ)) := funext hd
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (continuous_id.clm_comp continuous_const)).prodMk continuous_const

end Submission.Obl.iharm_fit_compactness
