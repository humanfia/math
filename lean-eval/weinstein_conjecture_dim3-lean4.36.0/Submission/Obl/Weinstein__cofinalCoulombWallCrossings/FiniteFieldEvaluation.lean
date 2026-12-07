-- Adapted from this LOT tree, o070/x0183 at fb27250, FiniteFieldEvaluation.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, FiniteFieldEvaluation.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, FiniteFieldEvaluation.lean.
import Mathlib

/-! # Joint smoothness and temporal differentiation of finite spatial fields -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.FiniteFields

open Module
open scoped ContDiff Manifold

variable {E H M V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth finite coordinates give a jointly smooth field on the spacetime cylinder. -/
theorem smooth (A : V →ₗ[ℝ] (M → Y)) (spatial : ∀ w, ContMDiff I 𝓘(ℝ,Y) ∞ (A w))
    {v : ℝ → V} (hv : ContDiff ℝ ∞ v) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,Y) ∞ (fun z : ℝ × M => A (v z.1) z.2) := by
  let b := finBasis ℝ V
  have expansion (u : V) (x : M) : A u x = ∑ i, (b.coord i u) • (A (b i) x) := by
    conv_lhs => rw [← b.sum_repr u,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply]
    rfl
  rw [show (fun z : ℝ × M => A (v z.1) z.2) =
    (fun z => ∑ i, (b.coord i (v z.1)) • A (b i) z.2) from funext (fun z => expansion (v z.1) z.2)]
  apply ContMDiff.sum
  intro i _
  have c : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => b.coord i (v z.1)) :=
    (((b.coord i).toContinuousLinearMap.contDiff.comp hv).contMDiff).comp contMDiff_fst
  have a : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,Y) ∞ (fun z : ℝ × M => A (b i) z.2) :=
    (spatial _).comp contMDiff_snd
  exact (contDiff_fst.smul contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ × Y => p.1 • p.2)).contMDiff.comp
    (c.prodMk_space a)

/-- At a fixed spatial point evaluation is a continuous linear map on a finite trial. -/
def atPoint (A : V →ₗ[ℝ] (M → Y)) (x : M) : V →L[ℝ] Y :=
  ((LinearMap.proj x).comp A).toContinuousLinearMap

omit [TopologicalSpace M] in
theorem hasDerivAt (A : V →ₗ[ℝ] (M → Y)) (x : M) {v : ℝ → V} {w : V} {t : ℝ}
    (h : HasDerivAt v w t) : HasDerivAt (fun s => A (v s) x) (A w x) t :=
  (atPoint A x).hasFDerivAt.comp_hasDerivAt t h

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.FiniteFields
