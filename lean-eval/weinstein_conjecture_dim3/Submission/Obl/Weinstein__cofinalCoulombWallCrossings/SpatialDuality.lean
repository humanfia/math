-- Adapted from this LOT tree, o070/x0183 at fb27250, SpatialDuality.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, SpatialDuality.lean.
-- Adapted from this LOT tree, o060/x0156 at 41bfad9, SpatialDuality.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PositiveTests
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WeakResidual
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.WeakGauge

/-! # Detecting the magnetic bound and exact spinor equation by smooth test fields -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (physical_inner_pair)
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

def magneticMass (z : Domain g) := ∫ x, ∑ j, |(field g z x).1 j| ∂g.vol

omit [FiniteDimensional ℝ E] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem component_test {R : M → Variation} {δ : ℝ}
    (bound : ∀ z : Domain g, (∀ x, (field g z x).2.2 = 0) →
      |∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (R x)⟫ ∂g.vol| ≤ δ * magneticMass g z)
    (j : Fin 3) {ζ : M → ℝ} (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ) :
    |∫ x, ζ x*(R x).1 j ∂g.vol| ≤ δ*(∫ x, |ζ x| ∂g.vol) := by
  let b := fun (x : M) (k : Fin 3) => if k = j then ζ x else 0
  have hb : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b := contMDiff_pi_module_iff.mpr fun k => by
    by_cases h : k = j
    · simpa only [b,ite_eq_left h] using hζ
    · simpa only [b,ite_eq_right h] using (contMDiff_const (c := (0:ℝ)))
  let z := ofSmooth g (v := fun x => (b x,(0:Spinor),(0:ℝ))) (hb.prodMk_space (contMDiff_const.prodMk_space contMDiff_const))
  have p := bound z (fun _ => rfl)
  have row (x : M) : ⟪fiberEquiv (field g z x),fiberEquiv (R x)⟫ = ζ x * (R x).1 j := by
    rw [physical_inner_pair]
    change variationPair (b x,(0:Spinor),(0:ℝ)) (R x) = _
    simp [variationPair,b,ite_mul,realPair]
  have mass : magneticMass g z = ∫ x, |ζ x| ∂g.vol := by
    apply integral_congr_ae (.of_forall fun x => ?_)
    change ∑ k, |ite (k=j) (ζ x) 0| = _
    simp [apply_ite abs]
  simpa only [row,mass] using p

omit [T2Space M] in
theorem rows_of_tests {R : M → Variation} (hR : ContMDiff I 𝓘(ℝ,Variation) ∞ R) {δ : ℝ}
    (bound : ∀ z : Domain g, (∀ x, (field g z x).2.2 = 0) →
      |∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (R x)⟫ ∂g.vol| ≤ δ * magneticMass g z) :
    (∀ x j, |(R x).1 j| ≤ δ) ∧ ∀ x, (R x).2.1 = 0 := by
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  constructor
  · intro x j
    let f := fun x => (R x).1 j
    have hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f := ((ContinuousLinearMap.proj j).comp formPart).contDiff.contMDiff.comp hR
    have le (ζ : M → ℝ) (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ) (nn : ∀ p, 0 ≤ ζ p) :
        |∫ p, ζ p*f p ∂g.vol| ≤ δ*(∫ p, ζ p ∂g.vol) := by
      simpa only [abs_of_nonneg (nn _)] using component_test g bound j hζ
    have hi := le_of_positive_tests g.vol hf (b := δ) (fun ζ hζ nn => (le_abs_self _).trans (le ζ hζ nn)) x
    have lo := le_of_positive_tests g.vol hf.neg (b := δ) (fun ζ hζ nn => by
      simp only [mul_neg,integral_neg]
      exact (neg_le_abs _).trans (le ζ hζ nn)) x
    exact abs_le.mpr ⟨neg_le.mp lo,hi⟩
  · let ψ := fun x => (R x).2.1
    have hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ := spinPart.contDiff.contMDiff.comp hR
    let z := ofSmooth g (v := fun x => ((0:Fin 3 → ℝ),ψ x,(0:ℝ)))
      (contMDiff_const.prodMk_space (hψ.prodMk_space contMDiff_const))
    have q := bound z (fun _ => rfl)
    have mass : magneticMass g z = 0 := by
      change (∫ x : M, ∑ j : Fin 3, |(0:Fin 3 → ℝ) j| ∂g.vol) = 0
      simp
    have row (x : M) : ⟪fiberEquiv (field g z x),fiberEquiv (R x)⟫ =
        fiberPair (field g z x) (field g z x) := by
      rw [physical_inner_pair,fiberPair_apply]
      change variationPair ((0:Fin 3 → ℝ),ψ x,(0:ℝ)) (R x) = variationPair ((0:Fin 3 → ℝ),ψ x,(0:ℝ)) ((0:Fin 3 → ℝ),ψ x,(0:ℝ))
      simp [variationPair,ψ]
    simp only [row,mass,mul_zero,abs_nonpos_iff] at q
    have zero := (l2Pair_self_eq_zero g (field_smooth g z).continuous).mp q
    intro x
    exact congrArg (fun y : Variation => y.2.1) (congrFun zero x)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
