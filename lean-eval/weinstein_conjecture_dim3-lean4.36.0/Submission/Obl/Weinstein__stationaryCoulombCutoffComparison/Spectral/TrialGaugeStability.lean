-- Adapted from this LOT tree, o060 at f6e9829, TrialGaugeStability.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeInverse

/-! # Quantitative stability of compressed Hessians in the physical graph norm -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open VariationHilbert GaugeInertia MorseIndex Module Filter DiscreteSpectral
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A perturbation smaller than half the inverse gap preserves the count
and leaves a quantitative lower bound for the new compression. -/
theorem stable_compression (T : Submodule ℝ V) [FiniteDimensional ℝ T] (A B : End ℝ V)
    (ha : A.IsSymmetric) (hb : B.IsSymmetric) {G : ℝ} (pos : 0 < G)
    (inverse : ∀ v : T, ‖(v:V)‖+‖A v‖ ≤ G*‖compression A T v‖)
    (small : ∀ v : T, ‖B v-A v‖ ≤ (1/(2*G))*(‖(v:V)‖+‖A v‖)) :
    below (compression B T) 0 = below (compression A T) 0 ∧
      ∀ v : T, (1/(2*G))*‖v‖ ≤ ‖compression B T v‖ := by
  let a := compression A T
  let b := compression B T
  have p : 0 < (1/(2*G)) := by positivity
  have diff (v : T) : ‖b v-a v‖ ≤ ‖a v‖/2 := by
    have proj := T.norm_orthogonalProjectionOnto_apply_le (B v-A v)
    rw [map_sub] at proj
    refine (proj.trans (small v)).trans ((mul_le_mul_of_nonneg_left (inverse v) p.le).trans_eq ?_)
    change 1/(2*G)*(G*‖a v‖) = ‖a v‖/2
    field_simp
  have gap : Gap a 0 := by
    intro v hv
    have iv := inverse v
    change ‖(v:V)‖+‖A v‖ ≤ G*‖a v‖ at iv
    rw [hv,zero_smul,norm_zero,mul_zero] at iv
    exact Subtype.ext (norm_eq_zero.mp (by linarith only [iv,norm_nonneg (v:V),norm_nonneg (A v)]))
  refine ⟨(below_zero_of_relative (compression_symmetric A T ha) (compression_symmetric B T hb) gap diff).symm,?_⟩
  intro v
  have cmp := norm_le_norm_sub_add (a v) (b v)
  rw [norm_sub_rev (a v) (b v)] at cmp
  have low : ‖a v‖ ≤ 2*‖b v‖ := by linarith only [cmp,diff v]
  have inv : ‖v‖ ≤ G*‖a v‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans (inverse v)
  rw [one_div,← div_eq_inv_mul]
  apply (div_le_iff₀ (show 0 < 2*G by positivity)).mpr
  exact inv.trans ((mul_le_mul_of_nonneg_left low pos.le).trans_eq (by ring))

/-- A scalar threshold and a coefficient displacement each enter linearly
in the graph-relative error. -/
theorem shifted_change (A B : End ℝ V) {K ε σ : ℝ} (hε : 0 ≤ ε)
    (hσ : |σ| ≤ ε) (compare : ∀ v, ‖B v-A v‖ ≤ K*ε*(‖v‖+‖A v‖)) (v : V) :
    ‖(B+σ • (LinearMap.id : End ℝ V)) v-A v‖ ≤ (K+1)*ε*(‖v‖+‖A v‖) := by
  have eq : (B+σ • (LinearMap.id : End ℝ V)) v-A v = (B v-A v)+σ • v := by
    change B v+σ • v-A v = _; abel
  rw [eq]
  have shift : ‖σ • v‖ ≤ ε*(‖v‖+‖A v‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε)
  exact (norm_add_le _ _).trans ((add_le_add (compare v) shift).trans_eq (by ring))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem smooth_preimage {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1)
    (w : Configuration I M) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) :
    ∃ v : Configuration I M, ContMDiff I 𝓘(ℝ,Spinor) ∞ v.spinor ∧ gaugeChange hq v = w := by
  let v : Configuration I M := ⟨w.potential - phaseConnection hq,w.curvature,fun x => star (q x) • w.spinor x⟩
  have hv : ContMDiff I 𝓘(ℝ,Spinor) ∞ v.spinor :=
    ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp
      (Complex.conjCLE.contDiff.contMDiff.comp hq)).clm_apply hw
  refine ⟨v,hv,?_⟩
  have spin : (fun x => q x • (star (q x) • w.spinor x)) = w.spinor := funext fun x => by
    rw [smul_smul,unit,one_smul]
  change Configuration.mk (w.potential - phaseConnection hq + phaseConnection hq) w.curvature _ = w
  rw [sub_add_cancel,spin]

/-- The raw trial may be arbitrary. A single coefficient bound controls its
endpoint operator relative to any smooth gauge transform of the fixed center. -/
theorem raw_graph_bound {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1)
      {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ) (v : Domain g),
      ‖operator g hw s 1 v - operator g (smooth hq hu) r 1 v‖ ≤
        K * coefficientDistance g (smooth hq hu) r hw s * (‖v‖+‖operator g (smooth hq hu) r 1 v‖) := by
  obtain ⟨K,hK,all⟩ := graph_bound g hu r
  refine ⟨K,hK,?_⟩
  intro q hq unit w hw s v
  obtain ⟨w₀,h₀,rfl⟩ := smooth_preimage hq unit w hw
  rw [show coefficientDistance g (smooth hq hu) r hw s = coefficientDistance g hu r h₀ s from
    distance g hq unit hu r h₀ s]
  exact all hq unit h₀ s v

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
