import Submission.Lib.FloerStationaryApproximation
import Submission.Lib.MonopoleActionArcs.Coupling
import Submission.Obl.Weinstein__boundedCoulombGauge
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Gauge

/-! # Coulomb representatives of approximate stationary values -/

noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FloerStationaryApproximation Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__gradedMonopoleTubeCompactness (grading_gauge_invariant)
open Submission.Obl.Weinstein__framedPrimitivePairing (spinor_moment_norm)
open MeasureTheory Filter Set Module SpectralBands

open scoped ContDiff Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

structure NearSolution (h : OneForm I (M := M)) (r K δ : ℝ) (u : Configuration I M) : Prop where
  smooth : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor
  exterior : IsExteriorDerivative I u.potential u.curvature
  spin : ∀ x, realPair (u.spinor x) (u.spinor x) ≤ K
  dirac : ∀ x, ‖g.frame.dirac (g.frame.components u.potential) u.spinor x‖ ≤ δ
  magnetic : ∀ x i, |g.frame.magnetic u.curvature x i -
    r * (moment i (u.spinor x) - g.frame.components a x i) -
    g.frame.curl (g.frame.components h) x i| ≤ δ

structure WindowLabel (r : ℝ) (d : ℤ) (δ : ℝ) (u : Configuration I M) : Prop where
  cert : ∃ j : ℤ, HasGrading g r u j ∧ j - (windowRank g r u 1 δ : ℤ) ≤ d ∧ d ≤ j + (negativeRank g r u δ : ℤ)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M]

set_option linter.unusedSectionVars false in
theorem NearSolution.gauge {h : OneForm I (M := M)} {r K δ : ℝ} {u : Configuration I M}
    (hu : NearSolution g h r K δ u) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (hunit : ∀ x, q x * star (q x) = 1) : NearSolution g h r K δ (gaugeChange hq u) := by
  refine ⟨(ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (hq.prodMk_space hu.smooth), exterior_add_phaseConnection hq hunit hu.exterior, ?_, ?_, ?_⟩
  · intro x
    simpa only [gaugeChange,realPair_unit_phase (hunit x)] using hu.spin x
  · intro x
    let A := g.frame.components (phaseConnection hq)
    let B := g.frame.components u.potential
    have hn : ‖q x‖ = 1 := by
      have hn := congrArg norm (hunit x)
      rw [norm_mul,norm_star,norm_one] at hn
      nlinarith [norm_nonneg (q x)]
    change ‖g.frame.dirac (fun y j => B y j + A y j) (fun y => q y • u.spinor y) x‖ ≤ δ
    rw [dirac_phase g.frame A B hq hu.smooth (fun j y => unit_phase_derivative hq hunit y (g.frame.vec j y)),
      norm_smul,hn,one_mul]
    exact hu.dirac x
  · intro x i
    simpa only [gaugeChange,moment_unit_phase (hunit x)] using hu.magnetic x i

theorem WindowLabel.gauge {r δ : ℝ} {d : ℤ} {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hd : WindowLabel g r d δ u)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1) :
    WindowLabel g r d δ (gaugeChange hq u) := by
  let w := gaugeChange hq u
  have hB (y j) : 1 * g.frame.components w.potential y j =
      1 * g.frame.components u.potential y j + g.frame.components (phaseConnection hq) y j := by simp [w,gaugeChange,Frame.components]
  have hΦ (x) : (1*Real.sqrt (2*r)) • w.spinor x = q x • ((1*Real.sqrt (2*r)) • u.spinor x) :=
    smul_comm .. 
  have hp := (spectrum_gauge_equivalent g hq h1 hB hΦ δ).2
  obtain ⟨j,hj,lo,hi⟩ := hd.cert
  refine ⟨j,(grading_gauge_invariant g hq h1 r u hu j).mpr hj,?_,?_⟩
  · change j - (windowRank g r w 1 δ : ℤ) ≤ d
    rw [← hp]
    exact lo
  suffices hn : negativeRank g r u δ ≤ negativeRank g r w δ by exact hi.trans (add_le_add_right (Int.ofNat_le.mpr hn) j)
  let T := changeVariationEquiv q h1
  have hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor :=
    (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp (hq.prodMk_space hu)
  let := VariationHilbert.finite_of_resolution g hw r 1
    (VariationHilbert.hessian_resolution_of_weak_eigen g hw r 1 (fun e _ he => weakEigen_smooth_rep g r w 1 e hw he)).some
    (J := Ico (-δ) 0) (R := |δ|) (fun e he => abs_le.mpr
      ⟨(neg_le_neg (le_abs_self δ)).trans he.1,he.2.le.trans (abs_nonneg _)⟩)
  let J := Ico (-δ) 0
  change finrank ℝ (band g r u 1 J) ≤ finrank ℝ (band g r w 1 J)
  rw [(Submodule.equivMapOfInjective T.toLinearMap T.injective (band g r u 1 J)).finrank_eq]
  apply Submodule.finrank_mono
  rw [band,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,⟨e,he,hv⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨e,he,changeVariation_smooth hq hv.1,fun x => ?_⟩
  change hessian g r w 1 (fun y => changeVariation (q y) (v y)) x = e • changeVariation (q x) (v x)
  rw [hessian_phase_intertwines g hq h1 hB hΦ hv.1,hv.2,map_smul]

theorem abs_moment_le (s : Spinor) (i : Fin 3) : |moment i s| ≤ realPair s s := by
  have h := Finset.single_le_sum (f := fun j : Fin 3 => (moment j s)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [spinor_moment_norm] at h
  have hs := Submission.Lib.SpinorFrame.realPair_self_eq_sq_norms s
  exact (sq_le_sq.mp h).trans (le_of_eq (abs_of_nonneg (by rw [hs]; positivity)))

theorem abs_contact_component (x : M) (i : Fin 3) : |g.frame.components a x i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j : Fin 3 => (g.frame.components a x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [g.unit] at h
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- At fixed coupling the bounded Coulomb gauge applied to the difference from
the perturbing potential preserves both the action and the allowed labels. -/
theorem coulomb_representatives [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
    (h : OneForm I (M := M)) (r K : ℝ) :
    ∃ A : ℝ, ∀ (δ v : ℝ) (d : ℤ), δ ≤ 1 → v ∈ approximateValues g h r d K δ →
      ∃ u : Configuration I M, NearSolution g h r K δ u ∧ WindowLabel g r d δ u ∧
        v = criticalValue g h r u ∧
        (∀ x, g.frame.divergence (fun y => g.frame.components u.potential y - g.frame.components h y) x = 0) ∧
        (∫ x, ∑ j, (g.frame.components u.potential x j - g.frame.components h x j)^2 ∂g.vol) ≤ A := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨A,rep⟩ := Submission.Weinstein.boundedCoulombGauge E H I M a c g (1 + |r| * (K+1))
  refine ⟨A,?_⟩
  rintro δ v d hδ ⟨u,j,hs,he,hspin,hdir,hmag,hj,hl,hh,rfl⟩
  let P := u.potential + (-1:ℝ) • h
  let z : Configuration I M := ⟨P,frameExterior g.frame P,u.spinor⟩
  obtain ⟨y,⟨q,hq,hunit,_,_,hP⟩,hdiv,hA⟩ := rep z (frameExterior_derivative g.frame P) (by
    intro x i
    change |g.frame.magnetic (frameExterior g.frame P) x i| ≤ _
    rw [frame_magnetic_curl _ (frameExterior_derivative _ _),show P = _ from rfl,curl_add_smul,
      ← frame_magnetic_curl _ he]
    have hm := (abs_moment_le (u.spinor x) i).trans (hspin x)
    have ha := abs_contact_component g x i
    have hrm := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hm ha)) (abs_nonneg r)
    rw [← abs_mul] at hrm
    have hd := (hmag x i).trans hδ
    rw [abs_le] at hd hrm ⊢
    constructor <;> linarith [hd.1,hd.2,hrm.1,hrm.2])
  let w := gaugeChange hq u
  have eq : (fun x => g.frame.components w.potential x - g.frame.components h x) =
      g.frame.components y.potential := by
    funext x i
    have hp := hP x (g.frame.vec i x)
    change u.potential x _ + phaseConnection hq x _ - h x _ = y.potential x _
    change y.potential x _ = u.potential x _ + (-1:ℝ) * h x _ + phaseConnection hq x _ at hp
    linarith
  refine ⟨w,NearSolution.gauge g ⟨hs,he,hspin,hdir,hmag⟩ hq hunit,
    WindowLabel.gauge g hs ⟨j,hj,hl,hh⟩ hq hunit,?_,by rw [eq]; exact hdiv,?_⟩
  · unfold criticalValue
    rw [charge_gaugeChange g hq hunit h u he]
    rfl
  · convert hA using 1
    congr 1
    funext x
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (congrFun (congrFun eq x) j)

end Submission.Obl.Weinstein__stationaryWindowActionConcentration
