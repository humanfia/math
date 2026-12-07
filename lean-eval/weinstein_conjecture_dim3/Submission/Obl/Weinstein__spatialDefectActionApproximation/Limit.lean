import Submission.Obl.Weinstein__spatialDefectActionApproximation.GraphBounds
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.WindowGradeLimits
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.SmoothPerturbations

/-! # The capped stationary action at a graph limit -/

noncomputable section
namespace Submission.Obl.Weinstein__spatialDefectActionApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FloerStationaryApproximation
open Submission.Lib.FramedFloerTransport
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__parametricIrreducibleTransversality (form_ext)
open MeasureTheory Filter Set CoulombAction EndpointGrade
open scoped ContDiff Manifold Topology ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "U" => referenceConfig g h
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "L" => graphL4 g h₀ 0 1
local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem action_of_state {u : Configuration I M} {r K ε : ℝ} (hu : Measured g h r K ε u) :
    graphCriticalValue g h r (G (state g h r hu.smooth)) = criticalValue g h r u := by
  apply graphCriticalValue_eq g h _ (fun _ => rfl) r u _ hu.exterior
  apply form_ext g.frame
  intro x j
  change g.frame.components u.potential x j = g.frame.components h x j +
    g.frame.components (connectionForm g (state g h r hu.smooth)) x j
  rw [connection_components]
  change g.frame.components u.potential x j = g.frame.components h x j + (field g (state g h r hu.smooth) x).1 j
  rw [state_field]
  exact (add_sub_cancel _ _).symm

private theorem distance_of_states (r : ℝ) {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) :
    coefficientDistance g hu r hw r = dist (L (G (state g h r hw))) (L (G (state g h r hu))) := by
  have diff : ofSmooth g (displacement_smooth g hu hw (r := r) (s := r)) =
      state g h r hw - state g h r hu := by
    apply field_injective g
    funext x
    change displacement g r u r w x = field g (state g h r hw) x - field g (state g h r hu) x
    rw [state_field, state_field]
    apply Prod.ext (sub_sub_sub_cancel_right ..).symm
    exact Prod.ext rfl (sub_zero _).symm
  rw [dist_eq_norm,graphL4_test,graphL4_test,← map_sub,coefficientDistance,diff]

omit [T2Space M] [I.Boundaryless] in
/-- Strong convergence of the physical coefficients passes the precise quadratic cap to a
smooth endpoint. The conversion back to the unscaled spinor uses the fixed positive coupling. -/
theorem spinor_cap_of_limit {r K : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (w : ℕ → Configuration I M)
    (hw : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w n).spinor)
    (cap : ∀ n x, realPair ((w n).spinor x) ((w n).spinor x) ≤ K)
    (lim : Tendsto (fun n => coefficientDistance g hu r (hw n) r) atTop (𝓝 0)) :
    ∀ x, realPair (u.spinor x) (u.spinor x) ≤ K := by
  let α := Real.sqrt (2*r)
  have hα : α ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let z := fun n => ofSmooth g (displacement_smooth g hu (hw n) (r := r) (s := r))
  have l4 : Tendsto (fun n => smoothAsL4 g (z n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr lim
  obtain ⟨φ,_,point⟩ := (tendstoInMeasure_of_tendsto_Lp l4).exists_seq_tendsto_ae
  let mass := fun s : Spinor => realPair s s
  have cm : Continuous mass := by
    simp only [mass, Submission.Lib.SpinorFrame.realPair_self_eq_sq_norms]
    fun_prop
  have aeCap : ∀ᵐ x ∂g.vol, mass (u.spinor x) ≤ K := by
    filter_upwards [point, ae_all_iff.mpr (fun n => smoothAsL4_ae g (z n)),
      Lp.coeFn_zero (E := Variation) (p := 4) (μ := g.vol)] with x hx hxz hx0
    let read := fun v : Variation => α⁻¹ • v.2.1 + u.spinor x
    have cr : Continuous read := by dsimp [read]; fun_prop
    have lim' : Tendsto (fun n => field g (z (φ n)) x) atTop (𝓝 0) := by
      rw [← show (0 : Lp Variation 4 g.vol) x = 0 from hx0]
      exact hx.congr fun n => hxz (φ n)
    have get (n : ℕ) : read (field g (z n) x) = (w n).spinor x := by
      change α⁻¹ • (α • (w n).spinor x - α • u.spinor x) + u.spinor x = _
      rw [← smul_sub,smul_smul,inv_mul_cancel₀ hα,one_smul,sub_add_cancel]
    have hu' : read 0 = u.spinor x := by simp [read]
    have lc := ((cm.comp cr).tendsto (0 : Variation)).comp lim'
    rw [Function.comp_apply,hu'] at lc
    exact le_of_tendsto lc (.of_forall fun n => by
      change mass (read (field g (z (φ n)) x)) ≤ K
      rw [get]
      exact cap _ _)
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have cp := cm.comp hu.continuous
  have he : (fun x => min (mass (u.spinor x)) K) = fun x => mass (u.spinor x) :=
    Measure.eq_of_ae_eq (aeCap.mono fun x hx => min_eq_left hx) (cp.min continuous_const) cp
  exact fun x => min_eq_left_iff.mp (congrFun he x)

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

open Submission.Obl.Weinstein__chargeBoundInFixedGrading
  (regular_hessian_square frame_components_continuous) in
private theorem endpoint_grade {u : Configuration I M} {r : ℝ}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : ∃ j, HasGrading g r u j := by
  have square := regular_hessian_square g r (fun _ => u) Prod.fst (fun _ => hu)
    ((frame_components_continuous g u.potential).comp continuous_snd) (hu.continuous.comp continuous_snd)
    continuous_fst
  obtain ⟨j,_,_,_,hj,_⟩ := square.indices
  exact ⟨j,(Submission.Obl.Weinstein__chargeBoundInFixedGrading.hasGrading_iff_windowIndex g r u j).mpr hj⟩

private theorem grade_at_limit {r : ℝ} {e d : ℤ}
    (sign : e = 1 ∨ e = -1) (margin : ReducibleMargin g h r e (e*d))
    (regular : ∀ u, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0)
    {u : Configuration I M} (hu : Solves g h r u) (w : ℕ → Configuration I M)
    (hw : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w n).spinor)
    (lim : Tendsto (fun n => coefficientDistance g hu.1 r (hw n) r) atTop (𝓝 0))
    {ε : ℕ → ℝ} (zero : Tendsto ε atTop (𝓝 0)) (grade : ∀ n, WindowLabel g r d (ε n) (w n)) :
    HasGrading g r u d := by
  obtain ⟨width,η,hwidth,hη,compare⟩ := grade_interval_L4 g r hu.1
  obtain ⟨n,hn,hε⟩ := ((lim.eventually (gt_mem_nhds hη)).and (zero.eventually (gt_mem_nhds hwidth))).exists
  obtain ⟨k,hk,hlo,hhi⟩ := (grade n).cert
  have cmp {j} (hj : HasGrading g r u j) := compare (hw n) hn hε.le hj hk hlo hhi
  have hirr : u.spinor ≠ 0 := by
    intro hu0
    obtain ⟨j,hj,beyond⟩ := margin u hu hu0
    obtain ⟨lo,hi,_⟩ := cmp hj
    rcases sign with rfl | rfl <;> simp only [one_mul,neg_one_mul] at beyond <;> omega
  obtain ⟨j,hj⟩ := endpoint_grade g hu.1
  exact ((cmp hj).2.2 (regular u hu hirr)).symm ▸ hj

/-- When the measurement indices tend to infinity, a subsequence of the actions converges
to a member of the pointwise approximate set at the original cap. -/
theorem action_subsequence {r K δ : ℝ} {d e : ℤ} (hr : 0 < r)
    (sign : e = 1 ∨ e = -1) (margin : ReducibleMargin g h r e (e*d))
    (regular : ∀ u, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0) (hδ : 0 ≤ δ)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (b : ℕ → ℝ)
    (hb : ∀ n, b n ∈ spatialValues g h r d K (k n)) :
    ∃ v ∈ approximateValues g h r d K δ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (b ∘ φ) atTop (𝓝 v) := by
  obtain ⟨C,reps⟩ := representatives g h r K
  choose w hw grade val div bd using fun n => reps (hb n)
  let y := fun n => state g h r (hw n).smooth
  have small : Tendsto (fun n => accuracy (k n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have hres : Tendsto (fun n => monopoleResidual g h₀ 0 (G (y n),r-0)) atTop (𝓝 0) := by
    rw [sub_zero,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le
      (residual_sq_le g h hr.le (hw n) (div n)))
    simpa only [mul_zero,Real.sqrt_zero] using (small.const_mul (1+4*r)).sqrt
  obtain ⟨R,bound⟩ := graph_bound g h (K := K) hr.le C
  have one (n : ℕ) : accuracy n ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n+1)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  obtain ⟨z,φ,hφ,lim,sol⟩ := bounded_residual_subsequence g (reference_solves g h) le_rfl hr
    (fun n => G (y n)) (R := R) (fun n => bound (hw n) (one _) (div n) (bd n)) hres
  let u := sliceConfiguration g 0 U r (field_smooth g z)
  have hu : Solves g h r u := sol
  have spatial := spatial_of_graph_limit g h (y ∘ φ) (fun _ _ => rfl) lim
  have atLimit : state g h r sol.1 = z := by
    apply field_injective g
    funext x
    change displacement g 0 U r u x = field g z x
    rw [show u = sliceConfiguration g 0 U r (field_smooth g z) from rfl, displacement_sliceConfiguration g hr]
    exact Prod.ext rfl (Prod.ext rfl (spatial x).symm)
  have l4 := ((graphL4 g h₀ 0 1).continuous.tendsto (G z)).comp lim
  have close : Tendsto (fun n => coefficientDistance g sol.1 r (hw (φ n)).smooth r) atTop (𝓝 0) := by
    simp_rw [distance_of_states g h,atLimit]
    exact tendsto_iff_dist_tendsto_zero.mp l4
  have cap := spinor_cap_of_limit g hr sol.1 (w ∘ φ) (fun n => (hw (φ n)).smooth)
    (fun n => (hw (φ n)).spin) close
  have cert := grade_at_limit g h sign margin regular sol (w ∘ φ) (fun n => (hw (φ n)).smooth)
    close (small.comp hφ.tendsto_atTop) (fun n => grade (φ n))
  refine ⟨criticalValue g h r u, ⟨u,d,sol.1,sol.2.1,cap,?_,?_,cert,by omega,by omega,rfl⟩,φ,hφ,?_⟩
  · intro x
    rw [hu.2.2.1 x, norm_zero]
    exact hδ
  · intro x j
    rw [hu.2.2.2 x j, add_sub_cancel_left, sub_self, abs_zero]
    exact hδ
  · have last := graphCriticalValue_eq g h z spatial r u rfl sol.2.1
    rw [← last]
    have cv := ((continuous_graphCriticalValue g h).tendsto (r,G z)).comp
      ((tendsto_const_nhds (x := r)).prodMk_nhds lim)
    exact cv.congr fun n => (action_of_state g h (hw (φ n))).trans (val (φ n)).symm

end Submission.Obl.Weinstein__spatialDefectActionApproximation
