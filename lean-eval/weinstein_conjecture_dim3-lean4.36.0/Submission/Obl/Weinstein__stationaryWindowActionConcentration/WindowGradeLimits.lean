-- Adapted from this LOT tree, o058/x0147 at 8dc74d5, WindowGradeLimits.lean.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GradingEdge
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.RelativeCut
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.HessianDisplacement
import Submission.Lib.FloerStationaryApproximation
import Submission.Lib.FramedFloerTransport

/-! Physical grading of approximately stationary fields in a shrinking spectral window. -/

noncomputable section

namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerStationaryApproximation Submission.Lib.FramedFloerTransport
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert DiscreteSpectral Set Module Filter
open scoped Manifold ContDiff Topology ENNReal

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem resolved (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : Nonempty (Resolution (operator g hu r 1)) :=
  hessian_resolution_of_weak_eigen g hu r 1 (fun e _ h => weakEigen_smooth_rep g r u 1 e hu h)

private theorem window_comparison (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {δ w : ℝ} (hw : 0 ≤ w) (hle : δ ≤ w) :
    windowRank g r u 1 δ ≤ windowRank g r u 1 w ∧
    negativeRank g r u δ + windowRank g r u 1 w ≤
      finrank ℝ (SpectralBands.band g r u 1 (Ico (-w) w)) := by
  let F (a b : ℝ) := SpectralBands.band g r u 1 (Ico a b)
  have finite (a b : ℝ) : FiniteDimensional ℝ (F a b) := by
    apply finite_of_resolution g hu r 1 (resolved g r hu).some (R := |a|+|b|)
    intro x hx
    exact abs_le.mpr ⟨by linarith only [hx.1,neg_abs_le a,abs_nonneg b],
      by linarith only [hx.2,le_abs_self b,abs_nonneg a]⟩
  have mono {a b c d : ℝ} (hac : c ≤ a) (hbd : b ≤ d) : finrank ℝ (F a b) ≤ finrank ℝ (F c d) := by
    let := finite c d
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    exact fun _ ⟨e,he,hv⟩ => ⟨e,⟨hac.trans he.1,he.2.trans_le hbd⟩,hv⟩
  refine ⟨mono le_rfl hle,?_⟩
  change finrank ℝ (F (-δ) 0) + finrank ℝ (F 0 w) ≤ _
  apply (Nat.add_le_add_right (mono (neg_le_neg hle) le_rfl) _).trans
  let := finite (-w) 0
  let := finite 0 w
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (F (-w) 0) (F 0 w)
  have hdis : Disjoint (F (-w) 0) (F 0 w) := SpectralBands.bands_disjoint g Ico_disjoint_Ico_same
  rw [hdis.eq_bot,finrank_bot,add_zero] at eq
  rw [← Ico_union_Ico_eq_Ico (neg_nonpos.mpr hw) hw,SpectralBands.band_union]
  exact eq.symm.le

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- At any smooth center, the two one-sided rank allowances together count
at most the dimension of its kernel. The neighborhood is measured in L⁴. -/
theorem grade_interval_L4 (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    ∃ w ε : ℝ, 0 < w ∧ 0 < ε ∧
    ∀ {v : Configuration I M} (hv : ContMDiff I 𝓘(ℝ,Spinor) ∞ v.spinor),
    coefficientDistance g hu r hv r < ε → ∀ {δ : ℝ}, δ ≤ w → ∀ {j k d : ℤ},
    HasGrading g r u j → HasGrading g r v k →
    k - (windowRank g r v 1 δ : ℤ) ≤ d → d ≤ k + (negativeRank g r v δ : ℤ) →
    j - (windowRank g r u 1 1 : ℤ) ≤ d ∧ d ≤ j ∧ (inGap g r u 1 0 → d = j) := by
  let A := operator g hu r 1
  let b := (resolved g r hu).some
  have hs := operator_symmetric g hu r 1
  obtain ⟨w,hw,hw₁,iso⟩ := isolating_width b hs
  have atpos := iso w hw.ne' (abs_of_pos hw).le
  have atneg := iso (-w) (neg_ne_zero.mpr hw.ne') (by rw [abs_neg,abs_of_pos hw])
  obtain ⟨dp,hp,poscut⟩ := gap_stable_graph b hs atpos
  obtain ⟨dn,hn,negcut⟩ := gap_stable_graph b hs atneg
  let θ := min dp dn
  obtain ⟨K,hK,err⟩ := endpoint_graph_bound g hu r
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨w,θ/K,hw,div_pos (lt_min hp hn) hK₀,?_⟩
  intro v hv hclose δ hδ j k d hj hk hkd hdk
  let k₀ (t : ℝ) := max 0 (min 1 t)
  let path (t : ℝ) := segment u v (k₀ t)
  have htc : Continuous k₀ := continuous_const.max (continuous_const.min continuous_id)
  have ht (t) : k₀ t ∈ Icc 0 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have sm (t) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (path t).spinor :=
    hu.add (((k₀ t) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp (hv.sub hu))
  let B (t : ℝ) := operator g (sm t) r 1
  have near (t) (x : Domain g) : ‖B t x - A x‖ ≤ θ * (‖x‖ + ‖A x‖) := by
    apply (err (sm t) r x).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [coefficientDistance_line g r (k₀ t) hu hv (sm t),abs_of_nonneg (ht t).1]
    have hnon : 0 ≤ coefficientDistance g hu r hv r := by unfold coefficientDistance; exact norm_nonneg _
    have hmul := mul_le_of_le_one_left hnon (ht t).2
    exact (mul_le_mul_of_nonneg_left hmul hK₀.le).trans (by linarith only [(lt_div_iff₀ hK₀).mp hclose])
  have gap (t : ℝ) : Gap (B t) w ∧ Gap (B t) (-w) := by
    constructor
    · exact poscut _ fun x => (near t x).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
    · exact negcut _ fun x => (near t x).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
  have pot (z : Configuration I M) := Submission.Obl.Weinstein__chargeBoundInFixedGrading.frame_components_continuous g z.potential
  have hB : Continuous (fun z : ℝ × M => g.frame.components (path z.1).potential z.2) :=
    ((pot u).comp continuous_snd).add ((htc.comp continuous_fst).smul (((pot v).sub (pot u)).comp continuous_snd))
  have hψ : Continuous (fun z : ℝ × M => (path z.1).spinor z.2) :=
    (hu.continuous.comp continuous_snd).add ((htc.comp continuous_fst).smul ((hv.continuous.sub hu.continuous).comp continuous_snd))
  have z : path 0 = u := by simpa only [path,k₀,min_eq_right zero_le_one,max_self] using segment_zero u v
  have o : path 1 = v := by simpa only [path,k₀,min_self,max_eq_right zero_le_one] using segment_one u v
  have changeGrade := grading_difference_at_cut g r path sm hB hψ (w := w)
    (fun t _ => ⟨hw,(gap_iff g (sm t) r 1 w).mp (gap t).1,(gap_iff g (sm t) r 1 (-w)).mp (gap t).2⟩)
    (j := j) (k := k) (z.symm ▸ hj) (o.symm ▸ hk)
  rw [z,o] at changeGrade
  have coord : Continuous (fun z : ℝ × M => coefficients g r (path z.1) 1 z.2) := by
    simpa only [coefficients,one_smul,one_mul,Pi.smul_apply',Pi.smul_apply] using hB.prodMk
      ((continuous_const (y := Real.sqrt (2*r))).smul hψ : Continuous (fun z : ℝ × M => Real.sqrt (2*r) • (path z.1).spinor z.2))
  have param : ContinuousDifference B := continuous_difference_of_coefficients g (fun _ => r)
    (fun _ => 1) path sm coord
  have ranks := constant_rank (A := B) (fun t => operator_symmetric g (sm t) r 1)
    (fun t => resolved g r (sm t)) param (show -w < w by linarith) (fun t => (gap t).symm) 0 1
  change finrank ℝ (band (operator g (sm 0) r 1) _) = finrank ℝ (band (operator g (sm 1) r 1) _) at ranks
  rw [band_rank g (sm 0),band_rank g (sm 1),z,o] at ranks
  have hb := isolated_band_eq_ker iso (J := Ico (-w) w) ⟨by linarith,hw⟩ (fun e he => abs_le.mpr ⟨he.1,he.2.le⟩)
  have hp := isolated_band_eq_ker iso (J := Ico 0 w) ⟨le_rfl,hw⟩ (fun e he => (abs_of_nonneg he.1).trans_le he.2.le)
  have c₀ : windowRank g r u 1 w = finrank ℝ (LinearMap.ker A) := by
    change finrank ℝ (SpectralBands.band g r u 1 (Ico 0 w)) = _
    rw [← band_rank g hu,hp]
  rw [← band_rank g hu,hb] at ranks
  have c₁ := (window_comparison g r hu zero_le_one hw₁).1
  have cmp := window_comparison g r hv hw.le hδ
  have c₂ : negativeRank g r v δ + windowRank g r v 1 w ≤ finrank ℝ (LinearMap.ker A) :=
    cmp.2.trans_eq ranks.symm
  have c₃ := cmp.1
  refine ⟨by omega,by omega,?_⟩
  intro reg
  have hg := (gap_iff g hu r 1 0).mpr reg
  have hker : LinearMap.ker A = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx => hg x (by simpa using hx)
  have hz : finrank ℝ (LinearMap.ker A) = 0 := by rw [hker,finrank_bot]
  omega

/-- A shrinking window around the spectral-flow degree selects a genuine
irreducible critical value whenever the limiting solution is regular on the
irreducible fiber and the reducible margin holds. -/
theorem critical_of_L4_limit {α : Type*} {l : Filter α} [l.NeBot]
    (h : OneForm I (M := M)) (r : ℝ) {e d : ℤ} (sign : e = 1 ∨ e = -1)
    (margin : ReducibleMargin g h r e (e*d))
    (regular : ∀ u, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0)
    {u : Configuration I M} (sol : Solves g h r u) (v : α → Configuration I M)
    (sm : ∀ i, ContMDiff I 𝓘(ℝ,Spinor) ∞ (v i).spinor)
    (conv : Tendsto (fun i => coefficientDistance g sol.1 r (sm i) r) l (𝓝 0))
    {δ : α → ℝ} (shrinks : Tendsto δ l (𝓝 0))
    (grades : ∀ᶠ i in l, ∃ k : ℤ, HasGrading g r (v i) k ∧
      k - (windowRank g r (v i) 1 (δ i) : ℤ) ≤ d ∧ d ≤ k + (negativeRank g r (v i) (δ i) : ℤ)) :
    Submission.Lib.MonopoleCurve.criticalValue g h r u ∈ criticalValues g h r d := by
  obtain ⟨w,ε,hw,hε,near⟩ := grade_interval_L4 g r sol.1
  obtain ⟨i,hi,hδ,k,hk,hlo,hhi⟩ := ((conv.eventually (gt_mem_nhds hε)).and
    ((shrinks.eventually (gt_mem_nhds hw)).and grades)).exists
  have comp {j} (hj : HasGrading g r u j) := near (sm i) hi hδ.le hj hk hlo hhi
  have irr : u.spinor ≠ 0 := by
    intro zero
    obtain ⟨j,cert,strict⟩ := margin u sol zero
    have hbounds := comp cert
    rcases sign with rfl | rfl <;> simp only [one_mul,neg_one_mul] at strict <;> omega
  exact ⟨u,⟨sol,irr⟩,fun j hj => ((comp hj).2.2 (regular u sol irr)).symm,rfl⟩

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
