import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SampleEquivalence
import Submission.Lib.ProjectedCurveSmoothing

open LeanEval.KnotTheory Set Function Filter Metric
open Submission.Lib.PolygonalMoves Submission.Lib.KnotMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings Submission.Obl.Piccirillo__projectVertexStep
open scoped NNReal Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem constant_projected {f : ℝ → R3} (hf : RegularParameter f) :
    ProjectedFamily (fun _ => f) := by
  obtain ⟨r,hr,hl⟩ := uniform_projected_arcs hf
  refine ProjectedFamily.of_secants (hf.cont.comp continuous_snd) (fun _ => ⟨hf.per,hf.inj⟩) hr ?_
  intro s
  obtain ⟨L,m,hm,h⟩ := hl s
  exact ⟨L,m,hm,fun _ => h⟩

/-- The two end curves of a projected family may run around the polygons
with different clocks and in opposite directions. -/
theorem finitePL_of_projected_end (P Q : PLKnot) (hQ : Q.IsSimple)
    {F : unitInterval → ℝ → R3} (hF : ProjectedFamily F)
    (h0 : F 0 = parameter P) (h1 : range (F 1) = Q.image) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ h '' P.image = Q.image := by
  let q := regularParameter_of_simple Q hQ
  obtain ⟨e,ce,me,pe,orient⟩ := match_periodic_parameters (hF.continuous.uncurry_left 1)
    q.cont (hF.periodic 1) q.per (hF.simple 1) q.inj (h1.trans (range_polygon_parameter Q).symm)
  let C (t : unitInterval) (s : ℝ) := parameter Q (changingClock e t s)
  have cf : ProjectedFamily C := (constant_projected q).reparam id continuous_id (changingClock e)
    (by unfold uncurry changingClock; fun_prop) (changingClock_mono me) (changingClock_period pe)
  have c0 : C 0 = (fun s => parameter Q (e s)) := by funext s; simp [C,changingClock]
  have c1 : C 1 = parameter Q := by funext s; simp [C,changingClock]
  have last := cf.sampleEquivalence
  rw [c0,c1] at last
  rcases orient with he | he
  · rw [funext he] at last
    exact finitePL_of_sample_equivalence P Q (.inl h0) (.inl rfl) (hF.sampleEquivalence.trans last)
  · rw [funext he] at last
    have first := hF.reverse.sampleEquivalence
    change SampleEquivalence (fun s => F 0 (-s)) (fun s => F 1 (-s)) at first
    rw [h0] at first
    exact finitePL_of_sample_equivalence P Q (.inr rfl) (.inl rfl) (first.trans last)

private theorem positive_projection {f : ℝ → R3} (L : R3 →L[ℝ] ℝ)
    {m C : ℝ} {w : R3 → R3} {k : ℝ≥0} (hw : LipschitzWith k w)
    (small : ‖L‖ * k * C < m) (t : unitInterval) {u v : ℝ} (huv : u < v)
    (lower : m*(v-u) ≤ L (f v-f u)) (upper : ‖f v-f u‖ ≤ C*(v-u)) :
    L (f u + (t:ℝ) • w (f u)) < L (f v + (t:ℝ) • w (f v)) := by
  let z := L (w (f v) - w (f u))
  have hl : |z| ≤ (‖L‖*(k:ℝ)*C)*(v-u) := by
    calc
      |z| ≤ ‖L‖ * ‖w (f v) - w (f u)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * ((k:ℝ) * ‖f v-f u‖) := mul_le_mul_of_nonneg_left (hw.dist_le_mul _ _) (norm_nonneg _)
      _ ≤ ‖L‖ * ((k:ℝ) * (C*(v-u))) := by gcongr
      _ = _ := by ring
  have ht : |(t:ℝ)*z| ≤ |z| := by
    rw [abs_mul,abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.2.2
  have hbad := (neg_abs_le ((t:ℝ)*z)).trans' (neg_le_neg (ht.trans hl))
  have good := mul_lt_mul_of_pos_right small (sub_pos.mpr huv)
  simp only [z,map_sub] at hbad lower
  simp only [map_add,map_smul,smul_eq_mul]
  linarith only [hbad,good,lower]

/-- Small ambient Lipschitz displacements preserve locally increasing
projections throughout the straight-line motion of a simple polygon. -/
theorem projected_lipschitz_motion {f : ℝ → R3} (hf : RegularParameter f) :
    ∃ k : ℝ≥0, 0 < k ∧ ∀ w : R3 → R3, LipschitzWith k w →
      ProjectedFamily (fun t s => f s + (t:ℝ) • w (f s)) := by
  classical
  choose L r m C hr hm hC bounds using hf.bounds
  obtain ⟨I,hcov⟩ := isCompact_Icc.elim_finite_subcover (s := Icc 0 period)
    (fun x : ℝ => ball x (r x)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  obtain ⟨ε,hε,limit⟩ := Submission.Lib.ProjectedCurveSmoothing.common_positive_radius
    (fun i : I => m i / (2*(‖L i‖ * C i + 1))) (fun i => by positivity [hm i, hC i])
  let k : ℝ≥0 := ⟨min ε (1/2),le_min hε.le (by norm_num)⟩
  have hk : 0 < k := show (0 : ℝ) < min ε (1/2) from lt_min hε (by norm_num)
  have half : k ≤ 1/2 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact min_le_right ε (1/2)
  refine ⟨k,hk,fun w hw => ?_⟩
  obtain ⟨H,hH⟩ := ambient_displacement w (hw.weaken half)
  refine ⟨?_,fun t s => by rw [hf.per s],fun t u hu v hv he => ?_,fun t s => ?_⟩
  · unfold uncurry
    exact (hf.cont.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul (hw.continuous.comp (hf.cont.comp continuous_snd)))
  · apply hf.inj hu hv
    have eq : H.H t (f u) = H.H t (f v) := (hH t _).trans (he.trans (hH t _).symm)
    exact (H.inv_left t _).symm.trans ((congrArg (H.Hinv t) eq).trans (H.inv_left t _))
  · let a := toIcoMod period_pos 0 s
    let n := toIcoDiv period_pos 0 s
    have ha : a ∈ Icc 0 period := Ico_subset_Icc_self (toIcoMod_mem_Ico' period_pos s)
    obtain ⟨i,hi,hin⟩ := mem_iUnion₂.mp (hcov ha)
    have hn : s - n • period = a := rfl
    have ch : Continuous (fun v : ℝ => v-n • period) := continuous_id.sub continuous_const
    have stay : {v : ℝ | v-n • period ∈ ball i (r i)} ∈ 𝓝 s :=
      ch.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (show s - n • period ∈ ball i (r i) by rwa [hn]))
    obtain ⟨d,hd,hstay⟩ := Metric.mem_nhds_iff.mp stay
    have slim : ‖L i‖ * (k:ℝ) * C i < m i := by
      have hden : 0 < 2*(‖L i‖ * C i + 1) := by positivity [hC i]
      have hle := (le_div_iff₀ hden).mp ((min_le_left ε (1/2)).trans (limit ⟨i,hi⟩))
      change (k:ℝ)*(2*(‖L i‖ * C i+1)) ≤ m i at hle
      nlinarith [show 0 < (k:ℝ) from hk, mul_nonneg (mul_nonneg (norm_nonneg (L i)) k.2) (hC i)]
    refine ⟨L i,d,hd,Eventually.of_forall (fun τ u hu v hv huv => ?_)⟩
    have h := bounds i (u - n • period) (hstay hu) (v - n • period) (hstay hv) (sub_le_sub_right huv.le _)
    simp only [hf.per.sub_zsmul_eq,sub_sub_sub_cancel_right] at h
    exact positive_projection (L i) hw slim τ huv h.1 h.2

/-- A polygonal image of an arbitrarily irregular but sufficiently small
Lipschitz perturbation is ambiently finite PL equivalent to the original. -/
theorem finitePL_of_lipschitz_polygon_displacement (P : PLKnot) (hP : P.IsSimple) :
    ∃ k : ℝ≥0, 0 < k ∧ ∀ (w : R3 → R3), LipschitzWith k w → ∀ Q : PLKnot, Q.IsSimple →
      (fun x => x + w x) '' P.image = Q.image →
      ∃ h : R3 ≃ₜ R3, FinitePL h ∧ h '' P.image = Q.image := by
  obtain ⟨k,hk,near⟩ := projected_lipschitz_motion (regularParameter_of_simple P hP)
  refine ⟨k,hk,fun w hw Q hQ h => ?_⟩
  apply finitePL_of_projected_end P Q hQ (near w hw)
  · funext s
    simp
  · simpa only [Icc.coe_one,one_smul,← range_polygon_parameter P,← range_comp,comp_def] using h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
