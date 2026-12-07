-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/CompressChart.lean.
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

/-! Compress an open Euclidean chart about a point while preserving its germ. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Function Topology LeanEval.KnotTheory

private def denom (r t : ℝ) := max r ((t+r)/2)

private theorem denom_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < denom r t :=
  hr.trans_le (le_max_left ..)

private theorem radial_strict {r : ℝ} (hr : 0 < r) :
    StrictMono (fun t => t / denom r t) := by
  intro s t h
  apply (div_lt_div_iff₀ (denom_pos hr s) (denom_pos hr t)).mpr
  by_cases ht : t ≤ r
  · simp only [denom,max_eq_left (show (s+r)/2 ≤ r by linarith),
      max_eq_left (show (t+r)/2 ≤ r by linarith)]
    exact mul_lt_mul_of_pos_right h hr
  · rw [denom,max_eq_right (show r ≤ (t+r)/2 by linarith)]
    by_cases hs : s ≤ r
    · rw [denom,max_eq_left (show (s+r)/2 ≤ r by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ t+r by linarith),
        mul_pos hr (show 0 < t-r by linarith)]
    · rw [denom,max_eq_right (show r ≤ (s+r)/2 by linarith)]
      nlinarith [mul_pos hr (sub_pos.mpr h)]

/-- The entire Euclidean space embeds in a prescribed neighborhood of its
center by a radial map which is the identity on a smaller neighborhood. -/
theorem compress_space_subspace (L : Submodule ℝ R3) {O : Set R3} (ho : IsOpen O) {c : R3} (hc : c ∈ O) (hcL : c ∈ L) :
    ∃ f : R3 → R3, IsOpenEmbedding f ∧ range f ⊆ O ∧
      (∀ x, f x ∈ L ↔ x ∈ L) ∧
      ∃ N : Set R3, IsOpen N ∧ c ∈ N ∧ EqOn f id N := by
  obtain ⟨R,hR,hO⟩ := Metric.isOpen_iff.mp ho c hc
  let r := R/2
  have hr : 0 < r := half_pos hR
  let f (x : R3) := (r / denom r ‖x-c‖) • (x-c) + c
  have cd : Continuous (fun x : R3 => denom r ‖x-c‖) := by unfold denom; fun_prop
  have cf : Continuous f := ((continuous_const.div cd (fun x => (denom_pos hr _).ne')).smul
    (continuous_id.sub continuous_const)).add continuous_const
  have hn (x : R3) : ‖f x-c‖ = (‖x-c‖ / denom r ‖x-c‖) * r := by
    simp only [f,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hr (denom_pos hr _))]
    ring
  have inj : Injective f := by
    intro x y he
    have hrad := (mul_left_inj' hr.ne').mp
      ((hn x).symm.trans ((congrArg (fun z => ‖z-c‖) he).trans (hn y)))
    have eq := (radial_strict hr).injective hrad
    have he' := add_right_cancel he
    change (r / denom r ‖x-c‖) • (x-c) = (r / denom r ‖y-c‖) • (y-c) at he'
    rw [eq] at he'
    exact sub_left_inj.mp ((smul_right_injective R3 (div_pos hr (denom_pos hr _)).ne') he')
  refine ⟨f,.of_continuous_injective_isOpenMap cf inj (fun U hU =>
    Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image hU cf.continuousOn inj.injOn), ?_,
    ?_,ball c r,isOpen_ball,mem_ball_self hr,?_⟩
  · rintro _ ⟨x,rfl⟩
    apply hO
    rw [mem_ball,dist_eq_norm,hn,show R = 2*r by dsimp [r]; ring]
    apply (mul_lt_mul_iff_left₀ hr).mpr
    apply (div_lt_iff₀ (denom_pos hr _)).mpr
    have := le_max_right r ((‖x-c‖+r)/2)
    dsimp [denom]
    linarith
  · intro x
    change (r / denom r ‖x-c‖) • (x-c) + c ∈ L ↔ x ∈ L
    rw [L.add_mem_iff_left hcL,L.smul_mem_iff (div_pos hr (denom_pos hr _)).ne',L.sub_mem_iff_left hcL]
  · intro x hx
    have h : ‖x-c‖ < r := by simpa only [mem_ball,dist_eq_norm] using hx
    simp [f,denom,max_eq_left (show (‖x-c‖+r)/2 ≤ r by linarith),hr.ne']

theorem compress_space {O : Set R3} (ho : IsOpen O) {c : R3} (hc : c ∈ O) :
    ∃ f : R3 → R3, IsOpenEmbedding f ∧ range f ⊆ O ∧
      ∃ N : Set R3, IsOpen N ∧ c ∈ N ∧ EqOn f id N := by
  obtain ⟨f,hf,hO,_,hN⟩ := compress_space_subspace ⊤ ho hc (Submodule.mem_top)
  exact ⟨f,hf,hO,hN⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
