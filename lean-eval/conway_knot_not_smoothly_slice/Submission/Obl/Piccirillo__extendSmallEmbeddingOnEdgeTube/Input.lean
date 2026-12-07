import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Extension
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Brouwer
import ChallengeDeps

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change LeanEval.KnotTheory

/-- The fixed point equation for the displacement on a ball gives a preimage
of its center. -/
private theorem hits_center {f : R3 → R3} {x : R3} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall x r)) (hd : ∀ z ∈ closedBall x r, dist (f z) z ≤ r) :
    x ∈ f '' closedBall x r := by
  let B := closedBall (0:R3) 1
  let p (v : B) := x + r • (v : R3)
  have hp (v : B) : p v ∈ closedBall x r := by
    change ‖x + r • (v:R3) - x‖ ≤ r
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hr.le
  let g (v : B) : B := ⟨r⁻¹ • (p v - f (p v)),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,← div_eq_inv_mul,div_le_one hr,norm_sub_rev]
    exact hd _ (hp v)⟩
  have pc : Continuous p := by dsimp [p]; fun_prop
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact (continuous_const (y := r⁻¹)).smul (pc.sub (hf.comp_continuous pc hp))
  obtain ⟨v,hv⟩ := Piccirillo__fillModelSolidTorusBoundary.exists_fixed_point_closedBall 3 g hg
  have he := congrArg (fun w : B => r • (w:R3)) hv
  change r • r⁻¹ • (p v - f (p v)) = r • (v:R3) at he
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul] at he
  have heq : x + r • (v:R3) = f (p v) + r • (v:R3) := by
    simpa only [add_comm (r • (v:R3))] using sub_eq_iff_eq_add.mp he
  exact ⟨p v,hp v,(add_right_cancel heq).symm⟩

private theorem inv_cont_on {K O : Set R3} {f : R3 → R3} (hc : IsCompact K) (hs : K ⊆ O)
    (hi : InjOn f O) (hf : ContinuousOn f O) : ContinuousOn (invFunOn f O) (f '' K) := by
  let e := Equiv.Set.imageOfInjOn f K (hi.mono hs)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have h : Continuous e := (continuousOn_iff_continuous_domRestrict.mp (hf.mono hs)).subtype_mk _
  let w := h.homeoOfEquivCompactToT2
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (continuous_subtype_val.comp w.symm.continuous).congr
  rintro ⟨_,z,hz,rfl⟩
  have eq : w ⟨z,hz⟩ = ⟨f z,mem_image_of_mem _ hz⟩ := rfl
  change (w.symm ⟨f z,_⟩ : R3) = invFunOn f O (f z)
  rw [← eq,w.symm_apply_apply,hi.leftInvOn_invFunOn (hs hz)]

def fromEmbedding (f : Field R3) (O : Set R3) : Change R3 := ⟨f, fun n => invFunOn (f n) O⟩

/-- Uniform convergence to inclusion on the open domain implies convergence
of inverse chart germs, including a common image neighborhood. -/
theorem fromEmbedding_at {f : Field R3} {O : Set R3} (ho : IsOpen O)
    (hc : ∀ n, ContinuousOn (f n) O) (hi : ∀ n, InjOn (f n) O)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ O, dist (f n y) y < ε)
    {x : R3} (hx : x ∈ O) : (fromEmbedding f O).At x x := by
  let a := fromEmbedding f O
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let r := R/3
  have hr : 0 < r := by dsimp [r]; positivity
  let K := closedBall x (r+r)
  have hk : K ⊆ O := (closedBall_subset_ball (show r+r < R by dsimp [r]; linarith)).trans hsub
  have hn : ∀ᶠ p in near x, ∃ z ∈ K, f p.1 z = p.2 := by
    filter_upwards [tendsto_fst.eventually (hd r hr),tendsto_snd.eventually (ball_mem_nhds x hr)] with p hb hy
    have sub : closedBall p.2 r ⊆ K := closedBall_subset_closedBall' (add_le_add_right (mem_ball.mp hy).le _)
    obtain ⟨z,hz,he⟩ := hits_center hr ((hc _).mono (sub.trans hk)) (fun z hz => (hb z (hk (sub hz))).le)
    exact ⟨z,sub hz,he⟩
  have dom : ∀ᶠ p in near x, p.2 ∈ O := tendsto_snd.eventually (ho.mem_nhds hx)
  have lim {g : Field R3} (H : ∀ ε > 0, ∀ᶠ p in near x, dist (g p.1 p.2) p.2 < ε) :
      Tendsto (liftField g) (near x) (near x) := by
    apply tendsto_fst.prodMk
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [H _ (half_pos he),tendsto_snd.eventually (ball_mem_nhds x (half_pos he))] with p hp hq
    exact (dist_triangle _ p.2 _).trans_lt (by linarith)
  have gl (n : ℕ) {y : R3} (hy : y ∈ O) : a.g n (f n y) = y := (hi n).leftInvOn_invFunOn hy
  refine ⟨lim ?_,lim ?_,dom.mono (fun p hy => (hc _).continuousAt (ho.mem_nhds hy)),?_,
    dom.mono (fun p hy => gl _ hy),?_⟩
  · intro ε he
    filter_upwards [dom,tendsto_fst.eventually (hd ε he)] with p hp hb using hb _ hp
  · intro ε he
    filter_upwards [hn,tendsto_fst.eventually (hd ε he)] with p ⟨z,hz,eq⟩ hb
    change dist (a.g _ _) _ < ε
    rw [← eq,gl _ (hk hz),dist_comm]
    exact hb _ (hk hz)
  · filter_upwards [near_local (P := fun n y => ∃ z ∈ K, f n z = y) hn] with p hp
    exact (inv_cont_on (isCompact_closedBall _ _) hk (hi p.1) (hc _)).continuousAt hp
  · filter_upwards [hn] with p ⟨z,hz,he⟩
    change f p.1 (a.g p.1 p.2) = p.2
    rw [← he,gl _ (hk hz)]

theorem compact_extension_three (a : Change R3) {K O : Set R3} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hr : ∀ x ∈ O, a.At x x) : Extends a K univ := by
  let e : E ≃ₜ R3 := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.symm
  apply extends_of_chart e
  rw [preimage_univ]
  exact compact_extension _ (e.isCompact_preimage.mpr hK) (hO.preimage e.continuous)
    (preimage_mono hKO) (fun x hx => carry_at _ (hr _ hx))

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
