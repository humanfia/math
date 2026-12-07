import Submission.Lib.KnotMotion

open Set Filter Metric Function LeanEval.KnotTheory
open scoped Topology ContDiff NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolation between the tangent affine parametrization at zero and the
given parametrization. -/
def tangentBlend (f : E → R3) (t : ℝ) (x : E) :=
  f 0 + fderiv ℝ f 0 x + t • (f x - (f 0 + fderiv ℝ f 0 x))

theorem tangentBlend_smooth {f : E → R3} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (uncurry (tangentBlend f)) := by
  let A := fderiv ℝ f 0
  have aff : ContDiff ℝ ∞ (fun p : ℝ × E => f 0 + A p.2) := contDiff_const.add (A.contDiff.comp contDiff_snd)
  exact aff.add (contDiff_fst.smul ((hf.comp contDiff_snd).sub aff))

/-- Throughout the interpolation from a smooth immersion to its tangent
affine map, one common ball about the center embeds regularly and stays in
the prescribed target neighborhood. -/
theorem tangentBlend_small_disk [FiniteDimensional ℝ E] {f : E → R3} (hf : ContDiff ℝ ∞ f)
    (hi : Injective (fderiv ℝ f 0)) {W : Set R3} (ow : IsOpen W) (inside : f 0 ∈ W) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ t : unitInterval,
      InjOn (tangentBlend f t) (closedBall 0 r) ∧
      (∀ x ∈ closedBall 0 r, Injective (fderiv ℝ (tangentBlend f t) x)) ∧
      MapsTo (tangentBlend f t) (closedBall 0 r) W := by
  let A := fderiv ℝ f 0
  let e (x : E) := f x - (f 0 + A x)
  have se : ContDiff ℝ ∞ e := hf.sub (contDiff_const.add A.contDiff)
  have de0 : fderiv ℝ e 0 = 0 := by
    have df := ((hf.differentiable (by simp) 0).hasFDerivAt.sub (A.hasFDerivAt.const_add (f 0))).fderiv
    change fderiv ℝ (f - fun x => f 0 + A x) 0 = 0
    simpa only [A,sub_self] using df
  obtain ⟨K,hK,anti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  let c : ℝ≥0 := K⁻¹/2
  have hc : 0 < c := by dsimp [c]; positivity
  have lower : (c:ℝ) < (K:ℝ)⁻¹ := by
    change (↑(K⁻¹/2):ℝ) < _
    push_cast
    exact half_lt_self (inv_pos.mpr (by exact_mod_cast hK))
  have near : ∀ᶠ x in 𝓝 (0:E), ‖fderiv ℝ e x‖₊ < c :=
    (se.continuous_fderiv (by simp)).nnNorm.continuousAt.eventually_lt continuousAt_const (by simpa only [de0,nnNorm_zero] using hc)
  have target : ∀ᶠ x in 𝓝 (0:E), ∀ t ∈ (univ : Set unitInterval), tangentBlend f t x ∈ W := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have cont : ContinuousAt (fun p : E × unitInterval => tangentBlend f p.2 p.1) (0,t) :=
      ((tangentBlend_smooth hf).continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).continuousAt
    exact cont.eventually (ow.mem_nhds (by simpa [tangentBlend] using inside))
  obtain ⟨δ,hδ,guard⟩ := Metric.mem_nhds_iff.mp (near.and target)
  let r := min (δ/2) (1/2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have sub : closedBall (0:E) r ⊆ ball 0 δ := closedBall_subset_ball ((min_le_left ..).trans_lt (half_lt_self hδ))
  have small {x : E} (hx : x ∈ closedBall 0 r) : ‖fderiv ℝ e x‖₊ ≤ c := (guard (sub hx)).1.le
  have lip : LipschitzOnWith c e (closedBall 0 r) := (convex_closedBall (0:E) r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => se.differentiable (by simp) x) (fun x hx => small hx)
  refine ⟨r,⟨hr,(min_le_right ..).trans_lt (by norm_num)⟩,fun t => ?_⟩
  have detect {u : E} {w : R3} (bound : ‖w‖ ≤ c * ‖u‖) (eq : A u + (t:ℝ) • w = 0) : u = 0 := by
    by_contra ne
    have low : (K:ℝ)⁻¹ * ‖u‖ ≤ ‖A u‖ := by
      have h := anti.mul_le_dist u 0
      change ↑K⁻¹ * dist u 0 ≤ dist (A u) (A 0) at h
      simpa only [NNReal.coe_inv,map_zero,dist_zero_right] using h
    have neg : A u = -((t:ℝ) • w) := by rw [←add_eq_zero_iff_eq_neg]; exact eq
    rw [neg,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1] at low
    exact (not_lt_of_ge (low.trans ((mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans bound)))
      (mul_lt_mul_of_pos_right lower (norm_pos_iff.mpr ne))
  refine ⟨?_,?_,fun x hx => (guard (sub hx)).2 t trivial⟩
  · intro x hx y hy eq
    apply sub_eq_zero.mp
    apply detect (show ‖e x-e y‖ ≤ c*‖x-y‖ by simpa only [dist_eq_norm] using lip.dist_le_mul x hx y hy)
    change f 0 + A x + (t:ℝ) • e x = f 0 + A y + (t:ℝ) • e y at eq
    rw [map_sub,smul_sub]
    linear_combination (norm := abel) eq
  · intro x hx
    let L := fderiv ℝ e x
    have dg : fderiv ℝ (tangentBlend f t) x = A + (t:ℝ) • L :=
      ((A.hasFDerivAt.const_add (f 0)).add ((se.differentiable (by simp) x).hasFDerivAt.const_smul (t:ℝ))).fderiv
    rw [dg]
    intro u v eq
    apply sub_eq_zero.mp
    have bound := (L.le_opNorm (u-v)).trans (mul_le_mul_of_nonneg_right (show ‖L‖ ≤ (c:ℝ) from small hx) (norm_nonneg _))
    apply detect bound
    change (A + (t:ℝ) • L) (u-v) = 0
    rw [map_sub,eq,sub_self]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
