import Submission.Obl.Piccirillo__traceOfKirbyReductions.TriangleRadius

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Metric Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep
open Submission.Lib.ProjectedCurveSmoothing
open scoped Topology unitInterval

noncomputable section

/-- Push each point of the triangular red rim radially inward towards a round
meridian. Every intermediate red point lies on its original radial segment
and misses the piercing. The uniform angular estimates permit simultaneous
rounding in the original physical coordinates. -/
theorem projected_triangle_contraction (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) :
    ∃ b > 0, ∀ k ∈ Ioc 0 b, ∃ H : I → ℝ → R3,
      Continuous (uncurry H) ∧ LocallyProjected H ∧ (∀ z, RegularParameter (H z)) ∧
      range (H 0) = F '' triangleRim s t ∧ H 1 = framedRadial F (fun _ => k) ∧
      ∀ z a, H z a ∈ segment ℝ (F 0) (H 0 a) ∧ H z a ≠ F 0 := by
  obtain ⟨b,hb,M,hM,K,hK,bd,lip⟩ := triangleRadius_bounds hs ht hst
  refine ⟨b,hb,?_⟩
  rintro k ⟨hk,hkb⟩
  let R := triangleRadius s t
  let B (z : I) (a : ℝ) := (1-(z:ℝ))*R a + (z:ℝ)*k
  let H (z : I) := framedRadial F (B z)
  have orig (z : I) (a : ℝ) : B z a ≤ R a := by
    have clipped := hkb.trans (bd a).1
    dsimp [B]; nlinarith [mul_nonneg z.2.1 (sub_nonneg.mpr clipped)]
  have low (z : I) (a : ℝ) : k ≤ B z a := by
    have d := sub_nonneg.mpr (hkb.trans (bd a).1)
    dsimp [B]; nlinarith only [mul_nonneg (sub_nonneg.mpr z.2.2) d]
  have pos (z : I) (a : ℝ) : 0 < B z a := hk.trans_le (low z a)
  have lipB (z : I) (u v : ℝ) : |B z v-B z u| ≤ K*|v-u| := by
    rw [show B z v-B z u = (1-(z:ℝ))*(R v-R u) by dsimp [B]; ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr z.2.2)]
    apply (mul_le_mul_of_nonneg_right (show 1-(z:ℝ) ≤ 1 by linarith [z.2.1]) (abs_nonneg _)).trans
    simpa using lip u v
  have Rper := triangleRadius_periodic s t
  have Rcont : Continuous R := (LipschitzWith.of_dist_le' fun x y => lip y x).continuous
  have C : Continuous (uncurry H) := by
    unfold H framedRadial B uncurry
    apply F.toContinuousAffineEquiv.continuous.comp
    apply Continuous.prodMk _ continuous_const
    have cB : Continuous (fun p : I × ℝ => (1-(p.1:ℝ))*R p.2 + (p.1:ℝ)*k) := by fun_prop
    exact cB.smul ((continuous_subtype_val.comp Circle.exp.continuous).comp continuous_snd)
  have start : H 0 = framedRadial F R := by funext a; simp [H,B]
  refine ⟨H,C,?_,?_,start ▸ range_triangle_radial F hs ht hst,?_,?_⟩
  · intro _ a
    obtain ⟨r,hr,m,hm,L,h⟩ := radial_projection F B hk hK low lipB a
    exact ⟨univ,univ_mem,r,hr,m,hm,L,fun z _ => h z⟩
  · intro z
    refine framedRadial_regular F (B z) (M := M) hk hK (low z) ?_ (lipB z) ?_
    · intro a
      rw [abs_of_pos (pos z a)]
      exact (orig z a).trans (bd a).2
    · intro a
      simp only [B,R,Rper a]
  · funext a
    simp [H,B,framedRadial]
  · intro z a
    let u : ℂ × ℝ := (R a • (Circle.exp a : ℂ),0)
    have p := hb.trans_le (bd a).1
    have ratio : B z a / R a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (pos z a).le p.le,(div_le_one p).mpr (orig z a)⟩
    have sc : (B z a / R a) • u = (B z a • (Circle.exp a : ℂ),(0 : ℝ)) := by
      apply Prod.ext
      · change (B z a / R a) • (R a • _) = _
        rw [smul_smul,div_mul_cancel₀ _ p.ne']
      · exact smul_zero _
    constructor
    · rw [start]
      change H z a ∈ segment ℝ (F.toAffineMap 0) (F.toAffineMap u)
      rw [← image_segment ℝ F.toAffineMap 0 u]
      refine ⟨_,?_,congrArg F sc⟩
      rw [segment_eq_image_lineMap]
      exact ⟨_,ratio,by simp [AffineMap.lineMap_apply_module']⟩
    · intro eq
      have e := congrArg Prod.fst (F.injective eq)
      change B z a • (Circle.exp a : ℂ) = 0 at e
      exact (smul_ne_zero (pos z a).ne' (Circle.exp a).coe_ne_zero) e

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
