import Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle.Support

set_option maxHeartbeats 400000

namespace Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle

open Set Metric
open scoped Topology InnerProductSpace

/-- The compact convex maximum principle in a finite-dimensional inner-product space. -/
theorem invariant_innerProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Q : E → E) (hQ : ContDiff ℝ 1 Q) (b : ℝ) (u P : ℝ → K → E)
    (F : Set E) (hF : IsClosed F) (hcv : Convex ℝ F)
    (htan : ∀ y ∈ F, ∀ L : E →L[ℝ] ℝ, (∀ v ∈ F, L v ≤ L y) → L (Q y) ≤ 0)
    (hu : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Icc 0 b ×ˢ univ))
    (hder : ∀ t ∈ Ioc 0 b, ∀ z, HasDerivWithinAt (fun s => u s z)
      (P t z + Q (u t z)) (Icc 0 b) t)
    (hP : ∀ t ∈ Ioc 0 b, ∀ z, ∀ L : E →L[ℝ] ℝ,
      (∀ w, L (u t w) ≤ L (u t z)) → L (P t z) ≤ 0)
    (hinit : ∀ z, u 0 z ∈ F) : ∀ s ∈ Icc 0 b, ∀ z, u s z ∈ F := by
  intro s hs z
  by_contra hnot
  have hne : F.Nonempty := ⟨u 0 z, hinit z⟩
  have hb : 0 ≤ b := hs.1.trans hs.2
  have hcpt : IsCompact (Icc (0 : ℝ) b ×ˢ (univ : Set K)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨R, hRpos, hR⟩ := (hcpt.image_of_continuousOn hu).isBounded.exists_pos_norm_le
  have hbound (t : ℝ) (ht : t ∈ Icc 0 b) (w : K) : ‖u t w‖ ≤ R :=
    hR _ ⟨(t, w), ⟨ht, mem_univ _⟩, rfl⟩
  let r := 2 * R + ‖u 0 z‖
  obtain ⟨C, hC⟩ := (hQ.contDiffOn (s := closedBall 0 r)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : E) r) (isCompact_closedBall 0 r)
  let a : ℝ := C + 1
  let W : ℝ × K → ℝ := fun p => Real.exp (-a * p.1) * infDist (u p.1 p.2) F
  have hW : ContinuousOn W (Icc 0 b ×ˢ univ) := by
    apply ContinuousOn.mul
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    · exact (continuous_infDist_pt F).comp_continuousOn hu
  obtain ⟨⟨t, w⟩, htw, hmax⟩ := hcpt.exists_isMaxOn ⟨(s, z), hs, mem_univ _⟩ hW
  have hpositive : 0 < W (t, w) := by
    have hpos : 0 < W (s, z) :=
      mul_pos (Real.exp_pos _) ((hF.notMem_iff_infDist_pos hne).mp hnot)
    exact hpos.trans_le (hmax ⟨hs, mem_univ _⟩)
  have ht0 : 0 < t := by
    have hnonneg := htw.1.1
    by_contra hn
    have ht : t = 0 := le_antisymm (le_of_not_gt hn) hnonneg
    simp [W, ht, infDist_zero_of_mem (hinit w)] at hpositive
  obtain ⟨y, hy, hdist, hsupp, hsupport⟩ := exists_support F hF hcv hne (u t w)
  let d := ‖u t w - y‖
  have hd : 0 < d := by
    change 0 < ‖u t w - y‖
    rw [hdist]
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (-a * t))).mp hpositive
  have htb : t ∈ Icc 0 b := htw.1
  have hti : t ∈ Ioc 0 b := ⟨ht0, htb.2⟩
  have hxu : u t w ∈ closedBall (0 : E) r := by
    rw [mem_closedBall, dist_zero_right]
    exact (hbound t htb w).trans (by dsimp [r]; nlinarith only [hRpos, norm_nonneg (u 0 z)])
  have hybound : y ∈ closedBall (0 : E) r := by
    have hnear : ‖u t w - y‖ ≤ ‖u t w - u 0 z‖ := by
      rw [hdist]
      simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := u t w) (hinit z)
    have htriangle := norm_sub_le (u t w) (u 0 z)
    have hytriangle : ‖y‖ ≤ ‖u t w‖ + ‖u t w - y‖ := by
      simpa [norm_sub_rev, add_comm] using norm_le_insert' y (u t w)
    rw [mem_closedBall, dist_zero_right]
    dsimp [r]
    nlinarith only [hnear, htriangle, hytriangle, hbound t htb w]
  let L : E →L[ℝ] ℝ := innerSL ℝ (u t w - y)
  have hLself : L (u t w - y) = d ^ 2 := by
    change inner ℝ (u t w - y) (u t w - y) = ‖u t w - y‖ ^ 2
    exact real_inner_self_eq_norm_sq _
  have hLy : L (Q y) ≤ 0 := by
    apply htan y hy L
    intro v hv
    have := hsupp v hv
    change L (v - y) ≤ 0 at this
    rw [map_sub] at this
    linarith
  have hLbound (v : E) : L (v - y) ≤ d * infDist v F := hsupport v
  have htime_space (q : ℝ × K) (hq : q ∈ Icc 0 b ×ˢ univ) :
      Real.exp (-a * q.1) * L (u q.1 q.2 - y) ≤ Real.exp (-a * t) * d ^ 2 := by
    calc
      Real.exp (-a * q.1) * L (u q.1 q.2 - y)
          ≤ Real.exp (-a * q.1) * (d * infDist (u q.1 q.2) F) :=
        mul_le_mul_of_nonneg_left (hLbound _) (Real.exp_pos _).le
      _ = d * W q := by dsimp [W]; ring
      _ ≤ d * W (t, w) := mul_le_mul_of_nonneg_left (hmax hq) hd.le
      _ = Real.exp (-a * t) * d ^ 2 := by dsimp [W]; rw [← hdist]; dsimp [d]; ring
  have hLP : L (P t w) ≤ 0 := by
    apply hP t hti w L
    intro v
    have h := (mul_le_mul_iff_right₀ (Real.exp_pos (-a * t))).mp
      (htime_space (t, v) ⟨htb, mem_univ _⟩)
    rw [← hLself, map_sub, map_sub] at h
    linarith
  have hreaction : L (P t w + Q (u t w)) ≤ (C : ℝ) * d ^ 2 := by
    have hQdiff : ‖Q (u t w) - Q y‖ ≤ (C : ℝ) * d :=
      hC.norm_sub_le hxu hybound
    calc
      L (P t w + Q (u t w)) = L (P t w) + L (Q y) + L (Q (u t w) - Q y) := by
        simp only [map_add, map_sub]
        ring
      _ ≤ L (Q (u t w) - Q y) := by linarith only [hLP, hLy]
      _ ≤ d * ‖Q (u t w) - Q y‖ := real_inner_le_norm _ _
      _ ≤ d * ((C : ℝ) * d) := mul_le_mul_of_nonneg_left hQdiff hd.le
      _ = (C : ℝ) * d ^ 2 := by ring
  let f : ℝ → ℝ := fun v => Real.exp (-a * v) * L (u v w - y)
  have hfmax : IsMaxOn f (Icc 0 b) t := by
    intro v hv
    change Real.exp (-a * v) * L (u v w - y) ≤ Real.exp (-a * t) * L (u t w - y)
    rw [hLself]
    exact htime_space (v, w) ⟨hv, mem_univ _⟩
  have hLd : HasDerivWithinAt (fun v => L (u v w - y))
      (L (P t w + Q (u t w))) (Icc 0 b) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t ((hder t hti w).sub_const y)
  have he : HasDerivAt (fun v : ℝ => Real.exp (-a * v)) (Real.exp (-a * t) * -a) t := by
    convert ((hasDerivAt_id t).const_mul (-a)).exp using 1 <;> simp
  have hfd := he.hasDerivWithinAt.mul hLd
  have hnonneg := derivative_nonneg_at_max ht0 htb.2 hfmax hfd
  rw [hLself] at hnonneg
  have hnegative : Real.exp (-a * t) * -a * d ^ 2 +
      Real.exp (-a * t) * L (P t w + Q (u t w)) < 0 := by
    have hepos := Real.exp_pos (-a * t)
    have hdsq : 0 < d ^ 2 := sq_pos_of_pos hd
    have hlt : L (P t w + Q (u t w)) - a * d ^ 2 < 0 := by
      dsimp [a]
      nlinarith only [hreaction, hdsq]
    convert mul_neg_of_pos_of_neg hepos hlt using 1
    ring
  exact (not_lt_of_ge hnonneg) hnegative

end Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle
