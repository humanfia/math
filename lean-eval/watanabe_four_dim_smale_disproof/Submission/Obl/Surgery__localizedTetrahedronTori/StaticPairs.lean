import Submission.Obl.Surgery__localizedTetrahedronTori.StaticExtensions

/-! A static surgery has a global smooth two-point coordinate map in either
direction. When both endpoints lie outside the unfilled body it is exactly
the product of the true exterior change of coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
open Set Metric TypeIPush PairChoice
open scoped ContDiff
noncomputable section

namespace Family
variable {M : Model} (K : Family M)

private def height : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def spatial : ContDiffBump (0:V) := ⟨M.R,M.R+1,by linarith [M.positive,M.room],by linarith⟩
private def markBump : ContDiffBump (0:V) := ⟨M.r/2,M.r,by linarith [M.positive],by linarith [M.positive]⟩
private def tunnelBump : ContDiffBump (1:ℂ) := ⟨M.r,2*M.r,M.positive,by linarith [M.positive]⟩

def markFlag (_ : Family M) (x : Space) : ℝ := height x.1 * markBump (M := M) x.2
def tunnelFlag (_ : Family M) (x : Space) : ℝ := height x.1 * spatial (M := M) x.2 * tunnelBump (M := M) x.2.fst

theorem smooth_markFlag : ContDiff ℝ ∞ K.markFlag :=
  (height.contDiff.comp contDiff_fst).mul (markBump.contDiff.comp contDiff_snd)

theorem smooth_tunnelFlag : ContDiff ℝ ∞ K.tunnelFlag :=
  ((height.contDiff.comp contDiff_fst).mul (spatial.contDiff.comp contDiff_snd)).mul
    (tunnelBump.contDiff.comp ((WithLp.fstL 2 ℝ ℂ ℝ).contDiff.comp contDiff_snd))

private theorem ht_one {x : Space} (hh : x.1 ∈ Icc (1/3:ℝ) (2/3)) : height x.1 = 1 :=
  height.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
    change ‖x.1‖ ≤ 1; rw [Real.norm_of_nonneg (by linarith [hh.1])]; linarith [hh.2]))

private theorem mark_one {x : Space} (hh : x.1 ∈ Icc (1/3:ℝ) (2/3)) (hx : ‖x.2‖ ≤ M.r/2) :
    K.markFlag x = 1 := by
  rw [markFlag,ht_one hh,markBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx),mul_one]

private theorem tunnel_one {x : Space} (hh : x.1 ∈ Icc (1/3:ℝ) (2/3)) (ho : ‖x.2‖ ≤ M.R)
    (hx : ‖x.2.fst-1‖ ≤ M.r) : K.tunnelFlag x = 1 := by
  rw [tunnelFlag,ht_one hh,spatial.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ho),
    (tunnelBump (M := M)).one_of_mem_closedBall (mem_closedBall.mpr ((dist_eq_norm x.2.fst (1:ℂ)) ▸ hx)),one_mul,one_mul]

private theorem mark_zero {x : Space} (hx : M.r ≤ ‖x.2‖) : K.markFlag x = 0 := by
  rw [markFlag,(markBump (M := M)).zero_of_le_dist (by simpa only [dist_zero_right,markBump] using hx),mul_zero]

private theorem tunnel_zero {x : Space} (hx : 2*M.r ≤ ‖x.2.fst-1‖) : K.tunnelFlag x = 0 := by
  rw [tunnelFlag,(tunnelBump (M := M)).zero_of_le_dist ((dist_eq_norm x.2.fst (1:ℂ)) ▸ hx),mul_zero]

theorem compact_markFlag : HasCompactSupport K.markFlag := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℝ) 2).prod (isCompact_closedBall (0:V) M.r))
  intro x hx
  constructor
  · by_contra h
    exact hx (by rw [markFlag,height.zero_of_le_dist (le_of_lt (lt_of_not_ge (mt mem_closedBall.mpr h))),zero_mul])
  · by_contra h
    exact hx (K.mark_zero (le_of_lt (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h))))

theorem compact_tunnelFlag : HasCompactSupport K.tunnelFlag := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℝ) 2).prod (isCompact_closedBall (0:V) (M.R+1)))
  intro x hx
  constructor
  · by_contra h
    exact hx (by rw [tunnelFlag,height.zero_of_le_dist (le_of_lt (lt_of_not_ge (mt mem_closedBall.mpr h))),zero_mul,zero_mul])
  · by_contra h
    exact hx (by rw [tunnelFlag,spatial.zero_of_le_dist (le_of_lt (lt_of_not_ge (mt mem_closedBall.mpr h))),mul_zero,zero_mul])

private theorem distance_to_tunnel (x : V) : 1 ≤ ‖x.fst-1‖ + ‖x‖ := by
  have h := norm_sub_norm_le (1:ℂ) x.fst
  rw [norm_one,norm_sub_rev] at h
  linarith [WithLp.norm_fst_le ℂ x]

theorem separate (x : Space) : K.markFlag x = 0 ∨ K.tunnelFlag x = 0 := by
  by_cases h : M.r ≤ ‖x.2‖
  · exact Or.inl (K.mark_zero h)
  · exact Or.inr (K.tunnel_zero (by linarith [distance_to_tunnel x.2,M.small]))

def choice (rev : Bool) : Choice Space where
  path p := K.extDir rev p.1 p.2.1
  smooth := K.smooth_extDir rev
  injective _ := (K.extDir ..).injective
  mark := K.markFlag
  smooth_mark := K.smooth_markFlag
  peg := K.tunnelFlag
  smooth_peg := K.smooth_tunnelFlag
  separated := K.separate

def body (_ : Family M) : Set Space := Icc (0:ℝ) 1 ×ˢ M.region
theorem compact_body : IsCompact K.body := isCompact_Icc.prod M.isCompact_region

theorem agreement (rev : Bool) {x : Space} (hx : x ∉ K.body) :
    (K.choice rev).fixedImage x (K.cutDir rev x) := by
  by_cases hh : x.1 ∈ Icc (1/3:ℝ) (2/3)
  · have ho : x.2 ∉ M.region := fun h ↦ hx ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,h⟩
    by_cases hf : ‖x.2‖ ≤ M.R
    · by_cases hp : M.r ≤ ‖x.2.fst-1‖
      · by_cases hn : M.r ≤ ‖x.2.fst-(-1)‖
        · have hm : ‖x.2‖ ≤ M.r/2 := (lt_of_not_ge fun h ↦ ho ⟨hf,hp,hn,h⟩).le
          refine Or.inr (Or.inl ⟨K.mark_one hh hm,fun b _ ↦ K.fixed_near_height rev 1 b hh ?_⟩)
          intro t; rw [ramp_one]; exact K.mark _ t x.2 (by linarith [M.positive])
        · have hs := lt_of_not_ge hn
          have h₁ := norm_sub_norm_le (-1:ℂ) x.2.fst
          rw [norm_neg,norm_one,norm_sub_rev] at h₁
          have ht := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) x.2.fst (-1)
          rw [norm_sub_rev (1:ℂ) x.2.fst] at ht
          have h₂ : ‖(1:ℂ)-(-1)‖ = 2 := by norm_num
          rw [h₂] at ht
          refine Or.inr (Or.inr (Or.inr ⟨K.mark_zero (by linarith [WithLp.norm_fst_le ℂ x.2,M.small]),
            K.tunnel_zero (by linarith [M.small]),?_,?_⟩))
          · intro b _; apply K.fixed_near_height rev 0 b hh
            intro t; rw [ramp_zero]; exact K.common _ _ _ (-1) (Or.inr rfl) (by linarith [M.positive])
          · intro m _; apply K.fixed_near_height rev m 0 hh
            intro t; rw [ramp_zero]; exact K.tunnel false _ _ _ (by change ‖x.2.fst-(-1)‖ ≤ 2*M.r; linarith [M.positive])
      · have hs := (lt_of_not_ge hp).le
        refine Or.inr (Or.inr (Or.inl ⟨K.tunnel_one hh hf hs,fun m _ ↦ K.fixed_near_height rev m 1 hh ?_⟩))
        intro t; rw [ramp_one]; exact K.tunnel true _ _ _ (by change ‖x.2.fst-1‖ ≤ 2*M.r; linarith [M.positive])
    · exact Or.inl fun p ↦ K.fixed_near_height rev p.1 p.2.1 hh fun t ↦ K.far _ _ (by linarith [M.positive])
  · exact Or.inl fun p ↦ K.fixed_away_height rev p.1 p.2.1 hh

def pair (rev : Bool) (p : Space × Space) := (K.choice rev).pair (0,p)

theorem smooth_pair (rev : Bool) : ContDiff ℝ ∞ (K.pair rev) :=
  (K.choice rev).smooth_pair.comp (contDiff_const.prodMk contDiff_id)

theorem distinct_pair (rev : Bool) {p : Space × Space} (hp : p.1 ≠ p.2) :
    (K.pair rev p).1 ≠ (K.pair rev p).2 := (K.choice rev).pair_distinct 0 hp

theorem swap_pair (rev : Bool) (p : Space × Space) :
    K.pair rev p.swap = (K.pair rev p).swap := (K.choice rev).pair_swap 0 p

theorem exterior_pair (rev : Bool) {x y : Space} (hx : x ∉ K.body) (hy : y ∉ K.body) :
    K.pair rev (x,y) = (K.cutDir rev x,K.cutDir rev y) := Prod.ext
  ((K.choice rev).image_left (K.agreement rev hx) y 0)
  ((K.choice rev).image_right (K.agreement rev hy) x 0)

end Family
end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
