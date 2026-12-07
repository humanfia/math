import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Neighborhood

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap Filter Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open scoped Topology

noncomputable section

theorem sweep_scaled_mem {w : Point} {p : Loop} {e : ℚ} (he : e ∈ I)
    {z : Point × ℚ} (hz : z ∈ cylinder p) :
    sweep (e • w) z ∈ sweep w '' cylinder p := by
  refine ⟨(z.1,z.2*e),⟨hz.1,mul_nonneg hz.2.1 he.1,(mul_le_mul_of_nonneg_left he.2 hz.2.1).trans (by simpa using hz.2.2)⟩,?_⟩
  simp only [sweep,smul_smul]

theorem sweep_scaled_inj {w : Point} {p : Loop} {e : ℚ} (he : e ∈ Ioc 0 1)
    (emb : InjOn (sweep w) (cylinder p)) : InjOn (sweep (e • w)) (cylinder p) := by
  intro x hx y hy h
  have res {z : Point × ℚ} (hz : z ∈ cylinder p) : (z.1,z.2*e) ∈ cylinder p :=
    ⟨hz.1,mul_nonneg hz.2.1 he.1.le,(mul_le_mul_of_nonneg_left he.2 hz.2.1).trans (by simpa using hz.2.2)⟩
  have eq := emb (res hx) (res hy) (by simpa only [sweep,smul_smul] using h)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  exact Prod.ext h₁ (mul_right_cancel₀ he.1.ne' h₂)

theorem transverse_frame {p : Loop} {w a b : Point} (hne : a ≠ b)
    (sub : segment ℚ a b ⊆ locus p) (emb : InjOn (sweep w) (cylinder p)) :
    ∃ F : Frame a b, F.W = w := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have ind : LinearIndependent ℚ ![d,w] := by
    apply (LinearIndependent.pair_iff' hd).2
    intro s eq
    have cont : Continuous (fun h : ℚ => 1/2+h*s) := by fun_prop
    have small : ∀ᶠ h : ℚ in smallPos, 1/2+h*s ∈ Ioo (0:ℚ) 1 :=
      cont.continuousAt.continuousWithinAt (isOpen_Ioo.mem_nhds (by norm_num))
    obtain ⟨h,hpos,hlt,hs⟩ := (small_pos.and
      (((eventually_lt_nhds (zero_lt_one' ℚ)).filter_mono nhdsWithin_le_nhds).and small)).exists
    let t : ℚ := 1/2
    have inP (u : ℚ) (hu : u ∈ I) := sub (segment_eq_image_lineMap (𝕜 := ℚ) a b ▸
      (show lineMap a b u ∈ lineMap a b '' I from ⟨u,hu,rfl⟩))
    have H := emb (x₁ := (lineMap a b t,h)) (x₂ := (lineMap a b (t+h*s),0))
      ⟨inP t (by constructor <;> norm_num [t]), hpos.le,hlt.le⟩
      ⟨inP _ ⟨hs.1.le,hs.2.le⟩,le_rfl,zero_le_one⟩ (by
        rw [← eq]
        simp only [sweep,lineMap_apply_module,d]
        module)
    exact hpos.ne' (congrArg Prod.snd H)
  let v := crossProduct d w
  have hv : v ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have eqn : area d w v = dotProduct v v := by
    simp only [area_eq,Submission.Lib.KirbyPictures.triple,v,cross_apply,dotProduct,Fin.sum_univ_three]
    dsimp
    ring
  refine ⟨⟨w,v,?_⟩,rfl⟩
  change 0 < area d w v
  rw [eqn]
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i)))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

def Frame.shrink {a b : Point} (F : Frame a b) (e : ℚ) (he : 0 < e) : Frame a b :=
  ⟨e • F.W,e • F.V,by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact mul_pos he (mul_pos he F.regular)⟩

theorem Frame.shrink_pt {a b : Point} (F : Frame a b) {e : ℚ} (he : 0 < e) (t : ℚ) (u : Plane) :
    (F.shrink e he).pt t u = lineMap a b t + e • F.radial u := by
  simp only [Frame.pt,Frame.radial_eq,Frame.shrink]
  module

/-- Thin the whole sweep and choose the twist interval simultaneously. The
same convex room contains every panel, independently of the number of turns. -/
theorem choose_window {a b : Point} (F : Frame a b) {U : Set Point} (cv : Convex ℚ U)
    (op : IsOpen U) (hc : lineMap a b (1/2 : ℚ) ∈ U) :
    ∃ (e : ℚ) (he : e ∈ Ioc 0 1) (l r : ℚ), 0 < l ∧ l < r ∧ r < 1 ∧
      ∀ t ∈ Icc l r, ∀ u ∈ ([0,R₀,R₁,R₂] : List Plane), (F.shrink e he.1).pt t u ∈ U := by
  let radii : List Plane := [0,R₀,R₁,R₂]
  have near (u : Plane) (s : ℚ) : ∀ᶠ e : ℚ in smallPos,
      lineMap a b (1/2+s*e) + e • F.radial u ∈ U := by
    have cont : Continuous (fun e : ℚ => lineMap a b (1/2+s*e) + e • F.radial u) := by
      simp only [lineMap_apply_module]; fun_prop
    exact cont.continuousAt.continuousWithinAt (op.mem_nhds (by simpa using hc))
  have all := (eventually_all_finite radii.finite_toSet).2 (fun u _ => (near u (-1)).and (near u 1))
  obtain ⟨e,he,half,hE⟩ := (small_pos.and
    (((eventually_lt_nhds (show (0:ℚ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds).and all)).exists
  let l := 1/2-e
  let r := 1/2+e
  have lr : l < r := by dsimp [l,r]; linarith
  refine ⟨e,⟨he,by linarith⟩,l,r,by dsimp [l]; linarith,lr,by dsimp [r]; linarith,?_⟩
  intro t ht u hu
  have Hl : (F.shrink e he).pt l u ∈ U := by
    rw [F.shrink_pt]
    simpa [l,sub_eq_add_neg] using (hE u hu).1
  have Hr : (F.shrink e he).pt r u ∈ U := by
    rw [F.shrink_pt]
    simpa [r] using (hE u hu).2
  obtain ⟨s,hs,rfl⟩ := segment_eq_image_lineMap (𝕜 := ℚ) l r ▸ segment_eq_Icc lr.le ▸ ht
  apply cv.segment_subset Hl Hr
  rw [segment_eq_image_lineMap]
  exact ⟨s,hs,by rw [Frame.pt_mix,lineMap_same]; rfl⟩

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
