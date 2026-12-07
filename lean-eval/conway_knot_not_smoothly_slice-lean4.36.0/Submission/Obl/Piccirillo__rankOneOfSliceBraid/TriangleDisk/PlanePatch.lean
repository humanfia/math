-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/PlanePatch.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.Slab

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ germ_of_formulas)

open Set Metric Filter Topology Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates Formulas AffineCharts)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
namespace Slab

noncomputable section

private abbrev reflection : Space ≃ₜ Space :=
  (Homeomorph.refl Plane).prodCongr (Homeomorph.neg ℝ)

private theorem reflection_charts : AffineCharts reflection := by
  have neg : Formulas (fun p : Space => -p.2) := by
    simpa only [zero_sub, id_eq] using (Formulas.const 0).sub (@Formulas.id Space _ _).snd
  exact ⟨Formulas.id.fst.pair neg, Formulas.id.fst.pair neg⟩

private theorem product_neighborhood {K : Set Plane} {O : Set Space} (hk : IsCompact K)
    (ho : IsOpen O) (h : ∀ w ∈ K, (w,0) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ K ×ˢ Icc (-δ) δ ⊆ O := by
  obtain ⟨A,B,_,hB,hA,h0,hAB⟩ := generalized_tube_lemma hk (isCompact_singleton (x := (0:ℝ))) ho
    (by rintro ⟨w,t⟩ ⟨hw,ht⟩; change t = 0 at ht; subst t; exact h w hw)
  obtain ⟨d,hd,hdB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨d/2,half_pos hd,?_⟩
  rintro ⟨w,t⟩ ⟨hw,hl,hu⟩
  exact hAB ⟨hA hw,hdB (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]; constructor <;> linarith)⟩

private def side (f : Space ≃ₜ Space) (x : Space) : Prop :=
  (0 ≤ x.2 ↔ 0 ≤ (f x).2) ∧ (x.2 ≤ 0 ↔ (f x).2 ≤ 0)

private theorem choose_side (f : Space ≃ₜ Space) {C : Set Space} {c : Plane}
    (ho : IsOpen C) (hc : Convex ℝ C) (hin : (c,0) ∈ C)
    (he : ∀ x ∈ C, (f x).2 = 0 ↔ x.2 = 0) :
    ∃ e : Space ≃ₜ Space, AffineCharts e ∧ (∀ w : Plane, e (w,0) = (w,0)) ∧
      ∀ x ∈ C, side (f.trans e) x := by
  let P := C ∩ {x : Space | 0 < x.2}
  let N := C ∩ {x : Space | x.2 < 0}
  let z (x : Space) := (f x).2
  have cont : Continuous z := f.continuous.snd
  have signs {S : Set Space} (hs : Convex ℝ S) (hn : ∀ x ∈ S, z x ≠ 0) :
      (∀ x ∈ S, 0 < z x) ∨ (∀ x ∈ S, z x < 0) := by
    have hp : IsOpen {x | 0 < z x} := isOpen_lt continuous_const cont
    have hm : IsOpen {x | z x < 0} := isOpen_lt cont continuous_const
    have dis : Disjoint {x | 0 < z x} {x | z x < 0} :=
      disjoint_left.mpr fun x (ha : 0 < z x) (hb : z x < 0) => ha.not_gt hb
    exact (hs.isPreconnected.subset_or_subset hp hm dis (fun x hx =>
      (lt_or_gt_of_ne (hn x hx)).symm)).imp (fun s x hx => s hx) (fun s x hx => s hx)
  have pp := signs (S := P) (hc.inter (convex_halfSpace_gt (LinearMap.snd ℝ Plane ℝ).isLinear 0))
    (fun x hx eq => hx.2.ne' ((he x hx.1).mp eq))
  have nn := signs (S := N) (hc.inter (convex_halfSpace_lt (LinearMap.snd ℝ Plane ℝ).isLinear 0))
    (fun x hx eq => hx.2.ne ((he x hx.1).mp eq))
  have him := (f.isOpenMap C ho).mem_nhds (mem_image_of_mem f hin)
  have hfz := (he _ hin).mpr rfl
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp him
  have hit (t : ℝ) (ht : |t| < d) : ∃ x ∈ C, z x = t := by
    have hy : ((f (c,0)).1,t) ∈ ball (f (c,0)) d := by
      simpa [mem_ball, Prod.dist_eq,hfz,Real.dist_eq, hd] using ht
    obtain ⟨x,hx,eq⟩ := hball hy
    exact ⟨x,hx,congrArg Prod.snd eq⟩
  rcases pp with pp | pp <;> rcases nn with nn | nn
  · obtain ⟨x,hx,eq⟩ := hit (-d/2) (by rw [abs_of_neg (by linarith)]; linarith)
    rcases lt_trichotomy x.2 0 with hn | hn | hp
    · linarith [nn x ⟨hx,hn⟩]
    · exact False.elim (by have hz : z x = 0 := (he _ hx).mpr hn; linarith)
    · linarith [pp x ⟨hx,hp⟩]
  · refine ⟨.refl _,.refl,fun _ => rfl,fun x hx => ?_⟩
    change (0 ≤ x.2 ↔ 0 ≤ z x) ∧ (x.2 ≤ 0 ↔ z x ≤ 0)
    rcases lt_trichotomy x.2 0 with hn | hn | hp
    · have hz := nn x ⟨hx,hn⟩; grind
    · have hz : z x = 0 := (he _ hx).mpr hn; simp [hz,hn]
    · have hz := pp x ⟨hx,hp⟩; grind
  · refine ⟨reflection,reflection_charts,fun w => Prod.ext rfl neg_zero,fun x hx => ?_⟩
    change (0 ≤ x.2 ↔ 0 ≤ -z x) ∧ (x.2 ≤ 0 ↔ -z x ≤ 0)
    rcases lt_trichotomy x.2 0 with hn | hn | hp
    · have hz := nn x ⟨hx,hn⟩; grind
    · have hz : z x = 0 := (he _ hx).mpr hn; simp [hz,hn]
    · have hz := pp x ⟨hx,hp⟩; grind
  · obtain ⟨x,hx,eq⟩ := hit (d/2) (by rw [abs_of_pos (half_pos hd)]; linarith)
    rcases lt_trichotomy x.2 0 with hn | hn | hp
    · linarith [nn x ⟨hx,hn⟩]
    · exact False.elim (by have hz : z x = 0 := (he _ hx).mpr hn; linarith)
    · linarith [pp x ⟨hx,hp⟩]

/-- The height is positive on the prescribed square, regardless of the
thickness later required by the current ambient homeomorphism. -/
private def cap (c : Plane) (r δ : ℝ) (w : Plane) := min (δ/2) (max 0 (r - ‖w-c‖))

private theorem cap_formulas (c : Plane) (r δ : ℝ) : Formulas (cap c r δ) := by
  have d := (@Formulas.id Plane _ _).sub (Formulas.const c)
  exact (Formulas.const (δ/2)).min ((Formulas.const 0).max
    ((Formulas.const r).sub (d.fst.abs.max d.snd.abs)))

/-- A marked flat disk patch has an ambient PL replacement on its entire
inner square. The replacement fixes the original trace everywhere on the
plane and retains previous ambient PL germs there. -/
theorem straighten_box (f : Space ≃ₜ Space) (U : Set Space) (hU : IsOpen U) (c : Plane)
    {r : ℝ} (hr : 0 < r)
    (hmark : ∀ w ∈ ball c (3*r), f (w,0) = (w,0))
    (hin : ∀ w ∈ closedBall c (2*r), (w,0) ∈ U) :
    ∃ (g : Space ≃ₜ Space) (K : Set Space), IsCompact K ∧ K ⊆ U ∧ EqOn g f Kᶜ ∧
      ∀ x : Space, x.2 = 0 → g x = f x ∧
        (x.1 ∈ ball c r ∨ Germ f x → Germ g x) := by
  let A := closedBall c (2*r)
  let W := ball c (3*r)
  let O := U ∩ (fun x : Space => (f x).1) ⁻¹' W
  have hAW : A ⊆ W := closedBall_subset_ball (by linarith)
  have hO : IsOpen O := hU.inter (isOpen_ball.preimage f.continuous.fst)
  obtain ⟨t,ht,hprism⟩ := product_neighborhood (isCompact_closedBall c (2*r)) hO
    (fun w hw => ⟨hin w hw, show (f (w,0)).1 ∈ W by rw [hmark w (hAW hw)]; exact hAW hw⟩)
  let C := ball c (2*r) ×ˢ Ioo (-t) t
  have co : IsOpen C := isOpen_ball.prod isOpen_Ioo
  have cO : C ⊆ O := (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hprism
  have cfix (x : Space) (hx : x ∈ C) (h : x.2 = 0) : f x = x := by
    have ex : x = (x.1,0) := Prod.ext rfl h
    exact ex ▸ hmark _ (hAW (ball_subset_closedBall hx.1))
  have zeros (x : Space) (hx : x ∈ C) : (f x).2 = 0 ↔ x.2 = 0 := by
    constructor
    · intro h
      have hf := hmark (f x).1 (cO hx).2
      have ex : f x = ((f x).1,0) := Prod.ext rfl h
      exact congrArg Prod.snd (f.injective (ex.trans hf.symm))
    · intro h; rw [cfix x hx h,h]
  obtain ⟨e,he,efix,hsides⟩ := choose_side f co
    ((convex_ball c (2*r)).prod (convex_Ioo (-t) t))
    (show (c,0) ∈ C from ⟨mem_ball_self (by linarith),by constructor <;> linarith⟩) zeros
  let H := f.trans e
  have Hfix {x : Space} (hx : x ∈ C) (h : x.2 = 0) : H x = x := by
    change e (f x) = x
    rw [cfix _ hx h]
    obtain ⟨w,z⟩ := x
    change z = 0 at h; subst z; exact efix _
  have hcx {w : Plane} (hw : w ∈ closedBall c r) : (w,0) ∈ C :=
    ⟨closedBall_subset_ball (by linarith) hw, by constructor <;> linarith⟩
  obtain ⟨δ,hδ,box⟩ := product_neighborhood (isCompact_closedBall c r)
    (co.inter (H.isOpenMap C co))
    (fun w hw => ⟨hcx hw, ⟨_,hcx hw,Hfix (hcx hw) rfl⟩⟩)
  let Q := closedBall c r ×ˢ Icc (-δ) δ
  let b := cap c r δ
  have bcont : Continuous b := by change Continuous (fun w : Plane => min (δ/2) (max 0 (r - ‖w-c‖))); fun_prop
  have bnn (w) : 0 ≤ b w := le_min (half_pos hδ).le (le_max_left ..)
  have positive (w) : 0 < b w ↔ w ∈ ball c r := by
    simp [b,cap,half_pos hδ,mem_ball,dist_eq_norm]
  have activeQ : active b ⊆ Q := by
    intro p hp
    change |p.2| < 2*b p.1 at hp
    have hpos : 0 < b p.1 := by linarith [abs_nonneg p.2]
    refine ⟨ball_subset_closedBall ((positive p.1).mp hpos), ?_⟩
    have hle : b p.1 ≤ δ/2 := min_le_left ..
    exact abs_le.mp (by linarith : |p.2| ≤ δ)
  have HC : Compatible b H := by
    intro x hx
    have hC : x ∈ C := by
      rcases hx with hx | hx
      · exact (box (activeQ hx)).1
      · exact H.injective.mem_set_image.mp (box (activeQ hx)).2
    exact ⟨(hsides _ hC).1,(hsides _ hC).2,Hfix hC⟩
  let G := lift bcont bnn HC
  let S := Q ∪ H.symm '' Q
  have hQ : IsCompact Q := (isCompact_closedBall ..).prod isCompact_Icc
  refine ⟨G.trans e.symm,S,hQ.union (hQ.image H.symm.continuous), ?_, ?_, ?_⟩
  · intro x hx
    apply (show x ∈ C → x ∈ U from fun z => (cO z).1)
    rcases hx with hx | ⟨y,hy,rfl⟩
    · exact (box hx).1
    · obtain ⟨z,hz,hzy⟩ := (box hy).2
      rwa [← hzy,H.symm_apply_apply]
  · intro x hx
    have hsame := lift_off_support (f := H) bnn (fun ha => hx (Or.inl (activeQ ha)))
      (fun ha => hx (Or.inr ⟨H x,activeQ ha,H.symm_apply_apply x⟩))
    change e.symm (liftMap b H x) = f x
    rw [hsame]; exact e.symm_apply_apply _
  · intro x hx
    constructor
    · have eq : G x = H x := by
        by_cases ha : 0 < b x.1
        · have ha' : x ∈ active b := by change |x.2| < 2*b x.1; rw [hx,abs_zero]; linarith
          exact (lift_fixes_slab bnn HC ha (by rw [hx,abs_zero]; exact ha.le)).trans
            (Hfix (box (activeQ ha')).1 hx).symm
        · have hn : x ∉ active b := by
            intro hz; change |x.2| < 2*b x.1 at hz; linarith [abs_nonneg x.2]
          apply lift_off_support bnn hn
          intro hy
          exact hn ((HC _ (Or.inr hy)).2.2 hx ▸ hy)
      exact (congrArg e.symm eq).trans (e.symm_apply_apply _)
    · intro hgood
      have hH : Germ H x ∨ 0 < b x.1 := by
        rcases hgood with hinner | hold
        · exact Or.inr ((positive _).mpr hinner)
        · exact Or.inl ((germ_of_formulas he.forward _).comp hold f.continuous.continuousAt)
      exact (germ_of_formulas he.backward _).comp
        (germ_lift bcont bnn (cap_formulas _ _ _) HC hx hH) G.continuous.continuousAt

end
end Slab
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
