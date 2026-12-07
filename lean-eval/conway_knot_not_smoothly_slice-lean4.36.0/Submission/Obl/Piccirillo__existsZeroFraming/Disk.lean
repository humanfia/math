import Submission.Obl.Piccirillo__existsZeroFraming.Compactness
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Lift

namespace Submission.Obl.Piccirillo__existsZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Set Filter Function Quaternion Topology
open scoped Topology ContDiff Real

noncomputable section

theorem periodic_eq {E : Type*} {f : ℝ → E} (hf : Periodic f period)
    {s t : ℝ} (h : unitVec s = unitVec t) : f s = f t := by
  obtain ⟨k,rfl⟩ := (unit_eq_iff ..).mp h
  exact hf.int_mul k t

def column (h s : ℝ) : Plane := (Real.cos s, (2*h-1)*Real.sin s)

theorem column_top (s : ℝ) : column 1 s = unitVec s := by norm_num [column,unitVec]
theorem column_bot (s : ℝ) : column 0 s = unitVec (-s) := by simp [column,unitVec]

/-- Every disk point lies on one vertical chord of the circle. -/
theorem column_surj {p : Plane} (hp : p ∈ disk2) :
    ∃ h ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) π, column h s = p := by
  change p.1^2+p.2^2 ≤ 1 at hp
  let s := Real.arccos p.1
  have hs : s ∈ Icc 0 π := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hc : Real.cos s = p.1 := Real.cos_arccos (by nlinarith [sq_nonneg p.2]) (by nlinarith [sq_nonneg p.2])
  have sn := Real.sin_nonneg_of_mem_Icc hs
  have eq := Real.sin_sq_add_cos_sq s
  rw [hc] at eq
  have le : -Real.sin s ≤ p.2 ∧ p.2 ≤ Real.sin s := by constructor <;> nlinarith
  by_cases hz : Real.sin s = 0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,s,hs,Prod.ext hc (by change _ * Real.sin s = p.2; rw [hz,mul_zero]; linarith)⟩
  · have hpos := lt_of_le_of_ne sn (Ne.symm hz)
    refine ⟨(p.2/Real.sin s + 1)/2, ?_, s,hs,Prod.ext hc ?_⟩
    · have h₁ : -1 ≤ p.2/Real.sin s := (le_div_iff₀ hpos).mpr (by linarith [le.1])
      have h₂ : p.2/Real.sin s ≤ 1 := (div_le_one hpos).mpr le.2
      constructor <;> linarith
    · change (2*((p.2/Real.sin s+1)/2)-1)*Real.sin s = p.2
      field_simp
      ring

def boxMap (z : BoxSpace) := (column z.1 z.2.1, unitVec z.2.2)

theorem box_surj : disk2 ×ˢ circle1 ⊆ boxMap '' box := by
  rintro ⟨p,v⟩ ⟨hp,hv⟩
  obtain ⟨h,hh,s,hs,eq⟩ := column_surj hp
  obtain ⟨t,ht,he⟩ := unit_periodic.exists_mem_Ico₀ period_pos (angleOf v)
  exact ⟨(h,s,t), ⟨hh,hs,Ico_subset_Icc_self ht⟩, Prod.ext eq (he.symm.trans (unit_of_mem hv))⟩

/-- A periodic map constant on the two collapsed chords descends continuously
from the compact box to the solid torus. -/
theorem descend_box {E : Type*} [TopologicalSpace E] (F : BoxSpace → E) (hc : ContinuousOn F box)
    (hp : ∀ h s : ℝ, Periodic (fun t => F (h,s,t)) period)
    (h₀ : ∀ h t, F (h,0,t) = F (1,0,t)) (hπ : ∀ h t, F (h,π,t) = F (1,π,t)) :
    ∃ G : Plane × Plane → E, ContinuousOn G (disk2 ×ˢ circle1) ∧
      ∀ h ∈ Icc 0 1, ∀ s ∈ Icc 0 π, ∀ t, G (column h s,unitVec t) = F (h,s,t) := by
  let G (p : Plane × Plane) := F (invFunOn boxMap box p)
  have respects {x y : BoxSpace} (hx : x ∈ box) (hy : y ∈ box) (he : boxMap x = boxMap y) : F x = F y := by
    obtain ⟨h,s,t⟩ := x
    obtain ⟨k,r,u⟩ := y
    obtain ⟨hc',hv⟩ := Prod.mk.inj he
    obtain ⟨hcos,hsin⟩ := Prod.mk.inj hc'
    have es : s = r := Real.strictAntiOn_cos.injOn hx.2.1 hy.2.1 hcos
    subst r
    have ev : F (h,s,t) = F (h,s,u) := periodic_eq (hp h s) hv
    rw [ev]
    rcases hx.2.1.1.eq_or_lt with hz | hpos
    · change 0 = s at hz
      subst s
      rw [h₀ h,h₀ k]
    rcases hx.2.1.2.eq_or_lt with hz | hlt
    · change s = π at hz
      subst s
      rw [hπ h,hπ k]
    have hn := Real.sin_pos_of_pos_of_lt_pi hpos hlt
    change (2*h-1)*Real.sin s = (2*k-1)*Real.sin s at hsin
    have eq := mul_right_cancel₀ hn.ne' hsin
    rw [show h = k by linarith]
  have agrees (x) (hx : x ∈ box) : G (boxMap x) = F x := respects
    (invFunOn_apply_mem hx) hx (invFunOn_apply_eq hx)
  let f : box → boxMap '' box := fun x => ⟨boxMap x.val, mem_image_of_mem _ x.property⟩
  have : CompactSpace box := isCompact_iff_compactSpace.mp box_compact
  have hf : Continuous f := by
    have hh : Continuous boxMap := by unfold boxMap column unitVec; fun_prop
    exact (hh.comp continuous_subtype_val).subtype_mk _
  have surj : Surjective f := by rintro ⟨p,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  have cG : ContinuousOn G (boxMap '' box) := by
    rw [continuousOn_iff_continuous_domRestrict, (IsQuotientMap.of_surjective_continuous surj hf).continuous_iff]
    exact hc.domRestrict.congr fun x => (agrees x x.property).symm
  refine ⟨G,cG.mono box_surj,?_⟩
  intro h hh s hs t
  have per : Periodic (fun t => (unitVec t,F (h,s,t))) period :=
    fun t => Prod.ext (unit_periodic t) (hp h s t)
  obtain ⟨u,hu,eq⟩ := per.exists_mem_Ico₀ period_pos t
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
  rw [e₁,e₂]
  exact agrees (h,s,u) ⟨hh,hs,Ico_subset_Icc_self hu⟩

/-- Measure the disk argument relative to the base angle. Multiplication by
the conjugate of a unit complex number preserves the disk. -/
def relative (z : Plane × Plane) : Plane × Plane :=
  ((z.1.1*z.2.1+z.1.2*z.2.2,z.1.2*z.2.1-z.1.1*z.2.2),z.2)

theorem relative_continuous : Continuous relative := by unfold relative; fun_prop
theorem relative_mem : MapsTo relative (disk2 ×ˢ circle1) (disk2 ×ˢ circle1) := by
  rintro ⟨⟨x,y⟩,⟨a,b⟩⟩ ⟨hp,hq⟩
  refine ⟨?_,hq⟩
  change x^2+y^2 ≤ 1 at hp
  change a^2+b^2 = 1 at hq
  change (x*a+y*b)^2+(y*a-x*b)^2 ≤ 1
  rwa [show (x*a+y*b)^2+(y*a-x*b)^2 = (x^2+y^2)*(a^2+b^2) by ring,hq,mul_one]

theorem relative_angles (s t : ℝ) : relative (unitVec s,unitVec t) = (unitVec (s-t),unitVec t) := by
  simp [relative,unitVec,Real.cos_sub,Real.sin_sub]

/-- A smooth periodic frame whose first parallel admits a nonvanishing
difference filling at every sufficiently small positive displacement. -/
theorem exists_framed_parallel (J : Knot) :
    ∃ (N M : ℝ → R3), ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ M ∧ Periodic N period ∧ Periodic M period ∧
      (∀ t u v w : ℝ, u • deriv J.curve t + v • N t + w • M t = 0 → u=0 ∧ v=0 ∧ w=0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, ∃ G : Plane × Plane → R3, ContinuousOn G (disk2 ×ˢ circle1) ∧
        (∀ z ∈ disk2 ×ˢ circle1, G z ≠ 0) ∧
        ∀ s t : ℝ, G (unitVec s,unitVec t) = J.curve s - (J.curve t + ε • N t) := by
  obtain ⟨L⟩ := lifts_exist J
  obtain ⟨B,hB⟩ := L.lift_ne
  obtain ⟨δ,hδ,he⟩ := L.displacement_radius B hB
  let N (t : ℝ) := -vecOf (L.normal t)
  let M (t : ℝ) := vecOf (L.axis t)
  refine ⟨N,M,(vecOf.contDiff.comp L.normal_smooth).neg, vecOf.contDiff.comp L.axis_smooth,
    fun t => congrArg (fun q => -vecOf q) (L.normal_periodic t),
    fun t => congrArg vecOf (L.axis_periodic t), L.transverse, δ,hδ,?_⟩
  intro ε hε
  let F (z : BoxSpace) := vecOf (L.displaced B ε z)
  have fc : ContinuousOn F box := vecOf.continuous.comp_continuousOn (L.displaced_continuous B ε)
  have fp (h s : ℝ) : Periodic (fun t => F (h,s,t)) period := by
    intro t
    simp only [F,ChordLifts.displaced,L.field_periodic B h s t,L.normal_periodic t]
  have f₀ (h t : ℝ) : F (h,0,t) = F (1,0,t) := by simp [F,ChordLifts.displaced]
  have fπ (h t : ℝ) : F (h,π,t) = F (1,π,t) := by simp only [F,ChordLifts.displaced,L.field_far B h t]
  obtain ⟨G,cG,hG⟩ := descend_box F fc fp f₀ fπ
  refine ⟨G ∘ relative,cG.comp relative_continuous.continuousOn relative_mem,?_,?_⟩
  · intro z hz eq
    obtain ⟨⟨h,s,t⟩,hbox,ez⟩ := box_surj (relative_mem hz)
    change G (relative z) = 0 at eq
    rw [← ez,show boxMap (h,s,t) = (column h s,unitVec t) from rfl,
      hG h hbox.1 s hbox.2.1 t] at eq
    apply he ε hε (h,s,t) hbox
    simpa only [F,quat_vec (L.displaced_pure B ε (h,s,t)),map_zero] using congrArg quatOf eq
  · intro s t
    rw [comp_apply,relative_angles]
    have per : Periodic (fun x => (unitVec x,J.curve (t+x))) period := fun x =>
      Prod.ext (unit_periodic x) (by change J.curve (t+(x+period)) = J.curve (t+x); rw [← add_assoc]; exact J.periodic _)
    obtain ⟨a,ha,ea⟩ := per.exists_mem_Ico period_pos (s-t) (-π)
    obtain ⟨eu,ec⟩ := Prod.mk.inj ea
    have hs : J.curve s = J.curve (t+a) := by simpa only [add_sub_cancel] using ec
    rw [eu,hs]
    have ht : a < π := by linarith [ha.2]
    by_cases h : 0 ≤ a
    · have ha' : a ∈ Icc 0 π := ⟨h,ht.le⟩
      rw [← column_top, hG 1 ⟨zero_le_one,le_rfl⟩ a ha' t]
      change vecOf (a • L.field B (1,a,t) + ε • L.normal t) = _
      rw [L.field_top B ha' t,chord_secant]
      simp only [one_mul,map_add,map_smul,vec_quat,N,smul_neg]
      abel
    · have ha' : -a ∈ Icc 0 π := ⟨by linarith,by linarith [ha.1]⟩
      rw [show unitVec a = column 0 (-a) by rw [column_bot,neg_neg],
        hG 0 ⟨le_rfl,zero_le_one⟩ (-a) ha' t]
      change vecOf ((-a) • L.field B (0,-a,t) + ε • L.normal t) = _
      rw [L.field_bottom B ha' t,chord_secant]
      simp only [neg_one_mul,neg_neg,map_add,map_smul,vec_quat,N,smul_neg]
      abel

end
end Submission.Obl.Piccirillo__existsZeroFraming
