import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Obl.Piccirillo__matchSplitRims.Paths
import Submission.Obl.Piccirillo__linearizeBidiskDifference.Filling

namespace Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants

open Set LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__matchSplitRims
open MeasureTheory

noncomputable section

/-- Extend a field on the two circle parameters by filling the first circle. -/
def HasCap (f : Plane → Plane → R3) : Prop :=
  ∃ G : Plane × Plane → R3, ContinuousOn G (disk2 ×ˢ circle1) ∧
    (∀ z ∈ disk2 ×ˢ circle1, G z ≠ 0) ∧
    ∀ u ∈ circle1, ∀ v ∈ circle1, G (u,v) = f u v

theorem continuousOn_join {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {r : X → ℝ} (hr : Continuous r) (c : ℝ) {f g : X → Y}
    (hf : ContinuousOn f (D ∩ {x | r x ≤ c})) (hg : ContinuousOn g (D ∩ {x | c ≤ r x}))
    (h : ∀ x ∈ D, r x = c → f x = g x) :
    ContinuousOn (fun x => if r x ≤ c then f x else g x) D := by
  apply ContinuousOn.if
  · intro x hx
    exact h x hx.1 (frontier_le_subset_eq hr continuous_const hx.2)
  · rwa [(isClosed_le hr continuous_const).closure_eq]
  · apply hg.mono (inter_subset_inter_right D ?_)
    apply (isClosed_le continuous_const hr).closure_subset_iff.mpr
    exact fun x hx => le_of_not_ge hx

abbrev Cylinder := (Icc (0:ℝ) 1) ×ˢ (circle1 ×ˢ circle1)

theorem HasCap.deform {f g : Plane → Plane → R3} (hf : HasCap f)
    (H : ℝ × Plane × Plane → R3) (hc : ContinuousOn H Cylinder)
    (hn : ∀ z ∈ Cylinder, H z ≠ 0)
    (h0 : ∀ u ∈ circle1, ∀ v ∈ circle1, H (0,u,v) = f u v)
    (h1 : ∀ u ∈ circle1, ∀ v ∈ circle1, H (1,u,v) = g u v) : HasCap g := by
  obtain ⟨G,cG,nG,bG⟩ := hf
  let s (z : Plane × Plane) := radius z.1
  have cs : Continuous s := radius_cont.comp continuous_fst
  let inside (z : Plane × Plane) := ((2:ℝ) • z.1, z.2)
  let outside (z : Plane × Plane) := (2*s z-1, direction z.1, z.2)
  let D := disk2 ×ˢ circle1
  have inn : MapsTo inside (D ∩ {z | s z ≤ 1/2}) D := by
    intro z hz
    refine ⟨mem_disk.mpr ?_,hz.1.2⟩
    rw [radius_smul]
    have := hz.2
    change s z ≤ 1/2 at this
    change |(2:ℝ)| * s z ≤ 1
    rw [abs_of_pos (by norm_num)]
    linarith
  have out : MapsTo outside (D ∩ {z | 1/2 ≤ s z}) Cylinder := by
    intro z hz
    have h := mem_disk.mp hz.1.1
    change s z ≤ 1 at h
    have le : 1/2 ≤ s z := hz.2
    exact ⟨⟨by change 0 ≤ 2*s z-1; linarith,by change 2*s z-1 ≤ 1; linarith⟩,
      direction_mem (show 0 < s z by linarith), hz.1.2⟩
  refine ⟨fun z => if s z ≤ 1/2 then G (inside z) else H (outside z), ?_, ?_, ?_⟩
  · apply continuousOn_join cs
    · exact cG.comp (show Continuous inside by dsimp [inside]; fun_prop).continuousOn inn
    · apply hc.comp _ out
      intro z hz
      have h : 1/2 ≤ s z := hz.2
      have hd := (direction_smooth (show 0 < s z by linarith)).continuousAt
      exact (((continuous_const.mul cs).sub continuous_const).continuousAt.prodMk
        ((hd.comp continuousAt_fst).prodMk continuousAt_snd)).continuousWithinAt
    · intro z hz he
      have ed : direction z.1 = (2:ℝ) • z.1 := by
        change (s z)⁻¹ • z.1 = _
        norm_num [he]
      have hu := direction_mem (show 0 < s z by rw [he]; norm_num)
      have ht : 2*s z-1 = 0 := by rw [he]; norm_num
      change G ((2:ℝ) • z.1,z.2) = H (2*s z-1,direction z.1,z.2)
      rw [ht, ← ed, bG _ hu _ hz.2,h0 _ hu _ hz.2]
  · intro z hz
    change (if s z ≤ 1/2 then G (inside z) else H (outside z)) ≠ 0
    split_ifs with h
    · exact nG _ (inn ⟨hz,h⟩)
    · exact hn _ (out ⟨hz,le_of_not_ge h⟩)
  · intro u hu v hv
    change (if radius u ≤ 1/2 then _ else H (2*radius u-1, direction u,v)) = g u v
    have er := mem_circle.mp hu
    norm_num [er,direction,h1 u hu v hv]

theorem radius_triangle (p q : Plane) : radius (p+q) ≤ radius p + radius q := by
  simpa only [Piccirillo__linearizeBidiskDifference.radius_norm,map_add] using
    norm_add_le (Complex.equivRealProdCLM.symm p) (Complex.equivRealProdCLM.symm q)

/-- A filling can exchange the two angular variables when the new first curve lies
on a smooth knot. Contract the old disk to a point of its rim. The remaining
loop can be coned from a point off all its sight lines. -/
theorem reverse_filling {a b : Plane → R3} {J : Knot} (ha : ContinuousOn a circle1)
    (hJ : MapsTo a circle1 (range J.curve)) (hab : FillsDifference b a) :
    FillsDifference a b := by
  obtain ⟨F,cF,nF,bF⟩ := hab
  let e : Plane := (1,0)
  have he : e ∈ circle1 := by norm_num [e, circle1]
  let c := b e
  have h₀ (u) (hu : u ∈ circle1) : a u ≠ c := by
    intro h
    apply nF (e,u) ⟨he.le,hu⟩
    rw [bF e he u hu,h,sub_self]
  have hS := nullCones_range (J.smooth.differentiable (by simp)) c
  obtain ⟨w,hw⟩ := (interior_eq_empty_iff_dense_compl.mp
    (volume.interior_eq_empty_of_null hS)).nonempty
  have hwc : w ≠ c := by
    rintro rfl
    exact hw ⟨J.curve 0,mem_range_self 0,0,by simp⟩
  have hc : HasCap (fun _ _ => w-c) :=
    ⟨fun _ => w-c,continuousOn_const,fun _ _ => sub_ne_zero.mpr hwc,fun _ _ _ _ => rfl⟩
  let cone (z : ℝ × Plane × Plane) := (1-z.1) • (w-c) + z.1 • (a z.2.1 - c)
  have fixed : HasCap (fun u _ => a u-c) := by
    apply hc.deform cone
    · have ac : ContinuousOn (fun z : ℝ × Plane × Plane => a z.2.1) Cylinder :=
        ha.comp (continuous_fst.comp continuous_snd).continuousOn (fun _ hz => hz.2.1)
      exact ((continuousOn_const.sub continuous_fst.continuousOn).smul continuousOn_const).add
        (continuous_fst.continuousOn.smul (ac.sub continuousOn_const))
    · rintro ⟨t,u,v⟩ hz hz0
      change (1-t) • (w-c) + t • (a u-c) = 0 at hz0
      by_cases ht : 1-t = 0
      · have et : t = 1 := by linarith
        exact h₀ u hz.2.1 (sub_eq_zero.mp (by simpa [et] using hz0))
      have hvec : (1-t) • (w-c) = -(t • (a u-c)) := eq_neg_of_add_eq_zero_left hz0
      apply hw
      refine ⟨a u,hJ hz.2.1,-((1-t)⁻¹ * t),sub_eq_iff_eq_add'.mp ?_⟩
      calc
        w-c = (1-t)⁻¹ • ((1-t) • (w-c)) := (inv_smul_smul₀ ht _).symm
        _ = -((1-t)⁻¹*t) • (a u-c) := by rw [hvec,smul_neg,smul_smul,neg_smul]
    · intro u hu v hv
      simp [cone]
    · intro u hu v hv
      simp [cone]
  let slide (z : ℝ × Plane × Plane) := ((1-z.1) • e + z.1 • z.2.2,z.2.1)
  have ms : MapsTo slide Cylinder (disk2 ×ˢ circle1) := by
    rintro ⟨t,u,v⟩ h
    have ht : t ∈ Icc (0:ℝ) 1 := h.1
    refine ⟨mem_disk.mpr ?_,h.2.1⟩
    apply (radius_triangle _ _).trans
    rw [radius_smul,radius_smul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1,
      mem_circle.mp he,mem_circle.mp h.2.2]
    linarith
  apply fixed.deform (fun z => -F (slide z))
  · exact (cF.comp (show Continuous slide by dsimp [slide]; fun_prop).continuousOn ms).neg
  · intro z hz
    exact neg_ne_zero.mpr (nF _ (ms hz))
  · intro u hu v hv
    simp [slide,c,bF e he u hu]
  · intro u hu v hv
    simp [slide,bF v hv u hu]

end
end Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants
