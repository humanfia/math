import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskCircle
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothSampling
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TangentDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeSampling
import Submission.Lib.MarkedSuperlevels.Extension

open Set Filter Metric Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- The rims of a smooth family of regular embedded disks form a family
suitable for polygonal sampling. -/
theorem disk_rim_projected (G : ℝ → ℂ → R3) (hg : ContDiff ℝ ∞ (uncurry G))
    (inj : ∀ t : unitInterval, InjOn (G t) (closedBall 0 1))
    (immersed : ∀ (t : unitInterval) x, x ∈ sphere (0:ℂ) 1 → Injective (fderiv ℝ (G t) x)) :
    ProjectedFamily (fun t s => G (t:ℝ) (diskCircle s)) := by
  let D (p : unitInterval × ℝ) := fderiv ℝ (G (p.1:ℝ)) (diskCircle p.2)
  let v (t : unitInterval) (s : ℝ) := D (t,s) (diskCircle s * Complex.I)
  let q (p : unitInterval × ℝ) := ((p.1:ℝ),diskCircle p.2)
  have cq : Continuous q := (continuous_subtype_val.comp continuous_fst).prodMk (diskCircle_smooth.continuous.comp continuous_snd)
  have dG : ContDiff ℝ ∞ (fun p : ℝ × ℂ => fderiv ℝ (G p.1) p.2) :=
    ContDiff.fderiv (f := fun z x => G z.1 x) (g := Prod.snd)
      (hg.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by decide)
  have cv : Continuous (uncurry v) := (dG.continuous.comp cq).clm_apply
    ((diskCircle_smooth.continuous.comp continuous_snd).mul continuous_const)
  have der (t : unitInterval) (s : ℝ) : HasDerivAt (fun x => G (t:ℝ) (diskCircle x)) (v t s) s :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (diskCircle s)).hasFDerivAt.comp_hasDerivAt
      s (diskCircle_deriv s)
  have rimMem (s : ℝ) : diskCircle s ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.mpr (diskCircle_norm s)
  apply projectedFamily_of_regular (F := fun t s => G (t:ℝ) (diskCircle s)) (v := v) (hg.continuous.comp cq) cv der
  · intro t s
    have ne : diskCircle s ≠ 0 := norm_ne_zero_iff.mp (by rw [diskCircle_norm]; norm_num)
    exact ((immersed t _ (rimMem s)).ne (mul_ne_zero ne Complex.I_ne_zero)).trans_eq (map_zero _)
  · exact fun t s => congrArg (G (t:ℝ)) (diskCircle_periodic s)
  · exact fun t s hs z hz eq => diskCircle_injective hs hz (inj _ (sphere_subset_closedBall (rimMem s))
      (sphere_subset_closedBall (rimMem z)) eq)

/-- A varying positive parameter radius may be used throughout a smooth
disk family. Both the injectivity and the ambient support are controlled
on the corresponding closed parameter disks. -/
theorem moving_disk_samples (G : ℝ → ℂ → R3) (d : ℝ → ℝ) (sg : ContDiff ℝ ∞ (uncurry G))
    (sd : ContDiff ℝ ∞ d) {W : Set R3} (ow : IsOpen W)
    (pos : ∀ t : unitInterval, 0 < d t)
    (inj : ∀ t : unitInterval, InjOn (G t) (closedBall 0 (d t)))
    (reg : ∀ (t : unitInterval) x, x ∈ closedBall 0 (d t) → Injective (fderiv ℝ (G t) x))
    (track : ∀ t : unitInterval, MapsTo (G t) (closedBall 0 (d t)) W) :
    SampleEquivalenceIn W (fun s => G 0 (d 0 • diskCircle s)) (fun s => G 1 (d 1 • diskCircle s)) := by
  let H (t : ℝ) (x : ℂ) := G t (d t • x)
  have sh : ContDiff ℝ ∞ (uncurry H) :=
    sg.comp (contDiff_fst.prodMk ((sd.comp contDiff_fst).smul contDiff_snd))
  have scale (t : unitInterval) {x : ℂ} (hx : x ∈ closedBall (0:ℂ) 1) : d t • x ∈ closedBall 0 (d t) := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (pos t)]
    exact mul_le_of_le_one_right (pos t).le (mem_closedBall_zero_iff.mp hx)
  have hi (t : unitInterval) : InjOn (H t) (closedBall 0 1) := fun _ hx _ hy eq =>
    smul_right_injective ℂ (pos t).ne' (inj t (scale t hx) (scale t hy) eq)
  have hr (t : unitInterval) (x : ℂ) (hx : x ∈ sphere (0:ℂ) 1) : Injective (fderiv ℝ (H t) x) := by
    let y := d t • x
    have hs : ContDiff ℝ ∞ (G t) := sg.comp (contDiff_const.prodMk contDiff_id)
    have ds : HasFDerivAt (fun z : ℂ => d t • z) (d t • ContinuousLinearMap.id ℝ ℂ) x :=
      (hasFDerivAt_id x).const_smul (d t)
    have dg : HasFDerivAt (H t) ((fderiv ℝ (G t) y).comp (d t • ContinuousLinearMap.id ℝ ℂ)) x :=
      (hs.differentiable (by simp) y).hasFDerivAt.comp x ds
    rw [dg.fderiv]
    exact (reg t y (scale t (sphere_subset_closedBall hx))).comp (smul_right_injective ℂ (pos t).ne')
  have family := disk_rim_projected H sh hi hr
  have inside (t : unitInterval) (s : ℝ) : H t (diskCircle s) ∈ W :=
    track t (scale t (mem_closedBall_zero_iff.mpr (diskCircle_norm s).le))
  exact family.sampleEquivalenceIn ow inside

/-- A smooth disk contracts through regular circles to its affine tangent
ellipse. Each sufficiently fine inscribed polygon can be carried to the
corresponding affine regular polygon by a finite PL map supported inside W.
The whole closed tangent disk lies in W. -/
theorem disk_rim_tangent_samples (f : ℂ → R3) {V : Set ℂ} {W : Set R3} (oV : IsOpen V)
    (dom : closedBall 0 1 ⊆ V) (sf : ContDiffOn ℝ ∞ f V)
    (fi : InjOn f (closedBall 0 1)) (reg : ∀ x ∈ closedBall 0 1, Injective (fderiv ℝ f x))
    (ow : IsOpen W) (track : MapsTo f (closedBall 0 1) W) :
    ∃ r ∈ Ioo (0:ℝ) 1, (∀ x ∈ closedBall (0:ℂ) (2*r), f 0 + fderiv ℝ f 0 x ∈ W) ∧
      SampleEquivalenceIn W (fun s => f (diskCircle s)) (fun s => f 0 + r • fderiv ℝ f 0 (diskCircle s)) := by
  let B := closedBall (0:ℂ) 1
  have center : (0:ℂ) ∈ B := mem_closedBall_self zero_le_one
  obtain ⟨g,sg,_,_,germ⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
    (isCompact_closedBall (0:ℂ) 1) oV dom sf
  have eq : EqOn g f B := fun x hx => (germ x hx).self_of_nhds
  have di (x : ℂ) (hx : x ∈ B) : fderiv ℝ g x = fderiv ℝ f x := (germ x hx).fderiv_eq
  obtain ⟨R,hR,full⟩ := tangentBlend_small_disk sg (di 0 center ▸ reg 0 center) ow (eq center ▸ track center)
  let r := R/2
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨half_pos hR.1,(half_lt_self hR.1).trans hR.2⟩
  have sub : closedBall (0:ℂ) r ⊆ closedBall 0 R := closedBall_subset_closedBall (half_le_self hR.1.le)
  let d (t : ℝ) := 1-t+t*r
  have rd (t : unitInterval) : d t ∈ Ioc (0:ℝ) 1 := by
    constructor
    · rcases eq_or_lt_of_le t.2.1 with e|ht
      · simp [d,←e]
      · dsimp [d]; nlinarith [t.2.2,mul_pos ht hr.1]
    · dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left hr.2.le t.2.1]
  have ds (t : unitInterval) : closedBall (0:ℂ) (d t) ⊆ B := closedBall_subset_closedBall (rd t).2
  have gi : InjOn g B := fun _ hx _ hy he => fi hx hy ((eq hx).symm.trans (he.trans (eq hy)))
  have a := moving_disk_samples (fun _ => g) d (sg.comp contDiff_snd)
    ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)) ow (fun t => (rd t).1)
    (fun t => gi.mono (ds t)) (fun t x hx => di _ (ds t hx) ▸ reg _ (ds t hx))
    (fun t _ hx => eq (ds t hx) ▸ track (ds t hx))
  let H (t : ℝ) := tangentBlend g (1-t)
  have sh : ContDiff ℝ ∞ (uncurry H) := (tangentBlend_smooth sg).comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have b := moving_disk_samples H (fun _ => r) sh contDiff_const ow (fun _ => hr.1)
    (fun t => (full (unitInterval.symm t)).1.mono sub)
    (fun t x hx => (full (unitInterval.symm t)).2.1 x (sub hx))
    (fun t _ hx => (full (unitInterval.symm t)).2.2 (sub hx))
  have rim (s : ℝ) : diskCircle s ∈ B := mem_closedBall_zero_iff.mpr (diskCircle_norm s).le
  have first : SampleEquivalenceIn W (fun s => f (diskCircle s)) (fun s => g (r • diskCircle s)) := by
    simpa only [d,sub_zero,zero_mul,add_zero,one_smul,sub_self,one_mul,zero_add,fun s => eq (rim s)] using a
  have last : SampleEquivalenceIn W (fun s => g (r • diskCircle s))
      (fun s => f 0 + r • fderiv ℝ f 0 (diskCircle s)) := by
    simpa only [H,sub_zero,sub_self,tangentBlend,one_smul,zero_smul,add_zero,add_sub_cancel,
      map_smul,eq center,di 0 center] using b
  refine ⟨r,hr,fun x hx => ?_,first.trans last⟩
  have twice : 2*r = R := by dsimp [r]; ring
  have mem : tangentBlend g 0 x ∈ W := (full 0).2.2 (show x ∈ closedBall (0:ℂ) R from twice ▸ hx)
  simpa only [tangentBlend,zero_smul,add_zero,eq center,di 0 center] using mem

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
