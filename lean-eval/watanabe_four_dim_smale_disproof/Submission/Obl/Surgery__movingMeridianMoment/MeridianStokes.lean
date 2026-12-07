import Submission.Obl.Surgery__movingMeridianMoment.Interpolant
import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes.Faces

/-! Stokes in coordinates ordered by homotopy parameter, clock, three spatial coordinates
and height. The first two parameter faces use the actual common return of the motion. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.MeridianStokes

open Set MeasureTheory
open scoped ContDiff
open PhysicalPage CoherentDeletions TypeIISurface MeridianData RelativePage MeridianComparison Interpolant
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes (hasFDerivAt_insert face_pullback insert_mem_box)
open Submission.Lib.CubicalGraphStokes

set_option maxRecDepth 3000

noncomputable section

def unpack (y : Coord 6) : ℝ × D := (y 0,read (Fin.tail y))
def heightRead (x : Coord 5) : ℝ × ℝ × V := read ![x 0,x 2,x 3,x 4,x 1]

theorem smooth_unpack : ContDiff ℝ ∞ unpack := by
  have ht : ContDiff ℝ ∞ (Fin.tail (α := fun _ : Fin 6 ↦ ℝ)) :=
    contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ ↦ ℝ) i.succ
  exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 0).prodMk (read.contDiff.comp ht)

theorem smooth_heightRead : ContDiff ℝ ∞ heightRead := by
  have he : ContDiff ℝ ∞ (fun x : Coord 5 ↦ ![x 0,x 2,x 3,x 4,x 1]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> exact contDiff_apply ℝ (fun _ ↦ ℝ) _
  exact read.contDiff.comp he

def lower (M : Motion) : Coord 6 := ![0,0,-(M.R+1),-(M.R+1),-(M.R+1),0]
def upper (M : Motion) : Coord 6 := ![1,1,M.R+1,M.R+1,M.R+1,1]

theorem lower_le (M : Motion) : lower M ≤ upper M := by
  intro i
  have h : -(M.R+1) ≤ M.R+1 := by linarith [M.room,M.positive]
  fin_cases i <;> first | exact h | exact zero_le_one

def faceBox (M : Motion) (i : Fin 6) := Icc (lower M ∘ i.succAbove) (upper M ∘ i.succAbove)

theorem box_mem (M : Motion) {y : Coord 6} (hy : y ∈ Icc (lower M) (upper M)) :
    unpack y ∈ band (ambient V) :=
  ⟨⟨hy.1 0,hy.2 0⟩,⟨hy.1 1,hy.2 1⟩,⟨hy.1 5,hy.2 5⟩,trivial⟩

theorem measured_domain (M : Motion) : MeasurableSet (domain M) :=
  (isClosed_Icc.prod (isClosed_Icc.prod (filled M).vertex.compact_region.isClosed)).measurableSet.preimage
    read.continuous.measurable

theorem spatial_bound (M : Motion) {x : Coord 5} (h : space (read x) ∈ W M) :
    |x 1| ≤ M.R ∧ |x 2| ≤ M.R ∧ |x 3| ≤ M.R := by
  let v := space (read x)
  have hv := ((mem_region M v).mp h).1
  have h₁ := (WithLp.norm_fst_le ℂ v).trans hv
  have h₂ := (WithLp.norm_snd_le ℂ v).trans hv
  exact ⟨(Complex.abs_re_le_norm v.fst).trans h₁,(Complex.abs_im_le_norm v.fst).trans h₁,
    (Real.norm_eq_abs _).symm.le.trans h₂⟩

theorem domain_subset (M : Motion) : domain M ⊆ faceBox M 0 := by
  intro x hx
  have hs := spatial_bound M (x := x) hx.2.2
  have pad {a : ℝ} (h : |a| ≤ M.R) : -(M.R+1) ≤ a ∧ a ≤ M.R+1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp h
    constructor <;> linarith
  constructor <;> intro i <;> fin_cases i
  exacts [hx.1.1,(pad hs.1).1,(pad hs.2.1).1,(pad hs.2.2).1,hx.2.1.1,
    hx.1.2,(pad hs.1).2,(pad hs.2.1).2,(pad hs.2.2).2,hx.2.1.2]

variable {M : Motion} {F : M.Flags} (C : Cutoff M)

def boxForm := pull unpack (total M F C)
def endValue (t : ℝ) (x : Coord 5) := pull read (trace t (total M F C)) x coordinateFrame

private theorem face_coeff (i : Fin 6) (c : ℝ) (x : Coord 5) :
    boxForm (F := F) C (i.insertNth c x) (i.removeNth coordinateFrame) =
    pull (unpack ∘ i.insertNth c) (total M F C) x coordinateFrame := by
  rw [← face_pullback i c x]
  exact congrArg (fun v : Coord 5 [⋀^Fin 5]→L[ℝ] ℝ ↦ v coordinateFrame)
    (pull_comp _ (hasFDerivAt_insert i c x).differentiableAt (smooth_unpack.differentiable (by simp) _))

private theorem along_face (A : Face M (ℝ × V)) {g : Coord 5 → ℝ × ℝ × V}
    (hg : ContDiff ℝ ∞ g) {i : Fin 6} {c : ℝ}
    (he : unpack ∘ i.insertNth c = cylinder A.incl ∘ g)
    (hm : MapsTo g (faceBox M i) (band A.src)) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [face_coeff,he,← pull_comp (total M F C) (hg.differentiable (by simp) _)
    ((smooth_cylinder (w := g x) A.smooth.contDiffAt).differentiableAt (by simp)),
    pull_eq_zero (face_total (F := F) C A (hm hx))]
  rfl

private theorem time_integral {c : ℝ} (hc : c = 0 ∨ c = 1) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) 1 c = 0 := by
  apply along_face C (timeFace M c hc) read.contDiff
  · rfl
  · intro x hx
    exact ⟨⟨hx.1 0,hx.2 0⟩,⟨hx.1 4,hx.2 4⟩,trivial⟩

private theorem height_integral {c : ℝ} (hc : c = 0 ∨ c = 1) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) 5 c = 0 := by
  apply along_face C (heightFace M c hc) smooth_heightRead
  · rfl
  · intro x hx
    exact ⟨⟨hx.1 0,hx.2 0⟩,⟨hx.1 1,hx.2 1⟩,trivial⟩

private theorem space_integral {i : Fin 6} (hi : i = 2 ∨ i = 3 ∨ i = 4) {c : ℝ}
    (hc : c = lower M i ∨ c = upper M i) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  let y : Coord 6 := i.insertNth c x
  have hc' : c ∈ Icc (lower M i) (upper M i) := by
    rcases hc with rfl | rfl
    exacts [left_mem_Icc.mpr (lower_le M i),right_mem_Icc.mpr (lower_le M i)]
  have hm := box_mem M (insert_mem_box (i := i) hc' hx)
  have hout : space (read (Fin.tail y)) ∉ W M := by
    intro hin
    obtain ⟨h₂,h₃,h₄⟩ := spatial_bound M hin
    have h : |y i| ≤ M.R := by rcases hi with rfl | rfl | rfl <;> assumption
    rw [show y i = c from Fin.insertNth_apply_same _ _ _] at h
    have el : lower M i = -(M.R+1) := by rcases hi with rfl | rfl | rfl <;> rfl
    have eu : upper M i = M.R+1 := by rcases hi with rfl | rfl | rfl <;> rfl
    rcases hc with rfl | rfl
    · rw [el,abs_neg] at h
      linarith [le_abs_self (M.R+1)]
    · rw [eu] at h
      linarith [le_abs_self (M.R+1)]
  have hn := away_total (F := F) C (x := unpack y) ⟨hm.1,hm.2.1,hm.2.2.1,hout⟩
  exact congrArg (fun a : Coord 6 [⋀^Fin 5]→L[ℝ] ℝ ↦ a (i.removeNth coordinateFrame))
    (pull_eq_zero (f := unpack) (x := y) hn)

theorem end_integral {t : ℝ} (ht : t ∈ Icc 0 1) :
    faceIntegral (lower M) (upper M) (boxForm (F := F) C) 0 t =
    ∫ x in domain M, endValue (F := F) C t x := by
  trans ∫ x in faceBox M 0, endValue (F := F) C t x
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    dsimp only
    rw [face_coeff C]
    change pull (Prod.mk t ∘ read) (total M F C) x coordinateFrame = _
    rw [← pull_comp _ read.differentiableAt (hasFDerivAt_prodMk_right t (read x)).differentiableAt]
    rfl
  · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (domain_subset M)
    rintro x ⟨hx,hnot⟩
    have hm := box_mem M (insert_mem_box (i := 0) (c := t) ht hx)
    have hout : space (read x) ∉ W M := fun h ↦ hnot ⟨hm.2.1,hm.2.2.1,h⟩
    have hn := away_total (F := F) C (x := (t,read x)) ⟨ht,hm.2.1,hm.2.2.1,hout⟩
    exact congrArg (fun a : Coord 5 [⋀^Fin 5]→L[ℝ] ℝ ↦ a coordinateFrame)
      (pull_eq_zero (f := read) (x := x) (pull_eq_zero (f := Prod.mk t) (x := read x) hn))

theorem equal_ends : (∫ x in domain M, endValue (F := F) C 1 x) =
    ∫ x in domain M, endValue (F := F) C 0 x := by
  let A := boxForm (F := F) C
  have hs {x : Coord 6} (hx : x ∈ Icc (lower M) (upper M)) : ContDiffAt ℝ ∞ A x :=
    smooth_pull smooth_unpack.contDiffAt (total_regular C _ (box_mem M hx))
  have h := box_stokes_closed (lower M) (upper M) (lower_le M) A
    (fun x hx ↦ (hs hx).continuousAt.continuousWithinAt) (by
      intro x hx
      have hc : x ∈ Icc (lower M) (upper M) :=
        ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩
      refine ⟨(hs hc).differentiableAt (by simp),?_⟩
      change extDeriv (pull unpack (total M F C)) x = 0
      rw [extDeriv_pull smooth_unpack.contDiffAt (total_regular C _ (box_mem M hc))]
      exact pull_eq_zero (total_closed C _ (box_mem M hc)))
  have other {i : Fin 6} (hi : i ≠ 0) {c : ℝ} (hc : c = lower M i ∨ c = upper M i) :
      faceIntegral (lower M) (upper M) A i c = 0 := by
    fin_cases i
    · exact (hi rfl).elim
    · exact time_integral C hc
    · exact space_integral C (.inl rfl) hc
    · exact space_integral C (.inr (.inl rfl)) hc
    · exact space_integral C (.inr (.inr rfl)) hc
    · exact height_integral C hc
  rw [Finset.sum_eq_single (0 : Fin 6) (fun i _ hi ↦ by rw [other hi (.inr rfl),other hi (.inl rfl),sub_self,mul_zero])
    (by simp)] at h
  change (-1:ℝ)^0 * (faceIntegral _ _ A 0 1 - faceIntegral _ _ A 0 0) = 0 at h
  rw [pow_zero,one_mul,sub_eq_zero] at h
  exact (end_integral (F := F) C (t := 1) (by simp)).symm.trans (h.trans (end_integral C (t := 0) (by simp)))

end
end Submission.Obl.Surgery__movingMeridianMoment.MeridianStokes
