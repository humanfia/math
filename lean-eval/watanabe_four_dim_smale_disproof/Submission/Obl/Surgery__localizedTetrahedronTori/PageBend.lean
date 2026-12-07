import Submission.Obl.Surgery__localizedTetrahedronTori.PageRadial

/-! A smooth change of ambient coordinates rotates the meridian circles
into the linking plane and separates the longitudinal connectors without
moving the spherical leaves. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PageBend

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial Metric
open scoped ContDiff

noncomputable section

private def bump (e : Fin 6) (t : ℝ) : ℝ := Real.smoothTransition (4-(t-layer e)^2)

def angle (i : Fin 4) (t : ℝ) : ℝ :=
  (Real.pi/2) * ∑ e : Fin 6, if tailOwner e = i then bump e t else 0

theorem smooth_angle (i : Fin 4) : ContDiff ℝ ∞ (angle i) := by
  apply contDiff_const.mul
  apply ContDiff.sum
  intro e _
  by_cases he : tailOwner e = i
  · simp only [he,ite_true]
    exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ 4-(t-layer e)^2))
  · simpa only [he,ite_false] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℝ)))

private theorem edge_owners_ne (e : Fin 6) : tailOwner e ≠ headOwner e := by
  fin_cases e <;> decide

private theorem separated {e k : Fin 6} (hne : k ≠ e) {t : ℝ} (ht : |t-layer e| ≤ 3/2) : bump k t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h₁ := abs_le.mp ht
  have hs : (k.val:ℝ)+1 ≤ e.val ∨ (e.val:ℝ)+1 ≤ k.val := by
    rcases lt_or_gt_of_ne (show k.val ≠ e.val from fun h ↦ hne (Fin.ext h)) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hv : 2 ≤ |t-layer k| := by
    rcases hs with hs | hs
    · exact le_trans (by dsimp [layer] at *; linarith : 2 ≤ t-layer k) (le_abs_self _)
    · exact le_trans (by dsimp [layer] at *; linarith : 2 ≤ -(t-layer k)) (neg_le_abs _)
  nlinarith [(sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)).mpr hv,sq_abs (t-layer k)]

theorem angle_on_leaf (l : Leaf) {t : ℝ} (ht : |t-center l| ≤ radius l) :
    angle (owner l) t = if l.1 then Real.pi/2 else 0 := by
  rcases l with ⟨b,e⟩
  have he : |t-layer e| ≤ 3/2 := by
    have hh := abs_le.mp ht
    cases b <;> simp [center,radius] at hh <;> apply abs_le.mpr <;> constructor <;> linarith
  have hother (k : Fin 6) (_ : k ∈ Finset.univ) (hk : k ≠ e) :
      (if tailOwner k = owner (b,e) then bump k t else 0) = 0 := by simp [separated hk he]
  rw [angle,Finset.sum_eq_single e hother (by simp)]
  have hb : bump e t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    nlinarith [(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)).mpr he,sq_abs (t-layer e)]
  cases b <;> simp [owner,edge_owners_ne,hb]

private def move (d : ℝ → ℝ) (g : ℝ → ℝ) (i : Fin 4) (x : E) : E :=
  let h := g (x 0)
  let c := Real.cos (d (x 0))
  let s := Real.sin (d (x 0))
  pt (x 0) (h+c*x 1-s*x 3) ((i:ℝ)*h+x 2) (h+s*x 1+c*x 3)

private def unmove (d : ℝ → ℝ) (g : ℝ → ℝ) (i : Fin 4) (x : E) : E :=
  let h := g (x 0)
  let c := Real.cos (d (x 0))
  let s := Real.sin (d (x 0))
  pt (x 0) (c*(x 1-h)+s*(x 3-h)) (x 2-(i:ℝ)*h) (-(s*(x 1-h))+c*(x 3-h))

private theorem inverse_left (d g : ℝ → ℝ) (i : Fin 4) (x : E) : unmove d g i (move d g i x) = x := by
  ext j
  fin_cases j <;> simp [move,unmove,pt] <;>
    nlinarith [congrArg (fun t : ℝ ↦ t * x 1) (Real.sin_sq_add_cos_sq (d (x 0))),
      congrArg (fun t : ℝ ↦ t * x 3) (Real.sin_sq_add_cos_sq (d (x 0)))]

private theorem inverse_right (d g : ℝ → ℝ) (i : Fin 4) (x : E) : move d g i (unmove d g i x) = x := by
  ext j
  fin_cases j <;> simp [move,unmove,pt] <;>
    nlinarith [congrArg (fun t : ℝ ↦ t * x 1) (Real.sin_sq_add_cos_sq (d (x 0))),
      congrArg (fun t : ℝ ↦ t * x 3) (Real.sin_sq_add_cos_sq (d (x 0))),
      congrArg (fun t : ℝ ↦ t * g (x 0)) (Real.sin_sq_add_cos_sq (d (x 0)))]

def bend (i : Fin 4) : SmoothPlacement E E := by
  have h : ContDiff ℝ ∞ (move (angle i) (gap i) i) := by
    apply contDiff_euclidean.mpr
    intro j
    have hd := smooth_angle i
    have hg := smooth_gap i
    fin_cases j <;> simp [move,pt] <;> fun_prop
  have hinv : ContDiff ℝ ∞ (unmove (angle i) (gap i) i) := by
    apply contDiff_euclidean.mpr
    intro j
    have hd := smooth_angle i
    have hg := smooth_gap i
    fin_cases j <;> simp [unmove,pt] <;> fun_prop
  exact SmoothPlacement.ofHomeomorph
    { toFun := move (angle i) (gap i) i
      invFun := unmove (angle i) (gap i) i
      left_inv := inverse_left _ _ _ 
      right_inv := inverse_right _ _ _
      continuous_toFun := h.continuous
      continuous_invFun := hinv.continuous } h hinv

theorem bend_axis (i : Fin 4) (t : ℝ) : (bend i).chart (t • axis) = connector i t := by
  change move _ _ _ _ = pt t (gap i t) ((i:ℝ)*gap i t) (gap i t)
  ext j
  fin_cases j <;> simp [move,pt,axis,PiLp.smul_apply]

/-- The rotation and wire displacement restrict to the stated round
meridian coordinates on every point of a filled normal disk. -/
theorem bend_leaf_formula (l : Leaf) (u : E) (hp : keep l.1 u = u) (hn : ‖u‖ ≤ 1) :
    (bend (owner l)).chart (center l • axis + radius l • u) =
      if l.1 then pt (center l+radius l*u 0) 0 0 (radius l*u 1)
      else pt (center l+radius l*u 0) (radius l*u 1) (radius l*u 2) 0 := by
  let x := center l • axis + radius l • u
  have ht : |x 0-center l| ≤ radius l := by
    have hu : |u 0| ≤ 1 := (PiLp.norm_apply_le u 0).trans hn
    simpa [x,axis,PiLp.add_apply,PiLp.smul_apply,abs_mul,abs_of_pos (radius_pos l)] using
      (mul_le_mul_of_nonneg_left hu (radius_pos l).le)
  have hg : gap (owner l) (x 0) = 0 := gap_zero_iff.mpr ⟨l,rfl,by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (radius_pos l).le).mpr ht⟩
  have ha := angle_on_leaf l ht
  simp [x,axis,PiLp.smul_apply,PiLp.add_apply] at hg ha
  have h3 : u 3 = 0 := (show (0:ℝ) = u 3 from congrArg (fun y : E ↦ y 3) hp).symm
  change move _ _ _ x = _
  cases hb : l.1
  · ext j; fin_cases j <;> simp [move,x,pt,axis,h3,hg,ha,hb,PiLp.smul_apply,PiLp.add_apply]
  · have h2 : u 2 = 0 := by
      have H := congrArg (fun y : E ↦ y 2) hp.symm
      simpa [keep,pt,hb] using H
    ext j; fin_cases j <;> simp [move,x,pt,axis,h2,h3,hg,ha,hb,PiLp.smul_apply,PiLp.add_apply]

theorem bend_leaf (l : Leaf) (b : Bool) (u : E) (hplane : keep l.1 u = u)
    (hn : ‖u‖ ≤ 1) (hs : b = false → ‖u‖ = 1) :
    (bend (owner l)).chart (center l • axis + radius l • u) ∈ block l b := by
  let x := center l • axis + radius l • u
  have ht : |x 0-center l| ≤ radius l := by
    have hh : |u 0| ≤ 1 := (PiLp.norm_apply_le u 0).trans hn
    simpa [x,axis,PiLp.add_apply,PiLp.smul_apply,abs_mul,abs_of_pos (radius_pos l)] using
      (mul_le_mul_of_nonneg_left hh (radius_pos l).le)
  have hg : gap (owner l) (x 0) = 0 := gap_zero_iff.mpr ⟨l,rfl,by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (radius_pos l).le).mpr ht⟩
  have ha := angle_on_leaf l ht
  simp [x,axis,PiLp.add_apply,PiLp.smul_apply] at ha hg
  have hy (k : Fin 4) := congrArg (fun z : E ↦ z k) hplane
  change move (angle (owner l)) (gap (owner l)) (owner l) x ∈ block l b
  let y := move (angle (owner l)) (gap (owner l)) (owner l) x
  change (if l.1 then y 1 = 0 ∧ y 2 = 0 else y 3 = 0) ∧
    (if b then (y 0-center l)^2+y 1^2+y 2^2+y 3^2 ≤ radius l^2
     else (y 0-center l)^2+y 1^2+y 2^2+y 3^2 = radius l^2)
  have eqn : (y 0-center l)^2+y 1^2+y 2^2+y 3^2 = radius l^2*‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
    cases hb : l.1 <;> simp [y,move,pt,ha,hb,hg,x,axis,PiLp.smul_apply,PiLp.add_apply] <;> ring
  constructor
  · cases hb : l.1 <;> simp [y,move,pt,ha,hb,hg,x,axis,PiLp.smul_apply,PiLp.add_apply] <;>
      have h₂ := hy 2 <;> have h₃ := hy 3 <;> simp [keep,hb,pt] at h₂ h₃ <;> first | simp [← h₃,← h₂] | simp [← h₃]
  · rw [eqn]
    cases b
    · simp [hs rfl]
    · simpa using mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hn)
        (sq_nonneg (radius l))

end
end PageBend
end Submission.Obl.Surgery__localizedTetrahedronTori
