import Submission.Obl.Clifford__triangleScaleInterpolation.Taylor
import Submission.Obl.Clifford__roundDescent.Even

/-! Barycentric coordinates as three squares. We lift from the triangle by
a globally smooth map, and descend a smooth family on the sphere, preserving
the prescribed traces. -/

noncomputable section
open Set
open scoped ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordStripTrials
open Submission.Obl.Clifford__roundDescent

namespace Submission.Obl.Clifford__triangleScaleInterpolation

def mass (u : Triple) : ℝ := u.1^2 + u.2.1^2 + u.2.2^2

/-- This denominator is positive everywhere, dominates the mass and equals
one on the unit sphere. -/
def weight (u : Triple) : ℝ := mass u + (1 - mass u)^2

def project (u : Triple) : Plane :=
  ((u.1^2 + u.2.1^2) / weight u, (u.1^2 - u.2.1^2) / weight u)

theorem weight_pos (u : Triple) : 0 < weight u := by
  unfold weight
  nlinarith [sq_nonneg (mass u - 1/2)]

theorem smooth_project : ContDiff ℝ ∞ project := by
  have hw : ContDiff ℝ ∞ weight := by unfold weight mass; fun_prop
  unfold project
  exact (((contDiff_fst.pow 2).add (contDiff_snd.fst.pow 2)).div hw
    (fun u => (weight_pos u).ne')).prodMk
      (((contDiff_fst.pow 2).sub (contDiff_snd.fst.pow 2)).div hw (fun u => (weight_pos u).ne'))

theorem project_mem (u : Triple) : project u ∈ domain := by
  have hw := weight_pos u
  constructor
  · simp only [project, abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> nlinarith)) hw.le
  · apply (div_le_iff₀ hw).mpr
    unfold weight mass
    nlinarith [sq_nonneg (1 - (u.1^2 + u.2.1^2 + u.2.2^2))]

theorem project_sphere {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    project (x,y,z) = (x^2+y^2,x^2-y^2) := by
  simp [project, weight, mass, h]

theorem norm_sphere {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    ‖(x,y,z)‖ ≤ 1 := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨?_, ?_, ?_⟩ <;> apply abs_le_of_sq_le_sq _ zero_le_one <;> nlinarith

/-- Average in the first space variable, descend it to its square and move
it to the last slot. This can be repeated even when the preceding extension
does not preserve the other symmetries off the prescribed set. -/
theorem square_step {f : ℝ × Triple → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ × Triple → ℝ, ContDiff ℝ ∞ g ∧ ∀ t x y z : ℝ,
      g (t,y,z,x^2) = (f (t,x,y,z) + f (t,-x,y,z)) / 2 := by
  let F (p : Half.SpaceTime) :=
    (f (p.2 0,p.1,p.2 1,p.2 2) + f (p.2 0,-p.1,p.2 1,p.2 2)) / 2
  have hs : ContDiff ℝ ∞ F := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun p : Half.SpaceTime => p.2 i) :=
      (contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd
    exact ((hf.comp ((hc 0).prodMk (contDiff_fst.prodMk ((hc 1).prodMk (hc 2))))).add
      (hf.comp ((hc 0).prodMk (contDiff_fst.neg.prodMk ((hc 1).prodMk (hc 2)))))).div_const _
  have he : Half.Even F := by
    intro p x
    simp only [F, neg_neg, add_comm]
  obtain ⟨G,hG,eq⟩ := Half.extend (Half.smooth_desc hs he)
  let pack (p : ℝ × Triple) : Y := ![p.1, p.2.1, p.2.2.1, 0]
  have hpack : ContDiff ℝ ∞ pack := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd.fst
    · exact contDiff_const
  refine ⟨fun p => G (p.2.2.2,pack p), hG.comp (contDiff_snd.snd.snd.prodMk hpack), ?_⟩
  intro t x y z
  dsimp only
  rw [eq (show (x^2,pack (t,y,z,x^2)) ∈ Half.future 0 from ⟨sq_nonneg x, mem_univ _⟩)]
  change F (Real.sqrt (x^2),pack (t,y,z,x^2)) = F (x,pack (t,y,z,x^2))
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    exact he _ x

/-- Every time slice agreeing with a lifted function on the unit cube will
agree with that function on the triangle after descent. -/
theorem descend {f : ℝ × Triple → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ × Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ (t : ℝ) (h : Field),
      (∀ u : Triple, ‖u‖ ≤ 1 → f (t,u) = h (project u)) →
      EqOn (fun p => g (t,p)) h domain := by
  obtain ⟨f₁,hs₁,he₁⟩ := square_step hf
  obtain ⟨f₂,hs₂,he₂⟩ := square_step hs₁
  obtain ⟨f₃,hs₃,he₃⟩ := square_step hs₂
  let coord (p : ℝ × Plane) : ℝ × Triple :=
    (p.1,(p.2.1+p.2.2)/2,(p.2.1-p.2.2)/2,1-p.2.1)
  have hc : ContDiff ℝ ∞ coord := by unfold coord; fun_prop
  refine ⟨f₃ ∘ coord, hs₃.comp hc, ?_⟩
  intro t h H
  have e (x y z : ℝ) (hx : x^2 + y^2 + z^2 = 1) :
      f (t,x,y,z) = h (x^2+y^2,x^2-y^2) := by
    rw [H _ (norm_sphere hx), project_sphere hx]
  have e₁ (x y z : ℝ) (hx : x^2 + y^2 + z^2 = 1) :
      f₁ (t,y,z,x^2) = h (x^2+y^2,x^2-y^2) := by
    rw [he₁, e x y z hx, e (-x) y z (by rwa [neg_sq]), neg_sq]
    ring
  have e₂ (x y z : ℝ) (hx : x^2 + y^2 + z^2 = 1) :
      f₂ (t,z,x^2,y^2) = h (x^2+y^2,x^2-y^2) := by
    rw [he₂, e₁ x y z hx, e₁ x (-y) z (by rwa [neg_sq]), neg_sq]
    ring
  have e₃ (x y z : ℝ) (hx : x^2 + y^2 + z^2 = 1) :
      f₃ (t,x^2,y^2,z^2) = h (x^2+y^2,x^2-y^2) := by
    rw [he₃, e₂ x y z hx, e₂ x y (-z) (by rwa [neg_sq])]
    ring
  rintro ⟨r,q⟩ ⟨hqr,hr⟩
  change |q| ≤ r at hqr
  change r ≤ 1 at hr
  obtain ⟨h₁,h₂⟩ := abs_le.mp hqr
  have hx : 0 ≤ (r+q)/2 := by linarith
  have hy : 0 ≤ (r-q)/2 := by linarith
  have hz : 0 ≤ 1-r := by linarith
  have hval := e₃ (Real.sqrt ((r+q)/2)) (Real.sqrt ((r-q)/2)) (Real.sqrt (1-r))
    (by rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz]; ring)
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz,
    show (r+q)/2+(r-q)/2 = r by ring, show (r+q)/2-(r-q)/2 = q by ring] at hval
  exact hval

end Submission.Obl.Clifford__triangleScaleInterpolation
