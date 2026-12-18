import Submission.Lib.CliffordRimJets
import Submission.Obl.Clifford__interiorJetBounds.ChartEqn.Equation

/-! # The transformed principal part as a sum of squares

The principal form from the interior calculation still applies for zero height.
The additional fiber square contributes a complementary spatial direction.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordSamples
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordJacobi (dir dir_dir timeDir space regular_near)
open Submission.Lib.CliffordRimJets (component)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimSymbol
open Submission.Lib
variable {H w : Profile} {b : Move} {δ l t : ℝ} {p o : Point} {z : Args}
  {D : Dual Point} {F : Point →L[ℝ] Point} {c : Point}

def pair (i j : Index) := (component i).smulRight (component j)
def total (l : ℝ) (p : Point) (D : Dual Point) (F : Point →L[ℝ] Point) (c : Point) :
    Symb Point := principal l p D F + quad c

def divided (D : Dual Point) (F : Point →L[ℝ] Point) (i : Index) :=
  ∑ k : Fin 5, D (space k) * component i (F (tang D (some k) none))

theorem expand (v : Point) : (∑ i : Index, component i v • basis i) = v := by
  rw [Fintype.sum_option]
  change v.2 • timeDir + (∑ i : Fin 5, v.1 i • space i) = _
  rw [← expand_x]
  delta timeDir
  simp [Prod.mk_add_mk]

theorem contract (A : Symb Point) (B : Hess Point) :
    (∑ i, ∑ j, A (pair i j) * B (basis i) (basis j)) = A B := by
  have he : (∑ i, ∑ j, B (basis i) (basis j) • pair i j) = B := by
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    conv => rhs; rw [← expand v, ← expand w]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,pair,
      ContinuousLinearMap.smulRight_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  conv => rhs; rw [← he]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem pair_eq (i j : Index) (v : Point) :
    pair i j v v = component i v * component j v := rfl

theorem quad_eq (v : Point) (B : Hess Point) : quad v B = B v v := rfl

theorem symm (l : ℝ) (p : Point) (D : Dual Point) (F : Point →L[ℝ] Point) (c : Point)
    (i j : Index) : total l p D F c (pair i j) = total l p D F c (pair j i) := by
  simp only [total,add_apply,quad_eq,principal_apply,pair_eq,mul_comm]

theorem tangent_ht (D : Dual Point) (i j : Fin 5) :
    (tang D (some i) (some j)).2 = 0 := by
  change D (space i) * (0:ℝ) - D (space j) * 0 = _
  ring

theorem tangent_time (D : Dual Point) (i : Fin 5) :
    (tang D (some i) none).2 = D (space i) := by
  change D (space i) * (1:ℝ) - D timeDir * 0 = _
  ring

theorem tang_flip (D : Dual Point) (i : Fin 5) :
    tang D none (some i) = -tang D (some i) none := (neg_sub _ _).symm

theorem height (l : ℝ) (p : Point) (D : Dual Point)
    (hf : ∀ v, (F v).2 = v.2) (hc : c.2 = 0) (i : Index) :
    total l p D F c (pair none i) = (4*l*p.2) * divided D F i := by
  have he (v : Point) : pair none i (F v) (F v) = v.2 * component i (F v) := by
    change (F v).2 * component i (F v) = _
    rw [hf]
  have h₂ : pair none i c c = 0 := by
    change c.2 * _ = _
    rw [hc,zero_mul]
  have h₀ : tang D none none = 0 := sub_self _
  rw [total,add_apply,quad_eq,h₂,add_zero,principal_apply]
  simp only [Fintype.sum_option,h₀,map_zero,mul_zero,zero_add,tang_flip,
    map_neg,Prod.snd_neg,neg_mul_neg,he,tangent_ht,tangent_time,zero_mul,Finset.sum_const_zero,add_zero]
  change 2⁻¹ * ((∑ k : Fin 5, (4*l*p.2)*1 * (D (space k) *
      component i (F (tang D (some k) none)))) +
    ∑ k : Fin 5, 1 * (4*l*p.2) * (D (space k) *
      component i (F (tang D (some k) none)))) = _
  simp only [one_mul,mul_one,← Finset.mul_sum,divided]
  ring

theorem divided_eq (D : Dual Point) (hf : ∀ v, (F v).2 = v.2) :
    divided D F none = ∑ k : Fin 5, D (space k) ^ 2 := by
  exact Finset.sum_congr rfl fun i _ => by
    change D (space i) * (F _).2 = _
    rw [hf,tangent_time,sq]


def cov (v : X) : Dual Point := ∑ i, v i • coord i

theorem cov_apply (v : X) (p : Point) : cov v p = dot v p.1 := by
  simp only [cov,sum_apply,smul_apply,smul_eq_mul,dot_def]
  rfl

theorem cov_time (v : X) : cov v (basis none) = 0 := by
  rw [cov_apply]
  change dot v 0 = _
  simp [dot_def]

theorem cov_space (v : X) (i : Fin 5) : cov v (basis (some i)) = v i :=
  (cov_apply _ _).trans (dot_of_axis _ _)

theorem space_sum (A : Symb Point) (v : X) :
    (∑ i, ∑ j, A (pair (some i) (some j)) * v i * v j) =
      A ((cov v).smulRight (cov v)) := by
  rw [← contract A]
  simp only [Fintype.sum_option,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
    cov_time,cov_space,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,mul_assoc]

theorem nonneg (p : Point) (D : Dual Point) (F : Point →L[ℝ] Point) (f : Dual Point) :
    0 ≤ principal 0 p D F (f.smulRight f) := by
  have hm (i : Ind) : 0 ≤ μ 0 p i := by
    cases i
    · change 0 ≤ 4 * (0:ℝ) * p.2; simp
    · exact zero_le_one
  rw [principal_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hm _) (hm _)) ?_)
  exact mul_self_nonneg _

/-- Evaluate on a single nonzero spatial covector. In the null space of the
fiber square, the projection followed by this covector is onto the real line. -/
theorem positive (hp : 0 ≤ p.2) (hc : c.2 = 0) (hd : D c = 1)
    (hf : ∀ v : Point, F v + D v • c = v) (v : X) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, total 0 p D F c (pair (some i) (some j)) * v i * v j := by
  rw [space_sum,total,add_apply,quad_eq,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul]
  by_cases he : cov v c = 0
  · let M := (cov v).comp F
    have hM (w : Point) : M w = cov v w := by
      have hh := congrArg (cov v) (hf w)
      rw [map_add,map_smul,he,smul_zero,add_zero] at hh
      exact hh
    have hs : Function.Surjective (fun x : X => M (x,0)) := by
      intro r
      refine ⟨(r / dot v v) • v,?_⟩
      dsimp only
      rw [hM,cov_apply,dot_right,div_mul_cancel₀ _ (mt (dot_eq_zero _).mp hv)]
    have ht : ∃ x : X, D (x,0) = 1 ∧ M (x,0) = 0 := by
      refine ⟨c.1,?_⟩
      rw [show (c.1,(0:ℝ)) = c by rw [← hc],hM]
      exact ⟨hd,he⟩
    have hid : ContinuousLinearMap.id ℝ ℝ ≠ 0 := by
      intro h
      exact one_ne_zero (DFunLike.congr_fun h (1:ℝ))
    have h₁ := (principal_ell (L := M) le_rfl hp hs ht).2 _ hid
    rw [he,zero_mul,add_zero,principal_apply]
    rw [principal_apply] at h₁
    exact h₁
  · exact add_pos_of_nonneg_of_pos (nonneg ..) (mul_self_pos.mpr he)

end Submission.Obl.Clifford__collarJetBounds.RimSymbol
