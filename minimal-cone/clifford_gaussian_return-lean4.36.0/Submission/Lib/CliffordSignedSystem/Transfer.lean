import Submission.Lib.CliffordStripContact

/-!
# From signed heights to amplitudes on an angular segment

The norm of a derivative of A is controlled by *one* derivative of qA
at some point no farther from the axis. Both norms use the original
max norm on pairs.
-/

open Set
open scoped ContDiff
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair T)
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Lib.CliffordStripContact.Division (signed L contract_deriv)
open Submission.Lib.CliffordStripContact (
  scalar_bound attain)
open Submission.Lib.CliffordJacobi (dir)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordSignedSystem

variable {A : Shape} {p v : Pair} {n : ℕ}

theorem component (ha : ContDiff ℝ ∞ A) (hv : ‖v‖ ≤ 1) (n : ℕ) (p : Pair) :
    ‖iteratedFDeriv ℝ n (dir v A) p‖ ≤ ‖iteratedFDeriv ℝ (n+1) A p‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ A) := ha.fderiv_right (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro w
  delta dir
  rw [iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  exact ((iteratedFDeriv ℝ n (fderiv ℝ A) p w).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      ((iteratedFDeriv ℝ n (fderiv ℝ A) p).le_opNorm w))

theorem transfer_dt (ha : ContDiff ℝ ∞ A) (n : ℕ) (p : Pair) :
    ∃ s ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ n A p‖ ≤
      ‖iteratedFDeriv ℝ n (dt (T A)) (L s p)‖ := by
  have hc : Continuous (fun s => ‖iteratedFDeriv ℝ n A (L s p)‖) :=
    (ha.continuous_iteratedFDeriv (by simp)).norm.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  let y := L s p
  obtain ⟨w,hw,he⟩ := attain (iteratedFDeriv ℝ n A y)
  rw [Real.norm_eq_abs] at he
  obtain ⟨e,he',hg⟩ : ∃ e : ℝ, |e| = 1 ∧
      e*iteratedFDeriv ℝ n A y w = ‖iteratedFDeriv ℝ n A y‖ := by
    rw [← he]
    rcases le_total 0 (iteratedFDeriv ℝ n A y w) with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩
  have h1 : L 1 p = p := by change (p.1,(1:ℝ)*p.2) = p; simp
  have hy : ‖iteratedFDeriv ℝ n A p‖ ≤ ‖iteratedFDeriv ℝ n A y‖ := by
    exact (congrArg (fun x => ‖iteratedFDeriv ℝ n A x‖) h1.symm).le.trans <| hm (show 1 ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  refine ⟨s,hs,hy.trans (hg.ge.trans ((signed ha ?_).trans (scalar_bound _ hw he')))⟩
  intro t ht
  have hts : t*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hs.1,(mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
  have h : L t y = L (t*s) p := by
    change (p.1,t*(s*p.2)) = (p.1,t*s*p.2)
    rw [mul_assoc]
  rw [hg]
  refine (scalar_bound _ hw he').trans ((contract_deriv ht ha n y).trans ?_)
  rw [h]
  exact hm hts

theorem transfer (ha : ContDiff ℝ ∞ A) (n : ℕ) (p : Pair) :
    ∃ q : ℝ, |q| ≤ |p.2| ∧
      ‖iteratedFDeriv ℝ n A p‖ ≤ ‖iteratedFDeriv ℝ (n+1) (T A) (p.1,q)‖ := by
  obtain ⟨s,hs,he⟩ := transfer_dt ha n p
  refine ⟨s*p.2,?_,he.trans (component (contDiff_snd.mul ha)
    (v := (0,1)) (by simp [Prod.norm_def]) n (L s p))⟩
  rw [abs_mul,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

end Submission.Lib.CliffordSignedSystem
