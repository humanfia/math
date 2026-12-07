import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPowerSeries.Equiv
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PolynomialDirection
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k] {n : ℕ}
def forms (v : Fin (n+1) → k) (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) k :=
  X i + C (v i) * X 0
private theorem degree_forms (v : Fin (n+1) → k) (i : Fin (n+1)) : (forms v i).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (max_le (totalDegree_X i).le
    ((totalDegree_mul ..).trans (by simp)))
private theorem degree_subst {σ τ : Type*} (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ k) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial,algebraMap_eq]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd d.support _).trans
  refine le_trans (Finset.sum_le_sum fun i _ ↦ (totalDegree_pow (g i) (d i)).trans ?_) (le_totalDegree hd)
  simpa using Nat.mul_le_mul_left (d i) (hg i)
private theorem coeff_on_axis (p : MvPolynomial (Fin (n+1)) k) (c : k)
    (hp : eval (Pi.single 0 c) p ≠ 0) : ∃ j : ℕ, p.coeff (Finsupp.single 0 j) ≠ 0 := by
  classical
  by_contra! hz
  apply hp
  rw [p.as_sum,map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [eval_monomial]
  by_cases he : d = Finsupp.single 0 (d 0)
  · rw [show p.coeff d = 0 from he ▸ hz _,zero_mul]
  · have ho : ∃ i, i ≠ 0 ∧ d i ≠ 0 := by
      by_contra! ht
      apply he
      ext i
      by_cases hi : i = 0
      · simp [hi]
      · simp [ht i hi,hi]
    obtain ⟨i,hi,hd⟩ := ho
    have eq : d.prod (fun j e ↦ Pi.single (M := fun _ : Fin (n+1) ↦ k) 0 c j ^ e) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hd) (by simp [Pi.single_eq_of_ne hi,hd])
    rw [eq,mul_zero]
/-- A nonzero polynomial over an infinite field remains nonzero on a line
whose first coordinate is nonzero. The shear preserves its degree bound. -/
theorem exists_direction [Infinite k] (p : MvPolynomial (Fin (n+1)) k) (hp : p ≠ 0) :
    ∃ (v : Fin (n+1) → k) (j : ℕ), v 0 = 0 ∧
      (aeval (forms v) p).coeff (Finsupp.single 0 j) ≠ 0 ∧
      (aeval (forms v) p).totalDegree ≤ p.totalDegree := by
  classical
  have hn : ∃ w : Fin (n+1) → k, eval w (p * X 0) ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hp (X_ne_zero 0)
    exact MvPolynomial.funext fun w ↦ (h w).trans (map_zero _).symm
  obtain ⟨w,hw⟩ := hn
  rw [map_mul,eval_X,mul_ne_zero_iff] at hw
  let v (i : Fin (n+1)) := if i = 0 then 0 else w i / w 0
  let t := Pi.single (M := fun _ : Fin (n+1) ↦ k) 0 (w 0)
  have ht (i : Fin (n+1)) : eval t (forms v i) = w i := by
    by_cases hi : i = 0 <;> simp [t,forms,v,hi,Pi.single_eq_of_ne,hw.2]
  have he : (eval t).comp (aeval (forms v)).toRingHom = eval w := by
    apply ringHom_ext
    · intro r
      simp
    · intro i
      simpa using ht i
  obtain ⟨j,hj⟩ := coeff_on_axis (aeval (forms v) p) (w 0)
    (show (eval t).comp (aeval (forms v)).toRingHom p ≠ 0 from he ▸ hw.1)
  exact ⟨v,j,ite_eq_left rfl,hj,degree_subst _ (degree_forms v) p⟩
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PolynomialDirection
