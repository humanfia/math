import Mathlib

namespace Submission.Obl.iharm_visc_stability

open Filter Topology Set
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma quartic_fderiv (L : V →L[ℝ] ℝ) (z x : V) :
    fderiv ℝ (fun y => (L (y - z)) ^ 4) x = (4 * (L (x - z)) ^ 3) • L := by
  simpa using (((L.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const z)).pow 4).fderiv

lemma quartic_fderiv_zero (L : V →L[ℝ] ℝ) (z : V) :
    fderiv ℝ (fun y => (L (y - z)) ^ 4) z = 0 := by
  rw [quartic_fderiv]
  simp

lemma quartic_fderiv2_zero (L : V →L[ℝ] ℝ) (z : V) :
    fderiv ℝ (fderiv ℝ (fun y => (L (y - z)) ^ 4)) z = 0 := by
  have heq : fderiv ℝ (fun y => (L (y - z)) ^ 4) =
      fun x => (4 * (L (x - z)) ^ 3) • L := funext (quartic_fderiv L z)
  rw [heq]
  have hL := (L.hasFDerivAt).comp z ((hasFDerivAt_id z).sub_const z)
  simpa using (((hL.pow 3).const_mul 4).smul_const L).fderiv

/-- A smooth strict perturbation, flat through order two at the contact point. -/
lemma exists_strict_perturbation [FiniteDimensional ℝ V] (z : V) :
    ∃ q : V → ℝ, ContDiff ℝ ∞ q ∧ q z = 0 ∧
      (∀ x, 0 ≤ q x) ∧ (∀ x, q x = 0 → x = z) ∧
      fderiv ℝ q z = 0 ∧ fderiv ℝ (fderiv ℝ q) z = 0 := by
  classical
  let e := (Module.finBasis ℝ V).equivFunL
  let L : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ :=
    fun i => (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let q : V → ℝ := fun x => ∑ i, (L i (x - z)) ^ 4
  have hcd (i : Fin (Module.finrank ℝ V)) :
      ContDiff ℝ ∞ (fun x => (L i (x - z)) ^ 4) := by
    fun_prop
  have hq : ContDiff ℝ ∞ q := ContDiff.sum fun i _ => hcd i
  have hq' (x : V) : fderiv ℝ q x =
      ∑ i, (4 * (L i (x - z)) ^ 3) • L i := by
    rw [show q = (fun y => ∑ i, (L i (y - z)) ^ 4) from rfl]
    rw [fderiv_fun_sum fun i _ => (hcd i).differentiable (by simp) x]
    simp_rw [quartic_fderiv]
  refine ⟨q, hq, ?_, ?_, ?_, ?_, ?_⟩
  · simp [q]
  · intro x
    exact Finset.sum_nonneg fun i _ => (by norm_num : Even 4).pow_nonneg (L i (x - z))
  · intro x hx
    have hzero : ∀ i, L i (x - z) = 0 := by
      intro i
      have hi : (L i (x - z)) ^ 4 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          (by norm_num : Even 4).pow_nonneg (L j (x - z)))).mp hx i (Finset.mem_univ i)
      exact eq_zero_of_pow_eq_zero hi
    have he : e (x - z) = 0 := by
      ext i
      exact hzero i
    exact sub_eq_zero.mp (e.injective (by simpa using he))
  · simp [hq']
  · have heq : fderiv ℝ q = fun x => ∑ i, (4 * (L i (x - z)) ^ 3) • L i :=
      funext hq'
    rw [heq, fderiv_fun_sum]
    · have hi (i : Fin (Module.finrank ℝ V)) :
          fderiv ℝ (fun x => (4 * (L i (x - z)) ^ 3) • L i) z = 0 := by
        have hL := ((L i).hasFDerivAt).comp z ((hasFDerivAt_id z).sub_const z)
        simpa using (((hL.pow 3).const_mul 4).smul_const (L i)).fderiv
      simp_rw [hi]
      simp
    · intro i _
      fun_prop

end Submission.Obl.iharm_visc_stability
