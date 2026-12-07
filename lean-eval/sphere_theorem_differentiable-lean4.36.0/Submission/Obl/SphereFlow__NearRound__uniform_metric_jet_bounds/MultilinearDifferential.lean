/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorialFinite

/-! The algebraic first variation of a multilinear form. -/

open Function Finset

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
namespace TensorCalculus

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum obtained by differentiating each vector argument once. -/
def firstVariation (A : MultilinearMap (RingHom.id ℝ) (fun _ : ι => V) ℝ) (u du : ι → V) : ℝ :=
  ∑ i, A (update u i (du i))

lemma firstVariation_add (A : MultilinearMap (RingHom.id ℝ) (fun _ : ι => V) ℝ) (u du dv : ι → V) :
    firstVariation A u (du + dv) = firstVariation A u du + firstVariation A u dv := by
  simp only [firstVariation, Pi.add_apply, A.map_update_add, sum_add_distrib]

lemma firstVariation_smul (A : MultilinearMap (RingHom.id ℝ) (fun _ : ι => V) ℝ) (u du : ι → V) (r : ℝ) :
    firstVariation A u (r • du) = r * firstVariation A u du := by
  simp only [firstVariation, Pi.smul_apply, A.map_update_smul, smul_eq_mul, mul_sum, RingHom.id_apply]

lemma firstVariation_update_add (A : MultilinearMap (RingHom.id ℝ) (fun _ : ι => V) ℝ)
    (u du : ι → V) (i : ι) (v w dv dw : V) :
    firstVariation A (update u i (v+w)) (update du i (dv+dw)) =
      firstVariation A (update u i v) (update du i dv) +
      firstVariation A (update u i w) (update du i dw) := by
  simp only [firstVariation, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j
    simp only [update_self, update_idem]
    exact A.map_update_add u i dv dw
  · simp only [update_of_ne hji]
    rw [update_comm (Ne.symm hji), update_comm (Ne.symm hji), update_comm (Ne.symm hji)]
    exact A.map_update_add (update u j (du j)) i v w

lemma firstVariation_update_smul (A : MultilinearMap (RingHom.id ℝ) (fun _ : ι => V) ℝ)
    (u du : ι → V) (i : ι) (v dv : V) (r s : ℝ) :
    firstVariation A (update u i (r • v)) (update du i (s • v + r • dv)) =
      s * A (update u i v) + r * firstVariation A (update u i v) (update du i dv) := by
  have he (j : ι) : A (update (update u i (r • v)) j (update du i (s • v + r • dv) j)) =
      (if j = i then s * A (update u i v) else 0) +
        r * A (update (update u i v) j (update du i dv j)) := by
    by_cases hji : j = i
    · subst j
      simp only [update_self, update_idem, ite_true, A.map_update_add, A.map_update_smul, smul_eq_mul, RingHom.id_apply]
    · simp only [update_of_ne hji, if_neg hji, zero_add]
      rw [update_comm (Ne.symm hji), update_comm (Ne.symm hji)]
      exact A.map_update_smul (update u j (du j)) i r v
  simp only [firstVariation, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]

end TensorCalculus
end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
