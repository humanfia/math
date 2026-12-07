import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorNorms
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Ring

open Finset

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

namespace TensorNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated trace definition equals the full coordinate contraction. -/
lemma pair_eq_inner {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (k : ℕ) (A B : Covariant (E := E) k) :
    pair b G k A B = inner (fun i j => (Matrix.of fun i j => G (b i) (b j))⁻¹ i j)
      (fun a => A (fun i => b (a i))) (fun a => B (fun i => b (a i))) := by
  classical
  have hs {r : ℕ} (f : (Fin (r+1) → Fin n) → ℝ) :
      ∑ v, f v = ∑ i, ∑ w : Fin r → Fin n, f (Fin.cons i w) := by
    simpa only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk] using
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Fin n)) f).symm
  induction k with
  | zero =>
    simp only [pair_zero, Shi.inner, Fintype.sum_unique, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    congr 1 <;> congr 1 <;> funext i <;> exact Fin.elim0 i
  | succ k ih =>
    rw [pair_succ]
    unfold traceForm
    simp only [ih, Shi.inner, hs, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      MultilinearMap.curryLeft_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := univ) (t := univ)]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro c _
    have hcons (i : Fin n) (a : Fin k → Fin n) :
        Fin.cons (b i) (fun l => b (a l)) = fun l => b ((Fin.cons i a : Fin (k+1) → Fin n) l) := by
      funext l
      exact Fin.cases rfl (fun _ => rfl) l
    rw [hcons, hcons]
    ring

end TensorNorm
end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
