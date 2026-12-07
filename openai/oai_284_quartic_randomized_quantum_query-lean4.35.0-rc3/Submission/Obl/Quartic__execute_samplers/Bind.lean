import Submission.Obl.Quartic__execute_samplers.Family
import Submission.Obl.Quartic__quantum_list_verification.Bind

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open QueryComplexity
open scoped BigOperators

/-- A retained outcome chooses a child with any finite workspace dimension. -/
lemma dependent_bind : Bind := by
  classical
  intro n w q r A v B
  let V := Fintype.card (Σ s : QBasis n w, Fin (v s))
  let child : QBasis n w → QuantumAlgorithm n V r := familyAlgorithm v B
  obtain ⟨W, D, e, hD⟩ := Submission.Obl.Quartic__quantum_list_verification.bind A child
  refine ⟨W, D, fun s => familyBasisEquiv n v (e s).2, ?_⟩
  intro x f
  change massExpect D x (fun s => f (familyBasisEquiv n v (e s).2)) = _
  have hseq : massExpect D x (fun s => f (familyBasisEquiv n v (e s).2)) =
      massExpect A x (fun s => massExpect (child s) x (fun u => f (familyBasisEquiv n v u))) := by
    unfold massExpect
    calc
      _ = ∑ s : QBasis n w × QBasis n V,
          f (familyBasisEquiv n v s.2) *
            (Complex.normSq (A.finalState x s.1) * Complex.normSq ((child s.1).finalState x s.2)) := by
        apply Fintype.sum_equiv e
        intro s
        have he := hD x (e s).1 (e s).2
        rw [e.symm_apply_apply] at he
        rw [he, Complex.normSq_mul]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        ring
  rw [hseq]
  apply congrArg (massExpect A x)
  funext s
  exact familyAlgorithm_expect v B s x f

end Submission.Obl.Quartic__execute_samplers
