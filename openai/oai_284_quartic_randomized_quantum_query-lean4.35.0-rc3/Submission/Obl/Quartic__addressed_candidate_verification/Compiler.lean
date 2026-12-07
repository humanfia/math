import Submission.Obl.Quartic__addressed_candidate_verification.ProductLift
import Submission.Obl.Quartic__addressed_candidate_verification.BindProbability
import Submission.Obl.Quartic__addressed_candidate_verification.Assembly

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Submission.Lib.QuarticCertificate WireSimulation
open Submission.Obl.Quartic__randomized_totalization

/-- Fresh decoding and controlled exact wire routing in the supplied bit-oracle model. -/
theorem candidate_compiler : CandidateCompiler := by
  intro m r l N S wa qa wb qb hm hN A norm B
  let n := Fintype.card (BitIndex m r l N S)
  let i₀ : Fin m := ⟨0, by omega⟩
  let fallback : Fin n := Fintype.equivFin _ (flagIndex i₀ i₀)
  have hn : 1 ≤ n := by have := fallback.isLt; omega
  let dwork := 1 * (n * 2 * Fintype.card (Virtual N wa)) ^ r
  let bwork := Fintype.card (Virtual (Fintype.card (ViewIndex m r l N S)) wb)
  let qf := (0 + r * (2 * qa)) + 2 * qb
  have hi : ∀ i : Fin m,
      ∃ C : QuantumAlgorithm n (dwork * (n * 2 * bwork)) qf,
        ∀ x, C.acceptProb x = candidateProbability A norm B x i := by
    intro i
    let inputWire : Fin r → Fin N → Fin n ⊕ Bool :=
      fun h j => .inl (Fintype.equivFin _ (inputIndex i h j))
    obtain ⟨D, output, hD⟩ := prepare_product hn A inputWire fallback
    let wire := fun s j => viewWire i (fun h => A.accept (output s h))
      ((Fintype.equivFin (ViewIndex m r l N S)).symm j)
    let L := fun s => liftAlgorithm B (wire s) fallback
    obtain ⟨C, hC⟩ := bind_probability hn D L
    refine ⟨C, ?_⟩
    intro x
    rw [hC]
    have hL : ∀ s, (L s).acceptProb x =
        B.acceptProb (viewInput x i (fun h => A.accept (output s h))) := by
      intro s
      exact liftAlgorithm_acceptProb B (wire s) fallback x
    simp_rw [hL]
    have hprod := hD x (fun u : Fin r → QBasis N wa =>
      B.acceptProb (viewInput x i (fun h => A.accept (u h))))
    have hinput (h : Fin r) :
        (fun j : Fin N => (inputWire h j).elim x id) =
          @columnInput m r l N S (@readInput m r l N S x) i h := rfl
    rw [candidateProbability_eq_average]
    simpa only [hinput] using hprod
  choose ver hprob using hi
  refine ⟨dwork * (n * 2 * bwork), qf, ver, ?_, fun x i => hprob i x⟩
  exact le_of_eq (by dsimp [qf]; ring)

end Submission.Obl.Quartic__addressed_candidate_verification
