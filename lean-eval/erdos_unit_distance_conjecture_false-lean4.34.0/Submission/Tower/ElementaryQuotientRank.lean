/-
This packages the unconditional universal-property/Burnside-basis step used in
the cyclic-cubic tower construction.  The argument follows
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/Section3.lean`.
-/

import Submission.Tower.BurnsideBasis
import Submission.Tower.FiniteTopologicalRank
import Submission.Tower.UniversalProperty

namespace Submission.Tower

/-- An everywhere-unramified elementary-abelian Galois extension of rank `k`
forces the maximal unramified pro-`p` group to have generator rank at least
`k`. -/
theorem generatorRank_ge_of_unramified_elementary_quotient
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] [FiniteDimensional F M]
    (hunr : IsEverywhereUnramified F M)
    (hp : IsPGroup p (M ≃ₐ[F] M))
    (k : ℕ)
    (helem : Nonempty
      ((M ≃ₐ[F] M) ≃* Multiplicative (Fin k → ZMod p))) :
    k ≤ generatorRank (MaxUnramifiedProPGaloisGroup F p) := by
  let G := MaxUnramifiedProPGaloisGroup F p
  have hG : IsFinitelyGeneratedProPGroup p G :=
    FiniteTopologicalRank.hyp_FiniteTopologicalRank_proved F p
  obtain ⟨φ, hφsurj, hφcont⟩ :=
    MaxUnramifiedProPGaloisGroup.quotient_of_unramified_p_extension
      F p M hunr hp
  let e : (M ≃ₐ[F] M) ≃* Multiplicative (Fin k → ZMod p) :=
    Classical.choice helem
  let ψ : G →* Multiplicative (Fin k → ZMod p) := e.toMonoidHom.comp φ
  have hψsurj : Function.Surjective ψ := e.surjective.comp hφsurj
  have hψcont : Continuous ψ := by
    have hecont : Continuous
        (e : (M ≃ₐ[F] M) → Multiplicative (Fin k → ZMod p)) :=
      continuous_of_discreteTopology
    exact hecont.comp hφcont
  apply burnside_basis G p hG k (Fin k → ZMod p)
      (by simp) ψ hψsurj hψcont

end Submission.Tower
