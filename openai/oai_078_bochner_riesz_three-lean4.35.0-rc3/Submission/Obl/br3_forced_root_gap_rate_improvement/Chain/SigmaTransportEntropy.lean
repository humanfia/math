import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.SigmaEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open scoped Submission.Lib.BR3SigmaCandidates
open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
open Submission.Lib.BR3PacketFinite.Information

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  (cand : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
    Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
      Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

variable (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
  Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

variable (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
  (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty)

omit hne in
/-- The native completed source observation is the literal sigma atom. -/
theorem sigma_partitionAtom_eq :
    Cut.partitionAtom (fun j : Cut.GeometricIndex S r bstar × Fin q =>
      winningSystem (F.localSystem j.1) (prep j.1) j.2) Sigma.fst (sigmaAtom (Ω := Ω) hpop) =
      (fun z : Σ j : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem j.1) (prep j.1) j.2).n =>
        (⟨z.1, z.2.2⟩ : Σ j : Cut.GeometricIndex S r bstar × Fin q,
          Fin (winningSystem (F.localSystem j.1) (prep j.1) j.2).n)) := by
  funext z
  unfold Cut.partitionAtom
  rw [sigmaAtom_self]

omit hne in
/-- The current class is already determined by the global source atom,
so its redundant copy on the right of clock entropy costs nothing. -/
theorem sigma_partitionClock_conditional
    (data : ∀ j : Cut.GeometricIndex S r bstar × Fin q,
      PacketSystem.LineTransportData (winningSystem (F.localSystem j.1) (prep j.1) j.2)
        (Σ j : Cut.GeometricIndex S r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem j.1) (prep j.1) j.2).n)) :
    let atom := Cut.partitionAtom (fun j : Cut.GeometricIndex S r bstar × Fin q =>
      winningSystem (F.localSystem j.1) (prep j.1) j.2) Sigma.fst (sigmaAtom (Ω := Ω) hpop)
    conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst)
        (fun z => (z.1, atom z)) =
      conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst) atom := by
  dsimp only
  let A := Cut.partitionAtom (fun j : Cut.GeometricIndex S r bstar × Fin q =>
    winningSystem (F.localSystem j.1) (prep j.1) j.2) Sigma.fst (sigmaAtom (Ω := Ω) hpop)
  let f := fun z : Σ j : Cut.GeometricIndex S r bstar × Fin q,
    Fin (winningSystem (F.localSystem j.1) (prep j.1) j.2).n => (z.1, z)
  have hf : Function.Injective f := fun a b heq => congrArg Prod.snd heq
  have H := conditional_comp_injective (tableMeasure (sigmaLaw W cand))
    (Measurable.of_discrete : Measurable (Cut.partitionClock data Sigma.fst))
    (Measurable.of_discrete : Measurable A) f hf
  convert H using 1 <;> rfl

include hne hpop in
/-- Remove the redundant clock tag and take exact class means in the
native before-credit estimate, retaining its one global information. -/
theorem sigma_before_credit_means
    (data : ∀ j : Cut.GeometricIndex S r bstar × Fin q,
      PacketSystem.LineTransportData (winningSystem (F.localSystem j.1) (prep j.1) j.2)
        (Σ j : Cut.GeometricIndex S r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem j.1) (prep j.1) j.2).n))
    (g : Cut.GeometricIndex S r bstar × Fin q → ℝ) (γ a h ξ η : ℝ) :
    let atom := Cut.partitionAtom (fun j : Cut.GeometricIndex S r bstar × Fin q =>
      winningSystem (F.localSystem j.1) (prep j.1) j.2) Sigma.fst (sigmaAtom (Ω := Ω) hpop)
    let HTD := conditional (tableMeasure (sigmaLaw W cand)) atom (fun z => (z.1, sigmaOld R z))
    let HC := conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst) atom
    let I := information (tableMeasure (sigmaLaw W cand)) atom (sigmaOld R) (Cut.partitionCell data Sigma.fst)
    (∑ z, sigmaLaw W cand z * apWeight γ 0 a) +
      (HTD + 2 * conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst)
          (fun z => (z.1, atom z)) + I) / S.ℓ ≤
        (∑ z, sigmaLaw W cand z * (g z.1 + 2 * ξ)) + γ * (2 * h) + 2 * η →
    apWeight γ 0 a + (HTD + 2 * HC + I) / S.ℓ ≤
      (∑ j, W.currentProb j * g j) + 2 * ξ + 2 * γ * h + 2 * η := by
  dsimp only
  intro H
  rw [sigma_partitionClock_conditional W cand hpop data,
    ← Finset.sum_mul, sigmaLaw_total W cand hne, one_mul,
    sigmaLaw_expectation_tag W cand hpop hne (fun j => g j + 2 * ξ)] at H
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, currentProb_total W, one_mul] at H
  nlinarith only [H]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
