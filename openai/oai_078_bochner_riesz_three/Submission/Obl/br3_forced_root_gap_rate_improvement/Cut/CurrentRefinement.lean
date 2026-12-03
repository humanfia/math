-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentRefinement.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricSamples

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]

/-- The actual nominal aperture maps on the original full sample.
All finite alphabets are chosen before any coefficient winner. -/
structure CurrentRefinement (x : ExtendedLaw S D Ω) where
  labels : GeometricIndex S r bstar → ℕ
  aperture : ∀ j, Fin (labels j) → Aperture
  label : ∀ j, Ω → Fin (labels j)
  equivalence : ∀ j, Fin (labels j) ≃ Fin k × (Fin 4 × (Bool × Bool))
  parent : ∀ j ω, (equivalence j (label j ω)).1 = x.label ω
  shape : ∀ j a, (aperture j a).b = (D (equivalence j a).1).b - bstar ∧
    (aperture j a).a = (D (equivalence j a).1).a - bstar ∧
    (aperture j a).U = (D (equivalence j a).1).U
  support : ∀ ω, 0 < x.probability ω →
    let j := geometricTag S r bstar (x.site ω)
    (F.localSystem j).Admissible (aperture j (label j ω)) ∧
      (F.localSystem j).Compat (geometricSite S r bstar j (x.site ω)) (aperture j (label j ω)) ∧
      0 < (F.localSystem j).mass (geometricSite S r bstar j (x.site ω))

/-- Simultaneously construct the literal coordinate/aperture refinement
for every geometric localizer. Zero-current cells need no physical law;
their unused labels have the same sixteen-cover shape and parent format. -/
theorem exists_current_refinement (hS : S.InClass B) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hrt : r ≤ S.t) (x : ExtendedLaw S D Ω)
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω)) :
    Nonempty (F.CurrentRefinement x) := by
  classical
  have hex (j : GeometricIndex S r bstar) :
      ∃ (N : ℕ) (A : Fin N → Aperture) (label : Ω → Fin N)
        (e : Fin N ≃ Fin k × (Fin 4 × (Bool × Bool))),
        (∀ ω, (e (label ω)).1 = x.label ω) ∧
        (∀ a, (A a).b = (D (e a).1).b - bstar ∧
          (A a).a = (D (e a).1).a - bstar ∧ (A a).U = (D (e a).1).U) ∧
        (∀ ω, 0 < x.probability ω → geometricTag S r bstar (x.site ω) = j →
          (F.localSystem j).Admissible (A (label ω)) ∧
          (F.localSystem j).Compat (geometricSite S r bstar j (x.site ω)) (A (label ω)) ∧
          0 < (F.localSystem j).mass (geometricSite S r bstar j (x.site ω))) := by
    by_cases hj : 0 < x.eventMass (fun ω => geometricTag S r bstar (x.site ω) = j)
    · let xj := geometricSample x r bstar j hj
      have hx (ω : Ω) (hω : 0 < xj.probability ω) :
          geometricTag S r bstar (x.site ω) = j ∧ 0 < x.probability ω :=
        x.condition_support _ hj hω
      have hf (ω : Ω) (hω : 0 < xj.probability ω) :
          S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
            (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass (xj.site ω) := by
        change S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
          S.mass (fiberObservation (geometricTag S r bstar) j
            (geometricSite S r bstar j (x.site ω)))
        rw [geometricSite_recover S r bstar j (x.site ω) (hx ω hω).1]
        exact hfloor ω (hx ω hω).2
      obtain ⟨N, A, y, e, hprob, hsite, hparent, hshape, -⟩ :=
        F.transfer_sample hS hr hb hrt j xj (fun ω hω => hbase ω (hx ω hω).2) hf 0
      refine ⟨N, A, y.label, e, hparent, hshape, ?_⟩
      intro ω hω hgeo
      have hxj : 0 < xj.probability ω := by
        change 0 < if geometricTag S r bstar (x.site ω) = j then
          x.probability ω / x.eventMass (fun v => geometricTag S r bstar (x.site v) = j) else 0
        rw [if_pos hgeo]
        exact div_pos hω hj
      have hy : 0 < y.probability ω := by rw [hprob]; exact hxj
      have hs := y.support ω hy
      rw [hsite] at hs
      exact hs
    · let Tag := Fin 4 × (Bool × Bool)
      let e := (Fintype.equivFin (Fin k × Tag)).symm
      let A := fun a =>
        { D (e a).1 with b := (D (e a).1).b - bstar, a := (D (e a).1).a - bstar }
      let label := fun ω => e.symm (x.label ω, (⟨0, by decide⟩, (false, false)))
      refine ⟨Fintype.card (Fin k × Tag), A, label, e, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
      · intro ω
        exact congrArg Prod.fst (e.apply_symm_apply _)
      · intro ω hω hgeo
        have hp := fiber_mass_pos x.probability x.nonneg
          (fun v => geometricTag S r bstar (x.site v)) ω hω
        rw [hgeo] at hp
        exact (hj (by simpa only [ExtendedLaw.eventMass, fiberMass, eq_comm] using hp)).elim
  choose N ap label e hparent hshape hsupport using hex
  exact ⟨⟨N, ap, label, e, hparent, hshape, fun ω hω => hsupport _ ω hω rfl⟩⟩

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
