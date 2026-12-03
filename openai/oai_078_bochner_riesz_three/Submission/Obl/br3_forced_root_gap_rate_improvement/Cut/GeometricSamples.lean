-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GeometricSamples.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricFamily
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalSampleLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

theorem geometric_fiber_nonempty (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) :
    Nonempty (Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m) := by
  classical
  have hj := ((geometricLocalizers S r bstar).equivFin.symm j).property
  change geometricLabel S r bstar j ∈ Finset.univ.image
    (fun O : Fin S.m => nominalGridLocalizerLabel S.ε r (S.ε ^ bstar)
      (S.c O) (S.W O) (S.Y O)) at hj
  obtain ⟨O, -, hO⟩ := Finset.mem_image.mp hj
  have htag : geometricTag S r bstar O = j :=
    geometricLabel_injective S r bstar ((geometricLabel_tag S r bstar O).trans hO)
  obtain ⟨i, -⟩ := (mem_range_fiberObservation_iff (geometricTag S r bstar) j O).mpr htag
  exact ⟨i⟩

/-- A total local site map. On its own geometric fiber it is the exact
inverse of the physical observation inclusion; its other values are unused. -/
noncomputable def geometricSite (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) (O : Fin S.m) :
    Fin (PacketSystem.fiberSystem S (geometricTag S r bstar) j).m := by
  classical
  exact if h : geometricTag S r bstar O = j then
    Classical.choose ((mem_range_fiberObservation_iff (geometricTag S r bstar) j O).mpr h)
  else Classical.choice (geometric_fiber_nonempty S r bstar j)

theorem geometricSite_recover (S : PacketSystem) (r bstar : ℝ)
    (j : GeometricIndex S r bstar) (O : Fin S.m) (h : geometricTag S r bstar O = j) :
    fiberObservation (geometricTag S r bstar) j (geometricSite S r bstar j O) = O := by
  classical
  simp only [geometricSite, dite_eq_left h]
  exact Classical.choose_spec
    ((mem_range_fiberObservation_iff (geometricTag S r bstar) j O).mpr h)

/-- Condition the full sample on a geometric cell and change only its
site coordinates. Every stochastic incoming label remains on the carrier. -/
noncomputable def geometricSample {S : PacketSystem} {k : ℕ}
    {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω] (x : ExtendedLaw S D Ω)
    (r bstar : ℝ) (j : GeometricIndex S r bstar)
    (hj : 0 < x.eventMass (fun ω => geometricTag S r bstar (x.site ω) = j)) :
    ExtendedLaw (PacketSystem.fiberSystem S (geometricTag S r bstar) j) D Ω := by
  classical
  let y := x.condition (fun ω => geometricTag S r bstar (x.site ω) = j) hj
  refine {
    probability := y.probability
    site := fun ω => geometricSite S r bstar j (x.site ω)
    label := x.label
    nonneg := y.nonneg
    total := y.total
    support := ?_ }
  intro ω hω
  obtain ⟨hgeo, hpos⟩ := x.condition_support _ hj hω
  change S.Admissible (D (x.label ω)) ∧
    S.Compat (fiberObservation (geometricTag S r bstar) j
      (geometricSite S r bstar j (x.site ω))) (D (x.label ω)) ∧
    0 < S.mass (fiberObservation (geometricTag S r bstar) j
      (geometricSite S r bstar j (x.site ω)))
  rw [geometricSite_recover S r bstar j (x.site ω) hgeo]
  exact x.support ω hpos

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- The actual family now transfers each geometric conditional FULL
sample using its deterministic sixteen-aperture cover. The exact parent,
orientation and depth identities are exposed for all later laws. -/
theorem transfer_sample (hS : S.InClass B) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hrt : r ≤ S.t) (j : GeometricIndex S r bstar)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    (x : ExtendedLaw (PacketSystem.fiberSystem S (geometricTag S r bstar) j) D Ω)
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
        (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass (x.site ω))
    (γ : ℝ) :
    ∃ (N : ℕ) (A : Fin N → Aperture) (y : ExtendedLaw (F.localSystem j) A Ω)
      (e : Fin N ≃ Fin k × (Fin 4 × (Bool × Bool))),
      y.probability = x.probability ∧ y.site = x.site ∧
      (∀ ω, (e (y.label ω)).1 = x.label ω) ∧
      (∀ a, (A a).b = (D (e a).1).b - bstar ∧
        (A a).a = (D (e a).1).a - bstar ∧ (A a).U = (D (e a).1).U) ∧
      x.score γ ≤ y.score γ + bstar * S.ℓ +
        3 * Real.log 2 + (1 / 2 : ℝ) * Real.log 16 := by
  obtain ⟨hSj, -, hcloc, -, -⟩ := geometric_fiber_geometry hS r bstar hr hb j
  exact extendedLaw_nominalLocalize
    (PacketSystem.fiberSystem S (geometricTag S r bstar) j)
    r bstar (geometricAnchor S r bstar j) (geometricVelocity S r bstar j)
    (geometricPosition S r bstar j) (F.roots j) (F.color j)
    hS.1 hS.2.1 (by change 0 < S.lam; linarith [hS.2.2.1])
    (sub_nonneg.mpr hrt)
    (fun O => (hSj.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1) hcloc x hbase
    2 γ (by norm_num) (fun ω hω => F.amplitude j (x.site ω) (hfloor ω hω))

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
