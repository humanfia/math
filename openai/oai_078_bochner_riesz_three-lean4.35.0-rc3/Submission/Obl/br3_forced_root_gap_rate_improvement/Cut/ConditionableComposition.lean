-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ConditionableComposition.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GreedyPreparation
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ConditionCurrent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

/-- A composition retains its actual current sample tag and can be
reconstructed after every positive event known by that tag. Positive new
cap bins are literal old cap bins in the selected event. -/
def ConditionableComposition (γ : ℝ) (B' Bₑ : ClassBounds) (r bstar err : ℝ)
    {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    (x : ExtendedLaw S D Ω) (K : ℝ) (A : CompositionData (x.toTest K)) : Prop :=
  ∃ t : Ω → Fin A.nJ,
    (∀ j, A.p j = fiberMass x.probability t j) ∧
    ∀ (good : Fin A.nJ → Prop) [DecidablePred good]
      (hg : 0 < x.eventMass (fun ω => good (t ω))),
    ∃ A' : CompositionData ((x.condition (fun ω => good (t ω)) hg).toTest K),
      A'.IsRel γ B' Bₑ (S.t - r) bstar err ∧
      A'.IsoData γ Bₑ (S.t - r) err ∧ A'.RootGeometry (S.t - r) bstar err ∧
      (∀ j, A'.A j ≤ (A'.loc j).rootBound) ∧
      ∃ e : Fin A'.nJ ≃ Fin A.nJ,
        ∀ j, 0 < A'.p j → good (e j) ∧ A'.g j = A.g (e j)

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep) {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

/-- Every part of the composition is actually rebuilt on the restricted
full sample, with the SAME physical families and local systems. This is
the current-event restriction needed before isotropic cap averaging. -/
theorem composition_conditionable (hB' : B'.Valid) (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hrt : r ≤ S.t) (hC : 0 < C) (hq : 0 < q) (hbzero : bstar = 0)
    (hH : 0 ≤ (S.HP - r - 2 * bstar) / 2)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ) (hroot : S.RootBoundedS γ K)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b)
    {err : ℝ} (herr : 0 ≤ err)
    (hrooterr : ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ err)
    (hscoreerr : scoreCost q / S.ℓ ≤ err)
    (hearliererr : (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err)
    (hmesh : 2 * ξ ≤ err)
    (hnearerr : (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ)) / S.ℓ ≤ err)
    (hisoerr : ((3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
      (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err) :
    ConditionableComposition γ B' Bₑ r bstar err x K (W.composition M tag K) := by
  classical
  let e := Fintype.equivFin (GeometricIndex S r bstar × Fin q)
  let t := fun ω => e (F.jointWinnerTag x W.win ω)
  refine ⟨t, ?_, ?_⟩
  · intro j
    dsimp only [composition, currentProb, fiberMass, t]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [e, Equiv.apply_eq_iff_eq_symm_apply]
    split_ifs <;> rfl
  · intro good _ hg
    let good' := fun j : GeometricIndex S r bstar × Fin q => good (e j)
    let W' := W.condition good' hg
    have hsub' (j : GeometricIndex S r bstar × Fin q) :
        W'.retained j ⊆ (M j.1).whole (tag j) := hsub j
    have hbase' (ω : Ω) (hω : 0 < (x.condition (fun ω => good (t ω)) hg).probability ω) :
        bstar ≤ (D (x.label ω)).b := hbase ω (x.condition_support _ hg hω).2
    refine ⟨W'.composition M tag K,
      W'.composition_isRel M tag K hB' hS hγ hγ1 hξ hr hb hrt hC hq hH color hearlier hroot
        hsub' hbase' hrooterr hscoreerr hearliererr,
      W'.composition_isoData M tag K hB' hS hγ hγ1 hξ hC hq hbzero
        (hrt.trans hS.2.2.2.2.2.2.1) color hearlier hroot hsub' hmesh hnearerr hisoerr,
      W'.composition_root_geometry M tag K hS hsub' herr,
      W'.composition_root_lower M tag K hS hξ.le hB'.2.2.2.2.1,
      Equiv.refl _, ?_⟩
    intro j hj
    have hgood := (x.positive_tag_condition (F.jointWinnerTag x W.win) good' hg
      (e.symm j) hj).1
    refine ⟨?_, rfl⟩
    simpa only [good', Equiv.apply_symm_apply, Equiv.refl_apply] using hgood

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
