import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CompositionDeficits
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentEvents

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin q}

/-- Exclude bad cap bins using their probability under the actual
current full law and its actual physical composition. -/
theorem cap_event_mass_ge_half (w : F.CurrentWinnerData x R prep)
    {γ β ξ K err η ζ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r 0,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r 0 × Fin q) → Fin nm × Fin ng)
    (hS : S.InClass B)
    (hbase : (w.composition M tag K).IsBase γ B' (S.t - r) 0 err)
    (hbefore : (w.composition M tag K).Kstar 0 ≤ K + β * r + 2 * err)
    (hlocal : ∀ j, 0 < (w.composition M tag K).p j →
      ((w.composition M tag K).loc j).nscore γ ≤
        ((w.composition M tag K).loc j).rootBound + β * (S.t - r) + err)
    (hcap : ∀ j, 0 < (w.composition M tag K).p j →
      ((w.composition M tag K).loc j).deficit γ β ≤ η * (S.t - r) →
      (w.composition M tag K).g j ≤ S.HP - r + ζ)
    (hθ : 0 < η * (S.t - r) + err)
    (hbudget : (x.toTest K).deficit γ β + 5 * err ≤ (η * (S.t - r) + err) / 2) :
    (1 / 2 : ℝ) ≤ x.eventMass (fun ω =>
      (((tag (F.jointWinnerTag x w.win ω)).2.val : ℝ) * ξ) ≤ S.HP - r + ζ) := by
  classical
  let A := w.composition M tag K
  have hrid : S.t - (S.t - r) = r := by ring
  have hbefore' : A.Kstar 0 ≤ K + β * (S.t - (S.t - r)) + 2 * err := by
    rw [hrid]
    exact hbefore
  have hcap' (j) (hj : 0 < A.p j)
      (hsat : (A.loc j).deficit γ β ≤ η * (S.t - r)) :
      A.g j ≤ S.HP - (S.t - (S.t - r)) + ζ := by
    rw [hrid]
    exact hcap j hj hsat
  have hm := A.good_cap_mass_ge_half (PacketSystem.ℓ_pos_of_inClass hS)
    hbase hbefore' hlocal hcap' hθ hbudget
  change (1 / 2 : ℝ) ≤ ∑ j, if A.g j ≤ S.HP - (S.t - (S.t - r)) + ζ
    then A.p j else 0 at hm
  rw [hrid] at hm
  let e := Fintype.equivFin (GeometricIndex S r 0 × Fin q)
  have hevent := x.eventMass_tag (fun ω => e (F.jointWinnerTag x w.win ω))
    (fun j => A.g j ≤ S.HP - r + ζ)
  have hmarg (a) : Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability
      (fun ω => e (F.jointWinnerTag x w.win ω)) a = A.p a :=
    w.composition_tag_marginal M tag K a
  simp_rw [hmarg] at hevent
  rw [← hevent] at hm
  simpa only [A, e, composition, Equiv.symm_apply_apply] using hm

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
