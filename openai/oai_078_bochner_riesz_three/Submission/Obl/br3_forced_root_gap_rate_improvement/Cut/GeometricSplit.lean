-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GeometricSplit.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCut
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ObservationFibers
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ScoreAmbiguity

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

noncomputable def geometricLocalizers (S : PacketSystem) (r bstar : ℝ) : Finset LocalizerGridLabel :=
  occupiedNominalGridLocalizers S.ε r (S.ε ^ bstar) S.c S.W S.Y

noncomputable def geometricLabel (S : PacketSystem) (r bstar : ℝ) :
    Fin (geometricLocalizers S r bstar).card → LocalizerGridLabel :=
  fun j => ((geometricLocalizers S r bstar).equivFin.symm j).val

noncomputable def geometricTag (S : PacketSystem) (r bstar : ℝ) :
    Fin S.m → Fin (geometricLocalizers S r bstar).card :=
  fun O => (geometricLocalizers S r bstar).equivFin
    ⟨nominalGridLocalizerLabel S.ε r (S.ε ^ bstar) (S.c O) (S.W O) (S.Y O),
      mem_occupiedNominalGridLocalizers S.ε r (S.ε ^ bstar) S.c S.W S.Y O⟩

theorem geometricLabel_injective (S : PacketSystem) (r bstar : ℝ) :
    Function.Injective (geometricLabel S r bstar) := by
  intro j l h
  exact (geometricLocalizers S r bstar).equivFin.symm.injective (Subtype.ext h)

theorem geometricLabel_tag (S : PacketSystem) (r bstar : ℝ) (O : Fin S.m) :
    geometricLabel S r bstar (geometricTag S r bstar O) =
      nominalGridLocalizerLabel S.ε r (S.ε ^ bstar) (S.c O) (S.W O) (S.Y O) :=
  congrArg Subtype.val ((geometricLocalizers S r bstar).equivFin.symm_apply_apply _)

/-- The enumerated geometric fibers satisfy every spatial/time guard of
the uniform nominal cut factory. Their source input is unchanged. -/
theorem geometric_fiber_geometry {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (r bstar : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (j : Fin (geometricLocalizers S r bstar).card) :
    let T := PacketSystem.fiberSystem S (geometricTag S r bstar) j
    let label := geometricLabel S r bstar j
    let Cr := nominalGridAnchor S.ε r label.1
    let V := gridLocalizerVelocity (S.ε ^ bstar) label
    let X := nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) label
    T.InClass B ∧ Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) ∧
      (∀ O, nominalLocalTime (T.ε ^ r) Cr (T.c O) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ O, ‖nominalLocalVelocity (T.ε ^ bstar) V (T.W O)‖ ≤ systemCutRadius B) ∧
      (∀ O, ‖nominalLocalPosition (T.ε ^ bstar) (T.ε ^ r) Cr V X (T.c O) (T.Y O)‖ ≤ systemCutRadius B) := by
  apply nominal_grid_restriction_geometry hS (fiberObservation (geometricTag S r bstar) j)
    (fiberObservation_injective _ _) r bstar hr hb (geometricLabel S r bstar j)
  intro O
  exact (geometricLabel_tag S r bstar _).symm.trans
    (congrArg (geometricLabel S r bstar) (fiberObservation_tag (geometricTag S r bstar) j O))

noncomputable def geometricApertureMenu (S : PacketSystem) (r bstar : ℝ) (D : Aperture) :
    Finset (Fin (geometricLocalizers S r bstar).card) := by
  classical
  exact Finset.univ.filter (fun j => geometricLabel S r bstar j ∈
    nominalApertureLocalizerMenu S.ε S.t r bstar D)

theorem geometricApertureMenu_card (S : PacketSystem) (r bstar : ℝ) (D : Aperture) :
    (geometricApertureMenu S r bstar D).card ≤ 102487 := by
  classical
  exact (Finset.card_le_card_of_injOn (geometricLabel S r bstar)
    (fun j hj => (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h => geometricLabel_injective S r bstar h)).trans
      (nominalApertureLocalizerMenu_card S.ε S.t r bstar D)

/-- The physical aperture compatibility supplies the actual bounded
localizer list on occupied support. -/
theorem geometricTag_mem_menu {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {r bstar : ℝ} (hr : 0 ≤ r) (hrt : r ≤ S.t)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (hp : S.EndpointLaw p D)
    (hbase : ∀ O a, 0 < p O a → bstar ≤ (D a).b)
    (O : Fin S.m) (a : Fin k) (ha : p O a ≠ 0) :
    geometricTag S r bstar O ∈ geometricApertureMenu S r bstar (D a) := by
  classical
  have hpos : 0 < p O a := lt_of_le_of_ne (hp.1 O a) (Ne.symm ha)
  obtain ⟨hadm, hcompat, _⟩ := hp.2.2 O a hpos
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [geometricLabel_tag]
  have hposition : InRect (D a).U (D a).w (S.ε ^ ((D a).b + S.t))
      (S.ε ^ ((D a).a + S.t))
      (S.Y O + (TimeBoxes.center (TimeBoxes.exponent S.ε S.t) (D a).k - S.c O) • S.W O) := by
    have hh := hcompat.2.2
    unfold PacketSystem.refPos at hh
    rw [hcompat.1] at hh
    exact hh
  exact nominalGridLocalizer_mem_apertureMenu hS.1 hS.2.1.le hr hrt (D a)
    (hbase O a hpos) hadm.2.1 (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
    (S.W O) (S.Y O) hcompat.1 hcompat.2.1 hposition

/-- A geometric score split on the original current law, with ACTUAL
restricted physical endpoint laws on each occupied fiber. The number of
all localizers never enters the error. -/
theorem geometric_score_split {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {r bstar γ : ℝ} (hr : 0 ≤ r) (hrt : r ≤ S.t)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (hp : S.EndpointLaw p D)
    (hbase : ∀ O a, 0 < p O a → bstar ≤ (D a).b) :
    S.scoreNat γ p D ≤ labelEntropy p (geometricTag S r bstar) +
      (∑ j, labelMass p (geometricTag S r bstar) j *
        (PacketSystem.fiberSystem S (geometricTag S r bstar) j).scoreNat γ
          (PacketSystem.fiberLaw (geometricTag S r bstar) j p) D) +
      (1 / 2 : ℝ) * Real.log 102487 := by
  classical
  have htotal : (0 : ℝ) < ∑ O, ∑ a, p O a := by rw [hp.2.1]; norm_num
  obtain ⟨O, _, _⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg (fun a _ => hp.1 O a))).mp htotal
  letI : Nonempty (Fin (geometricLocalizers S r bstar).card) := ⟨geometricTag S r bstar O⟩
  have hs :=
    Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.packetScoreNat_le_localizer_split_of_cover
      p (geometricTag S r bstar) 102487 (by decide) (geometricApertureMenu S r bstar ∘ D)
      (fun a => geometricApertureMenu_card S r bstar (D a)) hp.1 hp.2.1
      (geometricTag_mem_menu hS hr hrt p D hp hbase)
      S.mass (fun a => apWeight γ (D a).b (D a).a) S.ℓ
  have hcp (j) : ∀ O a, 0 ≤ condTable p (geometricTag S r bstar) j O a := by
    intro O a
    unfold condTable
    split_ifs
    · exact div_nonneg (hp.1 O a) (labelMass_nonneg hp.1 j)
    · exact le_rfl
  have hcond (j) : packetScoreNat (condTable p (geometricTag S r bstar) j) S.mass
      (fun a => apWeight γ (D a).b (D a).a) S.ℓ =
        S.scoreNat γ (condTable p (geometricTag S r bstar) j) D :=
    packetScoreNat_eq_frozen _ (hcp j) _ _ _
  have hscore : packetScoreNat p S.mass (fun a => apWeight γ (D a).b (D a).a) S.ℓ =
      S.scoreNat γ p D := packetScoreNat_eq_frozen p hp.1 _ _ _
  rw [hscore] at hs
  simp_rw [hcond] at hs
  norm_num only [Nat.cast_ofNat] at hs
  simpa only [PacketSystem.fiberLaw_score] using hs

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
