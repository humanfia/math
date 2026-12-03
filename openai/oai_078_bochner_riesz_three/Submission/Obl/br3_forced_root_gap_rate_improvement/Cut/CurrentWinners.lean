-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentWinners.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentRefinement
import Submission.Obl.br3_forced_root_gap_rate_improvement.CurrentScore

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]

noncomputable abbrev jointWinnerTag (x : ExtendedLaw S D Ω) {q : ℕ}
    (win : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).m → Fin q)
    (ω : Ω) : GeometricIndex S r bstar × Fin q :=
  (geometricTag S r bstar (x.site ω),
    win (geometricTag S r bstar (x.site ω))
      (geometricSite S r bstar (geometricTag S r bstar (x.site ω)) (x.site ω)))

/-- Actual selected systems and current full-sample conditional laws for
a numerical partition fixed before selection. -/
structure CurrentWinnerData (x : ExtendedLaw S D Ω) (R : F.CurrentRefinement x)
    {q : ℕ} (prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q) where
  win : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).m → Fin q
  laws : (GeometricIndex S r bstar × Fin q) → Ω → ℝ
  nonneg : ∀ j ω, 0 ≤ laws j ω
  total : ∀ j, (∑ ω, laws j ω) = 1
  joint : ∀ ω j, (if F.jointWinnerTag x win ω = j then x.probability ω else 0) =
    fiberMass x.probability (F.jointWinnerTag x win) j * laws j ω
  mass : ∀ ω, 0 < x.probability ω →
    S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 *
      (winningSystem (F.localSystem (F.jointWinnerTag x win ω).1)
        (prep (F.jointWinnerTag x win ω).1) (F.jointWinnerTag x win ω).2).mass
        (geometricSite S r bstar (F.jointWinnerTag x win ω).1 (x.site ω))
  endpoint : ∀ j, 0 < fiberMass x.probability (F.jointWinnerTag x win) j →
    ∃ law : ExtendedLaw (winningSystem (F.localSystem j.1) (prep j.1) j.2)
      (R.aperture j.1) Ω,
      law.probability = laws j ∧
      law.site = (fun ω => geometricSite S r bstar j.1 (x.site ω)) ∧
      law.label = R.label j.1

/-- Instantiate full-sample winner selection with the constructed
geometric systems, exact inverse site maps and literal aperture covers. -/
theorem exists_current_winners
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (x : ExtendedLaw S D Ω) (R : F.CurrentRefinement x)
    {q : ℕ} (hq : 0 < q)
    (prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω)) :
    Nonempty (F.CurrentWinnerData x R prep) := by
  classical
  obtain ⟨win, laws, hnonneg, htotal, hjoint, hmass, hendpoint⟩ :=
    exists_current_winner_laws F.localSystem (fun _ => B') F.valid hq prep
      R.labels R.aperture x.probability x.nonneg x.total
      (fun ω => geometricTag S r bstar (x.site ω))
      (fun j ω => geometricSite S r bstar j (x.site ω)) R.label R.support
  refine ⟨⟨win, laws, hnonneg, htotal, ?_, ?_, hendpoint⟩⟩
  · intro ω j
    by_cases hj : F.jointWinnerTag x win ω = j
    · simpa only [if_pos hj] using hjoint ω j
    · simpa only [if_neg hj] using hjoint ω j
  intro ω hω
  let j := geometricTag S r bstar (x.site ω)
  let o := geometricSite S r bstar j (x.site ω)
  have hrec : fiberObservation (geometricTag S r bstar) j o = x.site ω :=
    geometricSite_recover S r bstar j (x.site ω) rfl
  have hf : S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) j).mass o := by
    change _ ≤ S.mass (fiberObservation (geometricTag S r bstar) j o)
    rw [hrec]
    exact hfloor ω hω
  have hm : S.mass (x.site ω) ≤ 4 * (F.localSystem j).mass o := by
    have hh := F.mass_comparison j o hf
    change S.mass (fiberObservation (geometricTag S r bstar) j o) ≤ _ at hh
    rwa [hrec] at hh
  have hw := hmass ω hω
  change (F.localSystem j).mass o ≤ 4 * (q : ℝ) ^ 2 *
    (winningSystem (F.localSystem j) (prep j) (win j o)).mass o at hw
  change S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 *
    (winningSystem (F.localSystem j) (prep j) (win j o)).mass o
  nlinarith only [hm, hw]

namespace CurrentWinnerData

variable {F} {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

/-- The global score split is on the original physical pushforward.
The full CURRENT joint localizer/winner entropy has coefficient one;
only fixed relative geometric and numerical alphabets enter the cost. -/
theorem score_bound [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hS : S.InClass B) (hr : 0 ≤ r) (hrt : r ≤ S.t) (hq : 0 < q)
    (hbase : ∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b) (γ : ℝ) :
    x.score γ ≤
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
      (∑ j, fiberMass x.probability (F.jointWinnerTag x W.win) j *
        (winningSystem (F.localSystem j.1) (prep j.1) j.2).scoreNat γ
          (FiniteObservations.table (W.laws j)
            (fun ω => geometricSite S r bstar j.1 (x.site ω)) (R.label j.1))
          (R.aperture j.1)) +
      (3 / 2 : ℝ) * Real.log (16 * (q : ℝ) ^ 2) + bstar * S.ℓ +
      (1 / 2 : ℝ) * (Real.log 102487 + Real.log q + Real.log 16) := by
  classical
  have htot : 0 < ∑ ω, x.probability ω := by rw [x.total]; norm_num
  obtain ⟨ω₀, -, -⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => x.nonneg ω)).mp htot
  letI : Nonempty (GeometricIndex S r bstar) := ⟨geometricTag S r bstar (x.site ω₀)⟩
  obtain ⟨encode, decode, hcode⟩ := FiniteCut.exists_relative_localizer_code
    102487 (by decide) (fun a => geometricApertureMenu S r bstar (D a))
    (fun a => geometricApertureMenu_card S r bstar (D a))
  have hbase' : ∀ O a, 0 < x.physicalTable O a → bstar ≤ (D a).b :=
    FiniteObservations.table_property_of_support x.nonneg x.site x.label
      (fun _ a => bstar ≤ (D a).b) hbase
  have hgeo (ω : Ω) (hω : 0 < x.probability ω) :
      decode (x.label ω) (encode (x.label ω) (geometricTag S r bstar (x.site ω))) =
        geometricTag S r bstar (x.site ω) := by
    apply hcode
    have hp : 0 < x.physicalTable (x.site ω) (x.label ω) :=
      fiber_mass_pos x.probability x.nonneg (fun v => (x.site v, x.label v)) ω hω
    exact geometricTag_mem_menu hS hr hrt x.physicalTable D x.physical_endpointLaw hbase'
      (x.site ω) (x.label ω) hp.ne'
  have hamb := conditional_current_tag_le_of_relative_code x.probability x.nonneg x.total
    (fun ω => geometricTag S r bstar (x.site ω))
    (fun ω => W.win (geometricTag S r bstar (x.site ω))
      (geometricSite S r bstar (geometricTag S r bstar (x.site ω)) (x.site ω))) x.label
    (fun ω => encode (x.label ω) (geometricTag S r bstar (x.site ω))) decode hgeo
  let Tag := Fin 4 × (Bool × Bool)
  let et := Fintype.equivFin Tag
  have htag : Fintype.card Tag = 16 := by dsimp only [Tag]; norm_num
  let code := fun (j : GeometricIndex S r bstar × Fin q) (ω : Ω) =>
    et (R.equivalence j.1 (R.label j.1 ω)).2
  let decode' := fun (j : GeometricIndex S r bstar × Fin q) (a : Fin k)
    (t : Fin (Fintype.card Tag)) => (R.equivalence j.1).symm (a, et.symm t)
  have hs := frozenScore_current_local_scores_le
    (fun j : GeometricIndex S r bstar × Fin q => Fin (F.localSystem j.1).m)
    (fun j : GeometricIndex S r bstar × Fin q => Fin (R.labels j.1))
    x.probability x.nonneg x.total (F.jointWinnerTag x W.win) W.laws W.nonneg W.total
    (by
      intro ω j
      by_cases hj : F.jointWinnerTag x W.win ω = j
      · simpa only [if_pos hj] using W.joint ω j
      · simpa only [if_neg hj] using W.joint ω j)
    x.site x.label (fun j ω => geometricSite S r bstar j.1 (x.site ω))
    (fun j => R.label j.1) (fun j => fiberObservation (geometricTag S r bstar) j.1)
    (fun ω _ => geometricSite_recover S r bstar _ (x.site ω) rfl)
    code decode' (fun ω _ => by
      dsimp only [decode', code]
      rw [et.symm_apply_apply, ← R.parent (F.jointWinnerTag x W.win ω).1 ω]
      exact (R.equivalence _).symm_apply_apply _)
    S.mass (fun j => (winningSystem (F.localSystem j.1) (prep j.1) j.2).mass)
    (fun a => apWeight γ (D a).b (D a).a)
    (fun j a => apWeight γ (R.aperture j.1 a).b (R.aperture j.1 a).a)
    (ell := S.ℓ) (C := 16 * (q : ℝ) ^ 2) (c := 2 * bstar)
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS).le
    (by positivity) (fun ω hω => ⟨(x.support ω hω).2.2, W.mass ω hω⟩)
    (fun ω _ => by
      have hh := R.shape (F.jointWinnerTag x W.win ω).1
        (R.label (F.jointWinnerTag x W.win ω).1 ω)
      rw [R.parent] at hh
      rw [hh.1, hh.2.1, apWeight_sub_isotropic]
      linarith) (by simpa only [Fintype.card_fin, jointWinnerTag] using hamb)
  rw [htag] at hs
  change x.score γ ≤
    entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) +
      (∑ j, fiberMass x.probability (F.jointWinnerTag x W.win) j *
        (winningSystem (F.localSystem j.1) (prep j.1) j.2).scoreNat γ
          (FiniteObservations.table (W.laws j)
            (fun ω => geometricSite S r bstar j.1 (x.site ω)) (R.label j.1))
          (R.aperture j.1)) +
      (3 / 2 : ℝ) * Real.log (16 * (q : ℝ) ^ 2) +
      (S.ℓ / 2) * (2 * bstar) +
      (1 / 2 : ℝ) * (Real.log (102487 : ℕ) + Real.log q + Real.log (16 : ℕ)) at hs
  norm_num only [Nat.cast_ofNat] at hs
  change x.score γ ≤ _ at hs
  change x.score γ ≤ _
  linarith only [hs]

end CurrentWinnerData

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
