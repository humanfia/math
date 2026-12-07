import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierPhysicalCoordinates
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.FiberRatioCoarsening
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalComponent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

theorem currentProb_nonneg (j : GeometricIndex S r bstar × Fin q) : 0 ≤ W.currentProb j := by
  unfold currentProb fiberMass
  exact Finset.sum_nonneg (fun ω _ => by split_ifs; exact x.nonneg ω; exact le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The prechosen assigned query frames give the literal outgoing angle
condition on the actual earlier rows. -/
theorem assigned_outgoing_angle (hS : S.InClass B) (hr : 0 ≤ r)
    {h Cb : ℝ} (ht : S.t = r + 2 * h) (jout : Fin 16)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (G : ∀ j, (M j).AssignedGeometry)
    {N : ℕ} (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ) (A : Fin N → Aperture)
    (hmeta : ∀ O a, 0 < p O a → ∃ (geo : GeometricIndex S r bstar)
      (i : Fin (F.localSystem geo).n) (z : Fin q),
      F.earlierRoot O = ⟨geo, i⟩ ∧ 0 < W.currentProb (geo, z) ∧
      i ∈ W.retained (geo, z) ∧ (A a).U = ((G geo).aperture ((G geo).assignment i)).U)
    (halign : ∀ j, 0 < W.currentProb j → ∀ i ∈ W.retained j,
      |((G j.1).normal i /
        predict (F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i)).im| ≤ Cb * S.ε ^ h) :
    ∀ O a, 0 < p O a →
      |(apertureFrame (A a) /
        predict (Chain.siteKey (F.earlierSystem color) Cb h jout O)).im| ≤ Cb * S.ε ^ h := by
  intro O a hOa
  obtain ⟨geo, i, z, hroot, hj, hi, hU⟩ := hmeta O a hOa
  have hOi : F.earlierSite geo i = O := by
    exact (congrArg (fun w : F.EarlierIndex => F.earlierSite w.1 w.2) hroot.symm).trans
      (F.earlierSite_earlierRoot O)
  rw [apertureFrame_eq_of_U hU]
  change |((G geo).normal i / predict (Chain.siteKey (F.earlierSystem color) Cb h jout O)).im| ≤ _
  rw [← hOi, ← F.physicalSourceKey_siteKey hS hr ht Cb jout color geo i]
  exact halign (geo, z) hj i hi

set_option backward.isDefEq.respectTransparency false in
/-- The actual earlier row mixture carries outgoing geometric credit.
Only positive current classes need a count bound; zero-weight classes
are removed from the mixture without changing a physical row. -/
theorem has_geometric_credit_of_current_rows
    (hS : S.InClass B) (hr : 0 ≤ r) {h Cb kout η γ K : ℝ}
    (ht : S.t = r + 2 * h) (hCb : 1 ≤ Cb) (hη : 0 ≤ η) (jout : Fin 16)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ) (hn : ∀ p, ‖predict p‖ = 1)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    {N : ℕ} (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ) (A : Fin N → Aperture)
    {Bₑ : ClassBounds}
    (hvalid : (⟨F.earlierSystem color, K, N, p, A⟩ : ScoreTest).Valid Bₑ γ)
    (hrow : ∀ O, (∑ a, p O a) = ∑ z, W.currentProb ((F.earlierRoot O).1, z) *
      (if (F.earlierRoot O).2 ∈ W.retained ((F.earlierRoot O).1, z) then
        1 / ((W.retained ((F.earlierRoot O).1, z)).card : ℝ) else 0))
    (hangle : ∀ O a, 0 < p O a →
      |(apertureFrame (A a) /
        predict (Chain.siteKey (F.earlierSystem color) Cb h jout O)).im| ≤ Cb * S.ε ^ h)
    (hclass : ∀ j, 0 < W.currentProb j → ∀ key w,
      (((W.retained j).filter (fun i =>
        F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i = key ∧
        F.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict j.1 i = w)).card : ℝ) ≤
        S.ε ^ (kout - η) * (((W.retained j).filter (fun i =>
          F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i = key)).card : ℝ)) :
    Chain.HasGeometricCredit (⟨F.earlierSystem color, K, N, p, A⟩ : ScoreTest) kout η h Cb := by
  let cls := fun j : GeometricIndex S r bstar × Fin q =>
    if 0 < W.currentProb j then F.earlierPreparedClass prep j else ∅
  let weight := fun j : GeometricIndex S r bstar × Fin q =>
    W.currentProb j / ((F.earlierPreparedClass prep j).card : ℝ)
  apply Chain.hasGeometricCredit_of_rows_grid hvalid hCb hη jout predict hn hangle
    weight (fun j => div_nonneg (W.currentProb_nonneg j) (Nat.cast_nonneg _)) cls
  · intro O
    rw [W.earlier_row_mixture p hrow O]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < W.currentProb j
    · dsimp only [cls, weight]
      simp only [if_pos hj]
      by_cases hm : O ∈ F.earlierPreparedClass prep j
      · simp only [if_pos hm, mul_one, one_mul, div_eq_mul_inv]
      · simp only [if_neg hm, mul_zero]
    · have hz : W.currentProb j = 0 := le_antisymm (not_lt.mp hj) (W.currentProb_nonneg j)
      simp only [weight, hz, zero_mul, zero_div]
  · intro j key w
    by_cases hj : 0 < W.currentProb j
    · dsimp only [cls]
      simp only [if_pos hj]
      change (((((W.retained j).image (F.earlierSite j.1)).filter _).card : ℝ)) ≤ _
      apply FiniteCut.fiber_ratio_image (W.retained j) (F.earlierSite j.1)
        (F.earlierSite_injective j.1)
        (F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1)
        (Chain.siteKey (F.earlierSystem color) Cb h jout)
        (F.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict j.1)
        (fun O => Chain.normalBin (predict (Chain.siteKey (F.earlierSystem color) Cb h jout O))
          ((F.earlierSystem color).ε ^ (((F.earlierSystem color).HP - (F.earlierSystem color).t) / 2))
          ((F.earlierSystem color).W O))
        (fun i _ => (F.physicalSourceKey_siteKey hS hr ht Cb jout color j.1 i).symm)
        (fun i _ => (F.physicalSourceFine_siteKey hS hr ht Cb jout predict color j.1 i).symm)
        (hclass j hj) key w
    · simp only [cls, if_neg hj, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
        le_refl]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
