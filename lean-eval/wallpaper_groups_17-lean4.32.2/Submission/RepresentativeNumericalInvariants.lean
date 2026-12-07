import Submission.FixedPointCounts

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Number of distinct linear parts occurring in a Euclidean subgroup. -/
noncomputable def linearPartCount
    {d : ℕ} (G : Subgroup (EuclideanIsom d)) : ℕ :=
  Nat.card (linearParts G)

/-- Affine conjugacy preserves the number of occurring linear parts. -/
theorem AffinelyEquivalent.linearPartCount_eq
    {d : ℕ} {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    linearPartCount G = linearPartCount H := by
  rcases h with ⟨φ, hφ⟩
  exact Nat.card_congr (affineConjugacyLinearPartsEquiv φ hφ)

/-- Order of the displayed finite point group attached to a catalogue row. -/
def WallpaperCode.pointGroupOrder : WallpaperCode → ℕ
  | .p1 => 1
  | .p2 => 2
  | .p3 => 3
  | .p4 => 4
  | .p6 => 6
  | .pm | .pg | .cm => 2
  | .pmm | .pmg | .pgg | .cmm => 4
  | .p3m1 | .p31m => 6
  | .p4m | .p4g => 8
  | .p6m => 12

/-- Fixed-point-lift count of the explicit representative attached to a row. -/
def WallpaperCode.fixedPointOrder : WallpaperCode → ℕ
  | .p1 => 1
  | .p2 => 2
  | .p3 => 3
  | .p4 => 4
  | .p6 => 6
  | .pm => 2
  | .pg => 1
  | .cm => 2
  | .pmm => 4
  | .pmg => 3
  | .pgg => 2
  | .cmm => 4
  | .p3m1 | .p31m => 6
  | .p4m => 8
  | .p4g => 6
  | .p6m => 12

/-- The intrinsic linear-part count of each representative is its displayed point-group order. -/
theorem WallpaperCode.linearPartCount_representative
    (code : WallpaperCode) :
    linearPartCount code.representative.1 = code.pointGroupOrder := by
  cases code
  <;> simp only [WallpaperCode.representative,
    WallpaperCode.realization, WallpaperCode.pointGroupOrder,
    linearPartCount]
  all_goals
    first
    | exact (Nat.card_congr
        cyclicOneRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        cyclicTwoRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        cyclicThreeRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        cyclicFourRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        cyclicSixRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        dihedralOneSplitZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        pgRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        dihedralOneNonsplitZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        dihedralTwoSplitZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        pmgRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        pggRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        dihedralTwoNonsplitZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp)
    | exact (Nat.card_congr
        dihedralThreeEvenZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        dihedralThreeOddZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        dihedralFourZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        p4gRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])
    | exact (Nat.card_congr
        dihedralSixZeroRealization.pointGroupEquivLinearParts).symm.trans
          (by simp [DihedralGroup.card])

private theorem fixedPointLiftCount_zeroCocycle
    {P : Type*} [Group P]
    (R : EuclideanCocycleRealization P)
    (hzero : ∀ A : P, R.cocycle A = 0) :
    fixedPointLiftCount R.extensionSubgroup = Nat.card P :=
  R.fixedPointLiftCount_extensionSubgroup_eq_natCard_of_cocycle_eq_zero hzero

/-- The fixed-point-lift count of every explicit representative is the tabulated value. -/
theorem WallpaperCode.fixedPointLiftCount_representative
    (code : WallpaperCode) :
    fixedPointLiftCount code.representative.1 =
      code.fixedPointOrder := by
  cases code
  <;> simp only [WallpaperCode.representative,
    WallpaperCode.realization,
    EuclideanCocycleRealization.crystallographicGroup,
    WallpaperCode.fixedPointOrder]
  · exact
      (fixedPointLiftCount_zeroCocycle cyclicOneRealization
        (fun _ => rfl)).trans (by simp)
  · exact
      (fixedPointLiftCount_zeroCocycle cyclicTwoRealization
        (fun _ => rfl)).trans (by simp)
  · exact
      (fixedPointLiftCount_zeroCocycle cyclicThreeRealization
        (fun _ => rfl)).trans (by simp)
  · exact
      (fixedPointLiftCount_zeroCocycle cyclicFourRealization
        (fun _ => rfl)).trans (by simp)
  · exact
      (fixedPointLiftCount_zeroCocycle cyclicSixRealization
        (fun _ => rfl)).trans (by simp)
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralOneSplitZeroRealization
        (fun _ => rfl)).trans (by simp [DihedralGroup.card])
  · exact pgRealization_fixedPointLiftCount
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralOneNonsplitZeroRealization
        (fun _ => rfl)).trans (by simp [DihedralGroup.card])
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralTwoSplitZeroRealization
        (fun _ => rfl)).trans (by simp)
  · exact pmgRealization_fixedPointLiftCount
  · exact pggRealization_fixedPointLiftCount
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralTwoNonsplitZeroRealization
        (fun _ => rfl)).trans (by simp)
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralThreeEvenZeroRealization
        (fun _ => rfl)).trans (by simp [DihedralGroup.card])
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralThreeOddZeroRealization
        (fun _ => rfl)).trans (by simp [DihedralGroup.card])
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralFourZeroRealization
        (fun _ => rfl)).trans (by simp [DihedralGroup.card])
  · exact p4gRealization_fixedPointLiftCount
  · exact
      (fixedPointLiftCount_zeroCocycle
        dihedralSixZeroRealization
        (fun _ => rfl)).trans (by simp [DihedralGroup.card])

/-- Affine equivalence of representatives forces equality of both numerical invariants. -/
theorem WallpaperCode.numericalInvariants_eq_of_affinelyEquivalent
    {c d : WallpaperCode}
    (h : AffinelyEquivalent c.representative.1 d.representative.1) :
    c.pointGroupOrder = d.pointGroupOrder ∧
      c.fixedPointOrder = d.fixedPointOrder := by
  constructor
  · rw [← c.linearPartCount_representative,
      ← d.linearPartCount_representative]
    exact AffinelyEquivalent.linearPartCount_eq h
  · rw [← c.fixedPointLiftCount_representative,
      ← d.fixedPointLiftCount_representative]
    exact AffinelyEquivalent.fixedPointLiftCount_eq h

end

end Submission.Catalogue
