import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalFloorAt
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentEarlierDeficit
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentEarlierFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Hbar Cb u Cn : ℝ} {nm ng : ℕ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (G : ∀ j, (M j).AssignedGeometry)
  (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
  (coding : F.SourceCoding Cn Cb u jout shift off)
  (predict : ℝ × (Fin 4 → ℤ) → ℂ) (h : ℝ)
  (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified native assigned earlier test, including its actual
current-J marginal, both assigned depths, physical floor and deficit. -/
theorem exists_prepared_assigned_earlier (hS : S.InClass B) (hB' : B'.Valid)
    (hC : 0 < C) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hsmall : S.ε < currentEarlierFloorPrecision B' hB' floorPower C)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ)
    {K β err : ℝ} (hroot : S.RootBoundedS γ K)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound))
    (hqbound : (Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)) : ℝ) ≤ S.ε ^ (-(1 : ℝ)))
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω)) :
    let prep := F.preparedPartition M (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound
    let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
      (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
    (W.composition M tag K).IsBase γ B' (S.t - r) bstar err →
    (W.composition M tag K).Kstar bstar ≤ K + β * r + 2 * err →
    (∀ a, 0 < (W.composition M tag K).p a →
      ((W.composition M tag K).loc a).nscore γ ≤
        ((W.composition M tag K).loc a).rootBound + β * (S.t - r) + err) →
    (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log (Fintype.card
        (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
          (FiniteCut.CodedAssignedDepthMark Hbar ξ)))) / S.ℓ ≤ err →
    ∃ (N : ℕ) (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ) (A : Fin N → Aperture),
      let U : ScoreTest := ⟨F.earlierSystem color, K, N, p, A⟩
      U.Valid Bₑ γ ∧ U.deficit γ β ≤
        (3 / 2 : ℝ) * ((x.toTest K).deficit γ β + 5 * err) - err ∧
      U.HasOutputFloorAt (floorPower + 2 * B'.Hhi + ξ + 4) ∧
      (∀ j, Submission.Lib.BR3PacketFinite.Information.fiberMass
        (fun O => ∑ a, p O a) (F.earlierPreparedTag prep) j = W.currentProb j) ∧
      (∀ O a, 0 < p O a →
        (A a).b = bstar + (((F.preparedCodedMark (F.earlierPreparedTag prep O)).2.1.1.val : ℝ) * ξ) ∧
        (A a).a = bstar + (((F.preparedCodedMark (F.earlierPreparedTag prep O)).2.1.2.val : ℝ) * ξ)) := by
  dsimp only
  intro hbase hbefore hlocal hcost
  let mark := F.codedAssignedMarks M G hHbar hξ coding predict h
  let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
    (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
  let prep := F.preparedPartition M mark (F.nativeSourceCoarse Cn shift off)
    (F.physicalSourceFine Cb u jout predict) bound
  let q := Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
    (FiniteCut.CodedAssignedDepthMark Hbar ξ))
  have hq : 0 < q := by
    obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun ω _ => x.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, x.probability ω by rw [x.total]; norm_num)
    let geo := geometricTag S r bstar (x.site ω)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (W.win geo (geometricSite S r bstar geo (x.site ω))).isLt
  have hsub := F.prepared_retained_subset M mark (F.nativeSourceCoarse Cn shift off)
    (F.physicalSourceFine Cb u jout predict) bound W
  obtain ⟨N, p, A, hp, hrow, hmeta, hraw⟩ := W.exists_current_assigned_earlier_law hS hC
    color hr hb hq M G tag W.retained hsub (fun j hj => W.retained_nonempty j hj)
  let U : ScoreTest := ⟨F.earlierSystem color, K, N, p, A⟩
  have hsame : PacketSystem.SameInput S U.system := F.earlierSystem_sameInput color
  have hvalid : U.Valid Bₑ γ :=
    ⟨hearlier, (PacketSystem.rootBoundedS_of_sameInput hsame).mpr hroot, hp⟩
  have hdef := W.retained_earlier_deficit_bound M tag K hS hsub hbase hbefore hlocal
    hsame rfl rfl hraw hcost
  have hrows := W.assigned_earlier_rows_floor hS hB' hsmall color M tag hsub hqbound hfloor p
    (fun O a hOa => by
      obtain ⟨geo, i, z, hroot, hj, hi, _⟩ := hmeta O a hOa
      exact ⟨geo, i, z, hroot, hj, hi⟩)
  refine ⟨N, p, A, hvalid, hdef, hrows, W.earlierPreparedTag_fiberMass p hrow, ?_⟩
  intro O a hOa
  obtain ⟨geo, i, z, hroot, hj, hi, hU, hbd, had⟩ := hmeta O a hOa
  have hOi : F.earlierSite geo i = O := by
    exact (congrArg (fun w : F.EarlierIndex => F.earlierSite w.1 w.2) hroot.symm).trans
      (F.earlierSite_earlierRoot O)
  have htag : F.earlierPreparedTag prep O = (geo, z) := by
    apply (F.mem_earlierPreparedClass prep O (geo, z)).mp
    exact Finset.mem_image.mpr ⟨i, hi, hOi⟩
  have hd := F.prepared_coded_depths M G hHbar hξ coding predict h bound W (geo, z) i hi
  rw [htag, hbd, had, hd.2.1, hd.2.2.1]
  exact ⟨rfl, rfl⟩

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
