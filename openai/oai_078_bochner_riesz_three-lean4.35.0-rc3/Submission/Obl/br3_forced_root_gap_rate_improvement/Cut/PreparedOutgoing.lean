import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedPhysicalCredit
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentOutgoingCredit
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentEarlierDeficit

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
/-- Build the actual earlier original-input test and its outgoing
geometric credit after selecting high-count, aligned current classes.
Both the score and physical row law use the same current class weights. -/
theorem exists_prepared_outgoing (hS : S.InClass B) (hC : 0 < C)
    (hr : 0 ≤ r) (hb : 0 ≤ bstar) (ht : S.t = r + 2 * h)
    (hCb : 1 ≤ Cb) (hn : ∀ p, ‖predict p‖ = 1)
    (hu : u = (S.HP - S.t) / 2)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ)
    {K β err kout η : ℝ} (hroot : S.RootBoundedS γ K) (hη : 0 ≤ η)
    (hlog : Real.log 2 / S.ℓ ≤ η)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound)) :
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
    (∀ j, 0 < W.currentProb j → (F.preparedCodedMark j).2.2 = false) →
    (∀ j, 0 < W.currentProb j → kout ≤
      ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
        (Real.log 2 / S.ℓ)) →
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧ PacketSystem.SameInput S U.system ∧
      U.system.t = r ∧ U.rootBound = K ∧
      U.deficit γ β ≤ (3 / 2 : ℝ) * ((x.toTest K).deficit γ β + 5 * err) - err ∧
      Chain.HasGeometricCredit U kout η h Cb := by

  subst u
  dsimp only
  intro hbase hbefore hlocal hcost hnear hcount
  let mark := F.codedAssignedMarks M G hHbar hξ coding predict h
  let tag := fun z : F.CodedPreparedIndex nm ng Hbar ξ =>
    (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) z).1.1
  let prep := F.preparedPartition M mark (F.nativeSourceCoarse Cn shift off)
    (F.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict) bound
  let q := Fintype.card (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
    (FiniteCut.CodedAssignedDepthMark Hbar ξ))
  have hq : 0 < q := by
    obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun ω _ => x.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, x.probability ω by rw [x.total]; norm_num)
    let geo := geometricTag S r bstar (x.site ω)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (W.win geo (geometricSite S r bstar geo (x.site ω))).isLt
  have hsub := F.prepared_retained_subset M mark (F.nativeSourceCoarse Cn shift off)
    (F.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict) bound W
  obtain ⟨N, p, A, hp, hrow, hmeta, hraw⟩ := W.exists_current_assigned_earlier_law hS hC
    color hr hb hq M G tag W.retained hsub (fun j hj => W.retained_nonempty j hj)
  let U : ScoreTest := ⟨F.earlierSystem color, K, N, p, A⟩
  have hsame : PacketSystem.SameInput S U.system := F.earlierSystem_sameInput color
  have hvalid : U.Valid Bₑ γ :=
    ⟨hearlier, (PacketSystem.rootBoundedS_of_sameInput hsame).mpr hroot, hp⟩
  have hdef := W.retained_earlier_deficit_bound M tag K hS hsub hbase hbefore hlocal
    hsame rfl rfl hraw hcost
  have halign : ∀ j, 0 < W.currentProb j → ∀ i ∈ W.retained j,
      |((G j.1).normal i /
        predict (F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i)).im| ≤ Cb * S.ε ^ h := by
    intro j hj i hi
    have hf := (F.prepared_coded_depths M G hHbar hξ coding predict h bound W j i hi).2.2.2
    rw [hnear j hj] at hf
    have hh' : |((G j.1).normal i / predict (F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i)).im| < S.ε ^ h := by
      by_contra hn'
      exact Bool.false_ne_true (hf.mpr (not_lt.mp hn'))
    have hpow := Real.rpow_pos_of_pos hS.1 h
    nlinarith only [hh', hCb, hpow]
  have hangle := W.assigned_outgoing_angle hS hr ht jout predict color M G p A
    (fun O a hOa => by
      obtain ⟨geo, i, z, hroot, hj, hi, hU, _, _⟩ := hmeta O a hOa
      exact ⟨geo, i, z, hroot, hj, hi, hU⟩) halign
  have hclass : ∀ j, 0 < W.currentProb j → ∀ key w,
      (((W.retained j).filter (fun i =>
        F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i = key ∧
        F.physicalSourceFine Cb ((S.HP - S.t) / 2) jout predict j.1 i = w)).card : ℝ) ≤
        S.ε ^ (kout - η) * (((W.retained j).filter (fun i =>
          F.physicalSourceKey Cb ((S.HP - S.t) / 2) jout j.1 i = key)).card : ℝ) := by
    intro j hj key w
    have hc := F.prepared_physical_class_credit M coding predict mark Prod.fst
      (fun geo i => rfl) bound hS W j key w
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le
    have hco := hcount j hj
    nlinarith only [hco, hlog]
  refine ⟨U, hvalid, hsame, rfl, rfl, hdef, ?_⟩
  exact W.has_geometric_credit_of_current_rows hS hr ht hCb hη jout predict hn
    color p A hvalid hrow hangle hclass

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
