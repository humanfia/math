import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedOutgoing
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedErrors

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin q}

/-- Return the actual canonical exact isotropic next test, keeping both
its physical deficit and the prepared population's geometric credit.
Cap and common-level events are properties of the current law's support. -/
theorem exists_prepared_isotropic_continuation (W : F.CurrentWinnerData x R prep)
    {γ β ξ err K ν ζ h R' : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r 0,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r 0 × Fin q) → Fin nm × Fin ng)
    (hS : S.InClass B) (hC : 0 < C) (hq : 0 < q)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ) (hroot : S.RootBoundedS γ K)
    (hrt : r ≤ S.HP) (hd : S.t - r = 2 * h) (hR' : 0 ≤ R')
    (shift : GeometricIndex S r 0 → Fin 16) (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (lev : GeometricIndex S r 0 × Fin q → ℕ) (b : ℕ)
    (hprepared : ∀ j, 0 < W.currentProb j → W.retained j =
      F.preparedSubclass R' shift off j.1 ((M j.1).whole (tag j)) (lev j) b)
    (hrel : (W.composition M tag K).IsRel γ B' Bₑ (S.t - r) 0 err)
    (hlocal : ∀ a, 0 < (W.composition M tag K).p a →
      ((W.composition M tag K).loc a).nscore γ ≤
        ((W.composition M tag K).loc a).rootBound + (β + ν) * (S.t - r))
    (hcap : ∀ a, 0 < (W.composition M tag K).p a →
      (W.composition M tag K).g a ≤ S.HP - r + ζ)
    (hisoerr : ((3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
      (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧ PacketSystem.SameInput S U.system ∧
      U.system.t = r ∧ U.rootBound = K ∧
      (∀ O a, 0 < U.law O a →
        (U.aperture a).b = (S.HP - r) / 2 ∧ (U.aperture a).a = (S.HP - r) / 2) ∧
      U.deficit γ β ≤ (x.toTest K).deficit γ β + ν * (S.t - r) + 3 * err + ζ / 2 ∧
      IsotropicGeometricCredit U ((b : ℝ) * Real.log 2 / S.ℓ) (Real.log 2 / S.ℓ) h
        (64 * (2 * R' + 1)) := by
  classical
  let ret := fun j : GeometricIndex S r 0 × Fin q =>
    F.preparedSubclass R' shift off j.1 ((M j.1).whole (tag j)) (lev j) b
  have hret (j : GeometricIndex S r 0 × Fin q) : ret j ⊆ (M j.1).whole (tag j) :=
    Finset.filter_subset _ _
  have hne (j) (hj : 0 < W.currentProb j) : (ret j).Nonempty := by
    exact (congrArg Finset.Nonempty (hprepared j hj)).mp (W.retained_nonempty j hj)
  obtain ⟨N, p, ap, hp, hrow, hshape, hscore⟩ := W.exists_current_isotropic_rows
    hS hC color hrt hq M tag ret hret hne
  let U : ScoreTest := ⟨F.earlierSystem color, K, N, p, ap⟩
  have hU : U.Valid Bₑ γ := ⟨hearlier,
    (PacketSystem.rootBoundedS_of_sameInput (F.earlierSystem_sameInput color)).mpr hroot, hp⟩
  have hsame : PacketSystem.SameInput S U.system := F.earlierSystem_sameInput color
  have hπ (j : GeometricIndex S r 0 × Fin q) : 0 ≤ W.currentProb j := by
    unfold currentProb fiberMass
    apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact x.nonneg ω
    · exact le_rfl
  have hvalues : (∑ j, W.currentProb j * W.isotropicEarlierValue M tag ret j) =
      ∑ j, W.currentProb j * W.isotropicEarlierValue M tag W.retained j := by
    apply Finset.sum_congr rfl
    intro j _
    rcases (hπ j).eq_or_lt with hj | hj
    · simp only [← hj, zero_mul]
    · have he : ret j = W.retained j := (hprepared j hj).symm
      unfold isotropicEarlierValue
      rw [he]
  rw [hvalues] at hscore
  have hlow := W.normalized_earlier_comparison (γ := γ) hS _ hsame
    (W.isotropic_value_formula M tag K hS) (by
      change _ ≤ (F.earlierSystem color).scoreNat γ p ap + _
      linarith only [hscore]) hisoerr
  let A := W.composition M tag K
  have hloc (a) (ha : 0 < A.p a) :
      (A.loc a).nscore γ ≤ A.A a + (β + ν) * (S.t - r) + err := by
    have hh := hlocal a ha
    have hr := (hrel.1.2.2.1 a ha).2.2.2.2.2.2
    linarith only [hh, hr]
  have hP := A.nscore_le_Kstar_sub hrel.1 hloc
  have hmean := A.Kstar_sub_retention_le_isotropic hrel.1 (fun a ha => by
    have hh := hcap a ha
    change A.g a ≤ S.HP - (S.t - (S.t - r)) + ζ
    convert hh using 1 <;> ring)
  have hdef : U.deficit γ β ≤ (x.toTest K).deficit γ β +
      ν * (S.t - r) + 3 * err + ζ / 2 := by
    have hrid : S.t - (S.t - r) = r := by ring
    change A.Hloc + (∑ a, A.p a * (Real.log (A.N a) / S.ℓ +
      (3 / 2 : ℝ) * (Real.log (A.m a) / S.ℓ) + (S.HP - r) / 2)) - err ≤ U.nscore γ at hlow
    change A.Kstar 0 - (∑ a, A.p a * A.d1 a) ≤
      A.Hloc + (∑ a, A.p a * (Real.log (A.N a) / S.ℓ +
        (3 / 2 : ℝ) * (Real.log (A.m a) / S.ℓ) +
          (S.HP - (S.t - (S.t - r))) / 2)) + ζ / 2 at hmean
    rw [hrid] at hmean
    unfold ScoreTest.deficit
    change K + β * r - U.nscore γ ≤ K + β * S.t - (x.toTest K).nscore γ +
      ν * (S.t - r) + 3 * err + ζ / 2
    nlinarith only [hP, hmean, hlow]
  refine ⟨U, hU, hsame, rfl, rfl, hshape, hdef, ?_⟩
  exact F.prepared_isotropic_row_credit hS hd hR' color hearlier hroot shift off
    W.currentProb hπ (fun j => (M j.1).whole (tag j)) lev b p ap hp hrow

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
