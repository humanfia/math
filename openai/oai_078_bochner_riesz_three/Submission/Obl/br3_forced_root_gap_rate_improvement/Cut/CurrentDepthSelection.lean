import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.AssignedDepthSelection
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentEarlierFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

section Precision

variable {γ β α κ h rmin ϑ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (htransport : PositiveTransport) (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3)
    (hh : 0 < h) (hrmin : 0 < rmin) (hϑ : 0 < ϑ)

noncomputable def depthSelectionTolerance : ℝ :=
  Classical.choose (assigned_depth_bad_mass_small.{0} hγ hγ1 hβ hG htransport
    hα hκ hκ3 hh hrmin hϑ)

theorem depthSelectionTolerance_pos :
    0 < depthSelectionTolerance hγ hγ1 hβ hG htransport hα hκ hκ3 hh hrmin hϑ :=
  (Classical.choose_spec (assigned_depth_bad_mass_small.{0} hγ hγ1 hβ hG htransport
    hα hκ hκ3 hh hrmin hϑ)).1

noncomputable def depthSelectionPrecision (B : ClassBounds) (hB : B.Valid) (power : ℝ) : ℝ :=
  Classical.choose ((Classical.choose_spec
    (assigned_depth_bad_mass_small.{0} hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hrmin hϑ)).2 B hB power)

theorem depthSelectionPrecision_pos (B : ClassBounds) (hB : B.Valid) (power : ℝ) :
    0 < depthSelectionPrecision hγ hγ1 hβ hG htransport hα hκ hκ3 hh hrmin hϑ B hB power :=
  (Classical.choose_spec ((Classical.choose_spec
    (assigned_depth_bad_mass_small.{0} hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hrmin hϑ)).2 B hB power)).1

end Precision

namespace Cut.GeometricCutFamily.CurrentWinnerData

open Submission.Lib.BR3PacketFinite.Information

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- Native occupied-floor boundary and root-gap selection on the exact
assigned earlier rows, transferred back to the current winner law. -/
theorem current_depth_bad_mass_small {γ β α κ h rmin ϑ power K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (htransport : PositiveTransport) (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3)
    (hh : 0 < h) (hrmin : 0 < rmin) (hϑ : 0 < ϑ)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds} (hBₑ : Bₑ.Valid)
    (hsmall : S.ε < depthSelectionPrecision hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hrmin hϑ Bₑ hBₑ power)
    (ht : S.t - r = 2 * h) (hr : rmin ≤ r - h / 2)
    (hearly : S.t ≤ min α (κ / 4))
    (hcan : K = PacketSystem.rootLevel S γ) (hgap : PacketSystem.RootGap S γ α κ)
    {N : ℕ} (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ) (A : Fin N → Aperture)
    (hvalid : (⟨F.earlierSystem color, K, N, p, A⟩ : ScoreTest).Valid Bₑ γ)
    (hfloor : (⟨F.earlierSystem color, K, N, p, A⟩ : ScoreTest).HasOutputFloorAt power)
    (hdef : (⟨F.earlierSystem color, K, N, p, A⟩ : ScoreTest).deficit γ β ≤
      depthSelectionTolerance hγ hγ1 hβ hG htransport hα hκ hκ3 hh hrmin hϑ)
    (db da : GeometricIndex S r bstar × Fin q → ℝ)
    (hmarg : ∀ j, fiberMass (fun O => ∑ a, p O a) (F.earlierPreparedTag prep) j = W.currentProb j)
    (hdepth : ∀ O a, 0 < p O a →
      (A a).b = bstar + db (F.earlierPreparedTag prep O) ∧
      (A a).a = bstar + da (F.earlierPreparedTag prep O)) :
    (∑ j, if da j < (S.HP - S.t) / 2 - bstar then W.currentProb j else 0) ≤ ϑ ∧
    (∑ j, if (S.HP - S.t) / 2 - bstar - α / 4 ≤ db j then W.currentProb j else 0) ≤ ϑ := by
  let U : ScoreTest := ⟨F.earlierSystem color, K, N, p, A⟩
  have hcanU : U.rootBound = PacketSystem.rootLevel U.system γ := by
    rw [PacketSystem.rootLevel_of_sameInput (F.earlierSystem_sameInput color) γ]
    exact hcan
  have H := (Classical.choose_spec ((Classical.choose_spec
    (assigned_depth_bad_mass_small.{0} hγ hγ1 hβ hG htransport
      hα hκ hκ3 hh hrmin hϑ)).2 Bₑ hBₑ power)).2 U hvalid hsmall
    hr (by
      change r + 2 * h ≤ _
      have heq : r + 2 * h = S.t := by linarith only [ht]
      rw [heq]
      exact hearly)
    hfloor hcanU (PacketSystem.rootGap_of_sameInput (F.earlierSystem_sameInput color) hgap) hdef
    (F.earlierPreparedTag prep) W.currentProb (fun j => bstar + db j) (fun j => bstar + da j)
    hmarg hdepth
  have htarget : (U.system.HP - (U.system.t + 2 * h)) / 2 = (S.HP - S.t) / 2 := by
    change (S.HP - (r + 2 * h)) / 2 = _
    linarith only [ht]
  rw [htarget] at H
  constructor
  · convert H.1 using 1
    apply Finset.sum_congr rfl
    intro j _
    have he : (da j < (S.HP - S.t) / 2 - bstar) ↔
        bstar + da j < (S.HP - S.t) / 2 := by constructor <;> intro hz <;> linarith only [hz]
    simp only [he]
  · convert H.2 using 1
    apply Finset.sum_congr rfl
    intro j _
    have he : ((S.HP - S.t) / 2 - bstar - α / 4 ≤ db j) ↔
        (S.HP - S.t) / 2 - α / 4 ≤ bstar + db j := by constructor <;> intro hz <;> linarith only [hz]
    simp only [he]

end Cut.GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement
