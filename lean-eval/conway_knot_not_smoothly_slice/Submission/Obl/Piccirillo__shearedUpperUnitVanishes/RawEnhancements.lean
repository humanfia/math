-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawEnhancements.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.FrozenWord
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawWord

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle Matrix
open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Submission.Obl.Piccirillo__leeKnotHomologyDimension
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteState Pattern.finiteInside ColorBundle.finiteGen
  ColorBundle.fiberFinite packetCircleFintype

/-- The geometric identifications at closure, before choosing standard or
character labels. -/
structure CircleChart {B : Type} (P : Pattern B) (b : KnotBraid) where
  states : P.State ≃ Resolution b
  circles : ∀ s, P.Inside s ≃ Circle (states s)

namespace CircleChart
variable {B : Type} {P : Pattern B} {b : KnotBraid} (K : CircleChart P b)

def labels (s : P.State) : (P.Inside s → Bool) ≃ (Circle (K.states s) → Bool) :=
  (K.circles s).arrowCongr (Equiv.refl Bool)

def enhance : P.bundle.Gen ≃ Enhancement b := Equiv.sigmaCongr K.states K.labels

theorem resolve (i : P.bundle.Gen) : (K.enhance i).1 = K.states i.1 := rfl

theorem label_at (s : P.State) (x : P.Inside s → Bool) (i : P.Inside s) :
    (K.enhance ⟨s,x⟩).2 (K.circles s i) = x i := by
  change x ((K.circles s).symm (K.circles s i)) = _
  rw [Equiv.symm_apply_apply]

private theorem frozen_same (s : Resolution b) (y x : Circle s → Bool) :
    characters b ⟨s,y⟩ ⟨s,x⟩ = tensorCoeff x y := by
  unfold characters
  exact Matrix.blockDiagonal'_apply_eq (fun t : Resolution b => Fourier.basis (Circle t)) s y x

private theorem frozen_diff {s t : Resolution b} (h : s ≠ t) (y : Circle s → Bool) (x : Circle t → Bool) :
    characters b ⟨s,y⟩ ⟨t,x⟩ = 0 := by
  unfold characters
  exact Matrix.blockDiagonal'_apply_ne (fun t : Resolution b => Fourier.basis (Circle t)) y x h

/-- Tensor character coefficients are unchanged by renaming circles. -/
theorem coefficient (z a : P.bundle.Gen) : P.coefficient z a = characters b (K.enhance z) (K.enhance a) := by
  obtain ⟨s,y⟩ := z
  obtain ⟨t,x⟩ := a
  by_cases h : s = t
  · subst t
    rw [P.coefficient_same]
    change _ = characters b ⟨K.states s,K.labels s y⟩ ⟨K.states s,K.labels s x⟩
    rw [frozen_same]
    unfold tensorCoeff
    refine Eq.trans ?_ ((K.circles s).prod_comp (fun i => eigenCoeff (K.labels s x i) (K.labels s y i)))
    apply Finset.prod_congr rfl
    intro i _
    change eigenCoeff (x i) (y i) =
      eigenCoeff (x ((K.circles s).symm (K.circles s i))) (y ((K.circles s).symm (K.circles s i)))
    simp
  · rw [P.coefficient_diff h]
    exact (frozen_diff (mt K.states.injective.eq_iff.mp h) _ _).symm

variable [IsEmpty B] (φ : B → Bool)

/-- Closing has one external coloring and every generator is admissible. -/
def closedIndex : P.bundle.Fiber φ ≃ Enhancement b :=
  (Equiv.subtypeUnivEquiv (fun (_ : P.bundle.Gen) i => isEmptyElim i)).trans K.enhance

theorem characters_closed :
    P.characters φ = (characters b).submatrix (K.closedIndex φ) (K.closedIndex φ) := by
  ext z a
  exact K.coefficient z.val a.val

theorem unit_closed (s : P.State) (h : K.states s = (allUnit b).1)
    (u : P.bundle.Fiber φ) :
    K.closedIndex φ u = allUnit b ↔ u.val = P.unitGen s := by
  have hu : K.enhance (P.unitGen s) = allUnit b := by
    change (⟨K.states s,fun _ => false⟩ : Enhancement b) = ⟨(allUnit b).1,fun _ => false⟩
    exact congrArg (fun t : Resolution b => (⟨t,fun _ => false⟩ : Enhancement b)) h
  change K.enhance u.val = allUnit b ↔ _
  rw [← hu, K.enhance.injective.eq_iff]

end CircleChart
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
