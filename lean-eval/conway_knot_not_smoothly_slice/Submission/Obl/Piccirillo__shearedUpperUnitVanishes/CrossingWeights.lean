-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CrossingWeights.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawWord
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointMatrix

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CrossingWeights

open ColorBundle DiskReplay DiskReplay.DiskValue
open Submission.Obl.Piccirillo__leeBoundariesAreCycles (scale)
open Matrix

def matching (neg bit : Bool) : ℕ := if bit = neg then 0x0123 else 0x1032

theorem resolve (c : DiskReplay.Crossing) (bit : Bool) : c.resolve bit = matching c.negative bit := rfl

theorem partner_quad : ∀ neg bit, (partner (n := 4) (matching neg bit)) =
    DiskWiring.quadMate (bit == neg) := by decide +kernel

private theorem diagonal_checked : ∀ neg bit (n : Fin 16),
    fits (matching neg bit) (labels 4 n.val) = true →
      monomial (labels 4 n.val) (matching neg bit) (matching neg bit) 0 = Weight.unit := by decide +kernel

private theorem saddle_checked : ∀ neg (n : Fin 16), let φ := labels 4 n.val
    fits (matching neg false) φ = true → fits (matching neg true) φ = true →
      monomial φ (matching neg false) (matching neg true) 0 =
        if φ 0 then ⟨1,0,1⟩ else ⟨1,1,0⟩ := by decide +kernel

theorem fits_of_valid {neg bit : Bool} {φ : Fin 4 → Bool} (hf : ColorBundle.Fits (DiskWiring.quadMate (bit == neg)) φ) :
    fits (matching neg bit) φ = true :=
  decide_eq_true (by rwa [partner_quad])

theorem diagonal {neg bit : Bool} {φ : Fin 4 → Bool} (hf : ColorBundle.Fits (DiskWiring.quadMate (bit == neg)) φ) :
    value φ (matching neg bit) (matching neg bit) 0 = 1 := by
  have h := diagonal_checked neg bit (mask φ)
  rw [labels_mask] at h
  exact (congrArg Weight.value (h (fits_of_valid hf))).trans Weight.value_unit

theorem saddle {neg : Bool} {φ : Fin 4 → Bool}
    (a : ColorBundle.Fits (DiskWiring.quadMate (false == neg)) φ)
    (z : ColorBundle.Fits (DiskWiring.quadMate (true == neg)) φ) :
    value φ (matching neg false) (matching neg true) 0 = 2 * scale (φ 0) := by
  have h := saddle_checked neg (mask φ)
  dsimp only at h
  rw [labels_mask] at h
  rw [value,h (fits_of_valid a) (fits_of_valid z)]
  cases hc : φ 0 <;> simp [Weight.value]

abbrev validBit (neg bit : Bool) (φ : Fin 4 → Bool) :=
  ColorBundle.Fits (DiskWiring.quadMate (bit == neg)) φ

noncomputable section
open scoped Classical

abbrev X (neg : Bool) := (RawWord.crossing neg).shape.bundle

def site (neg bit : Bool) : (X neg).Gen := ⟨bit,Empty.elim⟩

theorem site_of (neg : Bool) (x : (X neg).Gen) : site neg x.1 = x := by
  obtain ⟨b,l⟩ := x
  exact congrArg (Sigma.mk b) (Subsingleton.elim (α := Empty → Bool) _ _)

theorem same_bit (neg : Bool) {φ : Fin 4 → Bool} (y x : (X neg).Fiber φ) :
    y = x ↔ y.val.1 = x.val.1 := by
  refine ⟨fun h => congrArg (fun a : (X neg).Fiber φ => a.val.1) h,fun h => Subtype.ext ?_⟩
  exact (site_of neg y.val).symm.trans ((congrArg (site neg) h).trans (site_of neg x.val))

theorem identity (neg : Bool) (φ : Fin 4 → Bool) (y x : (X neg).Fiber φ) :
    ident (X neg) φ y x = if y.val.1 = x.val.1 then
      value φ (matching neg x.val.1) (matching neg y.val.1) 0 else 0 := by
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl,diagonal x.property]
    exact Matrix.one_apply_eq (α := ℂ) x
  · rw [ite_eq_right (mt (same_bit neg y x).mpr h)]
    exact Matrix.one_apply_ne (α := ℂ) h

theorem differential (neg : Bool) (φ : Fin 4 → Bool) (y x : (X neg).Fiber φ) :
    (RawWord.crossing neg).marked.D φ y x = if x.val.1 = false ∧ y.val.1 = true then
      value φ (matching neg x.val.1) (matching neg y.val.1) 0 else 0 := by
  change (RawWord.crossingLetter neg (y.val.1,φ)).value (RawWord.crossingLetter neg (x.val.1,φ)) = _
  simp only [RawWord.crossingLetter,Leaf.value,true_and]
  change (if x.val.1 = false ∧ y.val.1 = true then 2 * scale (φ 0) else 0) = _
  by_cases h : x.val.1 = false ∧ y.val.1 = true
  · simp only [ite_eq_left h]
    have hx : validBit neg x.val.1 φ := x.property
    have hy : validBit neg y.val.1 φ := y.property
    rw [h.1] at hx ⊢
    rw [h.2] at hy ⊢
    exact (saddle hx hy).symm
  · simp only [ite_eq_right h]

theorem unit_bit (neg : Bool) (x : (X neg).Gen) :
    x = (RawWord.crossing neg).shape.unitGen neg ↔ x.1 = neg := by
  apply Iff.intro (fun h => congrArg Sigma.fst h)
  intro h
  refine (site_of neg x).symm.trans ((congrArg (site neg) h).trans ?_)
  exact congrArg (Sigma.mk neg) (Subsingleton.elim (α := Empty → Bool) _ _)

theorem marked (neg : Bool) (φ : Fin 4 → Bool)
    (o : ((RawWord.crossing neg).shape.orientation neg).Fiber φ) (x : (X neg).Fiber φ) :
    (RawWord.crossing neg).marked.U φ o x = if x.val.1 = neg then
      value φ (matching neg x.val.1) (matching neg neg) 0 else 0 := by
  change ((if x.val = (RawWord.crossing neg).shape.unitGen neg then 1 else 0 : ℚ) : ℂ) = _
  rw [unit_bit]
  by_cases h : x.val.1 = neg
  · simp only [ite_eq_left h]
    rw [h,diagonal (bit := neg) o.property]
    norm_num
  · simp only [ite_eq_right h,Rat.cast_zero]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CrossingWeights
