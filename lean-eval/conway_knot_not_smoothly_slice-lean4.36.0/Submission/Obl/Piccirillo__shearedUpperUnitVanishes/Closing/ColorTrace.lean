-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ColorTrace.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Surface
import Submission.Obl.Piccirillo__leeBoundariesAreCycles.ColorCube

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Obl.Piccirillo__leeBoundariesAreCycles
noncomputable section

def eigenSign (c : Bool) : ℂ := if c then -1 else 1

/-- Total contribution of one fixed color on a connected closed surface.
The disk power is the sum of (half the number of ports minus one) over its
disks. The sign power counts their dots and all X labels at its two ends. -/
def colorTerm (c : Bool) (diskPower inputs outputs signPower : ℕ) : ℂ :=
  (2*scale c)^diskPower * ((2*scale c)⁻¹)^inputs *
    (scale c)^outputs * (eigenSign c)^signPower

theorem sum_connected_colors (k i o g d : ℕ) (ho : 0 < o)
    (he : k+2 = 2*g + i + o) :
    ∑ c : Bool, colorTerm c k i o d =
      if (g+o+d) % 2 = 1 then (2 : ℂ)^g else 0 := by
  let t := g + o - 1
  have ht : t+1 = g+o := by dsimp [t]; omega
  have hv : k + o = 2*t + i := by omega
  have h₂ : (2 : ℂ)^o ≠ 0 := pow_ne_zero _ (by norm_num)
  have mag : (2 : ℂ)^t / 2^o = 2^g/2 := by
    apply (div_eq_div_iff h₂ (by norm_num)).mpr
    rw [← pow_succ, ht, pow_add]
  have close (c : Bool) : colorTerm c k i o d =
      ((2 : ℂ)^g/2) * (eigenSign c)^(t+d) := by
    let b := 2*scale c
    have hne : b ≠ 0 := mul_ne_zero (by norm_num) (scale_ne_zero c)
    have hs : b^2 = 2*eigenSign c := by
      cases c <;> simp [b,mul_pow,scale_sq,eigenSign] <;> norm_num
    have scale_eq : scale c = b/2 := by dsimp [b]; ring
    have cancel : b^k * b⁻¹^i * (b/2)^o = (b^2)^t / 2^o := by
      rw [div_pow, inv_pow]
      apply (eq_div_iff h₂).mpr
      calc
        _ = (b^k * b^o) / b^i := by field_simp
        _ = (b^2)^t := by rw [← pow_add, hv, pow_add, pow_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
    change b^k * b⁻¹^i * (scale c)^o * _ = _
    rw [scale_eq,cancel,hs,mul_pow,pow_add, ← mag]
    ring
  simp_rw [close]
  rw [Fintype.sum_bool]
  have even : (t+d)%2 = 0 ↔ (g+o+d)%2 = 1 := by omega
  by_cases h : (t+d)%2 = 0
  · have hp : Even (t+d) := Nat.even_iff.mpr h
    simp [eigenSign, hp.neg_one_pow, even.mp h]
  · have hp : Odd (t+d) := Nat.odd_iff.mpr (by omega)
    simp [eigenSign, hp.neg_one_pow, mt even.mpr h]

/-- This Euler equality and the existence of an output circle suffice for
the two-color trace on a component. -/
def Piece.Balanced (p : Piece) : Prop :=
  0 < pop p.outputs ∧ p.diskPower + 2 = 2*p.genus + pop p.inputs + pop p.outputs

theorem Piece.entry_eq_sum (p : Piece) (l r x y : ℕ) (h : p.Balanced) :
    (p.entry l r x y : ℂ) = ∑ c : Bool,
      colorTerm c p.diskPower (pop p.inputs) (pop p.outputs) (p.signPower l r x y) := by
  rw [sum_connected_colors _ _ _ _ _ h.1 h.2]
  simp only [Piece.entry, Int.cast_ite, Int.cast_pow, Int.cast_ofNat, Int.cast_zero]

theorem Surface.entry_eq_color_sum (S : Surface) (l r x y : ℕ)
    (h : ∀ p ∈ S.pieces, p.Balanced) :
    (S.entry l r x y : ℂ) =
      ∑ c : Fin S.pieces.length → Bool, ∏ j,
        let p := S.pieces.get j
        colorTerm (c j) p.diskPower (pop p.inputs) (pop p.outputs) (p.signPower l r x y) := by
  let f (j : Fin S.pieces.length) (c : Bool) :=
    let p := S.pieces.get j
    colorTerm c p.diskPower (pop p.inputs) (pop p.outputs) (p.signPower l r x y)
  change _ = ∑ c : Fin S.pieces.length → Bool, ∏ j, f j (c j)
  rw [← Fintype.prod_sum f]
  unfold Surface.entry
  conv_lhs => rw [← List.ofFn_get S.pieces, List.map_ofFn, List.prod_ofFn]
  push_cast
  exact Finset.prod_congr rfl fun i _ => (S.pieces.get i).entry_eq_sum l r x y
    (h _ (List.get_mem S.pieces i))

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
