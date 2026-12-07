-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/PartialProduct.lean.
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Ring.List

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/PartialProduct.lean. -/

/- Adapted from this LOT tree, o134/x0351 bba72af, DiskPartialProduct.lean. -/

/-! A partial multiplication on dotted arrows suffices when replaying a
finite list of Schur updates. Complete the lookup on misses by using words
in the original arrows, and evaluate these words multiplicatively. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PartialProduct

abbrev Arrow := ℕ × ℤ
abbrev Lookup := ℕ → ℕ → ℕ → ℕ → ℕ → Option (List Arrow)

/-- Masks below 128 retain their original meaning. Larger codes are binary
composites and also record the matching at the intermediate boundary. -/
def composite (b d e : ℕ) : ℕ := 128 + Nat.pair b (Nat.pair d e)

def table (L : Lookup) (a b c d e : ℕ) : List Arrow :=
  (L a b c d e).getD [(composite b d e,1)]

variable {F : Type*} [CommRing F]

def extend (v : ℕ → ℕ → ℕ → F) (a c n : ℕ) : F :=
  if n < 128 then v a c n else
    let p := (n-128).unpair
    let q := p.2.unpair
    extend v a p.1 q.1 * extend v p.1 c q.2
termination_by n
decreasing_by
  · have h₁ := Nat.unpair_right_le (n-128)
    have h₂ := Nat.unpair_left_le (n-128).unpair.2
    omega
  · have h₁ := Nat.unpair_right_le (n-128)
    have h₂ := Nat.unpair_right_le (n-128).unpair.2
    omega

theorem extend_atom (v : ℕ → ℕ → ℕ → F) (a c d : ℕ) (hd : d < 128) :
    extend v a c d = v a c d := by rw [extend,ite_eq_left hd]

theorem extend_composite (v : ℕ → ℕ → ℕ → F) (a b c d e : ℕ) :
    extend v a c (composite b d e) = extend v a b d * extend v b c e := by
  conv_lhs => rw [extend]
  simp [composite,Nat.unpair_pair]

/-- A source incompatible with the boundary coloring evaluates to zero on
composite masks as well as on atomic arrows. -/
theorem extend_zero_source (v : ℕ → ℕ → ℕ → F) (a : ℕ)
    (empty : ∀ c d, v a c d = 0) (c n : ℕ) : extend v a c n = 0 := by
  rw [extend]
  split
  · exact empty _ _
  · rename_i large
    let q := (n-128).unpair.2.unpair
    have h₁ := Nat.unpair_right_le (n-128)
    have h₂ := Nat.unpair_left_le (n-128).unpair.2
    have bound : q.1 < n := by dsimp [q]; omega
    change extend v a (n-128).unpair.1 q.1 * extend v (n-128).unpair.1 c q.2 = 0
    rw [extend_zero_source v a empty (n-128).unpair.1 q.1,zero_mul]
termination_by n

/-- A true table hit only uses ordinary dot masks, and evaluates to the
actual complex product on the chosen coloring. -/
structure Correct (L : Lookup) (v : ℕ → ℕ → ℕ → F) : Prop where
  bounded : ∀ a b c d e r, L a b c d e = some r →
    d < 128 ∧ e < 128 ∧ ∀ p ∈ r, p.1 < 128
  value : ∀ a b c d e r, L a b c d e = some r →
    (r.map (fun p => (p.2 : F) * v a c p.1)).sum = v a b d * v b c e

/-- This is the law required by DiskSchur.Interpretation, for all queries
including those absent from the finite table. -/
theorem product (L : Lookup) (v : ℕ → ℕ → ℕ → F) (ok : Correct L v) (a b c d e : ℕ) :
    ((table L a b c d e).map (fun p => (p.2 : F) * extend v a c p.1)).sum =
      extend v a b d * extend v b c e := by
  cases h : L a b c d e with
  | none => simp [table,h,extend_composite]
  | some r =>
    obtain ⟨hd,he,hr⟩ := ok.bounded _ _ _ _ _ r h
    have hm : r.map (fun p => (p.2 : F) * extend v a c p.1) =
        r.map (fun p => (p.2 : F) * v a c p.1) := by
      apply List.map_congr_left
      intro p hp
      rw [extend_atom _ _ _ _ (hr p hp)]
    simpa only [table,h,Option.getD_some,hm,extend_atom _ _ _ _ hd,extend_atom _ _ _ _ he]
      using ok.value _ _ _ _ _ r h

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PartialProduct
