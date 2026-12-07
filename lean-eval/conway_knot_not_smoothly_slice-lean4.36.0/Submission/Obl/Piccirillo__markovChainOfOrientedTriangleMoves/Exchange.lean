import Submission.Lib.ArtinMarkov

namespace Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves

open Submission.Lib.ArtinMarkov Relation

/-- The positive crossing between the old last position and the new position. -/
def lastLetter (n : ℕ+) : Letter (n.val + 1) :=
  ⟨(n.val : ℤ), by simp⟩

abbrev nextIndex (n : ℕ+) : ℕ+ := ⟨n.val + 1, Nat.succ_pos _⟩

theorem lastLetter_abs (n : ℕ+) : (lastLetter n).val.natAbs = n.val := rfl

theorem commute_two_added (n : ℕ+) (a : Braid n.val) :
    Commute (addStrand (addStrand a)) (crossing (lastLetter (nextIndex n))) := by
  obtain ⟨w, rfl⟩ := braidValue_surjective a
  induction w using FreeMonoid.inductionOn with
  | one => simp [Commute, SemiconjBy]
  | of g =>
    rw [braidValue_of, addStrand_crossing, addStrand_crossing]
    exact crossing_far _ _ (Nat.succ_lt_succ g.property.2)
  | mul a b ha hb => simpa only [map_mul] using ha.mul_left hb

private theorem exchange_conj {G : Type*} [Group G] (a b x y : G)
    (ha : Commute a y) (hb : Commute b y) (h : x * y * x = y * x * y) :
    IsConj ((a * x * b * x⁻¹) * (x⁻¹ * y * x))
      (a * (x * y * x⁻¹) * (x⁻¹ * b * x)) := by
  have h₁ : x⁻¹ * y * x = y * x * y⁻¹ := by
    calc
      _ = x⁻¹ * (y * x * y) * y⁻¹ := by group
      _ = _ := by rw [← h]; group
  have h₂ : x * y * x⁻¹ = y⁻¹ * x * y := by
    calc
      _ = y⁻¹ * (y * x * y) * x⁻¹ := by group
      _ = _ := by rw [← h]; group
  have ee : x⁻¹ * (x⁻¹ * y * x) = y * x * (y⁻¹ * y⁻¹) := by
    rw [h₁, ← mul_assoc, ← mul_assoc, h₁, mul_assoc]
  have ff : (x * y * x⁻¹) * x⁻¹ = (y⁻¹ * y⁻¹) * (x * y) := by
    calc
      _ = (y⁻¹ * x * y) * x⁻¹ := congrArg (· * x⁻¹) h₂
      _ = y⁻¹ * (x * y * x⁻¹) := by group
      _ = _ := by rw [h₂]; group
  let p := a * x * y * b * x
  let q := y⁻¹ * y⁻¹
  have source : a * x * b * x⁻¹ * (x⁻¹ * y * x) = p * q := by
    calc
      _ = (a * x) * (b * (x⁻¹ * (x⁻¹ * y * x))) := by group
      _ = (a * x) * ((b * y) * x * q) := by rw [ee]; dsimp [q]; group
      _ = _ := by rw [hb.eq]; dsimp [p, q]; group
  have target : a * (x * y * x⁻¹) * (x⁻¹ * b * x) = q * p := by
    calc
      _ = a * ((x * y * x⁻¹) * x⁻¹) * b * x := by group
      _ = (a * q) * (x * y) * b * x := by rw [ff]; dsimp [q]; group
      _ = _ := by rw [(ha.inv_right.mul_right ha.inv_right).eq]; dsimp [p, q]; group
  rw [source, target]
  exact isConj_iff.mpr ⟨q, by group⟩

private theorem exchange_of_three (k : ℕ+) (a b x : Braid k.val) (y : Letter (k.val + 1))
    (hy : y.val.natAbs = k.val) (ha : Commute (addStrand a) (crossing y))
    (hb : Commute (addStrand b) (crossing y))
    (h : addStrand x * crossing y * addStrand x = crossing y * addStrand x * crossing y) :
    EqvGen MarkovStep ⟨k, a * x * b * x⁻¹⟩ ⟨k, a * x⁻¹ * b * x⟩ := by
  let src := a * x * b * x⁻¹
  let tgt := a * x⁻¹ * b * x
  have first := markov_of_band_stabilization k src 1 x⁻¹ y hy
  have last := markov_of_band_stabilization k a (x⁻¹ * b * x) x y hy
  simp only [mul_one, map_one, map_inv, inv_inv] at first
  have ht : a * (x⁻¹ * b * x) = tgt := by dsimp [tgt]; group
  rw [ht] at last
  apply EqvGen.trans _ _ _ first
  refine EqvGen.trans _ _ _ (.rel _ _ (.conjugate _ ?_)) (.symm _ _ last)
  simpa only [src, map_mul, map_inv] using!
    (exchange_conj _ _ _ _ ha hb h)

/-- An exchange of two blocks passing on the opposite sides of the last strand.
A positive band stabilization on each side puts the two words at the same
index, where the braid relation and one conjugation identify them. -/
theorem markov_exchange (n : ℕ+) (a b : Braid n.val) :
    let x := crossing (lastLetter n)
    EqvGen MarkovStep ⟨nextIndex n, addStrand a * x * addStrand b * x⁻¹⟩
      ⟨nextIndex n, addStrand a * x⁻¹ * addStrand b * x⟩ := by
  let k := nextIndex n
  let x := crossing (lastLetter n)
  let y := lastLetter k
  have hab : 0 < (widen (lastLetter n)).val := by
    change 0 < (n.val : ℤ)
    exact_mod_cast n.property
  have hxy : y.val = (widen (lastLetter n)).val + 1 := Int.natCast_succ _
  have h := crossing_three (widen (lastLetter n)) y hab hxy
  rw [← addStrand_crossing] at h
  exact exchange_of_three k _ _ x y (lastLetter_abs k) (commute_two_added n a)
    (commute_two_added n b) h

end Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves
