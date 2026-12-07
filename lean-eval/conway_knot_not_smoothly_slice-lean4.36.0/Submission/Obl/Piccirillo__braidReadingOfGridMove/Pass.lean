import Submission.Obl.Piccirillo__braidReadingOfGridMove.Basic

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov
open Submission.Lib.InteriorStabilization (generator)

theorem gen_far (n i j : ℕ) (h : i+1 < j) : Commute (generator n i) (generator n j) := by
  unfold generator
  split <;> split
  · exact crossing_far _ _ h
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

theorem letter_pos (n j : ℕ) : letter n j = generator n j := rfl

theorem letter_neg (n j : ℕ) : letter n (-(j : ℤ)) = (generator n j)⁻¹ := by
  unfold letter generator
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  split
  · exact crossing_opposite (⟨(j : ℤ), by assumption⟩ : Letter n)
  · exact (inv_one.symm)

def rising (n p k : ℕ) : Braid n :=
  ((List.range' p k).map fun j => (generator n j)⁻¹).prod

theorem rising_zero (n p : ℕ) : rising n p 0 = 1 := rfl

theorem rising_succ (n p k : ℕ) :
    rising n p (k+1) = (generator n p)⁻¹ * rising n (p+1) k := by
  simp [rising, List.range'_succ]

theorem rising_split (n p a b : ℕ) :
    rising n p (a+b) = rising n p a * rising n (p+a) b := by
  unfold rising
  rw [← List.range'_append (s := p) (m := a) (n := b) (step := 1)]
  simp only [List.map_append, List.prod_append, Nat.one_mul]

def pass (n p q : ℕ) : Braid n :=
  if p ≤ q then rising n p (q-p) else (rising n q (p-q))⁻¹

theorem word_underpass (n p q : ℕ) : word n (Grid.underpass p q) = pass n p q := by
  unfold Grid.underpass pass
  split
  · simp [word, rising, List.map_map, Function.comp_def, letter_neg]
  · simp [word, rising, List.map_map, Function.comp_def, List.map_reverse, List.prod_inv_reverse,
      letter_pos]

/-- Move the distinguished strand from rank p under every strand to its right. -/
def outside (n p : ℕ) := rising n p (n-p)

theorem outside_split {n p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) :
    outside n p = rising n p (q-p) * outside n q := by
  unfold outside
  rw [show n-p = (q-p)+(n-q) by omega, rising_split, Nat.add_sub_of_le hpq]

theorem pass_outside (n p q : ℕ) (hp : p ≤ n) (hq : q ≤ n) :
    pass n p q = outside n p * (outside n q)⁻¹ := by
  unfold pass
  split
  · rw [outside_split ‹_› hq]; group
  · rw [outside_split (show q ≤ p by omega) hp]; group

private theorem far_rising (n i p k : ℕ) (h : i+1 < p ∨ p+k ≤ i-1) (h' : 0 < i) :
    Commute (generator n i) (rising n p k) := by
  apply Commute.list_prod_right
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have := List.mem_range'_1.mp hj
  apply Commute.inv_right
  rcases h with h | h
  · exact gen_far _ _ _ (by omega)
  · exact (gen_far _ _ _ (by omega)).symm

private theorem slide_pair {A : Type*} [Group A] {x y : A} (h : x*y*x = y*x*y) :
    x⁻¹*y⁻¹*x = y*(x⁻¹*y⁻¹) := by
  calc
    _ = (y*x)⁻¹ * (x*y*x) * (y*x)⁻¹ := by group
    _ = _ := by rw [h]; group

/-- Conjugating a crossing on the right of the hole shifts its index by one. -/
theorem outside_gen_above (n p j : ℕ) (hp : 0 < p) (hj : p ≤ j) (hn : j+1 < n) :
    SemiconjBy (outside n p) (generator n j) (generator n (j+1)) := by
  let x := generator n j
  let y := generator n (j+1)
  let A := rising n p (j-p)
  let B := outside n (j+2)
  have t : x*y*x = y*x*y := by
    have h₁ : 0 < j ∧ j < n := by omega
    have h₂ : 0 < j+1 ∧ j+1 < n := by omega
    simpa only [x, y, generator, dite_eq_left h₁, dite_eq_left h₂] using
      crossing_three (⟨j,h₁⟩ : Letter n) ⟨(j+1 : ℕ),h₂⟩ (by change 0 < (j : ℤ); omega) (by simp)
  have hx : Commute x B := far_rising _ _ _ _ (Or.inl (by omega)) (by omega)
  have hy : Commute y A := far_rising _ _ _ _ (Or.inr (by omega)) (by omega)
  have cut : outside n p = A * (x⁻¹*y⁻¹ * B) := by
    rw [outside_split hj (by omega : j ≤ n)]
    congr 1
    change rising n j (n-j) = _
    rw [show n-j = (n-(j+2)+1)+1 by omega, rising_succ, rising_succ]
    dsimp [x,y,B,outside]
    group
  change outside n p * x = y * outside n p
  rw [cut]
  calc
    _ = A * ((x⁻¹*y⁻¹) * x) * B := by rw [mul_assoc, mul_assoc, ← hx.eq]; group
    _ = _ := by rw [slide_pair t, ← mul_assoc, ← hy.eq]; group

theorem outside_gen_below (n p j : ℕ) (hj : 0 < j) (h : j+1 < p) :
    Commute (outside n p) (generator n j) :=
  (far_rising _ _ _ _ (Or.inl h) hj).symm

private theorem rising_natural {n : ℕ} (C : Braid n) (p k d : ℕ)
    (h : ∀ j, p ≤ j → j < p+k → SemiconjBy C (generator n j) (generator n (j+d))) :
    SemiconjBy C (rising n p k) (rising n (p+d) k) := by
  induction k generalizing p with
  | zero => simp [rising_zero, SemiconjBy]
  | succ k ih =>
    rw [rising_succ, rising_succ, show p+d+1 = (p+1)+d by omega]
    exact ((h p le_rfl (by omega)).inv_right).mul_right
      (ih (p+1) (fun j h₁ h₂ => h j (by omega) (by omega)))

theorem pass_natural {n : ℕ} (C : Braid n) (a b d : ℕ)
    (h : ∀ j, min a b ≤ j → j < max a b → SemiconjBy C (generator n j) (generator n (j+d))) :
    SemiconjBy C (pass n a b) (pass n (a+d) (b+d)) := by
  unfold pass
  simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  split
  · apply rising_natural
    intro j h₁ h₂
    exact h j (by omega) (by omega)
  · apply SemiconjBy.inv_right
    apply rising_natural
    intro j h₁ h₂
    exact h j (by omega) (by omega)

theorem outside_pass_below {n p a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : max a b < p) :
    Commute (outside n p) (pass n a b) :=
  pass_natural _ a b 0 (fun _ h₁ h₂ => outside_gen_below _ _ _ (by omega) (by omega))

theorem outside_pass_above {n p a b : ℕ} (hp : 0 < p) (h : p ≤ min a b) (hn : max a b < n) :
    SemiconjBy (outside n p) (pass n a b) (pass n (a+1) (b+1)) :=
  pass_natural _ a b 1 (fun _ h₁ h₂ => outside_gen_above _ _ _ hp (by omega) (by omega))

end Submission.Obl.Piccirillo__braidReadingOfGridMove
