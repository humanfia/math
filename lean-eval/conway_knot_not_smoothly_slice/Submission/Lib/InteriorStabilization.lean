-- Adapted from: here:o031
import Submission.Lib.ArtinMarkov

/-! A signed stabilization at any strand position gives a classical Markov chain. -/

namespace Submission.Lib.InteriorStabilization

open Submission.Lib.ArtinMarkov

/-- The two slides of the conjugating crossing, for arcs above or below the intervening strands. -/
private theorem slide_adjacent {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) :
    b * a * b⁻¹ = a⁻¹ * b * a ∧ b⁻¹ * a * b = a * b * a⁻¹ := by
  constructor
  · calc
      b * a * b⁻¹ = a⁻¹ * (a * b * a) * b⁻¹ := by group
      _ = a⁻¹ * (b * a * b) * b⁻¹ := by rw [h]
      _ = a⁻¹ * b * a := by group
  · calc
      b⁻¹ * a * b = b⁻¹ * (a * b * a) * a⁻¹ := by group
      _ = b⁻¹ * (b * a * b) * a⁻¹ := by rw [h]
      _ = a * b * a⁻¹ := by group

/-- Use the indicated sign for a crossing. -/
def signed {G : Type*} [Group G] (positive : Bool) (a : G) : G := if positive then a else a⁻¹

private theorem signed_slide {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) (above positive : Bool) :
    signed above b * signed positive a * (signed above b)⁻¹ =
      (signed above a)⁻¹ * signed positive b * signed above a := by
  have ⟨hp, hm⟩ := slide_adjacent h
  cases above <;> cases positive <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, inv_inv]
  · simpa [mul_assoc] using congrArg Inv.inv hm
  · exact hm
  · simpa [mul_assoc] using congrArg Inv.inv hp
  · exact hp

/-- Move a strand from the outside across k positions to the right of i. -/
def descending {G : Type*} [Group G] (s : ℕ → G) (i : ℕ) : ℕ → G
  | 0 => 1
  | k+1 => descending s (i+1) k * s (i+1)

/-- The path on the old strands obtained after sliding the terminal crossing to the outside. -/
def ascendingInverse {G : Type*} [Group G] (s : ℕ → G) (i : ℕ) : ℕ → G
  | 0 => 1
  | k+1 => (s i)⁻¹ * ascendingInverse s (i+1) k

private theorem commute_signed {G : Type*} [Group G] {a b : G} (h : Commute a b) (s : Bool) :
    Commute (signed s a) (signed s b) := by
  cases s
  · exact h.inv_left.inv_right
  · exact h

private theorem commute_descending {G : Type*} [Group G] (s : ℕ → G) (a : G) (i k : ℕ)
    (h : ∀ j, i < j → j ≤ i+k → Commute a (s j)) : Commute a (descending s i k) := by
  induction k generalizing i with
  | zero => exact Commute.one_right a
  | succ k ih =>
    exact (ih (i+1) (fun j h₁ h₂ => h j (by omega) (by omega))).mul_right
      (h (i+1) (by omega) (by omega))

/-- Move the central half twist past a consecutive string of uniformly signed crossings.
The new conjugator omits the outermost generator. -/
theorem slide_along_generators {G : Type*} [Group G] (x : ℕ → G) (above positive : Bool)
    (i k : ℕ) (h3 : ∀ a, i ≤ a → a < i+k →
      x a * x (a+1) * x a = x (a+1) * x a * x (a+1))
    (hfar : ∀ a b, i ≤ a → a+1 < b → b ≤ i+k → Commute (x a) (x b)) :
    let s := fun j => signed above (x j)
    descending s i k * signed positive (x i) * (descending s i k)⁻¹ =
      ascendingInverse s i k * signed positive (x (i+k)) * (ascendingInverse s i k)⁻¹ := by
  let s := fun j => signed above (x j)
  change descending s i k * _ * _ = ascendingInverse s i k * _ * _
  induction k generalizing i with
  | zero => simp [descending, ascendingInverse]
  | succ k ih =>
    let T := descending s (i+1) k
    have hT : Commute (s i) T := commute_descending s _ _ _ (fun j hj hk =>
      commute_signed (hfar i j le_rfl hj (by omega)) above)
    have hs : s (i+1) * signed positive (x i) * (s (i+1))⁻¹ =
        (s i)⁻¹ * signed positive (x (i+1)) * s i :=
      signed_slide (h3 i le_rfl (by omega)) above positive
    have hi := ih (i+1) (fun a ha hb => h3 a (by omega) (by omega))
      (fun a b ha hb hc => hfar a b (by omega) hb (by omega))
    rw [show i+(k+1) = i+1+k by omega]
    change (T * s (i+1)) * _ * (T * s (i+1))⁻¹ =
      ((s i)⁻¹ * ascendingInverse s (i+1) k) * _ * ((s i)⁻¹ * _)⁻¹
    calc
      _ = T * (s (i+1) * signed positive (x i) * (s (i+1))⁻¹) * T⁻¹ := by group
      _ = (T * (s i)⁻¹) * signed positive (x (i+1)) * (T * (s i)⁻¹)⁻¹ := by rw [hs]; group
      _ = ((s i)⁻¹ * T) * signed positive (x (i+1)) * ((s i)⁻¹ * T)⁻¹ := by rw [hT.inv_left.eq]
      _ = (s i)⁻¹ * (T * signed positive (x (i+1)) * T⁻¹) * s i := by group
      _ = _ := by rw [show T * signed positive (x (i+1)) * T⁻¹ = _ from hi]; group

/-- The positive generator at position j, with a total definition for index arithmetic. -/
def generator (n j : ℕ) : Braid n :=
  if h : 0 < j ∧ j < n then crossing ⟨(j : ℤ), h⟩ else 1

private theorem generator_far {n i j : ℕ} (hi : 0 < i) (hij : i+1 < j) (hj : j < n) :
    Commute (generator n i) (generator n j) := by
  have h₁ : 0 < i ∧ i < n := ⟨hi, by omega⟩
  have h₂ : 0 < j ∧ j < n := ⟨by omega, hj⟩
  simp only [generator, dite_eq_left h₁, dite_eq_left h₂]
  exact crossing_far _ _ hij

private theorem generator_three {n i : ℕ} (hi : 0 < i) (hh : i+1 < n) :
    generator n i * generator n (i+1) * generator n i =
      generator n (i+1) * generator n i * generator n (i+1) := by
  have h₁ : 0 < i ∧ i < n := ⟨hi, by omega⟩
  have h₂ : 0 < i+1 ∧ i+1 < n := ⟨by omega, hh⟩
  simpa only [generator, dite_eq_left h₁, dite_eq_left h₂] using
    crossing_three (⟨i,h₁⟩ : Letter n) ⟨(i+1 : ℕ),h₂⟩ (by change (0:ℤ) < i; exact_mod_cast hi) (by simp)

private theorem addStrand_generator {n i : ℕ} (hi : 0 < i) (hn : i < n) :
    addStrand (generator n i) = generator (n+1) i := by
  have h₁ : 0 < i ∧ i < n := ⟨hi, hn⟩
  have h₂ : 0 < i ∧ i < n+1 := ⟨hi, by omega⟩
  simp only [generator, dite_eq_left h₁, dite_eq_left h₂]
  exact addStrand_crossing (⟨i,h₁⟩ : Letter n)

private theorem addStrand_path (n i k : ℕ) (hi : 0 < i) (hk : i+k ≤ n) (above : Bool) :
    addStrand (ascendingInverse (fun j => signed above (generator n j)) i k) =
      ascendingInverse (fun j => signed above (generator (n+1) j)) i k := by
  induction k generalizing i with
  | zero => exact map_one _
  | succ k ih =>
    have hb : i<n := by omega
    have ht := ih (i+1) (by omega) (by omega)
    have he := addStrand_generator hi hb
    cases above <;> simp only [ascendingInverse, map_mul, map_inv, signed, Bool.false_eq_true,
      ↓reduceIte, he, inv_inv] at ht ⊢ <;> rw [ht]

/-- Stabilize at a cut between factors p and q. The chosen strand at position i lies k
positions from the outside. The new band passes on one side of all intervening strands. -/
theorem markov_of_interior_stabilization (n : ℕ+) (p q : Braid n.val) (i k : ℕ)
    (hi : 0 < i) (hk : i+k = n.val) (above positive : Bool) :
    let s := fun j => signed above (generator (n.val+1) j)
    Relation.EqvGen MarkovStep ⟨n,p*q⟩ ⟨⟨n.val+1, by omega⟩,
      addStrand p * (descending s i k * signed positive (generator (n.val+1) i) *
        (descending s i k)⁻¹) * addStrand q⟩ := by
  let gen := generator (n.val+1)
  let s := fun j => signed above (gen j)
  have he := slide_along_generators gen above positive i k
    (fun a ha hb => generator_three (by omega) (by omega))
    (fun a b ha hb hc => generator_far (by omega) hb (by omega))
  dsimp only at he ⊢
  rw [he, hk, ← addStrand_path n.val i k hi hk.le above]
  let g : Letter (n.val+1) := ⟨(n.val : ℤ), n.property, by simp⟩
  have hc : gen n.val = crossing g := by simp [gen, generator, g]
  cases positive with
  | true =>
    simpa only [signed, ↓reduceIte, hc] using
      (markov_of_band_stabilization n p q (ascendingInverse (fun j => signed above (generator n.val j)) i k)
        g rfl)
  | false =>
    have hneg : (opposite g).val.natAbs = n.val := by simp [opposite, g]
    simpa only [signed, Bool.false_eq_true, ↓reduceIte, hc, crossing_opposite] using
      (markov_of_band_stabilization n p q (ascendingInverse (fun j => signed above (generator n.val j)) i k)
        (opposite g) hneg)

end Submission.Lib.InteriorStabilization
