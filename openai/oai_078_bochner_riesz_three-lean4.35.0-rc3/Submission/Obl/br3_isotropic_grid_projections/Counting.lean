import Mathlib

set_option linter.unusedVariables false

namespace Submission.Obl.br3_isotropic_grid_projections

open Finset

/-- Count integer vectors in a coordinate box. -/
theorem integer_box_card {n : ℕ} (S : Finset (Fin n → ℤ)) (z : Fin n → ℤ)
    {R : ℝ} (hR : 0 ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, |(x i : ℝ) - (z i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 3) ^ n := by
  classical
  let B : ℕ := ⌈R⌉₊
  have hBR : R ≤ (B : ℝ) := Nat.le_ceil R
  have hBS : (B : ℝ) < R + 1 := Nat.ceil_lt_add_one hR
  let T : Fin n → Finset ℤ := fun i => Icc (z i - (B : ℤ)) (z i + (B : ℤ))
  have hT (i : Fin n) : (T i).card = 2 * B + 1 := by
    simp only [T, Int.card_Icc]
    omega
  have hsub : S ⊆ Fintype.piFinset T := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := (abs_le.mp ((hbox x hx i).trans hBR))
    have hh' : z i - (B : ℤ) ≤ x i ∧ x i ≤ z i + (B : ℤ) := by
      constructor
      · exact_mod_cast (show (z i : ℝ) - (B : ℝ) ≤ (x i : ℝ) by linarith [hh.1])
      · exact_mod_cast (show (x i : ℝ) ≤ (z i : ℝ) + (B : ℝ) by linarith [hh.2])
    exact mem_Icc.mpr hh'
  have hh := card_le_card hsub
  rw [Fintype.card_piFinset] at hh
  simp only [hT, prod_const, card_univ, Fintype.card_fin] at hh
  have hh' : (S.card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ n := by exact_mod_cast hh
  apply hh'.trans
  have hbase : 2 * (B : ℝ) + 1 ≤ 2 * R + 3 := by linarith
  exact pow_le_pow_left₀ (by positivity) hbase n

/-- A coordinate diameter bound gives a uniform cardinality bound. -/
theorem integer_diameter_card {n : ℕ} (S : Finset (Fin n → ℤ)) {R : ℝ}
    (hR : 0 ≤ R)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 3) ^ n := by
  classical
  obtain hS | hS := S.eq_empty_or_nonempty
  · simp only [hS, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨z, hz⟩ := hS
    exact integer_box_card S z hR (fun x hx i => hdiam x hx z hz i)

/-- Sum the numbers of image values occurring over each fiber of another map. -/
theorem image_card_le_of_fibers {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset X) (f : X → A) (g : X → B) {K : ℝ}
    (hK : ∀ b, (((S.filter (fun x => g x = b)).image f).card : ℝ) ≤ K) :
    ((S.image f).card : ℝ) ≤ K * (S.image g).card := by
  classical
  have heq : S.image f = (S.image g).biUnion
      (fun b => (S.filter (fun x => g x = b)).image f) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨g x, mem_image_of_mem g hx,
        mem_image_of_mem f (mem_filter.mpr ⟨hx, rfl⟩)⟩
    · intro ha
      obtain ⟨b, hb, ha⟩ := mem_biUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem f (mem_filter.mp hx).1
  calc
    ((S.image f).card : ℝ) ≤ ∑ b ∈ S.image g,
        (((S.filter (fun x => g x = b)).image f).card : ℝ) := by
      rw [heq]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _b ∈ S.image g, K := sum_le_sum (fun b hb => hK b)
    _ = K * (S.image g).card := by simp [mul_comm]

/-- The ordinary cardinality is bounded by the number of labels times the fiber bound. -/
theorem card_le_of_fibers {X B : Type*} [DecidableEq B]
    (S : Finset X) (g : X → B) {K : ℝ}
    (hK : ∀ b, ((S.filter (fun x => g x = b)).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ K * (S.image g).card := by
  classical
  simpa only [image_id] using image_card_le_of_fibers S id g (by simpa only [image_id] using hK)

/-- Rounding changes the difference of two reals by less than one. -/
theorem floor_sub_abs_le {a b R : ℝ} (h : |a - b| ≤ R) :
    |((⌊a⌋ : ℤ) : ℝ) - ((⌊b⌋ : ℤ) : ℝ)| ≤ R + 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  rw [abs_le] at h ⊢
  constructor <;> linarith

end Submission.Obl.br3_isotropic_grid_projections
