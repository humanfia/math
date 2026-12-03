import Submission.Obl.br3_isotropic_uniform_rate_gap.TwoSlopes
import Submission.Obl.br3_isotropic_uniform_rate_gap.LoomisWhitney

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- An integer box has a dimension-uniform cardinality bound, with arbitrary
real center and no lattice alignment assumption. -/
theorem integer_box_card {d : ℕ} (S : Finset (Fin d → ℤ)) (z : Fin d → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hbox : ∀ x ∈ S, ∀ j, |(x j : ℝ) - z j| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 2) ^ d := by
  classical
  let A : Fin d → Finset ℤ := fun j => Finset.Icc ⌊z j - R⌋ ⌊z j + R⌋
  have hsub : S ⊆ Fintype.piFinset A := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨hl, hu⟩ := abs_le.mp (hbox x hx j)
    apply mem_Icc.mpr
    constructor
    · have hle : z j - R ≤ (x j : ℝ) := by linarith
      simpa only [Int.floor_intCast] using Int.floor_mono hle
    · exact Int.le_floor.mpr (by linarith)
  have hA (j : Fin d) : ((A j).card : ℝ) ≤ 2 * R + 2 := by
    have hh := Submission.Obl.br3_discrete_high_low.cast_card_Icc_floor_le
      (show z j - R ≤ z j + R by linarith)
    change ((A j).card : ℝ) ≤ _ at hh
    linarith
  calc
    (S.card : ℝ) ≤ ((Fintype.piFinset A).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ = ∏ j, ((A j).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _j : Fin d, (2 * R + 2) :=
      prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hA j)
    _ = _ := by simp

/-- Summing exact fibers turns a uniform fiber bound into a cardinality bound. -/
theorem card_le_fiber_bound {X Y : Type*} [DecidableEq Y] (S : Finset X) (f : X → Y)
    {M : ℝ} (hM : ∀ y ∈ S.image f, ((S.filter (fun x => f x = y)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ M * (S.image f).card := by
  classical
  rw [card_eq_sum_card_image f S, Nat.cast_sum]
  have hh := sum_le_sum hM
  simpa only [sum_const, nsmul_eq_mul, mul_comm] using hh

/-- Loomis--Whitney remains useful after bounded ambiguity in the point
coordinates and bounded ambiguity in each projected cell. -/
theorem three_projection_card_bound {X A B C : Type*} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] (S : Finset X) (f : X → A × B × C)
    {M N₁ N₂ N₃ : ℝ} (hM : 0 ≤ M) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hN₃ : 0 ≤ N₃)
    (hpoint : ∀ y ∈ S.image f, ((S.filter (fun x => f x = y)).card : ℝ) ≤ M)
    (h₁ : (((S.image f).image (fun p => (p.1, p.2.1))).card : ℝ) ≤ N₁)
    (h₂ : (((S.image f).image (fun p => (p.1, p.2.2))).card : ℝ) ≤ N₂)
    (h₃ : (((S.image f).image (fun p => (p.2.1, p.2.2))).card : ℝ) ≤ N₃) :
    (S.card : ℝ) ^ 2 ≤ M ^ 2 * N₁ * N₂ * N₃ := by
  have hc := card_le_fiber_bound S f hpoint
  have hw := finite_loomis_whitney (S.image f)
  have hn := mul_le_mul
    (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) hN₁) h₃ (Nat.cast_nonneg _) (mul_nonneg hN₁ hN₂)
  calc
    (S.card : ℝ) ^ 2 ≤ (M * (S.image f).card) ^ 2 :=
      (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hM (Nat.cast_nonneg _))).mpr hc
    _ = M ^ 2 * ((S.image f).card : ℝ) ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * (N₁ * N₂ * N₃) :=
      mul_le_mul_of_nonneg_left (hw.trans hn) (sq_nonneg M)
    _ = _ := by ring

end Submission.Obl.br3_isotropic_uniform_rate_gap
