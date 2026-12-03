import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
The original endpoint families have three parameters: one time coordinate
and two spatial coordinates. Quantizing these coordinates bounds the size
of every separated family, independently of the windows or the phase.
-/

namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

open Finset
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem abs_sub_lt_of_time_cell_eq {lam x y : ℝ} (hlam : 0 < lam)
    (h : ⌊2 * lam * x⌋ = ⌊2 * lam * y⌋) : |x - y| < lam⁻¹ := by
  have hx := Int.floor_le (2 * lam * x)
  have hy := Int.floor_le (2 * lam * y)
  have hx' := Int.lt_floor_add_one (2 * lam * x)
  have hy' := Int.lt_floor_add_one (2 * lam * y)
  rw [h] at hx hx'
  have hmul : lam * |x - y| < 1 := by
    rw [← abs_of_pos hlam, ← abs_mul]
    apply abs_lt.mpr
    constructor <;> nlinarith
  have hd : |x - y| < 1 / lam := (lt_div_iff₀ hlam).mpr (by simpa [mul_comm] using hmul)
  simpa only [one_div] using hd

/-- A separated endpoint family in a fixed bounded strip has at most a
fixed multiple of `lam ^ 3` sites. -/
theorem endpoint_count_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Plane)
    {R lam : ℝ} (hR : 0 ≤ R) (hlam : 1 ≤ lam)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖X i - X j‖)
    (hc : ∀ i ∈ s, c i ∈ Set.Icc (0 : ℝ) 1)
    (hX : ∀ i ∈ s, ‖X i‖ ≤ R) :
    (s.card : ℝ) ≤ (3 * (8 * R + 2) ^ 2) * lam ^ 3 := by
  classical
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let tag : ι → ℤ × (ℤ × ℤ) := fun i =>
    (⌊2 * lam * c i⌋,
      br3_restricted_root_packet_bounds.planeCell (lam • X i))
  let cells : Finset (ℤ × (ℤ × ℤ)) :=
    Icc (0 : ℤ) ⌊2 * lam⌋ ×ˢ
      br3_restricted_root_packet_bounds.planeCells (0 : Plane) (lam * R)
  have hmem : ∀ i ∈ s, tag i ∈ cells := by
    intro i hi
    apply mem_product.mpr
    constructor
    · apply mem_Icc.mpr
      constructor
      · exact Int.floor_nonneg.mpr (by positivity [(hc i hi).1])
      · exact Int.floor_le_floor (by nlinarith [(hc i hi).2])
    · apply br3_restricted_root_packet_bounds.planeCell_mem
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hlam0.le]
      exact mul_le_mul_of_nonneg_left (hX i hi) hlam0.le
  have hinj : Set.InjOn tag (s : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have ht : |c i - c j| < lam⁻¹ :=
      abs_sub_lt_of_time_cell_eq hlam0 (congrArg Prod.fst hij)
    have hp : ‖lam • X i - lam • X j‖ < 1 := by
      apply br3_restricted_root_packet_bounds.norm_sub_lt_one_of_floor_eq
      intro k
      fin_cases k
      · exact congrArg (fun z => z.2.1) hij
      · exact congrArg (fun z => z.2.2) hij
    have hx : ‖X i - X j‖ < lam⁻¹ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam0.le] at hp
      have hd : ‖X i - X j‖ < 1 / lam := (lt_div_iff₀ hlam0).mpr (by simpa [mul_comm] using hp)
      simpa only [one_div] using hd
    rcases hsep i hi j hj hne with h | h <;> linarith
  have hcard : s.card ≤ cells.card := card_le_card_of_injOn tag hmem hinj
  have htime : ((Icc (0 : ℤ) ⌊2 * lam⌋).card : ℝ) ≤ 3 * lam := by
    have h0 : ⌈(0 : ℝ)⌉ = (0 : ℤ) := by norm_num
    have h := br3_restricted_root_packet_bounds.card_int_interval_le
      (show (0 : ℝ) ≤ 2 * lam by positivity)
    rw [h0] at h
    linarith
  have hspace :
      ((br3_restricted_root_packet_bounds.planeCells (0 : Plane) (lam * R)).card : ℝ) ≤
        (8 * R + 2) ^ 2 * lam ^ 2 := by
    apply (br3_restricted_root_packet_bounds.card_planeCells_le (0 : Plane)
      (mul_nonneg hlam0.le hR)).trans
    have hlin : 8 * (lam * R) + 2 ≤ (8 * R + 2) * lam := by nlinarith
    calc
      (8 * (lam * R) + 2) ^ 2 ≤ ((8 * R + 2) * lam) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      _ = (8 * R + 2) ^ 2 * lam ^ 2 := by ring
  calc
    (s.card : ℝ) ≤ cells.card := by exact_mod_cast hcard
    _ = ((Icc (0 : ℤ) ⌊2 * lam⌋).card : ℝ) *
        (br3_restricted_root_packet_bounds.planeCells (0 : Plane) (lam * R)).card := by
      simp only [cells, card_product, Nat.cast_mul]
    _ ≤ (3 * lam) * ((8 * R + 2) ^ 2 * lam ^ 2) :=
      mul_le_mul htime hspace (by positivity) (by positivity)
    _ = (3 * (8 * R + 2) ^ 2) * lam ^ 3 := by ring

theorem endpoint_fin_count_le {n : ℕ} (c : Fin n → ℝ) (X : Fin n → Plane)
    {R lam : ℝ} (hR : 0 ≤ R) (hlam : 1 ≤ lam)
    (hsep : ∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖X i - X j‖)
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) (hX : ∀ i, ‖X i‖ ≤ R) :
    (n : ℝ) ≤ (3 * (8 * R + 2) ^ 2) * lam ^ 3 := by
  simpa only [card_univ, Fintype.card_fin] using endpoint_count_le univ c X hR hlam
    (fun i _ j _ hij => hsep i j hij) (fun i _ => hc i) (fun i _ => hX i)

end Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates
