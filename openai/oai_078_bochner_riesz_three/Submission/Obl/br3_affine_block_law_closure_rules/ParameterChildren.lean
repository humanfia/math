import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts
import Submission.Obl.br3_affine_block_law_closure_rules.DirectionCoding

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore
open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem floor_nearby_one {a b : ℝ} (h : |a - b| ≤ 1) :
    ⌊a⌋ ∈ Icc (⌊b⌋ - 1) (⌊b⌋ + 1) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hl := Int.floor_le_floor (show b - 1 ≤ a by linarith)
  have hu := Int.floor_le_floor (show a ≤ b + 1 by linarith)
  rw [Int.floor_sub_one] at hl
  rw [Int.floor_add_one] at hu
  exact mem_Icc.mpr ⟨hl, hu⟩

theorem dyadic_radius {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (J : ℕ)
    (hRJ : 1 / (2 : ℝ) ^ J ≤ R) :
    ∃ b : ℕ, b ≤ J ∧ R ≤ 1 / (2 : ℝ) ^ b ∧ 1 / (2 : ℝ) ^ b ≤ 2 * R := by
  obtain ⟨b, hb, hb'⟩ := exists_nat_pow_near ((one_le_div hR).mpr hR1)
    (by norm_num : (1 : ℝ) < 2)
  have hxJ : 1 / R ≤ (2 : ℝ) ^ J := by
    apply (div_le_iff₀ hR).mpr
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ J)).mp hRJ
    nlinarith
  refine ⟨b, (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hb.trans hxJ), ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)).mpr
    have h := (le_div_iff₀ hR).mp hb
    nlinarith
  · rw [pow_succ] at hb'
    have h := (div_lt_iff₀ hR).mp hb'
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)).mpr
    nlinarith

/-- A square of radius at most the grid mesh meets at most nine cells.
The weights and the population retained inside the parent are arbitrary. -/
theorem weighted_box_of_cell_cap {Ω : Type*} [DecidableEq Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (T : Finset Ω) (x y : Ω → ℝ)
    {h R C : ℝ} (hh : 0 < h) (hR : R ≤ h) (hC : 0 ≤ C) (z₀ z₁ : ℝ)
    (hcap : ∀ ω ∈ T, |x ω - z₀| ≤ R → |y ω - z₁| ≤ R →
      fiberIn p T (fun a => (⌊x a / h⌋, ⌊y a / h⌋)) (⌊x ω / h⌋, ⌊y ω / h⌋) ≤ C) :
    ∑ ω ∈ T.filter (fun ω => |x ω - z₀| ≤ R ∧ |y ω - z₁| ≤ R), p ω ≤ 9 * C := by
  classical
  let S := T.filter (fun ω => |x ω - z₀| ≤ R ∧ |y ω - z₁| ≤ R)
  let f := fun ω => (⌊x ω / h⌋, ⌊y ω / h⌋)
  have hsub : S.image f ⊆ Icc (⌊z₀ / h⌋ - 1) (⌊z₀ / h⌋ + 1) ×ˢ
      Icc (⌊z₁ / h⌋ - 1) (⌊z₁ / h⌋ + 1) := by
    intro v hv
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hv
    have hx := (mem_filter.mp hω).2.1.trans hR
    have hy := (mem_filter.mp hω).2.2.trans hR
    have hx' : |x ω / h - z₀ / h| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, one_mul]
      exact hx
    have hy' : |y ω / h - z₁ / h| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, one_mul]
      exact hy
    exact mem_product.mpr ⟨floor_nearby_one hx', floor_nearby_one hy'⟩
  have hcard : (S.image f).card ≤ 9 := by
    apply (card_le_card hsub).trans
    simp only [card_product, Int.card_Icc]
    have hz (z : ℤ) : z + 1 + 1 - (z - 1) = 3 := by ring
    norm_num [hz]
  calc
    _ = ∑ v ∈ S.image f, fiberIn p S f v :=
      (sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem f hω) p).symm
    _ ≤ ∑ _v ∈ S.image f, C := by
      apply sum_le_sum
      intro v hv
      obtain ⟨ω, hω, rfl⟩ := mem_image.mp hv
      apply (fiberIn_mono hp (filter_subset _ _) f (f ω)).trans
      exact hcap ω (mem_filter.mp hω).1 (mem_filter.mp hω).2.1 (mem_filter.mp hω).2.2
    _ = ((S.image f).card : ℝ) * C := by simp
    _ ≤ 9 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
  (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def parameterPrefix (b : ℕ) (k : Fin D.M) : ℤ × ℤ :=
  (scalarPrefix 2 b (D.g k), scalarPrefix 2 b (D.e k))

theorem parameterPrefix_nested {b c : ℕ} (hbc : b ≤ c) {k l : Fin D.M}
    (h : D.parameterPrefix c k = D.parameterPrefix c l) :
    D.parameterPrefix b k = D.parameterPrefix b l := by
  apply Prod.ext
  · exact scalarPrefix_nested (by decide : 0 < 2) hbc
      (congrArg (fun p : ℤ × ℤ => p.1) h)
  · exact scalarPrefix_nested (by decide : 0 < 2) hbc
      (congrArg (fun p : ℤ × ℤ => p.2) h)

noncomputable def parameterParent (b : ℕ) (k : Fin D.M) : Finset (Fin D.M) :=
  univ.filter (fun l => D.parameterPrefix b l = D.parameterPrefix b k)

noncomputable def parameterMass (b : ℕ) (k : Fin D.M) : ℝ :=
  ∑ l ∈ D.parameterParent b k, D.ν l

theorem parameterMass_nonneg (b : ℕ) (k : Fin D.M) : 0 ≤ D.parameterMass b k :=
  sum_nonneg (fun l _ => D.label_nonneg l)

theorem parameterMass_eq_of_prefix {b : ℕ} {k l : Fin D.M}
    (h : D.parameterPrefix b k = D.parameterPrefix b l) :
    D.parameterMass b k = D.parameterMass b l := by
  simp only [parameterMass, parameterParent, h]

/-- The frozen joint child bound applies on every occupied dyadic parent. -/
theorem parameterMass_child (ht : r 1 = r 2) {b c : ℕ} (hbc : b ≤ c)
    (hc : ρ * 2 ^ c ≤ 1) (k : Fin D.M) :
    D.parameterMass c k ≤ ρ ^ (-κ) * 2 ^ (s * (b - c : ℝ)) * D.parameterMass b k := by
  simpa only [parameterMass, parameterParent, parameterPrefix, scalarPrefix,
    Prod.mk.injEq, Nat.cast_ofNat, mul_comm] using D.joint_child ht k b c hbc hc

/-- Conditioning on a full parameter parent has the local child ball
bound without the inverse mass of that parent. -/
theorem parameterParent_box (ht : r 1 = r 2) (hρ : 0 < ρ)
    {b c : ℕ} (hbc : b ≤ c) (hc : ρ * 2 ^ c ≤ 1)
    (k : Fin D.M) (z₀ z₁ R : ℝ) (hR : R ≤ 1 / (2 : ℝ) ^ c) :
    ∑ l ∈ (D.parameterParent b k).filter
        (fun l => |D.g l - z₀| ≤ R ∧ |D.e l - z₁| ≤ R), D.ν l ≤
      9 * (ρ ^ (-κ) * 2 ^ (s * (b - c : ℝ))) * D.parameterMass b k := by
  have hmesh : 0 < 1 / (2 : ℝ) ^ c := by positivity
  have hC : 0 ≤ ρ ^ (-κ) * 2 ^ (s * (b - c : ℝ)) * D.parameterMass b k :=
    mul_nonneg (by positivity) (D.parameterMass_nonneg b k)
  have h := weighted_box_of_cell_cap D.ν D.label_nonneg (D.parameterParent b k) D.g D.e
    hmesh hR hC z₀ z₁ (by
      intro l hl _ _
      have hparent := (mem_filter.mp hl).2
      have hle := D.parameterMass_child ht hbc hc l
      rw [D.parameterMass_eq_of_prefix hparent] at hle
      apply le_trans ?_ hle
      unfold fiberIn parameterMass parameterParent parameterPrefix scalarPrefix
      apply sum_le_sum_of_subset_of_nonneg
      · intro l' hl'
        simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hl' ⊢
        simpa only [one_div, div_inv_eq_mul, Nat.cast_ofNat, mul_comm] using hl'.2
      · intro l' _ _
        exact D.label_nonneg l')
  convert h using 1 <;> ring

theorem parameterParent_box_all (ht : r 1 = r 2) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (b J : ℕ) (hJ : ρ * 2 ^ (b + J) ≤ 1) (k : Fin D.M)
    (z₀ z₁ R : ℝ) (hRJ : 1 / (2 : ℝ) ^ J ≤ R) (hR1 : R ≤ 1) :
    ∑ l ∈ (D.parameterParent b k).filter
        (fun l => |D.g l - z₀| ≤ R / 2 ^ b ∧ |D.e l - z₁| ≤ R / 2 ^ b), D.ν l ≤
      (9 * 2 ^ s * ρ ^ (-κ)) * R ^ s * D.parameterMass b k := by
  have hR : 0 < R := (by positivity : (0 : ℝ) < 1 / 2 ^ J).trans_le hRJ
  obtain ⟨q, hqJ, hRq, hqR⟩ := dyadic_radius hR hR1 J hRJ
  have hc : ρ * 2 ^ (b + q) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.add_le_add_left hqJ b)) hρ.le).trans hJ
  have hmesh : R / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ (b + q) := by
    calc
      _ ≤ (1 / (2 : ℝ) ^ q) / (2 : ℝ) ^ b :=
        div_le_div_of_nonneg_right hRq (by positivity)
      _ = _ := by rw [pow_add]; field_simp; <;> ring
  have hpow : (2 : ℝ) ^ (s * (b - (b + q) : ℝ)) = (1 / (2 : ℝ) ^ q) ^ s := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
    push_cast
    ring
  have hM := D.parameterMass_nonneg b k
  have hbound := D.parameterParent_box ht hρ (Nat.le_add_right b q) hc k z₀ z₁
    (R / 2 ^ b) hmesh
  simp only [Nat.cast_add] at hbound
  rw [hpow] at hbound
  calc
    _ ≤ 9 * (ρ ^ (-κ) * (1 / (2 : ℝ) ^ q) ^ s) * D.parameterMass b k := hbound
    _ ≤ 9 * (ρ ^ (-κ) * (2 * R) ^ s) * D.parameterMass b k := by
      gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) hR.le]; ring

/-- The normalized local Frostman bound has no inverse original parent
mass. That mass cancels before the projection test is formed. -/
theorem parameterParent_conditional_cap (ht : r 1 = r 2) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (b J : ℕ) (hJ : ρ * 2 ^ (b + J) ≤ 1) (k : Fin D.M)
    (hM : 0 < D.parameterMass b k) (z₀ z₁ R : ℝ)
    (hRJ : 1 / (2 : ℝ) ^ J ≤ R) (hR1 : R ≤ 1) :
    (∑ l ∈ (D.parameterParent b k).filter
      (fun l => |D.g l - z₀| ≤ R / 2 ^ b ∧ |D.e l - z₁| ≤ R / 2 ^ b), D.ν l) /
        D.parameterMass b k ≤ (9 * 2 ^ s * ρ ^ (-κ)) * R ^ s := by
  exact (div_le_iff₀ hM).mpr
    (D.parameterParent_box_all ht hρ hs b J hJ k z₀ z₁ R hRJ hR1)

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
