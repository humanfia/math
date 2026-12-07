import Submission.Obl.br3_affine_block_law_closure_rules.ParameterChildren

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
  (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def localLaw (b : ℕ) (k l : Fin D.M) : ℝ :=
  if l ∈ D.parameterParent b k then D.ν l / D.parameterMass b k else 0

noncomputable def localCoord (f : Fin D.M → ℝ) (b : ℕ) (k l : Fin D.M) : ℝ :=
  if l ∈ D.parameterParent b k then (2 : ℝ) ^ b * f l - ⌊(2 : ℝ) ^ b * f k⌋ else 0

theorem localLaw_nonneg (b : ℕ) (k l : Fin D.M) : 0 ≤ D.localLaw b k l := by
  unfold localLaw
  split_ifs
  · exact div_nonneg (D.label_nonneg l) (D.parameterMass_nonneg b k)
  · exact le_rfl

theorem localLaw_event (b : ℕ) (k : Fin D.M) (event : Fin D.M → Prop) [DecidablePred event] :
    ∑ l ∈ univ.filter event, D.localLaw b k l =
      (∑ l ∈ (D.parameterParent b k).filter event, D.ν l) / D.parameterMass b k := by
  unfold localLaw parameterParent
  simp only [sum_filter, sum_div, mem_filter, mem_univ, true_and, ite_div, zero_div]
  apply sum_congr rfl
  intro l _
  by_cases hmem : D.parameterPrefix b l = D.parameterPrefix b k <;>
    by_cases hevent : event l <;> simp [hmem, hevent]

theorem localLaw_total (b : ℕ) (k : Fin D.M) (hM : 0 < D.parameterMass b k) :
    ∑ l, D.localLaw b k l = 1 := by
  have h := D.localLaw_event b k (fun _ => True)
  simp only [filter_true] at h
  change (∑ l, D.localLaw b k l) = D.parameterMass b k / D.parameterMass b k at h
  rw [div_self hM.ne'] at h
  exact h

private theorem abs_sub_floor_of_floor_eq {u v : ℝ} (h : ⌊u⌋ = ⌊v⌋) : |u - ⌊v⌋| ≤ 1 := by
  have hlo := Int.floor_le u
  have hhi := Int.lt_floor_add_one u
  rw [h] at hlo hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem localCoord_bound (f : Fin D.M → ℝ) (b : ℕ) (k : Fin D.M)
    (hf : ∀ l ∈ D.parameterParent b k, ⌊(2 : ℝ) ^ b * f l⌋ = ⌊(2 : ℝ) ^ b * f k⌋)
    (l : Fin D.M) : |D.localCoord f b k l| ≤ 1 := by
  unfold localCoord
  split_ifs with hl
  · exact abs_sub_floor_of_floor_eq (hf l hl)
  · norm_num

/-- Guarding zero point weights gives unit-square coordinates at every
point index, as required by the finite projection interface. -/
theorem local_point_bound (b : ℕ) (k l : Fin D.M) :
    |D.localCoord D.g b k l| ≤ 1 ∧ |D.localCoord D.e b k l| ≤ 1 := by
  constructor
  · apply D.localCoord_bound D.g b k _ l
    intro a ha
    have h := congrArg (fun p : ℤ × ℤ => p.1) (mem_filter.mp ha).2
    simpa only [parameterPrefix, scalarPrefix, Nat.cast_ofNat] using h
  · apply D.localCoord_bound D.e b k _ l
    intro a ha
    have h := congrArg (fun p : ℤ × ℤ => p.2) (mem_filter.mp ha).2
    simpa only [parameterPrefix, scalarPrefix, Nat.cast_ofNat] using h

theorem localCoord_rescale (f : Fin D.M → ℝ) (b : ℕ) (k l : Fin D.M)
    (hl : l ∈ D.parameterParent b k) (z : ℝ) :
    f l - (⌊(2 : ℝ) ^ b * f k⌋ + z) / (2 : ℝ) ^ b =
      (D.localCoord f b k l - z) / (2 : ℝ) ^ b := by
  rw [localCoord, ite_eq_left hl]
  field_simp
  <;> ring

/-- The actual normalized rescaled point population on a parameter
parent satisfies the local Frostman bound at every intermediate radius. -/
theorem localLaw_square_cap (ht : r 1 = r 2) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (b J : ℕ) (hJ : ρ * 2 ^ (b + J) ≤ 1) (k : Fin D.M)
    (hM : 0 < D.parameterMass b k) (z₀ z₁ R : ℝ)
    (hRJ : 1 / (2 : ℝ) ^ J ≤ R) (hR1 : R ≤ 1) :
    ∑ l ∈ univ.filter (fun l => |D.localCoord D.g b k l - z₀| ≤ R ∧
        |D.localCoord D.e b k l - z₁| ≤ R), D.localLaw b k l ≤
      (9 * 2 ^ s * ρ ^ (-κ)) * R ^ s := by
  rw [D.localLaw_event]
  have hpow : 0 < (2 : ℝ) ^ b := by positivity
  let c₀ := (⌊(2 : ℝ) ^ b * D.g k⌋ + z₀) / (2 : ℝ) ^ b
  let c₁ := (⌊(2 : ℝ) ^ b * D.e k⌋ + z₁) / (2 : ℝ) ^ b
  have hsub : (D.parameterParent b k).filter
        (fun l => |D.localCoord D.g b k l - z₀| ≤ R ∧ |D.localCoord D.e b k l - z₁| ≤ R) ⊆
      (D.parameterParent b k).filter
        (fun l => |D.g l - c₀| ≤ R / 2 ^ b ∧ |D.e l - c₁| ≤ R / 2 ^ b) := by
    intro l hl
    obtain ⟨hlP, hg, he⟩ := mem_filter.mp hl
    apply mem_filter.mpr ⟨hlP, ?_⟩
    constructor
    · change |D.g l - (⌊(2 : ℝ) ^ b * D.g k⌋ + z₀) / (2 : ℝ) ^ b| ≤ _
      rw [D.localCoord_rescale D.g b k l hlP z₀, abs_div, abs_of_pos hpow]
      exact div_le_div_of_nonneg_right hg hpow.le
    · change |D.e l - (⌊(2 : ℝ) ^ b * D.e k⌋ + z₁) / (2 : ℝ) ^ b| ≤ _
      rw [D.localCoord_rescale D.e b k l hlP z₁, abs_div, abs_of_pos hpow]
      exact div_le_div_of_nonneg_right he hpow.le
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => D.label_nonneg l)
  exact (div_le_div_of_nonneg_right hsum hM.le).trans
    (D.parameterParent_conditional_cap ht hρ hs b J hJ k hM c₀ c₁ R hRJ hR1)

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
