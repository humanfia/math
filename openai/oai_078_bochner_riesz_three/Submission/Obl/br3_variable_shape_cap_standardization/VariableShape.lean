import Mathlib
import Submission.Lib.BR3Transport
import Submission.Obl.br3_transport_score_row_conditioning.Score
import Submission.Obl.br3_variable_shape_cap_standardization.ColumnTagSplit
import Submission.Obl.br3_variable_shape_cap_standardization.ShapeBins

-- Written by session x0147 on o040 (branch x0147, commit eac5020), moved into this
-- obligation's namespace for o057.

/-!
# From fixed column shapes to variable column shapes

This is the content of o057 (`br3_variable_shape_cap_standardization`):
the cap-transport estimate for tables whose columns all have one shape `(b, a)`
implies it for tables with arbitrary column shapes `(b j, a j)`.

Bin the column shapes on a fixed mesh `ξ` (x0145's `ShapeBins`), split the
table along the bin tag (`tscore_le_tag_mixture`), and apply the fixed-shape
estimate to each component, at the rounded-down shape and the raised cap level
`h + log (1 / π z) / ℓ`.  The costs are `2ξ` for rounding,
`3 log (#tags) / ℓ` for splitting, and `H(tag) / ℓ ≤ log (#tags) / ℓ` for the
levels.
-/

open Finset

namespace Submission.Obl.br3_variable_shape_cap_standardization

open Submission.Obl.br3_transport_score_row_conditioning
open Submission.Lib.BR3Transport

/-- The fixed-shape cap-transport property (o057's hypothesis). -/
def FixedShapeProp : Prop :=
  ∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a + t ≤ L → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A₀ i‖ ≤ D) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b ∧ |((V i - z j) * r j).im| ≤ e ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ e ^ (b + t) ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ e ^ (a + t)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧ |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧ |((A₀ i - W) * R).im| ≤ e ^ A), μ i ≤ e ^ ((1 + γ) * B + (1 - γ) * A - h)) → ((1 + γ) * b + (1 - γ) * a) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ

/-- The variable-shape cap-transport property (o040's conclusion). -/
def VariableShapeProp : Prop :=
  ∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A₀ i‖ ≤ D) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧ |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧ |((A₀ i - W) * R).im| ≤ e ^ A), μ i ≤ e ^ ((1 + γ) * B + (1 - γ) * A - h)) → (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ

/-- The frozen score, written with explicit marginals, is `tscore`. -/
lemma frozen_score_eq_tscore {n m : ℕ} (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ)
    (ν : Fin m → ℝ) (ω c : Fin m → ℝ) (ℓ : ℝ)
    (hμ : ∀ i, μ i = ∑ j, p i j) (hν : ∀ j, ν j = ∑ i, p i j) :
    (∑ j, ν j * ω j) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
      2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / ℓ =
      tscore ω c ℓ p := by
  have hμ' : μ = fun i => ∑ j, p i j := funext hμ
  have hν' : ν = fun j => ∑ i, p i j := funext hν
  subst hμ' hν'
  rfl

/-- Raising a cap level by `log (1 / π) / log (1 / e)` divides the cap bound by `π`. -/
lemma rpow_level_shift {e π : ℝ} (he : 0 < e) (he1 : e < 1) (hπ : 0 < π) (x : ℝ) :
    e ^ (x - Real.log (1 / π) / Real.log (1 / e)) = e ^ x / π := by
  have hℓ : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  rw [Real.rpow_sub he]
  congr 1
  rw [Real.rpow_def_of_pos he]
  have hle : Real.log e = -Real.log (1 / e) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hle]
  have : -Real.log (1 / e) * (Real.log (1 / π) / Real.log (1 / e)) = Real.log π := by
    field_simp
    rw [one_div, Real.log_inv, neg_neg]
  rw [this, Real.exp_log hπ]

/-- Fixed shapes imply variable shapes (o057). -/
theorem variableShape_of_fixedShape (hFS : FixedShapeProp) : VariableShapeProp := by
  classical
  intro γ κ K τ D hγ hγ1 hκ hτ hτK hD
  set ξ : ℝ := κ / 6 with hξdef
  have hξ : 0 < ξ := by positivity
  set N : ℕ := shapeBinCount ξ K with hNdef
  set Λ : ℝ := Real.log ((N * N : ℕ) : ℝ) with hΛ
  have hΛnn : 0 ≤ Λ := Real.log_natCast_nonneg _
  obtain ⟨e₁, he₁, hFS'⟩ := hFS γ (κ / 3) K τ D hγ hγ1 (by positivity) hτ hτK hD
  set e₂ : ℝ := Real.exp (-(12 * Λ / κ)) with he₂def
  have he₂ : 0 < e₂ := Real.exp_pos _
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro e he he1 t L htτ htL hLK n m p μ ν V A₀ b a c r z w h hp hsum hμ hν hVA hshape hsep
    hcompat hcap
  have he1' : e < 1 := lt_of_lt_of_le he1 (min_le_right _ _)
  have hee₁ : e < min e₁ 1 := lt_of_lt_of_le he1 (min_le_min_right 1 (min_le_left _ _))
  have hee₂ : e < e₂ := lt_of_lt_of_le he1 ((min_le_left _ _).trans (min_le_right _ _))
  set ℓ : ℝ := Real.log (1 / e) with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div he).mpr he1')
  have hℓbig : 12 * Λ / κ ≤ ℓ := by
    have h1 : Real.log e < Real.log e₂ := Real.log_lt_log he hee₂
    rw [he₂def, Real.log_exp] at h1
    have h2 : ℓ = -Real.log e := by rw [hℓdef, one_div, Real.log_inv]
    linarith
  have hΛℓ : 4 * Λ / ℓ ≤ κ / 3 := by
    rw [div_le_iff₀ hℓ]
    have := (div_le_iff₀ hκ).mp hℓbig
    nlinarith
  have ht0 : 0 < t := lt_of_lt_of_le hτ htτ
  have haK : ∀ j, a j ≤ K := fun j => by linarith [(hshape j).2.2.1]
  -- the shape tag
  let tag : Fin m → Fin N × Fin N := fun j =>
    shapeBinTag ξ K (b j) (a j) hξ (hshape j).2.1 (haK j)
  let ζ : Fin m → Fin (N * N) := fun j => finProdFinEquiv (tag j)
  let bbar : Fin (N * N) → ℝ := fun y => ξ * ((finProdFinEquiv.symm y).1 : ℕ)
  let abar : Fin (N * N) → ℝ := fun y => ξ * ((finProdFinEquiv.symm y).2 : ℕ)
  have hbbar : ∀ j, bbar (ζ j) = roundedDepth ξ (b j) := by
    intro j
    simp only [bbar, ζ, Equiv.symm_apply_apply, tag, shapeBinTag, roundedDepth]
  have habar : ∀ j, abar (ζ j) = roundedDepth ξ (a j) := by
    intro j
    simp only [abar, ζ, Equiv.symm_apply_apply, tag, shapeBinTag, roundedDepth]
  -- the weights
  set ω : Fin m → ℝ := fun j => (1 + γ) * b j + (1 - γ) * a j with hωdef
  have hscore : (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) -
      (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / ℓ =
      tscore ω c ℓ p := frozen_score_eq_tscore p μ ν ω c ℓ hμ hν
  rw [hscore]
  -- split along the tag
  have hsplit := tscore_le_tag_mixture ζ ω c hℓ hp hsum
  rw [← hΛ] at hsplit
  set π : Fin (N * N) → ℝ := fun y => tagMass p ζ y with hπdef
  -- the bound on each component
  have hcomp : ∀ y, π y * tscore ω c ℓ (tagRestr p ζ y) ≤
      π y * (h + Real.log (1 / π y) / ℓ + γ * t + κ / 3 + 2 * ξ) := by
    intro y
    rcases (tagMass_nonneg ζ hp y).eq_or_lt with h0 | hπpos
    · change tagMass p ζ y * _ ≤ tagMass p ζ y * _
      rw [← h0]; simp
    change 0 < tagMass p ζ y at hπpos
    apply mul_le_mul_of_nonneg_left _ hπpos.le
    -- a column of this tag
    obtain ⟨j₀, hj₀, i₀, hpi₀⟩ : ∃ j₀, ζ j₀ = y ∧ ∃ i₀, 0 < p i₀ j₀ := by
      by_contra hne
      push Not at hne
      have : tagMass p ζ y = 0 := by
        unfold tagMass tagRow
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hjy
        · exact le_antisymm (hne j hjy i) (hp i j)
        · rfl
      linarith
    set q := tagRestr p ζ y with hqdef
    have hq : ∀ i j, 0 ≤ q i j := tagRestr_nonneg ζ hp y
    have hqsum : ∑ i, ∑ j, q i j = 1 := sum_tagRestr ζ y hπpos
    have hqpos : ∀ i j, 0 < q i j → ζ j = y ∧ 0 < p i j := by
      intro i j hij
      by_cases hjy : ζ j = y
      · refine ⟨hjy, ?_⟩
        have : q i j = p i j / tagMass p ζ y := by simp [hqdef, tagRestr, hjy]
        rw [this] at hij
        exact (div_pos_iff_of_pos_right hπpos).mp hij
      · have : q i j = 0 := by simp [hqdef, tagRestr, hjy]
        linarith
    -- the rounded shape of this tag
    have hb0 : 0 ≤ bbar y := mul_nonneg hξ.le (Nat.cast_nonneg _)
    have hba : bbar y ≤ abar y := by
      rw [← hj₀, hbbar, habar]
      exact roundedDepth_mono hξ (hshape j₀).2.1
    have haL : abar y + t ≤ L := by
      rw [← hj₀, habar]
      have := (roundedDepth_bounds hξ ((hshape j₀).1.trans (hshape j₀).2.1)).2.1
      linarith [(hshape j₀).2.2.1]
    -- compatibility at the rounded shape
    have hqcompat : ∀ i j, 0 < q i j →
        |((V i - z j) * r j).re| ≤ e ^ bbar y ∧ |((V i - z j) * r j).im| ≤ e ^ abar y ∧
        |((A₀ i + c j • V i - w j) * r j).re| ≤ e ^ (bbar y + t) ∧
        |((A₀ i + c j • V i - w j) * r j).im| ≤ e ^ (abar y + t) := by
      intro i j hij
      obtain ⟨hjy, hpij⟩ := hqpos i j hij
      obtain ⟨h1, h2, h3, h4⟩ := hcompat i j hpij
      have hr := rounded_shape_compatible hξ he he1'.le (hshape j).1
        ((hshape j).1.trans (hshape j).2.1) (V i) (A₀ i) (z j) (w j) (r j) (c j)
        ⟨h1, h2⟩ ⟨h3, h4⟩
      rw [← hjy, hbbar, habar]
      exact ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩
    -- cap bound at the raised level
    set hy : ℝ := h + Real.log (1 / π y) / ℓ with hhy
    have hqcap : ∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 →
        ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧
          |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧
          |((A₀ i - W) * R).im| ≤ e ^ A), (∑ j, q i j) ≤
          e ^ ((1 + γ) * B + (1 - γ) * A - hy) := by
      intro B A R Z W hB hBA hA hR
      have hc := hcap B A R Z W hB hBA hA hR
      calc ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧
            |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧
            |((A₀ i - W) * R).im| ≤ e ^ A), (∑ j, q i j)
          ≤ ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧
            |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧
            |((A₀ i - W) * R).im| ≤ e ^ A), μ i / π y := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hμ i]
            exact tagRestr_row_le ζ hp y i
        _ = (∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ e ^ B ∧
            |((V i - Z) * R).im| ≤ e ^ A ∧ |((A₀ i - W) * R).re| ≤ e ^ B ∧
            |((A₀ i - W) * R).im| ≤ e ^ A), μ i) / π y := by rw [Finset.sum_div]
        _ ≤ e ^ ((1 + γ) * B + (1 - γ) * A - h) / π y :=
            div_le_div_of_nonneg_right hc hπpos.le
        _ = e ^ ((1 + γ) * B + (1 - γ) * A - hy) := by
            rw [hhy, show (1 + γ) * B + (1 - γ) * A - (h + Real.log (1 / π y) / ℓ) =
              ((1 + γ) * B + (1 - γ) * A - h) - Real.log (1 / π y) / ℓ by ring]
            rw [rpow_level_shift he he1' hπpos]
    have hfs := hFS' e he hee₁ t L htτ htL hLK (bbar y) (abar y) hb0 hba haL n m q
      (fun i => ∑ j, q i j) (fun j => ∑ i, q i j) V A₀ c r z w hy hq hqsum
      (fun i => rfl) (fun j => rfl) hVA (fun j => ⟨(hshape j).2.2.2.1, (hshape j).2.2.2.2⟩)
      hsep hqcompat hqcap
    -- compare the weights
    have hweight : ∑ j, (∑ i, q i j) * ω j ≤
        ((1 + γ) * bbar y + (1 - γ) * abar y) + 2 * ξ := by
      have hle : ∀ j, (∑ i, q i j) * ω j ≤
          (∑ i, q i j) * (((1 + γ) * bbar y + (1 - γ) * abar y) + 2 * ξ) := by
        intro j
        rcases (Finset.sum_nonneg fun i _ => hq i j : 0 ≤ ∑ i, q i j).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · obtain ⟨i, hi⟩ : ∃ i, 0 < q i j := by
            by_contra hall
            push Not at hall
            have : ∑ i, q i j ≤ 0 := Finset.sum_nonpos fun i _ => hall i
            linarith
          obtain ⟨hjy, _⟩ := hqpos i j hi
          apply mul_le_mul_of_nonneg_left _ hpos.le
          have hl := apertureWeight_rounding_loss hξ hγ.le hγ1.le (hshape j).1
            ((hshape j).1.trans (hshape j).2.1)
          rw [← hjy, hbbar, habar]
          exact hl
      calc ∑ j, (∑ i, q i j) * ω j
          ≤ ∑ j, (∑ i, q i j) * (((1 + γ) * bbar y + (1 - γ) * abar y) + 2 * ξ) :=
            Finset.sum_le_sum fun j _ => hle j
        _ = ((1 + γ) * bbar y + (1 - γ) * abar y) + 2 * ξ := by
            rw [← Finset.sum_mul, Finset.sum_comm, hqsum, one_mul]
    have heq := frozen_score_eq_tscore q (fun i => ∑ j, q i j) (fun j => ∑ i, q i j) ω c ℓ
      (fun i => rfl) (fun j => rfl)
    rw [← heq]
    have hfs' : ((1 + γ) * bbar y + (1 - γ) * abar y) -
        (∑ i, ∑ j, q i j * (Real.log (q i j / ((∑ j, q i j) * ∑ i, q i j)) +
          2 * Real.log ((∑ k, if c k = c j then q i k else 0) / ∑ j, q i j))) / ℓ ≤
        hy + γ * t + κ / 3 := hfs
    linarith
  -- average the component bounds
  have hπsum : ∑ y, π y = 1 := by
    simp only [hπdef]
    rw [sum_tagMass, hsum]
  have hent : ∑ y, π y * Real.log (1 / π y) ≤ Λ := by
    have hb := Submission.Lib.BR3Transport.sum_mul_log_mass_le (fun y => π y)
      (fun y => tagMass_nonneg ζ hp y)
    simp only [Fintype.card_fin] at hb
    rw [hπsum, Real.log_one, one_mul] at hb
    have : ∑ y, π y * Real.log (1 / π y) = ∑ y, π y * (0 - Real.log (π y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [one_div, Real.log_inv]; ring
    rw [this, hΛ]
    exact_mod_cast hb
  have havg : ∑ y, π y * (h + Real.log (1 / π y) / ℓ + γ * t + κ / 3 + 2 * ξ) =
      h + γ * t + κ / 3 + 2 * ξ + (∑ y, π y * Real.log (1 / π y)) / ℓ := by
    have : ∀ y, π y * (h + Real.log (1 / π y) / ℓ + γ * t + κ / 3 + 2 * ξ) =
        π y * (h + γ * t + κ / 3 + 2 * ξ) + π y * Real.log (1 / π y) / ℓ := by
      intro y; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπsum, one_mul, Finset.sum_div]
  have hsum_comp := Finset.sum_le_sum fun y (_ : y ∈ univ) => hcomp y
  rw [havg] at hsum_comp
  have hentℓ : (∑ y, π y * Real.log (1 / π y)) / ℓ ≤ Λ / ℓ :=
    div_le_div_of_nonneg_right hent hℓ.le
  have hsplit' : tscore ω c ℓ p ≤ ∑ y, π y * tscore ω c ℓ (tagRestr p ζ y) + 3 * Λ / ℓ :=
    hsplit
  have h4 : 3 * Λ / ℓ + Λ / ℓ = 4 * Λ / ℓ := by ring
  have hξκ : 2 * ξ = κ / 3 := by rw [hξdef]; ring
  linarith

end Submission.Obl.br3_variable_shape_cap_standardization
