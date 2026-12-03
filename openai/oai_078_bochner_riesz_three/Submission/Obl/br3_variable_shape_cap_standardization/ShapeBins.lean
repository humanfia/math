import Submission.Lib.BR3Transport

-- Adapted from this LOT tree: o040 branch x0145, commit e588684,
-- Submission/Obl/br3_transport_of_cap_bounds/ShapeBins.lean (written by session x0145),
-- moved into this obligation's namespace for o057.

namespace Submission.Obl.br3_variable_shape_cap_standardization

open scoped BigOperators
open Submission.Lib.BR3Transport

/-- Round a nonnegative aperture depth down on a fixed precision-independent mesh. -/
noncomputable def roundedDepth (ξ x : ℝ) : ℝ := ξ * ⌊x / ξ⌋₊

lemma roundedDepth_bounds {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 ≤ x) :
    0 ≤ roundedDepth ξ x ∧ roundedDepth ξ x ≤ x ∧ x < roundedDepth ξ x + ξ := by
  have hfloor := Nat.floor_le (div_nonneg hx hξ.le)
  have hlt := Nat.lt_floor_add_one (x / ξ)
  refine ⟨mul_nonneg hξ.le (Nat.cast_nonneg _), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hfloor hξ.le).trans_eq
      (by field_simp : ξ * (x / ξ) = x)
  · have hh := (div_lt_iff₀ hξ).mp hlt
    dsimp only [roundedDepth]
    nlinarith

lemma roundedDepth_mono {ξ x y : ℝ} (hξ : 0 < ξ) (hxy : x ≤ y) :
    roundedDepth ξ x ≤ roundedDepth ξ y := by
  apply mul_le_mul_of_nonneg_left _ hξ.le
  exact_mod_cast Nat.floor_le_floor (div_le_div_of_nonneg_right hxy hξ.le)

/-- Both positive aperture weights together lose at most `2ξ` under rounding. -/
lemma apertureWeight_rounding_loss {ξ γ b a : ℝ} (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    (1 + γ) * b + (1 - γ) * a ≤
      (1 + γ) * roundedDepth ξ b + (1 - γ) * roundedDepth ξ a + 2 * ξ := by
  have hbb := (roundedDepth_bounds hξ hb).2.2.le
  have haa := (roundedDepth_bounds hξ ha).2.2.le
  have h1 := mul_le_mul_of_nonneg_left hbb (by linarith : 0 ≤ 1 + γ)
  have h2 := mul_le_mul_of_nonneg_left haa (sub_nonneg.mpr hγ1)
  nlinarith

/-- Rounding down only enlarges the target rectangles. -/
lemma rounded_shape_compatible {ξ e b a t : ℝ} (hξ : 0 < ξ)
    (he : 0 < e) (he1 : e ≤ 1) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (V A z w r : ℂ) (c : ℝ)
    (hV : InRectangle V z r (e ^ b) (e ^ a))
    (hX : InRectangle (A + c • V) w r (e ^ (b + t)) (e ^ (a + t))) :
    InRectangle V z r (e ^ roundedDepth ξ b) (e ^ roundedDepth ξ a) ∧
      InRectangle (A + c • V) w r
        (e ^ (roundedDepth ξ b + t)) (e ^ (roundedDepth ξ a + t)) := by
  have hbb := (roundedDepth_bounds hξ hb).2.1
  have haa := (roundedDepth_bounds hξ ha).2.1
  exact ⟨⟨hV.1.trans (Real.rpow_le_rpow_of_exponent_ge he he1 hbb),
    hV.2.trans (Real.rpow_le_rpow_of_exponent_ge he he1 haa)⟩,
    hX.1.trans (Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)),
    hX.2.trans (Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith))⟩

/-- The number of possible bins depends only on the fixed horizon and mesh. -/
noncomputable def shapeBinCount (ξ K : ℝ) : ℕ := ⌊K / ξ⌋₊ + 1

/-- A bounded shape has a label in a fixed finite alphabet. -/
noncomputable def shapeBinTag (ξ K b a : ℝ) (hξ : 0 < ξ) (hba : b ≤ a) (haK : a ≤ K) :
    Fin (shapeBinCount ξ K) × Fin (shapeBinCount ξ K) :=
  (⟨⌊b / ξ⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (hba.trans haK) hξ.le))⟩,
   ⟨⌊a / ξ⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right haK hξ.le))⟩)

lemma shapeBinTag_determines_rounded_shape {ξ K b a b' a' : ℝ}
    (hξ : 0 < ξ) (hba : b ≤ a) (haK : a ≤ K) (hba' : b' ≤ a') (haK' : a' ≤ K)
    (htag : shapeBinTag ξ K b a hξ hba haK = shapeBinTag ξ K b' a' hξ hba' haK') :
    roundedDepth ξ b = roundedDepth ξ b' ∧ roundedDepth ξ a = roundedDepth ξ a' := by
  have hb := congrArg (fun q => (q.1 : ℕ)) htag
  have ha := congrArg (fun q => (q.2 : ℕ)) htag
  dsimp only [shapeBinTag] at hb ha
  constructor <;> unfold roundedDepth
  · rw [hb]
  · rw [ha]

/-- A pointwise aperture-weight loss gives the same loss in the transport
score. No cardinality of either finite alphabet enters. -/
lemma transportScore_weight_loss {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq σ] (p : ι → κ → ℝ) (μ : ι → ℝ) (c : κ → σ) (ω ω' : κ → ℝ)
    (e δ : ℝ) (hp : ∀ i j, 0 ≤ p i j) (hω : ∀ j, ω j ≤ ω' j + δ) :
    transportScore e ω p μ c ≤ transportScore e ω' p μ c +
      δ * (∑ i, ∑ j, p i j) := by
  have hh : (∑ i, ∑ j, p i j * ω j) ≤ ∑ i, ∑ j, p i j * (ω' j + δ) := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hω j) (hp i j)
  have heq : (∑ i, ∑ j, p i j * (ω' j + δ)) =
      (∑ i, ∑ j, p i j * ω' j) + δ * (∑ i, ∑ j, p i j) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [heq] at hh
  unfold transportScore
  linarith

end Submission.Obl.br3_variable_shape_cap_standardization
