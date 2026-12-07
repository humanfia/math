import Submission.Lib.EisensteinWeakDescent.IsogenyIndices
/-! Adapted from the merged o035 branch x0178, IsogenyChain.lean.
Comparison of a chain of isogenies on two systems of point groups. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyChain
open Submission.Lib.EisensteinWeakDescent.IsogenyIndices
open scoped BigOperators
noncomputable section
variable {A : ℕ → Type*} [∀ i, CommGroup (A i)] (f : ∀ i, A i →* A (i+1))
/-- The map from the first group through the first m layers. -/
def composite : (m : ℕ) → A 0 →* A m
  | 0 => MonoidHom.id _
  | m+1 => (f m).comp (composite m)
theorem finite_kernel (h : ∀ i, Finite (f i).ker) (m : ℕ) :
    Finite (composite f m).ker := by
  induction m with
  | zero => simp [composite]; infer_instance
  | succ m ih =>
    have := h m
    exact finite_ker_comp _ _
/-- The index-to-kernel ratio of a chain on any one group of points. -/
theorem ratio_product (h : ∀ i, Finite (f i).ker) (m : ℕ) :
    ((composite f m).range.index : ℚ) / Nat.card (composite f m).ker =
      ∏ i ∈ Finset.range m, ((f i).range.index : ℚ) / Nat.card (f i).ker := by
  induction m with
  | zero =>
    have hid : (MonoidHom.id (A 0)).range = ⊤ := MonoidHom.range_eq_top.mpr Function.surjective_id
    simp [composite, hid]
  | succ m ih =>
    have := h m
    have := finite_kernel f h m
    rw [composite, ratio_comp, Finset.prod_range_succ, ih]
/-- Finite index for the whole local isogeny forces finite index on every layer. -/
theorem finite_index_of_composite (h : ∀ i, Finite (f i).ker) (m : ℕ)
    [(composite f m).range.FiniteIndex] {i : ℕ} (hi : i < m) : (f i).range.FiniteIndex := by
  have := finite_kernel f h m
  have hn : ((composite f m).range.index : ℚ) / Nat.card (composite f m).ker ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [ratio_product f h m] at hn
  exact ⟨fun e ↦ (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_range.mpr hi)) (by rw [e]; norm_num)⟩
/-- For an injective sequence, the image indices multiply, including the case of infinite index. -/
theorem index_product (h : ∀ i, Function.Injective (f i)) (m : ℕ) :
    (composite f m).range.index = ∏ i ∈ Finset.range m, (f i).range.index := by
  induction m with
  | zero => simpa [composite] using (show (MonoidHom.id (A 0)).range = ⊤ from
      MonoidHom.range_eq_top.mpr Function.surjective_id)
  | succ m ih =>
    rw [composite, MonoidHom.range_comp, Subgroup.index_map_of_injective _ (h m), ih, Finset.prod_range_succ]
/-- Finite-index hypotheses need only cover the maps entering the composite. -/
theorem finite_index_upto (m : ℕ) (h : ∀ i < m, (f i).range.FiniteIndex) :
    (composite f m).range.FiniteIndex := by
  induction m with
  | zero =>
    have hid : (MonoidHom.id (A 0)).range = ⊤ := MonoidHom.range_eq_top.mpr Function.surjective_id
    simpa only [composite, hid] using (inferInstance : (⊤ : Subgroup (A 0)).FiniteIndex)
  | succ m ih =>
    have := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have := h m m.lt_succ_self
    exact finiteIndex_range_comp (composite f m) (f m)
variable {B : ℕ → Type*} [∀ i, CommGroup (B i)] (g : ∀ i, B i →* B (i+1))
/-- If local lifting on each layer bounds its rational ratio by a prescribed
factor times its local ratio, all the intermediate terms cancel. -/
theorem comparison (hf : ∀ i, Finite (f i).ker) (hg : ∀ i, Finite (g i).ker)
    (w : ℕ → ℕ) (m : ℕ)
    (h : ∀ i < m, ((f i).range.index : ℚ) / Nat.card (f i).ker ≤
      w i * (((g i).range.index : ℚ) / Nat.card (g i).ker)) :
    ((composite f m).range.index : ℚ) / Nat.card (composite f m).ker ≤
      (∏ i ∈ Finset.range m, (w i : ℚ)) *
        (((composite g m).range.index : ℚ) / Nat.card (composite g m).ker) := by
  rw [ratio_product f hf, ratio_product g hg, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro i hi
    exact h i (Finset.mem_range.mp hi)
/-- When the toric local denominator absorbs the product of the layer
factors, the rational cokernel is no bigger than the rational kernel. -/
theorem index_le_kernel (hf : ∀ i, Finite (f i).ker) (hg : ∀ i, Finite (g i).ker)
    (w : ℕ → ℕ) (m : ℕ)
    (h : ∀ i < m, ((f i).range.index : ℚ) / Nat.card (f i).ker ≤
      w i * (((g i).range.index : ℚ) / Nat.card (g i).ker))
    (htor : (∏ i ∈ Finset.range m, w i) * (composite g m).range.index ≤ Nat.card (composite g m).ker) :
    (composite f m).range.index ≤ Nat.card (composite f m).ker := by
  have := finite_kernel f hf m
  have := finite_kernel g hg m
  have h₁ : 0 < (Nat.card (composite f m).ker : ℚ) := by exact_mod_cast Nat.card_pos
  have h₂ : 0 < (Nat.card (composite g m).ker : ℚ) := by exact_mod_cast Nat.card_pos
  have hc := comparison f g hf hg w m h
  rw [← Nat.cast_prod, ← mul_div_assoc] at hc
  have hle : (↑(∏ i ∈ Finset.range m, w i) : ℚ) * (composite g m).range.index ≤
      Nat.card (composite g m).ker := by exact_mod_cast htor
  exact_mod_cast (div_le_one h₁).mp (hc.trans ((div_le_one h₂).mpr hle))
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyChain
