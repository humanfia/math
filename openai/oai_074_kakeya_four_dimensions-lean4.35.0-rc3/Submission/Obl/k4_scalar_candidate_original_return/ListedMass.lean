import Submission.Obl.k4_scalar_candidate_original_return.Defs

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set
open scoped ENNReal

/-- A list of size at most D bounds the multiplicity of all successful
label events. Thus summed success loses at most D when converted to union mass. -/
theorem listed_sum_le_union {X : Type*} [MeasurableSpace X] {m D : ℕ}
    (μ : Measure X) (C : Fin m → Set X) (hC : ∀ i, MeasurableSet (C i))
    (L : X → Finset (Fin m)) (hL : ∀ i, MeasurableSet {x | i ∈ L x})
    (hD : ∀ x, (L x).card ≤ D) :
    (∑ i, μ {x | x ∈ C i ∧ i ∈ L x}) ≤
      (D : ENNReal) * μ {x | ∃ i, x ∈ C i ∧ i ∈ L x} := by
  classical
  let E : Fin m → Set X := fun i => {x | x ∈ C i ∧ i ∈ L x}
  let U : Set X := ⋃ i, E i
  have hE (i : Fin m) : MeasurableSet (E i) := (hC i).inter (hL i)
  have hU : MeasurableSet U := MeasurableSet.iUnion hE
  have hsum (x : X) : (∑ i, (E i).indicator (1 : X → ENNReal) x) ≤
      U.indicator (fun _ => (D : ENNReal)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      let S : Finset (Fin m) := Finset.univ.filter (fun i => x ∈ E i)
      have hS : S ⊆ L x := by
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2
      have heq : (∑ i, (E i).indicator (1 : X → ENNReal) x) = (S.card : ENNReal) := by
        calc
          _ = ∑ i : Fin m, if x ∈ E i then (1 : ENNReal) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : x ∈ E i <;> simp [hi]
          _ = ∑ _i ∈ S, (1 : ENNReal) :=
            (Finset.sum_filter (s := Finset.univ) (fun i => x ∈ E i)
              (fun _ : Fin m => (1 : ENNReal))).symm
          _ = _ := by simp
      rw [heq]
      exact_mod_cast (Finset.card_le_card hS).trans (hD x)
    · rw [indicator_of_notMem hx]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)) _
  have hmeasure (i : Fin m) : μ (E i) = ∫⁻ x, (E i).indicator (1 : X → ENNReal) x ∂μ :=
    (lintegral_indicator_one (hE i)).symm
  change (∑ i, μ (E i)) ≤ _
  simp_rw [hmeasure]
  have hlin := lintegral_finsetSum (μ := μ) (f := fun i x =>
    (E i).indicator (1 : X → ENNReal) x) Finset.univ
    (fun i _ => measurable_const.indicator (hE i))
  rw [← hlin]
  apply (lintegral_mono hsum).trans_eq
  have hh := lintegral_indicator_const (μ := μ) hU (D : ENNReal)
  have hUeq : U = {x | ∃ i, x ∈ C i ∧ i ∈ L x} := by
    ext x
    simp [U, E]
  rw [← hUeq]
  exact hh

/-- The list multiplicity bound also respects the unchanged world weights
and original world laws. -/
theorem weighted_listed_sum_le_union {X : Type*} [MeasurableSpace X] {W m D : ℕ}
    (μ : Fin W → Measure X) (ω : Fin W → ℝ) (γ : Fin m → Fin W)
    (C : Fin m → Set X) (hC : ∀ i, MeasurableSet (C i))
    (L : Fin W → X → Finset (Fin m))
    (hL : ∀ a i, MeasurableSet {x | i ∈ L a x})
    (hD : ∀ a x, (L a x).card ≤ D) :
    (∑ i, ENNReal.ofReal (ω (γ i)) * μ (γ i) {x | x ∈ C i ∧ i ∈ L (γ i) x}) ≤
      (D : ENNReal) * ∑ a, ENNReal.ofReal (ω a) * μ a {x | ∃ i, γ i = a ∧ x ∈ C i} := by
  classical
  have hlocal (a : Fin W) :
      (∑ i, μ a {x | (γ i = a ∧ x ∈ C i) ∧ i ∈ L a x}) ≤
        (D : ENNReal) * μ a {x | ∃ i, γ i = a ∧ x ∈ C i} := by
    have hCa (i : Fin m) : MeasurableSet {x | γ i = a ∧ x ∈ C i} := by
      by_cases hγ : γ i = a
      · simpa [hγ] using hC i
      · simpa [hγ] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
    apply (listed_sum_le_union (μ a) (fun i => {x | γ i = a ∧ x ∈ C i}) hCa
      (L a) (hL a) (hD a)).trans
    apply mul_le_mul_right
    apply measure_mono
    rintro x ⟨i, ⟨hγ, hx⟩, _⟩
    exact ⟨i, hγ, hx⟩
  have heq : (∑ i, ENNReal.ofReal (ω (γ i)) * μ (γ i) {x | x ∈ C i ∧ i ∈ L (γ i) x}) =
      ∑ a, ENNReal.ofReal (ω a) * ∑ i, μ a {x | (γ i = a ∧ x ∈ C i) ∧ i ∈ L a x} := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hterm (a : Fin W) :
        ENNReal.ofReal (ω a) * μ a {x | (γ i = a ∧ x ∈ C i) ∧ i ∈ L a x} =
        if γ i = a then ENNReal.ofReal (ω (γ i)) *
          μ (γ i) {x | x ∈ C i ∧ i ∈ L (γ i) x} else 0 := by
      by_cases hγ : γ i = a
      · subst a
        simp
      · simp [hγ]
    simp_rw [hterm]
    simp
  rw [heq]
  calc
    _ ≤ ∑ a, ENNReal.ofReal (ω a) *
        ((D : ENNReal) * μ a {x | ∃ i, γ i = a ∧ x ∈ C i}) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hlocal a) zero_le)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ac_rfl

end Submission.Obl.k4_scalar_candidate_original_return
