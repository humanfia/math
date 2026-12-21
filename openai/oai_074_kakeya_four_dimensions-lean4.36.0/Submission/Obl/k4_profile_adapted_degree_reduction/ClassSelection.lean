import Mathlib
import Submission.Lib.K4PolynomialRemezThree.Comparison

/-!
# Class selection with a polynomial Remez extension

A finite family of classes covers a source set of positive finite mass. One class carries at
least a `1/|T|` share of the mass. A base-density cap turns that share into a lower bound
`1/(Λ|T|)` on the (outer) volume of the class's base points. The polynomial Remez inequality in
three variables then extends any pointwise test bound, holding on that class's base points, to
the whole unit cube. The loss depends only on the degree, the cap `Λ` and the class count.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MeasureTheory Set MvPolynomial

noncomputable section

/-- Pigeonhole over a finite class set covering a set of positive mass. -/
theorem exists_heavy_class {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω)
    (hpos : μ S ≠ 0) {ι : Type*} (T : Finset ι) (cls : Ω → ι)
    (hcls : ∀ ω ∈ S, cls ω ∈ T) :
    ∃ t ∈ T, μ S ≤ (T.card : ENNReal) * μ (S ∩ cls ⁻¹' {t}) := by
  classical
  have hT : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hpos
    have hSe : S = ∅ := by
      ext ω
      simp only [mem_empty_iff_false, iff_false]
      intro hω
      have h' := hcls ω hω
      simp [h] at h'
    rw [hSe, measure_empty]
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun s => μ (S ∩ cls ⁻¹' {s})) hT
  refine ⟨t, ht, ?_⟩
  have hcover : S ⊆ ⋃ s ∈ T, S ∩ cls ⁻¹' {s} := by
    intro ω hω
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨cls ω, hcls ω hω, hω, rfl⟩
  calc μ S ≤ μ (⋃ s ∈ T, S ∩ cls ⁻¹' {s}) := measure_mono hcover
    _ ≤ ∑ s ∈ T, μ (S ∩ cls ⁻¹' {s}) := measure_biUnion_finset_le T _
    _ ≤ ∑ _s ∈ T, μ (S ∩ cls ⁻¹' {t}) := Finset.sum_le_sum (fun s hs => hmax s hs)
    _ = (T.card : ENNReal) * μ (S ∩ cls ⁻¹' {t}) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- A base-density cap bounds the mass of any subset by the outer volume of its base image. -/
theorem measure_le_cap_image {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S St : Set Ω) (hSt : St ⊆ S) (Z : Ω → Fin 3 → ℝ) (Λ : ℝ)
    (hcap : ∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal Λ * μ S * volume E) :
    μ St ≤ ENNReal.ofReal Λ * μ S * volume (Z '' St) := by
  have hE := measurableSet_toMeasurable volume (Z '' St)
  have hsub : St ⊆ S ∩ Z ⁻¹' (toMeasurable volume (Z '' St)) := by
    intro ω hω
    exact ⟨hSt hω, subset_toMeasurable volume (Z '' St) (mem_image_of_mem Z hω)⟩
  calc μ St ≤ μ (S ∩ Z ⁻¹' (toMeasurable volume (Z '' St))) := measure_mono hsub
    _ ≤ ENNReal.ofReal Λ * μ S * volume (toMeasurable volume (Z '' St)) := hcap _ hE
    _ = ENNReal.ofReal Λ * μ S * volume (Z '' St) := by rw [measure_toMeasurable]

/-- **Class selection with Remez.** If every point of a capped source set satisfies the
polynomial tests of its own class, one class carries a `1/|T|` share of the mass and its tests
hold on the whole unit cube, with a loss depending only on the degree, `Λ` and `|T|`. -/
theorem exists_class_remez {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Set Ω) (hpos : μ S ≠ 0)
    (Z : Ω → Fin 3 → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hcap : ∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal Λ * μ S * volume E)
    (hbox : ∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1)
    {ι : Type*} (T : Finset ι) (cls : Ω → ι) (hcls : ∀ ω ∈ S, cls ω ∈ T)
    (D k : ℕ) (Φ : ι → Fin k → MvPolynomial (Fin 3) ℝ)
    (hΦ : ∀ t i, (Φ t i).totalDegree ≤ D)
    (η : ℝ) (hη : 0 ≤ η) (htest : ∀ ω ∈ S, ∀ i, |eval (Z ω) (Φ (cls ω) i)| ≤ η) :
    ∃ t ∈ T, μ S ≤ (T.card : ENNReal) * μ (S ∩ cls ⁻¹' {t}) ∧
      ∀ i, ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
        |eval z (Φ t i)| ≤ (32 * ((D : ℝ) + 1) * (Λ * T.card + 1)) ^ (3 * D) * η := by
  obtain ⟨t, ht, hheavy⟩ := exists_heavy_class μ S hpos T cls hcls
  refine ⟨t, ht, hheavy, ?_⟩
  set St := S ∩ cls ⁻¹' {t} with hStdef
  set W := Z '' St with hWdef
  have hWbox : W ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
    rintro z ⟨ω, hω, rfl⟩
    exact hbox ω hω.1
  have hlow : μ St ≤ ENNReal.ofReal Λ * μ S * volume W :=
    measure_le_cap_image μ S St inter_subset_left Z Λ hcap
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  have hvW1 : volume W ≤ 1 := by
    calc volume W ≤ volume (Icc (0 : Fin 3 → ℝ) 1) := measure_mono hWbox
      _ = 1 := by simp [Real.volume_Icc_pi]
  have hvWtop : volume W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hvW1
  -- the chain in ENNReal
  have hchain : μ S ≤ (T.card : ENNReal) * (ENNReal.ofReal Λ * μ S * volume W) :=
    hheavy.trans (by gcongr)
  -- pass to real numbers
  set m := (μ S).toReal with hmdef
  set v := (volume W).toReal with hvdef
  have hm : 0 < m := ENNReal.toReal_pos hpos hfin
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hrhs_top : (T.card : ENNReal) * (ENNReal.ofReal Λ * μ S * volume W) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hvWtop)
  have hreal : m ≤ (T.card : ℝ) * (Λ * m * v) := by
    have h := (ENNReal.toReal_le_toReal hfin hrhs_top).2 hchain
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hΛ.le,
      hmdef, hvdef] using h
  have hone : 1 ≤ (T.card : ℝ) * Λ * v := by
    have h' : m * 1 ≤ m * ((T.card : ℝ) * Λ * v) := by nlinarith
    exact le_of_mul_le_mul_left h' hm
  -- the volume floor
  set η₀ : ℝ := 1 / (Λ * T.card + 1) with hη₀def
  have hcard0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hden : 0 < Λ * T.card + 1 := by positivity
  have hη₀pos : 0 < η₀ := by rw [hη₀def]; positivity
  have hη₀le1 : η₀ ≤ 1 := by
    rw [hη₀def, div_le_one hden]
    nlinarith [mul_nonneg hΛ.le hcard0]
  have hη₀v : η₀ ≤ v := by
    rw [hη₀def, div_le_iff₀ hden]
    nlinarith [mul_nonneg hΛ.le hcard0]
  have hmass : ENNReal.ofReal η₀ ≤ volume W := by
    calc ENNReal.ofReal η₀ ≤ ENNReal.ofReal v := ENNReal.ofReal_le_ofReal hη₀v
      _ = volume W := by rw [hvdef, ENNReal.ofReal_toReal hvWtop]
  have hfactor : 32 * ((D : ℝ) + 1) / η₀ = 32 * ((D : ℝ) + 1) * (Λ * T.card + 1) := by
    rw [hη₀def]
    field_simp
  intro i z hz
  have hbound : ∀ y ∈ W, |eval y (Φ t i)| ≤ η := by
    rintro y ⟨ω, hω, rfl⟩
    have hcl : cls ω = t := hω.2
    have h := htest ω hω.1 i
    rwa [hcl] at h
  have hR := Submission.Lib.K4PolynomialRemezThree.polynomial_remez_fin3 D (Φ t i) (hΦ t i) W
    hη₀pos hη₀le1 hη hWbox hmass hbound z hz
  rwa [hfactor] at hR

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
