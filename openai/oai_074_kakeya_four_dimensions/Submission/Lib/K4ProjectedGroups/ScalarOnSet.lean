import Mathlib

/-!
# Scalar mesh projection on a set of lines

`scalar_on_set` applies the scalar mesh projection (the frozen hypothesis
`ScalarMeshProjection`) to the restriction of an incidence law to a measurable set `G` of
lines, with the prior conditioned on `G`. Masses, caps and outputs are stated without the
normalization by `ν G`, which is internal. Line coefficients need only be bounded on `G`.
This is the form used for the projected groups of paper Section 8.2.

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/ScalarOnSet.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open MeasureTheory Set
open scoped Classical

noncomputable section

/-- The scalar mesh projection statement (paper Theorem 8.1), verbatim as frozen in this
tree (`ScalarMeshProjection` of k4_fixed_budget_quadratic_recovery, the first hypothesis of
o107's children). -/
def ScalarMeshProjection : Prop :=
  (∀ d s m C S U ε : ℝ, 0 ≤ d → d < 1 → 0 < s → s < m → 0 < C → 0 < S → 0 < U → U < m → 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (α : Type) [MeasurableSpace α] (ν : MeasureTheory.Measure α) (μ : MeasureTheory.Measure (α × ℝ)) (b : α → Fin 5 → ℝ) (c : ℝ) (angular : Bool), (fun a : ℝ => (fun σ : ℝ => (fun y : α → ℝ → ℝ => (fun x : α → ℝ → ℝ => (fun z : α × ℝ → Fin 2 → ℤ => Measurable b → MeasureTheory.IsProbabilityMeasure ν → μ ≤ ENNReal.ofReal (N ^ η) • (ν.prod MeasureTheory.volume) → μ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 → ENNReal.ofReal (N ^ (-η)) ≤ μ Set.univ → (∀ l i, |b l i| ≤ N ^ η) → N ^ (-C) ≤ c → c ≤ N ^ C → (∀ (r : ℝ) (q : Fin 2 → ℤ) (j : ℤ), 0 ≤ r → r ≤ s → μ {p | z p = q ∧ ⌊x p.1 p.2 / (N ^ (-r))⌋ = j} ≤ ENNReal.ofReal (N ^ η * σ ^ 2 * c * (N ^ (-r)) ^ d)) → (∃ F : Finset ((Fin 2 → ℤ) × ℤ), (F.card : ℝ) * σ ^ 2 ≤ N ^ η * c⁻¹ * a ^ (-d) ∧ ∀ᵐ p ∂μ, (z p, ⌊x p.1 p.2 / a⌋) ∈ F) → (angular = true → ∀ (r : ℝ) (q : Fin 2 → ℤ) (j k : ℤ), 0 < r → r ≤ U → μ {p | z p = q ∧ ⌊x p.1 p.2 / a⌋ = j ∧ ⌊b p.1 1 / (N ^ (-r))⌋ = k} ≤ ENNReal.ofReal (N ^ η * σ ^ 2 * c * a ^ d * N ^ (-S * r))) → ∃ (n : ℕ) (β : ℝ) (A : Fin n → Set α) (u v : Fin n → ℝ) (P : Fin n → MvPolynomial (Fin 2) ℝ), σ / N ^ ε ≤ β ∧ β ≤ N ^ ε ∧ (angular = true → N ^ (-ε) ≤ β) ∧ (∀ i, MeasurableSet (A i)) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, |u i| + |v i| ≤ N ^ ε ∧ (P i).totalDegree ≤ 2 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (-1 : ℝ) 1, |MvPolynomial.eval ![t, u i + t * v i + β * w] (P i)| ≤ N ^ ε) ∧ (∀ l ∈ A i, ∀ t ∈ Set.Icc (0 : ℝ) 1, |y l t - u i - t * v i| ≤ N ^ ε * β ∧ |x l t - MvPolynomial.eval ![t, y l t] (P i)| ≤ N ^ ε * a) ∧ ENNReal.ofReal (c * a ^ d * β / N ^ ε) ≤ μ (A i ×ˢ Set.Icc (0 : ℝ) 1)) ∧ ENNReal.ofReal (N ^ (-ε)) ≤ μ {p | ∃ i, p.1 ∈ A i}) (fun p => ![⌊p.2 / σ⌋, ⌊y p.1 p.2 / σ⌋])) (fun l t => b l 2 + t * b l 3 + t ^ 2 * b l 4)) (fun l t => b l 0 + t * b l 1)) (N ^ (-m))) (N ^ (-s)))

theorem scalar_on_set (hS : ScalarMeshProjection)
    {d s m C S U ε : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) (hs : 0 < s) (hsm : s < m)
    (hC : 0 < C) (hS0 : 0 < S) (hU : 0 < U) (hUm : U < m) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (α : Type) [MeasurableSpace α] (ν : Measure α) (μ : Measure (α × ℝ))
        (G : Set α) (b : α → Fin 5 → ℝ) (c : ℝ),
        IsProbabilityMeasure ν → MeasurableSet G → ν G ≠ 0 → Measurable b →
        μ ≤ ENNReal.ofReal (N ^ η) • (ν.prod volume) →
        μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 →
        ENNReal.ofReal (N ^ (-η)) * ν G ≤ μ (G ×ˢ univ) →
        (∀ l ∈ G, ∀ i, |b l i| ≤ N ^ η) →
        N ^ (-C) ≤ c → c ≤ N ^ C →
        (∀ (r : ℝ) (q : Fin 2 → ℤ) (j : ℤ), 0 ≤ r → r ≤ s →
          μ {p | p.1 ∈ G ∧
            ![⌊p.2 / N ^ (-m)⌋, ⌊(b p.1 0 + p.2 * b p.1 1) / N ^ (-m)⌋] = q ∧
            ⌊(b p.1 2 + p.2 * b p.1 3 + p.2 ^ 2 * b p.1 4) / N ^ (-r)⌋ = j} ≤
            ENNReal.ofReal (N ^ η * (N ^ (-m)) ^ 2 * c * (N ^ (-r)) ^ d) * ν G) →
        (∃ F : Finset ((Fin 2 → ℤ) × ℤ),
          (F.card : ℝ) * (N ^ (-m)) ^ 2 ≤ N ^ η * c⁻¹ * (N ^ (-s)) ^ (-d) ∧
          ∀ᵐ p ∂(μ.restrict (G ×ˢ univ)),
            (![⌊p.2 / N ^ (-m)⌋, ⌊(b p.1 0 + p.2 * b p.1 1) / N ^ (-m)⌋],
              ⌊(b p.1 2 + p.2 * b p.1 3 + p.2 ^ 2 * b p.1 4) / N ^ (-s)⌋) ∈ F) →
        ∃ (n : ℕ) (β : ℝ) (A : Fin n → Set α) (u v : Fin n → ℝ)
          (P : Fin n → MvPolynomial (Fin 2) ℝ),
          N ^ (-m) / N ^ ε ≤ β ∧ β ≤ N ^ ε ∧
          (∀ i, MeasurableSet (A i) ∧ A i ⊆ G) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i, |u i| + |v i| ≤ N ^ ε ∧ (P i).totalDegree ≤ 2 ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1,
              |MvPolynomial.eval ![t, u i + t * v i + β * w] (P i)| ≤ N ^ ε) ∧
            (∀ l ∈ A i, ∀ t ∈ Icc (0 : ℝ) 1,
              |b l 0 + t * b l 1 - u i - t * v i| ≤ N ^ ε * β ∧
              |b l 2 + t * b l 3 + t ^ 2 * b l 4 -
                MvPolynomial.eval ![t, b l 0 + t * b l 1] (P i)| ≤ N ^ ε * N ^ (-s)) ∧
            ENNReal.ofReal (c * (N ^ (-s)) ^ d * β / N ^ ε) * ν G ≤ μ (A i ×ˢ Icc (0 : ℝ) 1)) ∧
          ENNReal.ofReal (N ^ (-ε)) * ν G ≤ μ {p | ∃ i, p.1 ∈ A i} := by
  obtain ⟨η, hη, N₀, hN₀, hmain⟩ := hS d s m C S U ε hd hd1 hs hsm hC hS0 hU hUm hε
  refine ⟨η, hη, N₀, hN₀, ?_⟩
  intro N hN α _ ν μ G b c hν hG hG0 hb hdom hsupp hmass hbd hc1 hc2 hcap hcover
  have hNpos : 0 < N := by linarith
  have hGt : ν G ≠ ⊤ := measure_ne_top ν G
  have hGU : MeasurableSet (G ×ˢ (univ : Set ℝ)) := hG.prod MeasurableSet.univ
  set w := ν G with hw
  let νG : Measure α := w⁻¹ • ν.restrict G
  let μG : Measure (α × ℝ) := w⁻¹ • μ.restrict (G ×ˢ univ)
  let bG : α → Fin 5 → ℝ := fun l => if l ∈ G then b l else 0
  have hbG : ∀ l ∈ G, bG l = b l := fun l hl => by simp only [bG, hl, ite_true]
  have hμG : ∀ E : Set (α × ℝ), μG E = w⁻¹ * μ (E ∩ G ×ˢ univ) := by
    intro E
    simp only [μG, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hGU]
  -- the hypotheses of the scalar theorem for the conditioned data
  have hbGm : Measurable bG := by
    simp only [bG]
    exact Measurable.ite hG hb measurable_const
  have hνG : IsProbabilityMeasure νG := by
    constructor
    simp only [νG, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
    exact ENNReal.inv_mul_cancel hG0 hGt
  have hdomG : μG ≤ ENNReal.ofReal (N ^ η) • (νG.prod volume) := by
    intro E
    have h1 : μ.restrict (G ×ˢ univ) ≤
        (ENNReal.ofReal (N ^ η) • (ν.prod volume)).restrict (G ×ˢ univ) :=
      Measure.restrict_mono le_rfl hdom
    rw [Measure.restrict_smul, ← Measure.restrict_prod_eq_prod_univ] at h1
    have h2 : νG.prod (volume : Measure ℝ) = w⁻¹ • ((ν.restrict G).prod (volume : Measure ℝ)) := by
      simp only [νG]
      exact Measure.prod_smul_left _
    rw [h2]
    simp only [μG, Measure.smul_apply, smul_eq_mul]
    calc w⁻¹ * μ.restrict (G ×ˢ univ) E
        ≤ w⁻¹ * (ENNReal.ofReal (N ^ η) * ((ν.restrict G).prod volume) E) := by
          gcongr
          have := h1 E
          simpa only [Measure.smul_apply, smul_eq_mul] using this
      _ = ENNReal.ofReal (N ^ η) * (w⁻¹ * ((ν.restrict G).prod volume) E) := by ring
  have hsuppG : μG (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμG]
    have : μ ((univ ×ˢ Icc (0 : ℝ) 1)ᶜ ∩ G ×ˢ univ) = 0 :=
      measure_mono_null inter_subset_left hsupp
    rw [this, mul_zero]
  have hmassG : ENNReal.ofReal (N ^ (-η)) ≤ μG univ := by
    rw [hμG, univ_inter]
    calc ENNReal.ofReal (N ^ (-η)) = w⁻¹ * (ENNReal.ofReal (N ^ (-η)) * w) := by
          rw [mul_comm (ENNReal.ofReal _) w, ← mul_assoc, ENNReal.inv_mul_cancel hG0 hGt, one_mul]
      _ ≤ w⁻¹ * μ (G ×ˢ univ) := by gcongr
  have hbdG : ∀ l i, |bG l i| ≤ N ^ η := by
    intro l i
    by_cases hl : l ∈ G
    · rw [hbG l hl]; exact hbd l hl i
    · simp only [bG, hl, ite_false, Pi.zero_apply, abs_zero]
      exact Real.rpow_nonneg hNpos.le _
  have hcapG : ∀ (r : ℝ) (q : Fin 2 → ℤ) (j : ℤ), 0 ≤ r → r ≤ s →
      μG {p | ![⌊p.2 / N ^ (-m)⌋, ⌊(bG p.1 0 + p.2 * bG p.1 1) / N ^ (-m)⌋] = q ∧
        ⌊(bG p.1 2 + p.2 * bG p.1 3 + p.2 ^ 2 * bG p.1 4) / N ^ (-r)⌋ = j} ≤
        ENNReal.ofReal (N ^ η * (N ^ (-m)) ^ 2 * c * (N ^ (-r)) ^ d) := by
    intro r q j hr hrs
    rw [hμG]
    have hset : {p : α × ℝ | ![⌊p.2 / N ^ (-m)⌋, ⌊(bG p.1 0 + p.2 * bG p.1 1) / N ^ (-m)⌋] = q ∧
        ⌊(bG p.1 2 + p.2 * bG p.1 3 + p.2 ^ 2 * bG p.1 4) / N ^ (-r)⌋ = j} ∩ G ×ˢ univ =
        {p | p.1 ∈ G ∧ ![⌊p.2 / N ^ (-m)⌋, ⌊(b p.1 0 + p.2 * b p.1 1) / N ^ (-m)⌋] = q ∧
          ⌊(b p.1 2 + p.2 * b p.1 3 + p.2 ^ 2 * b p.1 4) / N ^ (-r)⌋ = j} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
      constructor
      · rintro ⟨h, hp⟩
        rw [hbG p.1 hp] at h
        exact ⟨hp, h⟩
      · rintro ⟨hp, h⟩
        rw [hbG p.1 hp]
        exact ⟨h, hp⟩
    rw [hset]
    calc w⁻¹ * μ _ ≤ w⁻¹ * (ENNReal.ofReal (N ^ η * (N ^ (-m)) ^ 2 * c * (N ^ (-r)) ^ d) * w) := by
          gcongr
          exact hcap r q j hr hrs
      _ = _ := by
          rw [mul_comm (ENNReal.ofReal _) w, ← mul_assoc, ENNReal.inv_mul_cancel hG0 hGt, one_mul]
  have hcoverG : ∃ F : Finset ((Fin 2 → ℤ) × ℤ),
      (F.card : ℝ) * (N ^ (-m)) ^ 2 ≤ N ^ η * c⁻¹ * (N ^ (-s)) ^ (-d) ∧
      ∀ᵐ p ∂μG, (![⌊p.2 / N ^ (-m)⌋, ⌊(bG p.1 0 + p.2 * bG p.1 1) / N ^ (-m)⌋],
        ⌊(bG p.1 2 + p.2 * bG p.1 3 + p.2 ^ 2 * bG p.1 4) / N ^ (-s)⌋) ∈ F := by
    obtain ⟨F, hF, hFae⟩ := hcover
    refine ⟨F, hF, ?_⟩
    have hac : μG ≪ μ.restrict (G ×ˢ univ) := Measure.AbsolutelyContinuous.smul_left
      (Measure.AbsolutelyContinuous.refl _) _
    have hmem : ∀ᵐ p ∂(μ.restrict (G ×ˢ univ)), p ∈ G ×ˢ (univ : Set ℝ) :=
      ae_restrict_mem hGU
    apply hac
    filter_upwards [hFae, hmem] with p hp hpG
    rw [hbG p.1 hpG.1]
    exact hp
  have hout := hmain N hN α νG μG bG c false hbGm hνG hdomG hsuppG hmassG hbdG hc1 hc2
    hcapG hcoverG (fun h => absurd h (by decide))
  obtain ⟨n, β, A, u, v, P, hβ1, hβ2, -, hAm, hAd, hfits, hcov⟩ := hout
  refine ⟨n, β, fun i => A i ∩ G, u, v, P, hβ1, hβ2, fun i => ⟨(hAm i).inter hG,
    inter_subset_right⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hAd i j hij).mono inter_subset_left inter_subset_left
  · intro i
    obtain ⟨huv, hdeg, hbound, hfit, hmassi⟩ := hfits i
    refine ⟨huv, hdeg, hbound, ?_, ?_⟩
    · intro l hl t ht
      have h := hfit l hl.1 t ht
      simp only [hbG l hl.2] at h
      exact h
    · rw [hμG] at hmassi
      have hset : (A i ×ˢ Icc (0 : ℝ) 1) ∩ G ×ˢ univ = (A i ∩ G) ×ˢ Icc (0 : ℝ) 1 := by
        ext p
        simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
        tauto
      rw [hset] at hmassi
      calc ENNReal.ofReal (c * (N ^ (-s)) ^ d * β / N ^ ε) * w
          ≤ (w⁻¹ * μ ((A i ∩ G) ×ˢ Icc (0 : ℝ) 1)) * w := by gcongr
        _ = μ ((A i ∩ G) ×ˢ Icc (0 : ℝ) 1) := by
          rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hG0 hGt, one_mul]
  · rw [hμG] at hcov
    have hset : {p : α × ℝ | ∃ i, p.1 ∈ A i} ∩ G ×ˢ univ = {p | ∃ i, p.1 ∈ A i ∩ G} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
      constructor
      · rintro ⟨⟨i, hi⟩, hG'⟩
        exact ⟨i, hi, hG'⟩
      · rintro ⟨i, hi, hG'⟩
        exact ⟨⟨i, hi⟩, hG'⟩
    rw [hset] at hcov
    calc ENNReal.ofReal (N ^ (-ε)) * w ≤ (w⁻¹ * μ {p | ∃ i, p.1 ∈ A i ∩ G}) * w := by gcongr
      _ = μ {p | ∃ i, p.1 ∈ A i ∩ G} := by
        rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hG0 hGt, one_mul]

end

end Submission.Lib.K4ProjectedGroups
