import Submission.Obl.FixedPriceTransfer.Sampling

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

/-- Proposition 5.1's sampling step, on the original ambient Bernoulli space. -/
theorem bernoulliSampling :
    ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : FreeGroup (Fin 100) →* Γ),
      Function.Injective ι →
    ∀ (μ : Measure (Γ → unitInterval)) (_ : MulAction Γ (Γ → unitInterval)),
      μ = Measure.infinitePi (fun _ : Γ => (volume : Measure unitInterval)) →
      (∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) →
    ∀ (n : ℕ → ℕ) (σ : (k : ℕ) → FreeGroup (Fin 100) →* Equiv.Perm (Fin (n k))),
      (∀ k : ℕ, 0 < n k) → Tendsto n atTop atTop →
      (∀ g : FreeGroup (Fin 100), g ≠ 1 → Tendsto
        (fun k : ℕ => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ))
        atTop (nhds (0 : ℝ))) →
    ∀ (m : ℕ) (L : Fin m → Set (Γ → unitInterval)) (P : Set (Γ → unitInterval)) (F : Finset Γ),
      (∀ i : Fin m, MeasurableSet (L i)) → MeasurableSet P →
      (∀ (i : Fin m) (x y : Γ → unitInterval), (∀ h ∈ F, x h = y h) →
        (x ∈ L i ↔ y ∈ L i)) →
      (∀ x y : Γ → unitInterval, (∀ h ∈ F, x h = y h) → (x ∈ P ↔ y ∈ P)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (ξ : Fin (n k) → Γ → unitInterval),
      (∀ (v : Fin (n k)) (q : FreeGroup (Fin 100)),
        ξ (σ k q⁻¹ v) = ι q⁻¹ • ξ v) ∧
      (((∑ i : Fin m, Set.ncard {v : Fin (n k) | ξ v ∈ L i}) +
        Set.ncard {v : Fin (n k) | ξ v ∉ P} : ℕ) : ENNReal) / (n k : ENNReal) ≤
        (∑ i : Fin m, μ (L i)) + μ Pᶜ + ENNReal.ofReal ε := by
  intro Γ _ _ ι hι μ _ hμ hact n σ hn hgrowth hfree m L P F hL hP hdepL hdepP ε hε
  subst μ
  let μ₀ : Measure (Γ → unitInterval) :=
    Measure.infinitePi (fun _ : Γ => (volume : Measure unitInterval))
  have hLC (i : Fin m) : L i ∈ measurableCylinders (fun _ : Γ => unitInterval) :=
    mem_measurableCylinders_of_finite_dependence F (hL i) (hdepL i)
  have hPC : P ∈ measurableCylinders (fun _ : Γ => unitInterval) :=
    mem_measurableCylinders_of_finite_dependence F hP hdepP
  obtain ⟨k, z, hz⟩ := exists_finiteAmbientName_count_average_le ι
    (volume : Measure unitInterval) n σ hn hfree L Pᶜ hLC
    (compl_mem_measurableCylinders hPC) ε hε
  refine ⟨k, fun v => finiteAmbientName ι (σ k) v z, ?_, ?_⟩
  · intro v q
    funext h
    simpa only [hact, map_inv, inv_inv] using
      finiteAmbientName_equivariant ι hι (σ k) v z q h
  · have hμfinite (S : Set (Γ → unitInterval)) : μ₀ S ≠ ∞ := measure_ne_top _ _
    have hsum : (∑ i : Fin m, μ₀ (L i)) ≠ ∞ :=
      ENNReal.sum_ne_top.2 (fun i _ => hμfinite (L i))
    have hcost : ((∑ i : Fin m, μ₀ (L i)) + μ₀ Pᶜ + ENNReal.ofReal ε) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hsum, hμfinite Pᶜ⟩,
        ENNReal.ofReal_ne_top⟩
    have hcostReal : ((∑ i : Fin m, μ₀ (L i)) + μ₀ Pᶜ + ENNReal.ofReal ε).toReal =
        (∑ i : Fin m, μ₀.real (L i)) + μ₀.real Pᶜ + ε := by
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hsum, hμfinite Pᶜ⟩)
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hsum (hμfinite Pᶜ),
        ENNReal.toReal_sum (fun i _ => hμfinite (L i)), ENNReal.toReal_ofReal hε.le]
      rfl
    have hn0 : (n k : ENNReal) ≠ 0 := by exact_mod_cast (hn k).ne'
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) hn0) hcost).1
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hcostReal]
    simpa only [Nat.cast_add, Nat.cast_sum, Set.mem_ofPred_eq, Set.mem_compl_iff] using hz

end Submission.Obl.FixedPriceTransfer
