import Submission.Obl.TransferLabelledGraphing.LabelledGraphing

theorem Submission.TransferLabelledGraphing :
    ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : FreeGroup (Fin 100) →* Γ),
      Function.Injective ι →
    ∀ (μ : MeasureTheory.Measure (Γ → unitInterval)) (_ : MulAction Γ (Γ → unitInterval)),
      μ = MeasureTheory.Measure.infinitePi
        (fun _ : Γ => (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) →
      (∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) →
    ∀ (J : Subgroup (FreeGroup (Fin 100))) (a : FreeGroup (Fin 100)) (E : FixedPrice.Graphing μ),
      (∀ (i : ℕ) (x : Γ → unitInterval), x ∈ (E i).dom →
        ∃ b : FreeGroup (Fin 100), ι b • x = (E i).toFun x) →
      Filter.Eventually (fun x : Γ → unitInterval => ∀ b : FreeGroup (Fin 100),
        Relation.EqvGen (fun y z : Γ → unitInterval =>
          (∃ j : J, ι j • y = z) ∨ FixedPrice.Graphing.Step E y z) x (ι b • x))
        (MeasureTheory.ae μ) →
      MeasureTheory.IsProbabilityMeasure μ ∧ FixedPrice.IsPMPAction Γ μ ∧
      ∃ (g : ℕ → FreeGroup (Fin 100)) (L : ℕ → Set (Γ → unitInterval)),
        (∀ i : ℕ, MeasurableSet (L i)) ∧
        (∑' i : ℕ, μ (L i)) ≤ FixedPrice.Graphing.cost E ∧
        Filter.Eventually (fun x : Γ → unitInterval => Relation.EqvGen
          (fun h q : FreeGroup (Fin 100) =>
            (∃ j : J, q = h * (j : FreeGroup (Fin 100))) ∨
            ∃ i : ℕ, q = h * g i ∧ (ι (h⁻¹) • x) ∈ L i) 1 a) (MeasureTheory.ae μ) := by
  intro Γ _ _ ι hι μ _ hμ hshift J a E hsub hconn
  exact Submission.Obl.TransferLabelledGraphing.labelledGraphing
    ι hι μ hμ hshift J a E hsub hconn
