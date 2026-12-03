-- Adapted from this tree, o005, branch x0093, commit509ea28, Submission/Obl/br3_ren_wang/SharpSoftAssembly.lean.
-- Uses the common RegularBridge to avoid aggregate import cycles.
import Submission.Obl.br3_ren_wang.RegularBridge
import Submission.Obl.br3_ren_wang.SharpSoftInduction

/-- A soft pointwise recurrence gives the full frozen regularly branching input.
The incidence conclusion already holds without using either regularity hypothesis. -/
theorem Submission.Obl.br3_ren_wang.regular_middle_of_soft_core
    (hcore : Submission.Obl.br3_ren_wang.SharpSoft.SoftCore) :
    Submission.Obl.br3_ren_wang.RegularMiddleInput := by
  intro s d α hs hs1 hsd hd hα
  obtain ⟨η, D, c, hη, hD, hc, h⟩ :=
    Submission.Obl.br3_ren_wang.SharpSoft.sharp_middle_raw_incidence
      hcore hs hs1 hsd hd α hα
  refine ⟨η, hη, ?_⟩
  intro N _hN
  refine ⟨D, c, hD, hc, ?_⟩
  intro ρ hρ hρD n _hn _hn' q _hq P hP hbox hsep hnc m T hm hT _hPreg _hTreg
  exact h ρ hρ hρD P hP hbox hsep hnc m T hm hT

/-- The complete frozen o005 conclusion from the global soft pointwise core. -/
theorem Submission.Obl.br3_ren_wang.of_soft_core
    (hcore : Submission.Obl.br3_ren_wang.SharpSoft.SoftCore) : ∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) * M ≤ ((P.biUnion T).card : ℝ) :=
  Submission.Obl.br3_ren_wang.of_regular_middle
    (Submission.Obl.br3_ren_wang.regular_middle_of_soft_core hcore)

/-- The full frozen theorem from the exact sparse-transfer input and a
homogeneous improvement for every strict middle pair of the soft baseline. -/
theorem Submission.Obl.br3_ren_wang.of_sparse_homogeneous
    (hSparse : Submission.Obl.br3_ren_wang.SharpSoft.FrozenSparseInput)
    (hHom : ∀ γ : ℝ, 0 < γ →
      Submission.Obl.br3_ren_wang.SharpSoft.SoftWindow γ →
        Submission.Obl.br3_ren_wang.SharpSoft.HomogeneousGain γ) : ∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) * M ≤ ((P.biUnion T).card : ℝ) :=
  Submission.Obl.br3_ren_wang.of_soft_core
    (Submission.Obl.br3_ren_wang.SharpSoft.soft_core_of_homogeneous hSparse hHom)
