import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativePolynomialFamilies
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeSourceFamilies
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.SourceCoordinateShears

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

/-- A literal sign test in the common normalized source coordinates. -/
def normalizedSourceTest {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (p : MvPolynomial (Fin (n + 1) ⊕ κ) ℝ) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ) :=
  NoetherShears.equivalence q (sourcePolynomialCore p)

theorem normalizedSourceTest_eval {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (p : MvPolynomial (Fin (n + 1) ⊕ κ) ℝ) (v : κ → ℝ) (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval v) x (normalizedSourceTest q p) =
      MvPolynomial.eval (Sum.elim (sourceNormalizationHomeomorph q x) v) p :=
  (sourceNormalization_eval q (sourcePolynomialCore p) (MvPolynomial.eval v) x).trans
    (sourcePolynomialCore_eval p (sourceNormalizationHomeomorph q x) v)

/-- A finite relative family admits one common source normalization on a
nonempty relative open. Its normalized active product has fixed nonzero
vertical leading scalar, every inactive test vanishes, and all family signs
are retained exactly after the actual source homeomorphism. -/
theorem exists_normalized_relative_family_sign_data
    {B κ I : Type} [TopologicalSpace B] [Fintype I] (n : ℕ)
    (u : B → (κ → ℝ)) (hu : Continuous u)
    (S : I → Set (B × (Fin (n + 1) → ℝ)))
    (hS : ∀ i, RelativePolynomialSet u (S i))
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      ∃ (P : Finset (MvPolynomial (Fin (n + 1) ⊕ κ) ℝ)) (s : Finset P)
        (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ)) (a : MvPolynomial κ ℝ),
        q ≠ 0 ∧
        (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
          (NoetherShears.equivalence q q)).leadingCoeff = MvPolynomial.C a ∧
        (∀ w : W, MvPolynomial.eval (u w.val) a ≠ 0) ∧
        (∀ p : P, p ∉ s → ∀ (w : W) (x : Fin (n + 1) → ℝ),
          MvPolynomial.eval₂ (MvPolynomial.eval (u w.val)) x (normalizedSourceTest q p.val) = 0) ∧
        (∀ (w : W) (x : Fin (n + 1) → ℝ),
          MvPolynomial.eval₂ (MvPolynomial.eval (u w.val)) x (NoetherShears.equivalence q q) =
            ∏ p ∈ s, MvPolynomial.eval₂ (MvPolynomial.eval (u w.val)) x
              (normalizedSourceTest q p.val)) ∧
        (∀ i (z w : W × (Fin (n + 1) → ℝ)),
          (∀ p : P,
            (0 < MvPolynomial.eval₂ (MvPolynomial.eval (u z.1.val)) z.2
              (normalizedSourceTest q p.val) ↔
            0 < MvPolynomial.eval₂ (MvPolynomial.eval (u w.1.val)) w.2
              (normalizedSourceTest q p.val))) →
          ((z.1.val, sourceNormalizationHomeomorph q z.2) ∈ S i ↔
            (w.1.val, sourceNormalizationHomeomorph q w.2) ∈ S i)) := by
  classical
  obtain ⟨P, _, hsign⟩ := relativePolynomialSet_finite_family_sign_data u S hS
  obtain ⟨W, hWV, hW, s, q, a, hinactive, _, hq, hprod, ha, hlead⟩ :=
    exists_open_relative_active_source_family n (fun p : P => sourcePolynomialCore p.val) u hu V hV
  refine ⟨W, hWV, hW, P, s, q, a, hq, hlead, ha, ?_, ?_, ?_⟩
  · intro p hp w x
    change MvPolynomial.eval₂ (MvPolynomial.eval (u w.val)) x
      (NoetherShears.equivalence q (sourcePolynomialCore p.val)) = 0
    rw [sourceNormalization_eval, MvPolynomial.eval₂_eq_eval_map, hinactive p hp w]
    exact map_zero _
  · intro w x
    calc
      _ = MvPolynomial.eval₂ (MvPolynomial.eval (u w.val))
          (sourceNormalizationHomeomorph q x) q := sourceNormalization_eval q q _ x
      _ = MvPolynomial.eval₂ (MvPolynomial.eval (u w.val))
          (sourceNormalizationHomeomorph q x) (∏ p ∈ s, sourcePolynomialCore p.val) := by
        simpa only [MvPolynomial.eval₂_eq_eval_map] using congrArg
          (fun p : MvPolynomial (Fin (n + 1)) ℝ =>
            MvPolynomial.eval (sourceNormalizationHomeomorph q x) p) (hprod w)
      _ = ∏ p ∈ s, MvPolynomial.eval₂ (MvPolynomial.eval (u w.val))
          (sourceNormalizationHomeomorph q x) (sourcePolynomialCore p.val) := by
        change (MvPolynomial.eval₂Hom _ _) (∏ p ∈ s, sourcePolynomialCore p.val) = _
        rw [map_prod]
        rfl
      _ = _ := Finset.prod_congr rfl (fun p _ =>
        (sourceNormalization_eval q (sourcePolynomialCore p.val) (MvPolynomial.eval (u w.val)) x).symm)
  · intro i z w hzw
    apply hsign i (z.1.val, sourceNormalizationHomeomorph q z.2)
      (w.1.val, sourceNormalizationHomeomorph q w.2)
    intro p hp
    rw [← normalizedSourceTest_eval q p (u z.1.val) z.2,
      ← normalizedSourceTest_eval q p (u w.1.val) w.2]
    exact hzw ⟨p, hp⟩

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
