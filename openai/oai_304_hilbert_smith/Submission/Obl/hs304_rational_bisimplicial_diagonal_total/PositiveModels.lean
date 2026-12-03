/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.AcyclicModels

/-!
# Acyclic models with an explicit comparison in degrees zero and one

Specifying the first two chain components avoids augmentation bookkeeping:
the extension and homotopy-uniqueness arguments then use exactness only in
positive degrees of the representing models.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.PositiveModels

universe v u vA uA

variable {C : Type u} [Category.{v} C] {A : Type uA} [Category.{vA} A]
  [Abelian A] [HasCoproducts.{v} A]

open AcyclicModels

variable {P Q : ChainComplex (Cᵒᵖ ⥤ A) ℕ}

/-- Exactness of every positive-degree target short complex on all source models. -/
def PositiveExact (B : ∀ n, ModelBasis (P.X n)) (Q : ChainComplex (Cᵒᵖ ⥤ A) ℕ) : Prop :=
  ∀ n i k, ((ShortComplex.mk (Q.d (k + 2) (k + 1)) (Q.d (k + 1) k)
    (Q.d_comp_d _ _ _)).map ((evaluation Cᵒᵖ A).obj (op ((B n).model i)))).Exact

/-- Extend an explicit comparison in degrees zero and one to all degrees. -/
theorem exists_chainMap (B : ∀ n, ModelBasis (P.X n)) (hQ : PositiveExact B Q)
    (f₀ : P.X 0 ⟶ Q.X 0) (f₁ : P.X 1 ⟶ Q.X 1)
    (hf₁ : f₁ ≫ Q.d 1 0 = P.d 1 0 ≫ f₀) :
    ∃ F : P ⟶ Q, F.f 0 = f₀ ∧ F.f 1 = f₁ := by
  classical
  have next (n : ℕ) (g : P.X n ⟶ Q.X n) (g' : P.X (n + 1) ⟶ Q.X (n + 1))
      (w : g' ≫ Q.d (n + 1) n = P.d (n + 1) n ≫ g) :
      ∃ g'' : P.X (n + 2) ⟶ Q.X (n + 2),
        g'' ≫ Q.d (n + 2) (n + 1) = P.d (n + 2) (n + 1) ≫ g' := by
    apply (B (n + 2)).exists_lift
      (ShortComplex.mk (Q.d (n + 2) (n + 1)) (Q.d (n + 1) n) (Q.d_comp_d _ _ _))
      (fun i => hQ (n + 2) i n)
    simp [w]
  refine ⟨ChainComplex.mkHom _ _ f₀ f₁ hf₁ (fun n p =>
    ⟨(next n p.1 p.2.1 p.2.2).choose, (next n p.1 p.2.1 p.2.2).choose_spec⟩), ?_, ?_⟩
  · rfl
  · rfl

/-- A natural chain map zero in degree zero is nullhomotopic whenever its
target is exact in positive degrees of the source models. -/
theorem nonempty_nullHomotopy (B : ∀ n, ModelBasis (P.X n)) (hQ : PositiveExact B Q)
    (F : P ⟶ Q) (hF : F.f 0 = 0) : Nonempty (Homotopy F 0) := by
  classical
  obtain ⟨h₁, hh₁⟩ := (B 1).exists_lift
    (ShortComplex.mk (Q.d 2 1) (Q.d 1 0) (Q.d_comp_d _ _ _))
    (fun i => hQ 1 i 0) (F.f 1) (by rw [F.comm, hF, comp_zero])
  have next (n : ℕ) (g : P.X n ⟶ Q.X (n + 1))
      (g' : P.X (n + 1) ⟶ Q.X (n + 2))
      (w : F.f (n + 1) = P.d (n + 1) n ≫ g + g' ≫ Q.d (n + 2) (n + 1)) :
      ∃ g'' : P.X (n + 2) ⟶ Q.X (n + 3),
        g'' ≫ Q.d (n + 3) (n + 2) = F.f (n + 2) - P.d (n + 2) (n + 1) ≫ g' := by
    apply (B (n + 2)).exists_lift
      (ShortComplex.mk (Q.d (n + 3) (n + 2)) (Q.d (n + 2) (n + 1)) (Q.d_comp_d _ _ _))
      (fun i => hQ (n + 2) i (n + 1))
    simp [w]
  refine ⟨Homotopy.mkInductive F 0 (by simp [hF]) h₁ (by simp [hh₁]) (fun n p => ?_)⟩
  exact ⟨(next n p.1 p.2.1 p.2.2).choose,
    by rw [(next n p.1 p.2.1 p.2.2).choose_spec, add_sub_cancel]⟩

/-- Chain comparisons agreeing in degree zero are naturally homotopic. -/
theorem nonempty_homotopy (B : ∀ n, ModelBasis (P.X n)) (hQ : PositiveExact B Q)
    (F G : P ⟶ Q) (h : F.f 0 = G.f 0) : Nonempty (Homotopy F G) := by
  obtain ⟨hFG⟩ := nonempty_nullHomotopy B hQ (F - G) (by simp [h])
  exact ⟨Homotopy.equivSubZero.symm hFG⟩

/-- A degree-zero isomorphism and compatible degree-one maps extend to a
natural homotopy equivalence under positive modelwise exactness. -/
theorem exists_homotopyEquiv (BP : ∀ n, ModelBasis (P.X n))
    (BQ : ∀ n, ModelBasis (Q.X n))
    (hPP : PositiveExact BP P) (hPQ : PositiveExact BP Q)
    (hQP : PositiveExact BQ P) (hQQ : PositiveExact BQ Q)
    (e₀ : P.X 0 ≅ Q.X 0) (f₁ : P.X 1 ⟶ Q.X 1) (g₁ : Q.X 1 ⟶ P.X 1)
    (hf₁ : f₁ ≫ Q.d 1 0 = P.d 1 0 ≫ e₀.hom)
    (hg₁ : g₁ ≫ P.d 1 0 = Q.d 1 0 ≫ e₀.inv) :
    ∃ e : HomotopyEquiv P Q, e.hom.f 0 = e₀.hom ∧ e.inv.f 0 = e₀.inv ∧
      e.hom.f 1 = f₁ ∧ e.inv.f 1 = g₁ := by
  obtain ⟨F, hF₀, hF₁⟩ := exists_chainMap BP hPQ e₀.hom f₁ hf₁
  obtain ⟨G, hG₀, hG₁⟩ := exists_chainMap BQ hQP e₀.inv g₁ hg₁
  obtain ⟨hFG⟩ := nonempty_homotopy BP hPP (F ≫ G) (𝟙 _) (by simp [hF₀, hG₀])
  obtain ⟨hGF⟩ := nonempty_homotopy BQ hQQ (G ≫ F) (𝟙 _) (by simp [hF₀, hG₀])
  exact ⟨⟨F, G, hFG, hGF⟩, hF₀, hG₀, hF₁, hG₁⟩

/-- Forget the prescribed low-degree components of the comparison. -/
theorem nonempty_homotopyEquiv (BP : ∀ n, ModelBasis (P.X n))
    (BQ : ∀ n, ModelBasis (Q.X n))
    (hPP : PositiveExact BP P) (hPQ : PositiveExact BP Q)
    (hQP : PositiveExact BQ P) (hQQ : PositiveExact BQ Q)
    (e₀ : P.X 0 ≅ Q.X 0) (f₁ : P.X 1 ⟶ Q.X 1) (g₁ : Q.X 1 ⟶ P.X 1)
    (hf₁ : f₁ ≫ Q.d 1 0 = P.d 1 0 ≫ e₀.hom)
    (hg₁ : g₁ ≫ P.d 1 0 = Q.d 1 0 ≫ e₀.inv) : Nonempty (HomotopyEquiv P Q) := by
  obtain ⟨e, _⟩ := exists_homotopyEquiv BP BQ hPP hPQ hQP hQQ e₀ f₁ g₁ hf₁ hg₁
  exact ⟨e⟩

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.PositiveModels
