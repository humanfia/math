/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Acyclic models for natural chain comparisons

A coproduct of free representable functors lifts through a sequence that is
exact on its representing models. Exactness on all objects is unnecessary.
This is the lifting step used in the acyclic-models proof of the simplicial
Eilenberg–Zilber comparison.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.AcyclicModels

universe v u uA vA

variable {C : Type u} [Category.{v} C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasCoproducts.{v} A]

/-- A presentation by free representables with projective coefficients. -/
structure ModelBasis (P : Cᵒᵖ ⥤ A) where
  Index : Type v
  model : Index → C
  coefficient : Index → A
  projective : ∀ i, Projective (coefficient i)
  presentation : P ≅ ∐ fun i => Presheaf.freeYoneda (model i) (coefficient i)

noncomputable def ModelBasis.single {P : Cᵒᵖ ⥤ A} (M : C) (G : A) [Projective G]
    (e : P ≅ Presheaf.freeYoneda M G) : ModelBasis P where
  Index := ULift.{v} Unit
  model _ := M
  coefficient _ := G
  projective _ := inferInstance
  presentation := e ≪≫ (coproductUniqueIso
    (fun _ : ULift.{v} Unit => Presheaf.freeYoneda M G)).symm

/-- Transport a model presentation across a natural isomorphism. -/
noncomputable def ModelBasis.ofIso {P Q : Cᵒᵖ ⥤ A} (e : P ≅ Q)
    (B : ModelBasis Q) : ModelBasis P where
  Index := B.Index
  model := B.model
  coefficient := B.coefficient
  projective := B.projective
  presentation := e ≪≫ B.presentation

/-- A coproduct of freely modelled functors is freely modelled. -/
noncomputable def ModelBasis.coproduct {ι : Type v} (F : ι → Cᵒᵖ ⥤ A)
    (B : ∀ i, ModelBasis (F i)) : ModelBasis (∐ F) where
  Index := Σ i, (B i).Index
  model a := (B a.1).model a.2
  coefficient a := (B a.1).coefficient a.2
  projective a := (B a.1).projective a.2
  presentation := Sigma.mapIso (fun i => (B i).presentation) ≪≫
    sigmaSigmaIso (fun i => (B i).Index)
      (fun i j => Presheaf.freeYoneda ((B i).model j) ((B i).coefficient j))

section Basis

variable {P : Cᵒᵖ ⥤ A} (B : ModelBasis P)

/-- Modelwise exactness lifts every cycle with a freely modelled source. -/
theorem ModelBasis.exists_lift (S : ShortComplex (Cᵒᵖ ⥤ A))
    (hS : ∀ i, (S.map ((evaluation Cᵒᵖ A).obj (op (B.model i)))).Exact)
    (f : P ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    ∃ g : P ⟶ S.X₁, g ≫ S.f = f := by
  classical
  let a (i : B.Index) : Presheaf.freeYoneda (B.model i) (B.coefficient i) ⟶ S.X₂ :=
    Sigma.ι (fun i => Presheaf.freeYoneda (B.model i) (B.coefficient i)) i ≫
      B.presentation.inv ≫ f
  have ha (i : B.Index) :
      Presheaf.freeYonedaHomEquiv (a i) ≫ S.g.app (op (B.model i)) = 0 := by
    rw [← Presheaf.freeYonedaHomEquiv_comp]
    have h : a i ≫ S.g = 0 := by simp [a, hf]
    rw [h]
    simp [Presheaf.freeYonedaHomEquiv]
    exact comp_zero
  let b (i : B.Index) : B.coefficient i ⟶ S.X₁.obj (op (B.model i)) := by
    let _ := B.projective i
    exact (hS i).liftFromProjective (Presheaf.freeYonedaHomEquiv (a i)) (ha i)
  have hb (i : B.Index) : b i ≫ S.f.app (op (B.model i)) =
      Presheaf.freeYonedaHomEquiv (a i) := by
    let _ := B.projective i
    exact (hS i).liftFromProjective_comp _ _
  refine ⟨B.presentation.hom ≫ Sigma.desc (fun i => Presheaf.freeYonedaHomEquiv.symm (b i)), ?_⟩
  rw [Category.assoc, ← Iso.eq_inv_comp]
  apply Sigma.hom_ext
  intro i
  simp only [Sigma.ι_comp_desc_assoc]
  apply Presheaf.freeYonedaHomEquiv.injective
  simpa only [a, Presheaf.freeYonedaHomEquiv_comp, Equiv.apply_symm_apply] using hb i

end Basis

/-- A chain complex together with a map from degree zero annihilating boundaries. -/
structure Augmented (H : Cᵒᵖ ⥤ A) where
  complex : ChainComplex (Cᵒᵖ ⥤ A) ℕ
  ε : complex.X 0 ⟶ H
  condition : complex.d 1 0 ≫ ε = 0

variable {H K : Cᵒᵖ ⥤ A}

/-- Exactness of an augmented complex at one representing model. -/
structure ExactAtModel (Q : Augmented H) (M : C) : Prop where
  zero : ((ShortComplex.mk (Q.complex.d 1 0) Q.ε Q.condition).map
    ((evaluation Cᵒᵖ A).obj (op M))).Exact
  positive : ∀ n, ((ShortComplex.mk (Q.complex.d (n + 2) (n + 1))
    (Q.complex.d (n + 1) n) (Q.complex.d_comp_d _ _ _)).map
    ((evaluation Cᵒᵖ A).obj (op M))).Exact

namespace Augmented

variable (P : Augmented H) (Q : Augmented K)
  (B : ∀ n, ModelBasis (P.complex.X n))
  (hQ : ∀ n i, ExactAtModel Q ((B n).model i))

include B hQ

/-- A degree-zero comparison extends naturally to every chain degree when
the source is freely modelled and the target is exact on those models. -/
theorem exists_chainMap (f : H ⟶ K) (f₀ : P.complex.X 0 ⟶ Q.complex.X 0)
    (hf₀ : f₀ ≫ Q.ε = P.ε ≫ f) :
    ∃ F : P.complex ⟶ Q.complex, F.f 0 = f₀ := by
  classical
  obtain ⟨f₁, hf₁⟩ := (B 1).exists_lift
    (ShortComplex.mk (Q.complex.d 1 0) Q.ε Q.condition)
    (fun i => (hQ 1 i).zero) (P.complex.d 1 0 ≫ f₀) (by
      rw [Category.assoc, hf₀, ← Category.assoc, P.condition, zero_comp])
  have next (n : ℕ) (g : P.complex.X n ⟶ Q.complex.X n)
      (g' : P.complex.X (n + 1) ⟶ Q.complex.X (n + 1))
      (w : g' ≫ Q.complex.d (n + 1) n = P.complex.d (n + 1) n ≫ g) :
      ∃ g'' : P.complex.X (n + 2) ⟶ Q.complex.X (n + 2),
        g'' ≫ Q.complex.d (n + 2) (n + 1) = P.complex.d (n + 2) (n + 1) ≫ g' := by
    apply (B (n + 2)).exists_lift
      (ShortComplex.mk (Q.complex.d (n + 2) (n + 1))
        (Q.complex.d (n + 1) n) (Q.complex.d_comp_d _ _ _))
      (fun i => (hQ (n + 2) i).positive n)
    simp [w]
  exact ⟨ChainComplex.mkHom _ _ f₀ f₁ hf₁ (fun n p =>
    ⟨(next n p.1 p.2.1 p.2.2).choose, (next n p.1 p.2.1 p.2.2).choose_spec⟩), rfl⟩

/-- An augmentation-preserving map which is zero after augmentation is
naturally nullhomotopic, provided the target is exact on the source models. -/
theorem nonempty_nullHomotopy (F : P.complex ⟶ Q.complex)
    (hF : F.f 0 ≫ Q.ε = 0) : Nonempty (Homotopy F 0) := by
  classical
  obtain ⟨h₀, hh₀⟩ := (B 0).exists_lift
    (ShortComplex.mk (Q.complex.d 1 0) Q.ε Q.condition)
    (fun i => (hQ 0 i).zero) (F.f 0) hF
  obtain ⟨h₁, hh₁⟩ := (B 1).exists_lift
    (ShortComplex.mk (Q.complex.d 2 1) (Q.complex.d 1 0) (Q.complex.d_comp_d _ _ _))
    (fun i => (hQ 1 i).positive 0)
    (F.f 1 - P.complex.d 1 0 ≫ h₀) (by
      rw [sub_comp, Category.assoc, F.comm, hh₀, sub_self])
  have next (n : ℕ) (g : P.complex.X n ⟶ Q.complex.X (n + 1))
      (g' : P.complex.X (n + 1) ⟶ Q.complex.X (n + 2))
      (w : F.f (n + 1) = P.complex.d (n + 1) n ≫ g +
        g' ≫ Q.complex.d (n + 2) (n + 1)) :
      ∃ g'' : P.complex.X (n + 2) ⟶ Q.complex.X (n + 3),
        g'' ≫ Q.complex.d (n + 3) (n + 2) = F.f (n + 2) -
          P.complex.d (n + 2) (n + 1) ≫ g' := by
    apply (B (n + 2)).exists_lift
      (ShortComplex.mk (Q.complex.d (n + 3) (n + 2))
        (Q.complex.d (n + 2) (n + 1)) (Q.complex.d_comp_d _ _ _))
      (fun i => (hQ (n + 2) i).positive (n + 1))
    simp [w]
  refine ⟨Homotopy.mkInductive F h₀ hh₀.symm h₁ ?_ (fun n p => ?_)⟩
  · rw [hh₁, add_sub_cancel]
  · exact ⟨(next n p.1 p.2.1 p.2.2).choose,
      by rw [(next n p.1 p.2.1 p.2.2).choose_spec, add_sub_cancel]⟩

/-- Natural comparisons agreeing after augmentation are naturally chain homotopic. -/
theorem nonempty_homotopy (F G : P.complex ⟶ Q.complex)
    (h : F.f 0 ≫ Q.ε = G.f 0 ≫ Q.ε) : Nonempty (Homotopy F G) := by
  obtain ⟨hFG⟩ := nonempty_nullHomotopy P Q B hQ (F - G) (by
    simpa only [HomologicalComplex.sub_f_apply, sub_comp, sub_eq_zero] using h)
  exact ⟨Homotopy.equivSubZero.symm hFG⟩

end Augmented

namespace Augmented

variable (P Q : Augmented H)
  (BP : ∀ n, ModelBasis (P.complex.X n))
  (BQ : ∀ n, ModelBasis (Q.complex.X n))

/-- Two natural chain constructions, exact on their common models, are
homotopy equivalent as soon as their degree-zero comparisons agree with
augmentation. -/
theorem nonempty_homotopyEquiv
    (hPP : ∀ n i, ExactAtModel P ((BP n).model i))
    (hPQ : ∀ n i, ExactAtModel Q ((BP n).model i))
    (hQP : ∀ n i, ExactAtModel P ((BQ n).model i))
    (hQQ : ∀ n i, ExactAtModel Q ((BQ n).model i))
    (e₀ : P.complex.X 0 ≅ Q.complex.X 0) (he₀ : e₀.hom ≫ Q.ε = P.ε) :
    Nonempty (HomotopyEquiv P.complex Q.complex) := by
  have he₀' : e₀.inv ≫ P.ε = Q.ε := by rw [← he₀]; simp
  obtain ⟨F, hF⟩ := exists_chainMap P Q BP hPQ (𝟙 H) e₀.hom (by simpa using he₀)
  obtain ⟨G, hG⟩ := exists_chainMap Q P BQ hQP (𝟙 H) e₀.inv (by simpa using he₀')
  obtain ⟨hFG⟩ := nonempty_homotopy P P BP hPP (F ≫ G) (𝟙 _) (by simp [hF, hG])
  obtain ⟨hGF⟩ := nonempty_homotopy Q Q BQ hQQ (G ≫ F) (𝟙 _) (by simp [hF, hG])
  exact ⟨⟨F, G, hFG, hGF⟩⟩

end Augmented

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.AcyclicModels
