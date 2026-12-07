/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/Transpose.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.ConstantRows
import Submission.Obl.hs304_relative_dress_lower_e2_rows.SectionTransport

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {A A' T T' E B : Type} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace T] [TopologicalSpace T']
  [TopologicalSpace E] [TopologicalSpace B]

/-- The projected base simplex of a singular simplex in a row space. -/
def rowBase (p : C(E, B)) (t₀ : T) (τ : C(A, ConstantRowSpace p T)) : C(A, B) :=
  p.comp ((⟨fun u => u.val t₀,
    (continuous_eval_const t₀).comp continuous_subtype_val⟩ : C(ConstantRowSpace p T, E)).comp τ)

/-- Transpose a singular simplex in the row space to a singular simplex
in the space of sections over its base simplex. -/
def rowToSection [LocallyCompactSpace T] (p : C(E, B)) (t₀ : T)
    (τ : C(A, ConstantRowSpace p T)) : C(T, SectionSpace p (rowBase p t₀ τ)) where
  toFun t :=
    ⟨⟨fun a => (τ a).val t,
      ((continuous_eval_const t).comp continuous_subtype_val).comp τ.continuous⟩,
      by ext a; exact (τ a).property t t₀⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp (τ.continuous.comp continuous_snd)).eval continuous_fst

/-- The reverse transpose sends a singular simplex of sections to a
singular simplex in the corresponding constant-projection row space. -/
def sectionToRow [LocallyCompactSpace A] (p : C(E, B)) (σ : C(A, B))
    (L : C(T, SectionSpace p σ)) : C(A, ConstantRowSpace p T) where
  toFun a :=
    ⟨⟨fun t => (L t).val a,
      ((continuous_eval_const a).comp continuous_subtype_val).comp L.continuous⟩,
      fun t t' => (congrArg (fun f : C(A, B) => f a) (L t).property).trans
        (congrArg (fun f : C(A, B) => f a) (L t').property).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp (L.continuous.comp continuous_snd)).eval continuous_fst

@[simp]
theorem sectionToRow_rowToSection [LocallyCompactSpace A] [LocallyCompactSpace T]
    (p : C(E, B)) (t₀ : T) (τ : C(A, ConstantRowSpace p T)) :
    sectionToRow p (rowBase p t₀ τ) (rowToSection p t₀ τ) = τ := by
  ext a t
  rfl

@[simp]
theorem rowBase_sectionToRow [LocallyCompactSpace A] (p : C(E, B)) (t₀ : T)
    (σ : C(A, B)) (L : C(T, SectionSpace p σ)) :
    rowBase p t₀ (sectionToRow p σ L) = σ := by
  ext a
  exact congrArg (fun f : C(A, B) => f a) (L t₀).property

private theorem sectionMap_heq {p : C(E, B)} {σ σ' : C(A, B)} (hσ : σ = σ')
    (L : C(T, SectionSpace p σ)) (L' : C(T, SectionSpace p σ'))
    (hval : ∀ t a, (L t).val a = (L' t).val a) : HEq L L' := by
  cases hσ
  apply heq_of_eq
  ext t a
  exact hval t a

/-- The set-level transpose used to decompose each vertical Dress column
as a disjoint union of singular complexes of section spaces. -/
def rowSectionEquiv [LocallyCompactSpace A] [LocallyCompactSpace T]
    (p : C(E, B)) (t₀ : T) :
    C(A, ConstantRowSpace p T) ≃ (Σ σ : C(A, B), C(T, SectionSpace p σ)) where
  toFun τ := ⟨rowBase p t₀ τ, rowToSection p t₀ τ⟩
  invFun z := sectionToRow p z.1 z.2
  left_inv := sectionToRow_rowToSection p t₀
  right_inv z := by
    rcases z with ⟨σ, L⟩
    apply Sigma.ext (rowBase_sectionToRow p t₀ σ L)
    exact sectionMap_heq (rowBase_sectionToRow p t₀ σ L) _ _ (fun _ _ => rfl)

/-- Restriction in the vertical simplex variable. -/
def constantRowPrecomp (p : C(E, B)) (k : C(T', T)) :
    C(ConstantRowSpace p T, ConstantRowSpace p T') where
  toFun u := ⟨u.val.comp k, fun x y => u.property (k x) (k y)⟩
  continuous_toFun := ((ContinuousMap.continuous_precomp k).comp
    continuous_subtype_val).subtype_mk _

/-- The transpose is compatible with vertical restriction, despite the
different evaluation points used to extract its base simplex. -/
theorem rowSectionEquiv_vertical [LocallyCompactSpace A] [LocallyCompactSpace T]
    [LocallyCompactSpace T'] (p : C(E, B)) (t₀ : T) (t₀' : T')
    (τ : C(A, ConstantRowSpace p T)) (k : C(T', T)) :
    rowSectionEquiv p t₀' ((constantRowPrecomp p k).comp τ) =
      ⟨rowBase p t₀ τ, (rowToSection p t₀ τ).comp k⟩ := by
  have hbase : rowBase p t₀' ((constantRowPrecomp p k).comp τ) = rowBase p t₀ τ := by
    ext a
    exact (τ a).property (k t₀') t₀
  apply Sigma.ext hbase
  exact sectionMap_heq hbase _ _ (fun _ _ => rfl)

/-- The transpose is compatible with horizontal restriction. On the
section side this is precisely restriction of a section of the base map. -/
theorem rowSectionEquiv_horizontal [LocallyCompactSpace A] [LocallyCompactSpace A']
    [LocallyCompactSpace T] (p : C(E, B)) (t₀ : T)
    (τ : C(A, ConstantRowSpace p T)) (f : C(A', A)) :
    rowSectionEquiv p t₀ (τ.comp f) =
      ⟨(rowBase p t₀ τ).comp f,
        (sectionPrecomp p (rowBase p t₀ τ) f).comp (rowToSection p t₀ τ)⟩ := by
  apply Sigma.ext rfl
  apply heq_of_eq
  ext t a
  rfl

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
