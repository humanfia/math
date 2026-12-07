import Mathlib

open CategoryTheory Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_dress_column_homology_chains

noncomputable section

variable {E X K L : Type} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace K] [TopologicalSpace L]

/-- Maps into a single fiber, with the explicit subtype topology. -/
abbrev Fiberwise (π : C(E, X)) (L : Type) [TopologicalSpace L] :=
  {z : X × C(L, E) // ∀ t, π (z.2 t) = z.1}

/-- Sections of a projection over one fixed continuous map. -/
abbrev Sections (π : C(E, X)) (σ : C(K, X)) :=
  {u : C(K, E) // ∀ k, π (u k) = σ k}

/-- Restriction of a family taking values in one fiber. -/
def restrictFiberwise (π : C(E, X)) {L' : Type} [TopologicalSpace L']
    (g : C(L', L)) : C(Fiberwise π L, Fiberwise π L') where
  toFun z := ⟨(z.val.1, z.val.2.comp g), fun l ↦ z.property (g l)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((ContinuousMap.continuous_precomp g).comp
        (continuous_snd.comp continuous_subtype_val))

/-- Restriction of sections along a map of their base domains. -/
def restrictSections (π : C(E, X)) (σ : C(K, X)) {K' : Type} [TopologicalSpace K']
    (g : C(K', K)) : C(Sections π σ, Sections π (σ.comp g)) where
  toFun u := ⟨u.val.comp g, fun k ↦ u.property (g k)⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp g).comp continuous_subtype_val).subtype_mk _

variable [LocallyCompactSpace K] [LocallyCompactSpace L]

/-- The base simplex of a simplex in the fiberwise mapping space. -/
def sectionBase (π : C(E, X)) (v : C(K, Fiberwise π L)) : C(K, X) :=
  ⟨fun k ↦ (v k).val.1, by fun_prop⟩

/-- Exchanging the two simplex variables produces a family of sections. -/
def sectionTranspose (π : C(E, X)) (v : C(K, Fiberwise π L)) :
    C(L, Sections π (sectionBase π v)) where
  toFun l := ⟨⟨fun k ↦ (v k).val.2 l, by fun_prop⟩, fun k ↦ (v k).property l⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : L × K ↦ (v z.2).val.2 z.1)
    fun_prop

/-- A family of sections gives a simplex of the fiberwise mapping space. -/
def sectionUntranspose (π : C(E, X)) (σ : C(K, X)) (u : C(L, Sections π σ)) :
    C(K, Fiberwise π L) where
  toFun k := ⟨(σ k, ⟨fun l ↦ (u l).val k, by fun_prop⟩), fun l ↦ (u l).property k⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk σ.continuous
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : K × L ↦ (u z.2).val z.1)
    fun_prop

/-- The generators in a Dress column are exactly singular simplices in
section spaces indexed by the base simplex. -/
def sectionTransposeEquiv (π : C(E, X)) :
    C(K, Fiberwise π L) ≃ Σ σ : C(K, X), C(L, Sections π σ) where
  toFun v := ⟨sectionBase π v, sectionTranspose π v⟩
  invFun z := sectionUntranspose π z.1 z.2
  left_inv v := by
    apply ContinuousMap.ext
    intro k
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro l
      rfl
  right_inv z := by
    rcases z with ⟨σ, u⟩
    have hσ : sectionBase π (sectionUntranspose π σ u) = σ := rfl
    apply Sigma.ext hσ
    apply heq_of_eq
    apply ContinuousMap.ext
    intro l
    apply Subtype.ext
    apply ContinuousMap.ext
    intro k
    rfl

omit [LocallyCompactSpace L] in
@[simp] theorem sectionUntranspose_precomp_fiber (π : C(E, X))
    (σ : C(K, X)) (u : C(L, Sections π σ))
    {L' : Type} [TopologicalSpace L'] [LocallyCompactSpace L'] (g : C(L', L)) :
    sectionUntranspose π σ (u.comp g) =
      (restrictFiberwise π g).comp (sectionUntranspose π σ u) := rfl

omit [LocallyCompactSpace L] in
@[simp] theorem sectionUntranspose_precomp_base (π : C(E, X))
    (σ : C(K, X)) (u : C(L, Sections π σ))
    {K' : Type} [TopologicalSpace K'] [LocallyCompactSpace K'] (g : C(K', K)) :
    sectionUntranspose π (σ.comp g) ((restrictSections π σ g).comp u) =
      (sectionUntranspose π σ u).comp g := rfl

end

end Submission.Obl.hs304_dress_column_homology_chains
