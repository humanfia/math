import Mathlib

/-!+# Homology and lifting against simplicial monomorphisms

A simplicial map with the right lifting property against monomorphisms admits
a section and a simplicial homotopy from its section composite to the identity.
-/

noncomputable section

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

private abbrev EmptySSet : SSet.{0} := (Functor.const _).obj PEmpty

private def emptyMap (X : SSet.{0}) : EmptySSet ⟶ X where
  app _ := ↾fun z => PEmpty.elim z
  naturality _ _ _ := by ext z; exact PEmpty.elim z

private theorem emptyMap_mono (X : SSet.{0}) : Mono (emptyMap X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro z
  exact PEmpty.elim z

private abbrev Ends : SSet.{0} := (Functor.const _).obj (Fin 2)

private def endsInclusion : Ends ⟶ (Δ[1] : SSet.{0}) where
  app n := ↾fun b => SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋1⦌ b)
  naturality _ _ _ := by
    ext b
    apply SSet.stdSimplex.objEquiv.injective
    rfl

private theorem endsInclusion_mono : Mono endsInclusion := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b h
  exact congrArg (fun f => SSet.stdSimplex.objEquiv f 0) h

private def endMap (X : SSet.{0}) (b : Fin 2) : X ⟶ X ⊗ Ends where
  app _ := ↾fun x => (x, b)
  naturality _ _ _ := by ext x <;> rfl

private def endsMap {X : SSet.{0}} (f g : X ⟶ X) : X ⊗ Ends ⟶ X := by
  classical
  exact
    { app n := ↾fun z => if z.2 = (0 : Fin 2) then f.app n z.1 else g.app n z.1
      naturality n m θ := by
        ext z
        change (if z.2 = (0 : Fin 2) then f.app m (X.map θ z.1) else
          g.app m (X.map θ z.1)) =
          X.map θ (if z.2 = (0 : Fin 2) then f.app n z.1 else g.app n z.1)
        split_ifs <;> simpa using ConcreteCategory.congr_hom (NatTrans.naturality _ θ) z.1 }

private theorem endMap_endsMap {X : SSet.{0}} (f g : X ⟶ X) :
    endMap X 0 ≫ endsMap f g = f ∧ endMap X 1 ≫ endsMap f g = g := by
  constructor <;> ext n x <;> simp [endMap, endsMap]

/-- A map lifting against all simplicial monomorphisms has a section. -/
theorem exists_section_of_rlp_monomorphisms {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  letI := emptyMap_mono Y
  letI := hp (emptyMap Y) (by infer_instance)
  have sq : CommSq (emptyMap X) (emptyMap Y) p (𝟙 Y) := by
    constructor
    ext n z
    exact PEmpty.elim z
  exact ⟨sq.lift, sq.fac_right⟩

/-- Any two maps over the same base are simplicially homotopic when the target
map lifts against all monomorphisms. -/
theorem homotopy_of_rlp_monomorphisms {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p)
    (f g : X ⟶ X) (hf : f ≫ p = p) (hg : g ≫ p = p) :
    Nonempty (SSet.Homotopy f g) := by
  letI := endsInclusion_mono
  let j : X ⊗ Ends ⟶ X ⊗ Δ[1] := X ◁ endsInclusion
  haveI : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro a b h
    change (a.1, endsInclusion.app n a.2) = (b.1, endsInclusion.app n b.2) at h
    apply Prod.ext
    · exact (Prod.mk.inj h).1
    · exact (mono_iff_injective (endsInclusion.app n)).1 inferInstance (Prod.mk.inj h).2
  letI := hp j (by infer_instance)
  have sq : CommSq (endsMap f g) j p (fst X Δ[1] ≫ p) := by
    classical
    constructor
    ext n z
    change p.app n (if z.2 = (0 : Fin 2) then f.app n z.1 else g.app n z.1) =
      p.app n z.1
    split_ifs
    · exact congrArg (fun t : X ⟶ Y => t.app n z.1) hf
    · exact congrArg (fun t : X ⟶ Y => t.app n z.1) hg
  refine ⟨{ h := sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · have h : endMap X 0 ≫ j = SSet.ι₀ := rfl
    rw [← h, Category.assoc, sq.fac_left]
    exact (endMap_endsMap f g).1
  · have h : endMap X 1 ≫ j = SSet.ι₁ := rfl
    rw [← h, Category.assoc, sq.fac_left]
    exact (endMap_endsMap f g).2
  · ext n z
    exact z.1.2.elim

/-- Lifting against all monomorphisms gives an isomorphism on simplicial
homology, with arbitrary coefficients in a preadditive category. -/
def homologyIsoOfRlpMonomorphisms {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p)
    {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    X.homology R n ≅ Y.homology R n := by
  let s := (exists_section_of_rlp_monomorphisms p hp).choose
  have hs : s ≫ p = 𝟙 Y := (exists_section_of_rlp_monomorphisms p hp).choose_spec
  let H := Classical.choice (homotopy_of_rlp_monomorphisms p hp (p ≫ s) (𝟙 X)
    (by simp [hs]) (by simp))
  exact
    { hom := SSet.homologyMap p R n
      inv := SSet.homologyMap s R n
      hom_inv_id := by
        rw [← SSet.homologyMap_comp]
        exact (H.congr_homologyMap R n).trans (SSet.homologyMap_id X R n)
      inv_hom_id := by rw [← SSet.homologyMap_comp, hs, SSet.homologyMap_id] }

/-- It suffices to lift against the boundary inclusions. -/
def homologyIsoOfBoundaryLifting {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p)
    {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    X.homology R n ≅ Y.homology R n :=
  homologyIsoOfRlpMonomorphisms p (by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact hp m) R n

end Submission.Obl.hs304_aspherical_singular_group_homology
