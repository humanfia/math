import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace EtaleEquality
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
variable {X Y T V : Scheme.{u}} (q : Y ⟶ X) [Etale q] (f h : T ⟶ Y) (w : f ≫ q = h ≫ q)
def locus : T.Opens := pullback.lift f h w ⁻¹ᵁ (pullback.diagonal q).opensRange
theorem isClosed [IsSeparated q] : IsClosed (locus q f h w).1 :=
  (pullback.diagonal q).isClosedEmbedding.isClosed_range.preimage (pullback.lift f h w).continuous
theorem range_iff (k : V ⟶ T) : Set.range k ⊆ (locus q f h w).1 ↔ k ≫ f = k ≫ h := by
  let l := pullback.lift f h w
  let δ := pullback.diagonal q
  constructor
  · intro inc
    have hi : Set.range (k ≫ l) ⊆ Set.range δ := by rintro _ ⟨z,rfl⟩; exact inc ⟨z,rfl⟩
    let b := IsOpenImmersion.lift δ (k ≫ l) hi
    have hb : b ≫ δ = k ≫ l := IsOpenImmersion.lift_fac ..
    have hf := hb =≫ pullback.fst q q
    have hh := hb =≫ pullback.snd q q
    simp only [Category.assoc, δ, l, pullback.diagonal_fst, pullback.diagonal_snd,
      Category.comp_id, pullback.lift_fst, pullback.lift_snd] at hf hh
    exact hf.symm.trans hh
  · rintro eq _ ⟨z,rfl⟩
    have e : (k ≫ f) ≫ δ = k ≫ l := pullback.hom_ext (by simp [l,δ]) (by simp [l,δ,eq])
    exact ⟨(k ≫ f) z,congr($(e) z)⟩
theorem local_eq {x : T} (hx : x ∈ locus q f h w) :
    ∃ U : T.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ h :=
  ⟨_,hx,(range_iff q f h w _).mp (by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl)⟩
theorem geometricPoint (T : Scheme.{u}) (x : T) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (v : Spec (.of K) ⟶ T), ∀ z, v z = x := by
  let k := T.residueField x
  let K := AlgebraicClosure k
  exact ⟨K,inferInstance,inferInstance, Spec.algebraMap k K ≫ T.fromSpecResidueField x,
    fun z => T.fromSpecResidueField_apply x ((Spec.algebraMap k K) z)⟩
end
end EtaleEquality
namespace DeckAction
open AlgebraicGeometry CategoryTheory Limits EtaleEquality
universe u
noncomputable section
variable {X Y : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
def GeometricTransitive : Prop := ∀ (K : Type u) [Field K] [IsAlgClosed K] (f h : Spec (.of K) ⟶ Y),
  f ≫ q = h ≫ q → ∃ g, f ≫ A.hom g = h
def GeometricFree : Prop := ∀ (K : Type u) [Field K] [IsAlgClosed K] (f : Spec (.of K) ⟶ Y)
  (g : G), f ≫ A.hom g = f → g = 1
theorem locallyTransitive_of_geometric [Etale q] (trans : A.GeometricTransitive) : A.LocallyTransitive := by
  intro T f h w x
  obtain ⟨K,_,_,b,hb⟩ := geometricPoint T x
  obtain ⟨g,hg⟩ := trans K (b ≫ f) (b ≫ h) (by simp only [Category.assoc,w])
  have e : (f ≫ A.hom g) ≫ q = h ≫ q := by rw [Category.assoc, A.over, w]
  have inc := (range_iff q _ _ e b).mpr ((Category.assoc ..).symm.trans hg)
  obtain ⟨U,hx,hU⟩ := local_eq q _ _ e (inc ⟨_,hb (IsLocalRing.closedPoint K)⟩)
  exact ⟨g,U,hx,(Category.assoc ..).trans hU⟩
def graph (g : G) : Y ⟶ pullback q q := pullback.lift (𝟙 Y) (A.hom g) (by rw [Category.id_comp,A.over])
theorem graph_one : A.graph 1 = pullback.diagonal q := by
  apply pullback.hom_ext <;> simp [graph, A.one]
theorem graph_avoids_diagonal [Etale q] (free : A.GeometricFree) {g : G} (hg : g ≠ 1) (y : Y) :
    A.graph g y ∉ Set.range (pullback.diagonal q) := by
  intro e
  obtain ⟨K,_,_,b,hb⟩ := geometricPoint Y y
  let w : 𝟙 Y ≫ q = A.hom g ≫ q := by rw [Category.id_comp,A.over]
  have h : Set.range b ⊆ (locus q (𝟙 Y) (A.hom g) w).1 := by
    rintro _ ⟨z,rfl⟩
    rw [hb]; exact e
  exact hg (free K b g (((range_iff q _ _ w b).mp h).symm.trans (Category.comp_id b)))
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
