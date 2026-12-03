-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialFibreGeometry.MayerVietorisFinite

/-!
# Finite homology from finite good covers

All homology groups here are native integral singular homology. The proof
uses the pinned Mayer–Vietoris exact sequence and induction on a finite cover.
-/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry.GoodCover

open CategoryTheory Limits Mathoverflow1973
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

/-- Integral singular homology is finitely generated in every degree. -/
def FiniteHomology (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, Module.Finite ℤ (SingularMayerVietoris.SingularHomology X n)

/-- The empty space has zero singular chains. -/
theorem subsingleton_homology_of_isEmpty (X : Type) [TopologicalSpace X]
    [IsEmpty X] (n : ℕ) :
    Subsingleton (SingularMayerVietoris.SingularHomology X n) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have : S.HasDimensionLT 0 := S.notNonempty_iff_hasDimensionLT_zero.mp (by
    rintro ⟨a⟩
    exact isEmptyElim ((TopCat.toSSetObjEquiv (TopCat.of X) _ a) (Classical.arbitrary _)))
  have hz := SSet.isZero_chainComplex S (ModuleCat.of ℤ ℤ)
  have hz' := (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map_isZero hz
  exact ModuleCat.subsingleton_of_isZero hz'

/-- Empty spaces have finite integral homology in every degree. -/
theorem finiteHomology_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    FiniteHomology X := by
  intro n
  have := subsingleton_homology_of_isEmpty X n
  infer_instance

/-- Finite generation is invariant under homeomorphism. -/
theorem FiniteHomology.of_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : FiniteHomology X) (e : X ≃ₜ Y) :
    FiniteHomology Y := by
  intro n
  have := hX n
  let F : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  let e' : SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology Y n :=
    (F.mapIso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)).toLinearEquiv.toAddEquiv.toIntLinearEquiv
  exact Module.Finite.equiv e'

/-- Contractible spaces have the homology of a point, using the pinned
native singular-homology calculation. -/
theorem finiteHomology_of_contractible (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : FiniteHomology X := by
  intro n
  exact finite_homology_contractible X n

/-- Restricting the ambient space does not change a contained subspace. -/
def preimageHomeomorph {X : Type} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) :
    (Subtype.val ⁻¹' B : Set A) ≃ₜ B :=
  Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
    simpa only [Subtype.range_coe] using hBA)

/-- Two open subspaces with finite homology have a union with finite homology
when their intersection also does. -/
theorem finiteHomology_union {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hFU : FiniteHomology U) (hFV : FiniteHomology V)
    (hFI : FiniteHomology (U ∩ V : Set X)) : FiniteHomology (U ∪ V : Set X) := by
  let U' : Set (U ∪ V : Set X) := Subtype.val ⁻¹' U
  let V' : Set (U ∪ V : Set X) := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hcover : U' ∪ V' = Set.univ := by
    ext x
    change (x.val ∈ U ∨ x.val ∈ V) ↔ True
    exact ⟨fun _ => True.intro, fun _ => x.2⟩
  have hFU' : FiniteHomology U' := hFU.of_homeomorph (preimageHomeomorph Set.subset_union_left).symm
  have hFV' : FiniteHomology V' := hFV.of_homeomorph (preimageHomeomorph Set.subset_union_right).symm
  have hFI' : FiniteHomology (U' ∩ V' : Set (U ∪ V : Set X)) :=
    hFI.of_homeomorph (preimageHomeomorph
      (show U ∩ V ⊆ U ∪ V from fun _ hx => Or.inl hx.1)).symm
  intro n
  have := hFU' n
  have := hFV' n
  cases n with
  | zero => exact finite_of_open_cover_zero U' V' hU' hV' hcover
  | succ n =>
    have := hFI' n
    exact finite_of_open_cover_succ U' V' hU' hV' hcover n

/-- A finite open union has finite integral homology if every nonempty
intersection of its members has finite integral homology. -/
theorem finiteHomology_biUnion {X ι : Type} [TopologicalSpace X]
    (s : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (U i))
    (hfinite : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      FiniteHomology (⋂ i ∈ t, U i)) :
    FiniteHomology (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hEq : (⋃ i ∈ (∅ : Finset ι), U i) = ∅ := by ext x; simp
    rw [hEq]
    exact finiteHomology_of_isEmpty (∅ : Set X)
  | @insert a s ha ih =>
    have hFs := ih U (fun i hi => hopen i (Finset.mem_insert_of_mem hi))
      (fun t hts ht => hfinite t (hts.trans (Finset.subset_insert a s)) ht)
    have hFa : FiniteHomology (U a) := by
      have hEq : (⋂ i ∈ ({a} : Finset ι), U i) = U a := by ext x; simp
      have hf := hfinite {a} (by simp) (by simp)
      rw [hEq] at hf
      exact hf
    have hFI : FiniteHomology ((⋃ i ∈ s, U i) ∩ U a : Set X) := by
      have hF := ih (fun i => U i ∩ U a)
        (fun i hi => (hopen i (Finset.mem_insert_of_mem hi)).inter (hopen a (by simp)))
        (by
          intro t hts ht
          have hEq : (⋂ i ∈ t, U i ∩ U a) = ⋂ i ∈ insert a t, U i := by
            ext x
            simp only [Set.mem_iInter, Set.mem_inter_iff]
            obtain ⟨i, hi⟩ := ht
            constructor
            · intro hx j hj
              rcases Finset.mem_insert.mp hj with rfl | hj
              · exact (hx i hi).2
              · exact (hx j hj).1
            · intro hx j hj
              exact ⟨hx j (Finset.mem_insert_of_mem hj), hx a (Finset.mem_insert_self a t)⟩
          rw [hEq]
          exact hfinite (insert a t) (Finset.insert_subset_insert a hts) (by simp))
      have hEq : (⋃ i ∈ s, U i ∩ U a) = (⋃ i ∈ s, U i) ∩ U a := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        aesop
      rw [hEq] at hF
      exact hF
    have hOU : IsOpen (⋃ i ∈ s, U i) := isOpen_iUnion (fun i => isOpen_iUnion (fun hi => hopen i (Finset.mem_insert_of_mem hi)))
    have hEq : (⋃ i ∈ insert a s, U i) = (⋃ i ∈ s, U i) ∪ U a := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
      aesop
    rw [hEq]
    exact finiteHomology_union (⋃ i ∈ s, U i) (U a) hOU (hopen a (by simp)) hFs hFa hFI

/-- A finite open cover whose finite nonempty intersections have finite homology
makes the ambient space finite in every homological degree. -/
theorem finiteHomology_of_cover {X ι : Type} [TopologicalSpace X]
    (s : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (U i)) (hcover : (⋃ i ∈ s, U i) = Set.univ)
    (hfinite : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      FiniteHomology (⋂ i ∈ t, U i)) : FiniteHomology X :=
  (finiteHomology_biUnion s U hopen hfinite).of_homeomorph
    ((Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ X))

/-- Finite good covers, allowing empty intersections, give finite integral
singular homology in every degree. -/
theorem finiteHomology_of_good_cover {X ι : Type} [TopologicalSpace X]
    (s : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (U i)) (hcover : (⋃ i ∈ s, U i) = Set.univ)
    (hgood : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      IsEmpty (⋂ i ∈ t, U i) ∨ ContractibleSpace (⋂ i ∈ t, U i)) :
    FiniteHomology X := by
  apply finiteHomology_of_cover s U hopen hcover
  intro t hts ht
  rcases hgood t hts ht with h | h
  · letI := h
    exact finiteHomology_of_isEmpty _
  · letI := h
    exact finiteHomology_of_contractible _

end Submission.Lib.HS304SimplicialFibreGeometry.GoodCover
