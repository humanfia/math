import Submission.Lib.GroupHomExtension.Descent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- A separated morphism locally of finite type between varieties over an algebraically
closed field is universally injective if it is injective on rational points. -/
theorem universallyInjective_of_points {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] (f : X ⟶ Y)
    [LocallyOfFiniteType f.left] [IsSeparated f.left]
    (hi : Function.Injective (fun x : Over.mk (𝟙 (Spec (.of k))) ⟶ X ↦ x ≫ f)) :
    UniversallyInjective f.left := by
  let D := pullback f.left f.left
  let l := pullback.fst f.left f.left
  let r := pullback.snd f.left f.left
  let d := l ≫ X.hom
  have hlr : l ≫ X.hom = r ≫ X.hom := by
    rw [← f.w,← Category.assoc,pullback.condition,Category.assoc]
  have : LocallyOfFiniteType d := inferInstanceAs (LocallyOfFiniteType (pullback.fst f.left f.left ≫ X.hom))
  have : JacobsonSpace D := LocallyOfFiniteType.jacobsonSpace d
  let δ := pullback.diagonal f.left
  have hclosed (z : D) (hz : IsClosed {z}) : z ∈ Set.range δ := by
    let t := pointOfClosedPoint d z hz
    let a : Over.mk (𝟙 (Spec (.of k))) ⟶ X := Over.homMk (t ≫ l) (by
      rw [Category.assoc]; exact pointOfClosedPoint_comp ..)
    let b : Over.mk (𝟙 (Spec (.of k))) ⟶ X := Over.homMk (t ≫ r) (by
      rw [Category.assoc,← hlr]; exact pointOfClosedPoint_comp ..)
    have hab : a = b := hi (Over.OverMorphism.ext (by
      change (t ≫ l) ≫ f.left = (t ≫ r) ≫ f.left
      simp only [l,r,Category.assoc,pullback.condition]))
    have ht : a.left ≫ δ = t := by
      apply pullback.hom_ext
      · exact (Category.assoc ..).trans (by rw [pullback.diagonal_fst,Category.comp_id]; rfl)
      · exact (Category.assoc ..).trans (by
          rw [pullback.diagonal_snd,Category.comp_id,hab]; rfl)
    exact ⟨a.left (closedPoint k),(congrArg (fun m : Spec (.of k) ⟶ D ↦ m (closedPoint k)) ht).trans
      (pointOfClosedPoint_apply ..)⟩
  apply (UniversallyInjective.iff_diagonal f.left).mpr
  constructor
  intro z
  by_contra hn
  have hn' : (Set.range δ)ᶜ.Nonempty := ⟨z,hn⟩
  have hδ : IsClosed (Set.range δ) := δ.isClosedEmbedding.isClosed_range
  obtain ⟨w,hw,hc⟩ := nonempty_inter_closedPoints hn' hδ.isOpen_compl.isLocallyClosed
  exact hw (hclosed w hc)
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
/-- The generic and residue maps jointly cover the underlying trait. -/
theorem generic_or_residue (z : Spec (.of R)) :
    z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K))) ∨
      z ∈ Set.range (Spec.map (CommRingCat.ofHom (residue R))) := by
  by_cases h : z.asIdeal = ⊥
  · left
    exact ⟨⟨⊥,inferInstance⟩,PrimeSpectrum.ext (((RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective R K)).trans h.symm)⟩
  · right
    refine ⟨closedPoint (ResidueField R),?_⟩
    change PrimeSpectrum.comap (residue R) _ = z
    rw [PrimeSpectrum.comap_residue]
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (z.isPrime.isMaximal h)).symm
/-- To distinguish arbitrary scheme points on a trait, it is enough to
distinguish points on the generic and special fibers. -/
theorem injective_of_fibers {X Y : Over (Spec (.of R))} (f : X ⟶ Y)
    (hg : Function.Injective ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map f).left)
    (hs : Function.Injective ((Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).map f).left) :
    Function.Injective f.left := by
  intro x y h
  have fiber {T : Scheme.{u}} (i : T ⟶ Spec (.of R))
      (hi : Function.Injective ((Over.pullback i).map f).left)
      (hy : Y.hom (f.left x) ∈ Set.range i) : x = y := by
    obtain ⟨t,ht⟩ := hy
    obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.hom) (g := i) (f.left x) t ht.symm
    have he := Scheme.image_preimage_eq_of_isPullback
      (Submission.Lib.GroupHomExtension.base_change_square i f) ({z} : Set ↥(pullback Y.hom i))
    change pullback.fst X.hom i '' (((Over.pullback i).map f).left ⁻¹' {z}) =
      f.left ⁻¹' (pullback.fst Y.hom i '' {z}) at he
    rw [Set.image_singleton,hz] at he
    have hu : (f.left ⁻¹' {f.left x}).Subsingleton := by
      rw [← he]
      exact ((Set.subsingleton_singleton.preimage hi)).image _
    exact hu rfl h.symm
  exact (generic_or_residue K (Y.hom (f.left x))).elim (fiber _ hg) (fiber _ hs)
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
