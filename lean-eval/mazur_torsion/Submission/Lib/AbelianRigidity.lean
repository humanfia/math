import Submission.Lib.AbelianHomExtension
import Submission.Lib.GeometricDivisors
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.LimitsOver
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
/-! Rigidity for proper families and pointed morphisms of abelian varieties.
Adapted from: here:o051 -/
namespace Submission.Lib.AbelianRigidity
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- Maps from a pointed proper integral scheme over a field to an affine scheme
are determined by their value at the section. -/
theorem affine_map_eq_of_section (K : Type u) [Field K] {X A : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [UniversallyClosed p] [IsIntegral X] [IsAffine A]
    (t : Spec (.of K) ⟶ X) (ht : t ≫ p = 𝟙 _) (f : X ⟶ A) : f = p ≫ t ≫ f := by
  let := (isField_of_universallyClosed K p).toField
  have ht' : Function.Injective t.appTop.hom := t.appTop.hom.injective
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  ext a
  apply ht'
  change t.appTop.hom (f.appTop.hom a) =
    t.appTop.hom (p.appTop.hom (t.appTop.hom (f.appTop.hom a)))
  have h := congrArg (fun v : Spec (.of K) ⟶ Spec (.of K) =>
    v.appTop.hom (t.appTop.hom (f.appTop.hom a))) ht
  exact h.symm
/-- For a proper family with integral total space, geometrically integral fibers,
and a section, a map contracting one fiber to a point factors through the base.
An affine neighborhood of that value contains the image of the generic fiber by
closedness of the projection. -/
theorem rigidity_of_fiber {X Y Z : Scheme.{u}} [IsIntegral X] [Z.IsSeparated]
    (p : X ⟶ Y) [UniversallyClosed p] [GeometricallyIntegral p]
    (t : Y ⟶ X) (ht : t ≫ p = 𝟙 Y) (f : X ⟶ Z)
    (y₀ : Y) (z₀ : Z) (h₀ : ∀ x : X, p x = y₀ → f x = z₀) :
    f = p ≫ t ≫ f := by
  let y := p (genericPoint X)
  obtain ⟨_, ⟨V, hV, rfl⟩, hz, _⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₀) isOpen_univ
  let U : Z.Opens := V
  have : IsAffine U := hV
  let D : Set Y := p '' ((f ⁻¹ᵁ V : X.Opens) : Set X)ᶜ
  have hD : IsClosed D := p.isClosedMap _ (f ⁻¹ᵁ V).isOpen.isClosed_compl
  have hy₀ : y₀ ∉ D := by
    rintro ⟨x, hx, e⟩
    exact hx (show f x ∈ V from h₀ x e ▸ hz)
  have hspec : y ⤳ y₀ := by
    have hh := (genericPoint_specializes (t y₀)).map p.continuous
    rw [← Scheme.Hom.comp_apply, ht] at hh
    exact hh
  have hy : y ∉ D := fun e => hy₀ (hspec.mem_closed hD e)
  let i := p.fiberι y
  let k := p.fiberToSpecResidueField y
  let ti : Spec (Y.residueField y) ⟶ p.fiber y := pullback.lift
    (Y.fromSpecResidueField y ≫ t) (𝟙 _) (by simp [Category.assoc, ht])
  have hti : ti ≫ k = 𝟙 _ := pullback.lift_snd ..
  have hti' : ti ≫ i = Y.fromSpecResidueField y ≫ t := pullback.lift_fst ..
  have hVf : Set.range (i ≫ f) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    by_contra h
    apply hy
    refine ⟨i x, h, ?_⟩
    exact (p.range_fiberι y ▸ Set.mem_range_self (f := i) x :
      i x ∈ p ⁻¹' {y})
  let g := IsOpenImmersion.lift U.ι (i ≫ f) hVf
  have hg : g ≫ U.ι = i ≫ f := IsOpenImmersion.lift_fac U.ι (i ≫ f) hVf
  have : UniversallyClosed k := inferInstanceAs (UniversallyClosed (pullback.snd p _))
  have hf := affine_map_eq_of_section (Y.residueField y) k ti hti g
  have hdominant : IsDominant i := by
    constructor
    change Dense (Set.range (p.fiberι y))
    rw [p.range_fiberι y]
    exact (dense_iff_closure_eq.mpr (genericPoint_spec X)).mono (Set.singleton_subset_iff.mpr rfl)
  apply ext_of_isDominant i
  calc
    i ≫ f = g ≫ U.ι := hg.symm
    _ = (k ≫ ti ≫ g) ≫ U.ι := congrArg (· ≫ U.ι) hf
    _ = i ≫ p ≫ t ≫ f := by
      simp only [Category.assoc, hg]
      rw [← Category.assoc ti i, hti', Category.assoc, ← Category.assoc k]
      exact (congrArg (· ≫ t ≫ f) (p.fiber_fac y).symm).trans (Category.assoc ..)
open MonoidalCategory CartesianMonoidalCategory MonObj
/-- A morphism from a product is constant if it is constant on the two coordinate
slices and the second factor is proper and geometrically integral. -/
theorem rigidity_on_product {K : Type u} [Field K] {X Y Z : Over (Spec (.of K))}
    [IsIntegral (X ⊗ Y).left] [UniversallyClosed Y.hom] [GeometricallyIntegral Y.hom]
    [Z.left.IsSeparated] (x : 𝟙_ _ ⟶ X) (y : 𝟙_ _ ⟶ Y) (z : 𝟙_ _ ⟶ Z)
    (f : X ⊗ Y ⟶ Z) (hx : (x ▷ Y) ≫ f = toUnit _ ≫ z)
    (hy : lift (𝟙 X) (toUnit _ ≫ y) ≫ f = toUnit _ ≫ z) :
    f = toUnit _ ≫ z := by
  let p := fst X Y
  let t := lift (𝟙 X) (toUnit _ ≫ y)
  have ht : t ≫ p = 𝟙 X := lift_fst _ _
  have : UniversallyClosed p.left := inferInstanceAs (UniversallyClosed (pullback.fst X.hom Y.hom))
  have : GeometricallyIntegral p.left :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst X.hom Y.hom))
  let pt := IsLocalRing.closedPoint K
  have h₀ (a : (X ⊗ Y).left) (ha : p.left a = x.left pt) : f.left a = z.left pt := by
    have hr : a ∈ Set.range (x ▷ Y).left := by
      rw [← tensorHom_id, Over.tensorHom_left, Scheme.Pullback.range_map]
      exact ⟨⟨pt, ha.symm⟩, ⟨(snd X Y).left a, rfl⟩⟩
    obtain ⟨b, rfl⟩ := hr
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hx]
    exact congrArg z.left (Subsingleton.elim (α := PrimeSpectrum K) ((toUnit ((𝟙_ (Over (Spec (.of K)))) ⊗ Y)).left b) pt)
  apply Over.OverMorphism.ext
  have h := rigidity_of_fiber p.left t.left (congrArg Over.Hom.left ht) f.left
    (x.left pt) (z.left pt) h₀
  change f.left = (p ≫ t ≫ f).left at h
  rw [show t ≫ f = toUnit _ ≫ z from hy] at h
  exact h.trans (congrArg Over.Hom.left (show p ≫ toUnit _ ≫ z = toUnit _ ≫ z by simp))
/-- A pointed morphism out of a proper geometrically integral group over a field
preserves multiplication. Apply rigidity to the difference between the two sides
of the multiplication identity. -/
theorem isMonHom_of_pointed {K : Type u} [Field K] {G H : Over (Spec (.of K))}
    [GrpObj G] [GrpObj H] [UniversallyClosed G.hom] [GeometricallyIntegral G.hom]
    [IsIntegral (G ⊗ G).left] [H.left.IsSeparated] (v : G ⟶ H)
    (hv : η[G] ≫ v = η[H]) : IsMonHom v where
  one_hom := hv
  mul_hom := by
    let d := (μ[G] ≫ v) / ((v ⊗ₘ v) ≫ μ[H])
    have h₁ : (η[G] ▷ G) ≫ d = 1 := by
      rw [GrpObj.comp_div, div_eq_one]
      rw [← Category.assoc, MonObj.one_mul, ← Category.assoc, ← tensorHom_id,
        tensorHom_comp_tensorHom, hv, Category.id_comp, tensorHom_def']
      simp
    have h₂ : lift (𝟙 G) (toUnit _ ≫ η[G]) ≫ d = 1 := by
      rw [GrpObj.comp_div, div_eq_one]
      simp [lift_map_assoc, hv]
    have h := rigidity_on_product η[G] η[G] η[H] d h₁ h₂
    exact div_eq_one.mp (show d = 1 from h)
open Submission.Lib.PointedAlbanese
/-- Every field fiber of an abelian scheme is integral. -/
theorem geometricallyIntegral_abelianScheme {S : Scheme.{u}} (A : AbelianScheme S) :
    GeometricallyIntegral A.group.X.hom := by
  constructor
  intro K _ y Z fst snd hp
  let P := Submission.Lib.GeometricDivisors.baseChange y A
  have := P.smooth
  have := P.proper
  have := P.connected
  have : IsIntegral (pullback A.group.X.hom y) :=
    Submission.Lib.AbelianHomExtension.integral_smooth_connected_group K P.group.X
  exact AlgebraicGeometry.IsIntegral.of_isIso hp.isoPullback.inv
/-- Pointed morphisms of abelian varieties over a field are group homomorphisms. -/
theorem isMonHom_of_pointed_abelianScheme {K : Type u} [Field K]
    {A B : AbelianScheme (Spec (.of K))} (f : A.group.X ⟶ B.group.X)
    (h : η[A.group.X] ≫ f = η[B.group.X]) : IsMonHom f := by
  have := A.proper
  have := A.smooth
  have := geometricallyIntegral_abelianScheme A
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  have : IsLocallyNoetherian A.group.X.left := LocallyOfFiniteType.isLocallyNoetherian A.group.X.hom
  have : IsIntegral (A.group.X ⊗ A.group.X).left :=
    inferInstanceAs (IsIntegral (pullback A.group.X.hom A.group.X.hom))
  have := B.proper
  have : B.group.X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from B.group.X.hom]
    infer_instance
  exact isMonHom_of_pointed f h
end Submission.Lib.AbelianRigidity
