import Mathlib

/-!
# The actual sheaf of locally constant coefficient modules

This is the coefficient sheaf used in the orbit-character construction. It
is defined as a module-valued sheaf, with sections the existing Mathlib type
`LocallyConstant`. No derived direct image or duality is asserted here.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite

/-- Local constancy is a local predicate on sections of a constant family. -/
noncomputable def locallyConstantLocalPredicate (X : TopCat.{0}) (A : Type) :
    TopCat.LocalPredicate (fun _ : X => A) where
  pred {_} f := IsLocallyConstant f
  res {_ _} i f hf := hf.comp_continuous (Opens.isOpenEmbedding_of_le i.le).continuous
  locality {_} f h := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro x
    obtain ⟨V, hxV, i, hi⟩ := h x
    let xv : V := ⟨x.1, hxV⟩
    obtain ⟨W, hW, hxW, hconst⟩ := hi.exists_open xv
    have he := Opens.isOpenEmbedding_of_le i.le
    have hix : i xv = x := Subtype.ext rfl
    refine ⟨i '' W, he.isOpenMap _ hW, ⟨xv, hxW, hix⟩, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (hconst z hz).trans (congrArg f hix)

/-- The underlying type-valued coefficient sheaf. -/
noncomputable def locallyConstantTypeSheaf (X : TopCat.{0}) (A : Type) : X.Sheaf (Type) :=
  TopCat.subsheafToTypes (locallyConstantLocalPredicate X A)

/-- A locally constant coefficient germ is determined by its value, and
every coefficient value is the germ of a constant section. -/
theorem locallyConstant_stalkToFiber_bijective (X : TopCat.{0}) (A : Type) (x : X) :
    Function.Bijective (TopCat.stalkToFiber (locallyConstantLocalPredicate X A) x) := by
  constructor
  · apply TopCat.stalkToFiber_injective
    intro U V fU hfU fV hfV hmatch
    change IsLocallyConstant fU at hfU
    change IsLocallyConstant fV at hfV
    let Z : OpenNhds x := U ⊓ V
    let E : Set Z.1 := {y |
      fU ⟨y.1, y.2.1⟩ = fV ⟨y.1, y.2.2⟩}
    have hE : IsOpen E := by
      have hpair : IsLocallyConstant (fun y : Z.1 =>
          (fU ⟨y.1, y.2.1⟩, fV ⟨y.1, y.2.2⟩)) :=
        (hfU.comp_continuous (by fun_prop)).prodMk
          (hfV.comp_continuous (by fun_prop))
      exact hpair {z : A × A | z.1 = z.2}
    have himage : IsOpen ((Subtype.val : Z.1 → X) '' E) :=
      Z.1.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hE
    let W : OpenNhds x :=
      ⟨⟨(Subtype.val : Z.1 → X) '' E, himage⟩,
        ⟨⟨x, U.2, V.2⟩, hmatch, rfl⟩⟩
    have hWU : W ≤ U := by
      rintro y ⟨z, hz, rfl⟩
      exact z.2.1
    have hWV : W ≤ V := by
      rintro y ⟨z, hz, rfl⟩
      exact z.2.2
    refine ⟨W, homOfLE hWU, homOfLE hWV, ?_⟩
    rintro ⟨y, hy⟩
    rcases hy with ⟨z, hz, rfl⟩
    exact hz
  · apply TopCat.stalkToFiber_surjective
    intro a
    exact ⟨⊤, fun _ => a, IsLocallyConstant.const a, rfl⟩

/-- The module-valued presheaf with locally constant sections and ordinary
restrictions. -/
noncomputable def locallyConstantModulePresheaf (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    (X : TopCat.{0}) : X.Presheaf (ModuleCat R) where
  obj U := ModuleCat.of R (LocallyConstant U.unop A)
  map i := ModuleCat.ofHom (LocallyConstant.comapₗ R
    ⟨i.unop, (Opens.isOpenEmbedding_of_le i.unop.le).continuous⟩)
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

/-- Forgetting the module structure gives the usual local-predicate sheaf. -/
noncomputable def locallyConstantModuleUnderlyingIso (R A : Type) [Ring R] [AddCommGroup A]
    [Module R A] (X : TopCat.{0}) :
    (locallyConstantModulePresheaf R A X ⋙ forget (ModuleCat R)) ≅
      (locallyConstantTypeSheaf X A).obj :=
  NatIso.ofComponents
    (fun U => {
      hom := ↾fun (f : LocallyConstant U.unop A) => ⟨fun x => f x, f.isLocallyConstant⟩
      inv := ↾fun f => ⟨f.1, f.2⟩
      hom_inv_id := by ext f; rfl
      inv_hom_id := by ext f; rfl })
    (by intro U V i; ext f; rfl)

/-- The locally constant module presheaf satisfies the sheaf condition. -/
theorem locallyConstantModulePresheaf_isSheaf (R A : Type) [Ring R] [AddCommGroup A]
    [Module R A] (X : TopCat.{0}) :
    (locallyConstantModulePresheaf R A X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat R))]
  exact TopCat.Presheaf.isSheaf_of_iso (locallyConstantModuleUnderlyingIso R A X).symm
    (locallyConstantTypeSheaf X A).property

/-- The sheaf of locally constant coefficient modules. For the paper's real
coefficient plane take `R = ℝ` and `A = ℂ`. -/
noncomputable def locallyConstantModuleSheaf (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    (X : TopCat.{0}) : X.Sheaf (ModuleCat R) :=
  ⟨locallyConstantModulePresheaf R A X, locallyConstantModulePresheaf_isSheaf R A X⟩

/-- A linear coefficient map induces an actual morphism of coefficient
sheaves, with its usual pointwise formula on every open set. -/
noncomputable def locallyConstantSheafMap {R A B : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (L : A →ₗ[R] B) (X : TopCat.{0}) :
    locallyConstantModuleSheaf R A X ⟶ locallyConstantModuleSheaf R B X where
  hom := {
    app _ := ModuleCat.ofHom (LocallyConstant.mapₗ R L)
    naturality := by intro U V i; ext f; rfl }

/-- The (underived) direct image of the actual locally constant coefficient
sheaf. Taking `q` to be the orbit map gives the paper's orbit sheaf. -/
noncomputable def locallyConstantPushforward (R A : Type) [Ring R]
    [AddCommGroup A] [Module R A] {X Y : TopCat.{0}} (q : X ⟶ Y) :
    Y.Sheaf (ModuleCat R) :=
  (TopCat.Sheaf.pushforward (ModuleCat R) q).obj (locallyConstantModuleSheaf R A X)

/-- Precomposition by an upstairs map over the base acts on the direct
image sheaf. Naturality is the compatibility with ordinary restriction. -/
noncomputable def locallyConstantPushforwardPrecompose (R A : Type) [Ring R]
    [AddCommGroup A] [Module R A] {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) :
    locallyConstantPushforward R A q ⟶ locallyConstantPushforward R A q where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ R (Z := A)
      (show C({x : X | q x ∈ U.unop}, {x : X | q x ∈ U.unop}) from
        ⟨fun x => ⟨h x.1, by
            change q (h x.1) ∈ U.unop
            rw [hq]
            exact x.2⟩,
          by fun_prop⟩))
    naturality := by intro U V i; ext f; rfl }

/-- Translation minus complex scalar multiplication on the real coefficient
direct image. -/
noncomputable def characterSheafOperator {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) :
    locallyConstantPushforward ℝ ℂ q ⟶ locallyConstantPushforward ℝ ℂ q := by
  let F := locallyConstantPushforward ℝ ℂ q
  let T : F ⟶ F := locallyConstantPushforwardPrecompose ℝ ℂ q h hq
  let M : F ⟶ F := (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
    (locallyConstantSheafMap (LinearMap.mulLeft ℝ zeta) X)
  exact T - M

/-- The actual eigensheaf is a kernel in Mathlib's abelian sheaf category. -/
noncomputable def characterEigenSheaf {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) :
    Y.Sheaf (ModuleCat ℝ) :=
  CategoryTheory.Limits.kernel (characterSheafOperator q h hq zeta)

/-- Sections over a fixed open set, as a limit-preserving functor. -/
noncomputable def coefficientSectionFunctor (R : Type) [Ring R] (Y : TopCat.{0})
    (U : Opens Y) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⥤ ModuleCat.{0} R :=
  CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⋙
    (CategoryTheory.evaluation (Opens Y)ᵒᵖ (ModuleCat.{0} R)).obj (op U)

/-- Kernels of module sheaves have the expected module of sections. -/
noncomputable def sheafKernelSectionsIso {R : Type} [Ring R] {Y : TopCat.{0}}
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R)}
    (f : F ⟶ G) (U : Opens Y) :
    (coefficientSectionFunctor R Y U).obj (CategoryTheory.Limits.kernel f) ≅
      ModuleCat.of R ((coefficientSectionFunctor R Y U).map f).hom.ker := by
  have : (coefficientSectionFunctor R Y U).PreservesZeroMorphisms :=
    ⟨by intro F G; rfl⟩
  have : CategoryTheory.Limits.PreservesLimit (CategoryTheory.Limits.parallelPair f 0)
      (coefficientSectionFunctor R Y U) := by
    dsimp [coefficientSectionFunctor]
    infer_instance
  exact CategoryTheory.Limits.PreservesKernel.iso (coefficientSectionFunctor R Y U) f ≪≫
    ModuleCat.kernelIsoKer ((coefficientSectionFunctor R Y U).map f)

/-- The section operator with its concrete locally constant module type. -/
noncomputable def characterSectionOperator {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) (U : Opens Y) :
    LocallyConstant {x : X | q x ∈ U} ℂ →ₗ[ℝ]
      LocallyConstant {x : X | q x ∈ U} ℂ :=
  ((characterSheafOperator q h hq zeta).hom.app (op U)).hom

set_option backward.isDefEq.respectTransparency false in
/-- On sections, the actual character-sheaf operator is the pointwise
eigenfunction equation, with the full complex scalar retained. -/
theorem characterSheafOperator_apply {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ)
    (U : Opens Y) (s : LocallyConstant {x : X | q x ∈ U} ℂ)
    (x : {x : X | q x ∈ U}) :
    characterSectionOperator q h hq zeta U s x =
      s ⟨h x.1, by change q (h x.1) ∈ U; rw [hq]; exact x.2⟩ - zeta * s x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Membership in the section kernel is precisely the eigenfunction law. -/
theorem mem_characterSheafOperator_ker_iff {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ)
    (U : Opens Y) (s : LocallyConstant {x : X | q x ∈ U} ℂ) :
    s ∈ (characterSectionOperator q h hq zeta U).ker ↔
      ∀ x : {x : X | q x ∈ U},
        s ⟨h x.1, by change q (h x.1) ∈ U; rw [hq]; exact x.2⟩ = zeta * s x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hs x
    have hx := congrArg (fun t : LocallyConstant {x : X | q x ∈ U} ℂ => t x) hs
    change s ⟨h x.1, _⟩ - zeta * s x = 0 at hx
    exact sub_eq_zero.mp hx
  · intro hs
    ext x
    change s ⟨h x.1, _⟩ - zeta * s x = 0
    exact sub_eq_zero.mpr (hs x)

/-- The eigensheaf section module is canonically the kernel of the explicit
pointwise eigenfunction operator. -/
noncomputable def characterEigenSheafSectionsIso {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (zeta : ℂ) (U : Opens Y) :
    (coefficientSectionFunctor ℝ Y U).obj (characterEigenSheaf q h hq zeta) ≅
      ModuleCat.of ℝ (characterSectionOperator q h hq zeta U).ker :=
  sheafKernelSectionsIso (characterSheafOperator q h hq zeta) U

end Submission.Lib.HS304CoefficientSheaf
