import Submission.Obl.hs304_native_open_cover_cofinality.NativeSources

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_open_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_compact_source_germ_calculus.Poly
open Submission.Obl.hs304_native_cover_cofinality
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped ZeroObject

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance {X Y : TopCat.{0}} (q : X ⟶ Y) : (derivedPush q).CommShift ℤ := by
  dsimp [derivedPush]; infer_instance
local instance {X Y : TopCat.{0}} (q : X ⟶ Y) : (derivedPush q).IsTriangulated := by
  dsimp [derivedPush]; infer_instance
local instance (d : ℕ) (s : Bool) : (sphereObjects d s).IsTriangulated := by
  cases s
  · exact testObjects_triangulated _
  · exact semiCoverTriangulated d
local instance (d : ℕ) (s : Bool) : (sphereObjects d s).IsClosedUnderIsomorphisms := by
  cases s
  · dsimp [sphereObjects, testObjects]; infer_instance
  · exact semiCoverIso d
local instance (d : ℕ) : T2Space (TestSpace.sphere d).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _

theorem sphereObjects_le_test (d : ℕ) (s : Bool) :
    sphereObjects d s ≤ testObjects (TestSpace.sphere d).top := by
  cases s
  · exact le_rfl
  · exact Submission.Lib.HS304SemialgebraicWitt.semialgebraicObjects_le d

/-- A source cutoff can be required to satisfy any thick property containing
all native generators whose full source image is in W. The closed-locus
condition is checked on the source, so Z itself need not be contained in O. -/
theorem source_cutoff (d : ℕ) (s : Bool)
    (P : ObjectProperty (Ambient (TestSpace.sphere d).top))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (W : Set (TestSpace.sphere d).top)
    (hgen : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (hK : K.faces.Finite) (f : C(↥K.space, (TestSpace.sphere d).top)),
      nativeGraph d s K f → (∀ x, f x ∈ W) →
      P ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))))
    {N : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top)) (hf : nativeGraph d s K f)
    (Z O : Set (TestSpace.sphere d).top) (hZ : IsClosed Z) (hO : IsOpen O)
    (hZO : ∀ x, f x ∈ Z → f x ∈ O) (hOW : ∀ x, f x ∈ O → f x ∈ W) :
    ∃ c : Cutoff ((derivedPush (TopCat.ofHom f)).obj
      (realConstantComplex (TopCat.of ↥K.space))) Z O, P c.obj := by
  letI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK)
  let F : Set (Fin N → ℝ) := Subtype.val '' (f ⁻¹' Z)
  have hF : IsCompact F := (hZ.preimage f.continuous).isCompact.image continuous_subtype_val
  have hFK : F ⊆ K.space := by rintro x ⟨y, _, rfl⟩; exact y.property
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hO.preimage f.continuous)
  have hFV : F ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    change y ∈ Subtype.val ⁻¹' V
    rw [hVeq]
    exact hZO y hy
  obtain ⟨U₀, C₀, hU, hFU, hUC, hCV, hCc, hCK, hCcover, hBcover⟩ :=
    SourceModels.Cutoff.exists_finite_polyhedron_halfspace_cutoff K hK F V hF hFK hV hFV
  let X := TopCat.of ↥K.space
  let U : Set X := Subtype.val ⁻¹' U₀
  let C : Set X := Subtype.val ⁻¹' C₀
  have hC : IsCompact C := (hCc.isClosed.preimage continuous_subtype_val).isCompact
  let Q := P ⊓ sphereObjects d s
  have hgenQ : ∀ (M : ℕ) (L : _root_.Geometry.SimplicialComplex ℝ (Fin M → ℝ))
      (hL : L.faces.Finite) (g : C(↥L.space, (TestSpace.sphere d).top)),
      nativeGraph d s L g → (∀ x, g x ∈ W) →
      Q ((derivedPush (TopCat.ofHom g)).obj (realConstantComplex (TopCat.of ↥L.space))) := by
    intro M L hL g hg hW
    exact ⟨hgen M L hL g hg hW, native_generator_mem d s L hL g hg⟩
  have hCW : ∀ x : ↥K.space, x.val ∈ C₀ → f x ∈ W := by
    intro x hx
    apply hOW x
    change x ∈ f ⁻¹' O
    rw [← hVeq]
    exact hCV hx
  have hCQ := cell_cover_of_generators d s Q W hgenQ K C₀ hCK hCcover f hf hCW
  have hBQ := cell_cover_of_generators d s Q W hgenQ K (C₀ \ U₀)
    (Set.sdiff_subset.trans hCK) hBcover f hf (fun x hx => hCW x hx.1)
  have hkernel : Q ((derivedPush (TopCat.ofHom f)).obj (cutoffCoefficientComplex X C U)) :=
    pushed_kernel_of_closed_pieces Q (TopCat.ofHom f) C U (hC.isClosed.sdiff hU) hCQ hBQ
  let B := (derivedPush (TopCat.ofHom f)).obj (cutoffCoefficientComplex X C U)
  let t := (derivedPush (TopCat.ofHom f)).map
    (cutoffToConstantComplex X C U hC.isClosed hU (Set.preimage_mono hUC))
  let N₀ : Opens (TestSpace.sphere d).top := ⟨(f '' Uᶜ)ᶜ,
    (f.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl⟩
  have hZN : Z ⊆ N₀ := by
    intro y hy
    rintro ⟨x, hx, hxy⟩
    exact hx (hFU ⟨x, by change f x ∈ Z; rw [hxy]; exact hy, rfl⟩)
  have hNU : f ⁻¹' (N₀ : Set (TestSpace.sphere d).top) ⊆ U := by
    intro x hx
    by_contra hxu
    exact hx ⟨x, hxu, rfl⟩
  have hCO : f '' C ⊆ O := by
    rintro y ⟨x, hx, rfl⟩
    change x ∈ f ⁻¹' O
    rw [← hVeq]
    exact hCV hx
  have hiso : IsIso ((restrictTo N₀).map t) := by
    haveI := cutoffToConstantComplex_restriction_isIso_of_le X C U hC.isClosed hU
      (Set.preimage_mono hUC) ((Opens.map (TopCat.ofHom f)).obj N₀) hNU
    exact derivedPush_isIso_on_open_of_source (TopCat.ofHom f) N₀ _
  exact ⟨{
    obj := B
    mem := sphereObjects_le_test d s B hkernel.2
    hom := t
    supp := f '' C
    isCompact_supp := hC.image f.continuous
    supp_subset := hCO
    supportedIn := fun y hy r => derivedPush_cutoff_stalk_isZero (TopCat.ofHom f) C U hC y hy r
    nbhd := N₀
    subset_nbhd := hZN
    isIso_nbhd := hiso }, hkernel.1⟩

/-- Generators with full image in W have the stronger relative cutoffs. -/
theorem relative_cutoffs_generator (d : ℕ) (s : Bool)
    (W : Set (TestSpace.sphere d).top)
    {N : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top)) (hf : nativeGraph d s K f)
    (hW : ∀ x, f x ∈ W) :
    cutoffSystem (sphereObjects d s) (relativeCondition W)
      ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) := by
  intro Z O hZ hO hZO
  exact source_cutoff d s (sphereObjects d s) W
    (fun _ L hL g hg _ => native_generator_mem d s L hL g hg) K hK f hf Z O hZ hO
    (fun x hx => hZO ⟨hx, hW x⟩) (fun x _ => hW x)

/-- Stabilized native objects compactly supported in W have cutoffs near
any closed Z with Z ∩ W contained in the requested open support. -/
theorem relative_stabilized_native_cutoffs (d : ℕ) (s : Bool)
    (W : Opens (TestSpace.sphere d).top)
    (A : Ambient (TestSpace.sphere d).top) (hA : sphereObjects d s A)
    (hAW : CompactSupportIn (W : Set (TestSpace.sphere d).top) A) :
    cutoffSystem (sphereObjects d s) (relativeCondition (W : Set (TestSpace.sphere d).top))
      (A ⊞ A⟦(1 : ℤ)⟧) := by
  let H := sphereObjects d s
  let P := cutoffSystem H (relativeCondition (W : Set (TestSpace.sphere d).top))
  letI : P.IsTriangulated := cutoffSystem_triangulated _ _
  letI : P.IsClosedUnderIsomorphisms := cutoffSystem_closedUnderIsomorphisms _ _
  letI : P.retractClosure.IsTriangulated := cutoffSystem_retractClosure_triangulated _ _
  let Q := cutoffSystem P.retractClosure (regionalCondition (W : Set (TestSpace.sphere d).top))
  letI : Q.IsTriangulated := cutoffSystem_triangulated _ _
  letI : Q.IsClosedUnderIsomorphisms := cutoffSystem_closedUnderIsomorphisms _ _
  have hgen : nativeGenerators d s ≤ Q := by
    have hsource {N : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
        (hK : K.faces.Finite) (f : C(↥K.space, (TestSpace.sphere d).top))
        (hf : nativeGraph d s K f) : Q ((derivedPush (TopCat.ofHom f)).obj
          (realConstantComplex (TopCat.of ↥K.space))) := by
      intro Z O hZ hO hZO
      exact source_cutoff d s P.retractClosure W
        (fun _ L hL g hg hW => P.le_retractClosure _
          (relative_cutoffs_generator d s W L hL g hg hW)) K hK f hf Z O hZ hO
        (fun _ hx => hZO.1 hx) (fun _ hx => hZO.2 hx)
    intro B hB
    cases s
    · obtain rfl | ⟨N, K, hK, f, ⟨e⟩⟩ := hB
      · exact Q.prop_zero
      · exact Q.prop_of_iso e.symm (hsource K hK f (by intro h; cases h))
    · obtain rfl | ⟨N, K, hK, f, hf, ⟨e⟩⟩ := hB
      · exact Q.prop_zero
      · exact Q.prop_of_iso e.symm (hsource K hK f (fun _ => hf))
  obtain ⟨K, hK, hKW, hsupp⟩ := hAW
  have hP : P.retractClosure A := property_of_regional_cutoffs P.retractClosure W W.isOpen
    (nativeGenerators d s) hgen A (by rw [nativeGenerators_envelope]; exact hA) K hK hKW hsupp
  obtain ⟨B, hB, ⟨r⟩⟩ := hP
  exact sum_shift_mem_of_retract P hB r

end
end Submission.Obl.hs304_native_open_cover_cofinality
