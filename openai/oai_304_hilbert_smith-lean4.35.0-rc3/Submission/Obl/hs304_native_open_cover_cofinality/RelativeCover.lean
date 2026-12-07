import Submission.Obl.hs304_native_open_cover_cofinality.SourceCutoffs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_open_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_native_cover_cofinality
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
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

theorem sphereSupport_eq_nativeSupport (d : ℕ) (s : Bool)
    (U : Opens (TestSpace.sphere d).top) :
    sphereSupport d s U = nativeSupport (sphereObjects d s) U := by
  funext A
  dsimp only [sphereSupport, nativeSupport, ObjectProperty.inverseImage]
  exact propext (compactSupportIn_iff_cohomology (TestSpace.sphere d).top
    (U : Set (TestSpace.sphere d).top) A.obj).symm

local instance sphereSupportTriangulated (d : ℕ) (s : Bool)
    (U : Opens (TestSpace.sphere d).top) : (sphereSupport d s U).IsTriangulated := by
  rw [sphereSupport_eq_nativeSupport]
  exact nativeSupportTriangulated _ _

local instance sphereSupportRetracts (d : ℕ) (s : Bool)
    (U : Opens (TestSpace.sphere d).top) : (sphereSupport d s U).IsStableUnderRetracts := by
  rw [sphereSupport_eq_nativeSupport]
  exact nativeSupportRetracts _ _

local instance sphereSupportIso (d : ℕ) (s : Bool)
    (U : Opens (TestSpace.sphere d).top) : (sphereSupport d s U).IsClosedUnderIsomorphisms := by
  rw [sphereSupport_eq_nativeSupport]
  dsimp [nativeSupport]
  infer_instance

abbrev regionSupport (d : ℕ) (s : Bool) (W U : Opens (TestSpace.sphere d).top) :
    ObjectProperty (sphereSupport d s W).FullSubcategory :=
  (sphereSupport d s U).inverseImage (sphereSupport d s W).ι

local instance regionSupportRetracts (d : ℕ) (s : Bool)
    (W U : Opens (TestSpace.sphere d).top) : (regionSupport d s W U).IsStableUnderRetracts :=
  ⟨fun r h => (sphereSupport d s U).prop_of_retract (r.map (sphereSupport d s W).ι) h⟩

/-- Factorization through the intersection, now inside objects supported in W.
The closed locus includes the entire complement of U; relative cutoffs allow
this even though U and V only cover W. -/
theorem relative_support_leftLocalizing (d : ℕ) (s : Bool)
    (U V W : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = W) :
    (regionSupport d s W V).IsVerdierLeftLocalizing (regionSupport d s W U) where
  fac {A B} f hA hB := by
    obtain ⟨Sₐ, hSₐ, hSₐV, hAsupp⟩ := hA
    obtain ⟨Sᵦ, hSᵦ, hSᵦU, hBsupp⟩ := hB
    have hBS : SupportedIn (TestSpace.sphere d).top B.obj.obj Sᵦ := hBsupp
    let B' := B.obj.obj ⊞ B.obj.obj⟦(1 : ℤ)⟧
    have hB' : SupportedIn (TestSpace.sphere d).top B' Sᵦ := by
      simpa only [Set.union_self, binaryBiproductTriangle, Triangle.mk_obj₂] using
        SupportedIn.of_distinguished₂
          (binaryBiproductTriangle B.obj.obj (B.obj.obj⟦(1 : ℤ)⟧))
          (binaryBiproductTriangle_distinguished _ _) hBS (hBS.shift 1)
    have hZV : (((U : Set (TestSpace.sphere d).top)ᶜ ∪ Sₐ) ∩ W) ⊆ V := by
      rintro x ⟨hx | hx, hxW⟩
      · have hxUV : x ∈ U ∨ x ∈ V := by
          change x ∈ (U ⊔ V : Opens (TestSpace.sphere d).top)
          rw [hcover]
          exact hxW
        exact hxUV.resolve_left hx
      · exact hSₐV hx
    obtain ⟨c, hc⟩ := relative_stabilized_native_cutoffs d s W B.obj.obj
      B.obj.property B.property ((U : Set (TestSpace.sphere d).top)ᶜ ∪ Sₐ) V
      (U.isOpen.isClosed_compl.union hSₐ.isClosed) V.isOpen hZV
    have hsupp := Cutoff.compactSupport_inter c
      (fun x hx => c.subset_nbhd (Or.inl hx)) Sᵦ hSᵦ hSᵦU hB'
    obtain ⟨K, hK, hKUV, hKsupp⟩ :=
      (compactSupportIn_iff_cohomology _ ((U : Set (TestSpace.sphere d).top) ∩ V) c.obj).mp hsupp
    have hVW : V ≤ W := by rw [← hcover]; exact le_sup_right
    let C : (sphereSupport d s W).FullSubcategory :=
      ⟨⟨c.obj, hc⟩, K, hK, (fun x hx => hVW (hKUV hx).2), hKsupp⟩
    have hCU : regionSupport d s W U C :=
      ⟨K, hK, (fun x hx => (hKUV hx).1), hKsupp⟩
    have hCV : regionSupport d s W V C :=
      ⟨K, hK, (fun x hx => (hKUV hx).2), hKsupp⟩
    obtain ⟨a, ha⟩ := factor_through_cutoff (openInclusion c.nbhd)
      (openInclusion_isOpenEmbedding c.nbhd) A.obj.obj B' c.obj Sₐ
      (fun x hx => ⟨⟨x, c.subset_nbhd (Or.inr hx)⟩, rfl⟩)
      hAsupp c.hom c.isIso_nbhd (f.hom.hom ≫ biprod.inl)
    refine ⟨C, ObjectProperty.homMk (ObjectProperty.homMk a),
      ObjectProperty.homMk (ObjectProperty.homMk (c.hom ≫ biprod.fst)), hCV, hCU, ?_⟩
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    change a ≫ c.hom ≫ biprod.fst = f.hom.hom
    rw [← Category.assoc, ha]
    simp

/-- U-supported and V-supported objects thickly generate the native category
supported in W. The compact cone bound is intersected with the union of the
original support and the cutoff support. -/
theorem relative_open_cover_generates (d : ℕ) (s : Bool)
    (U V W : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = W) :
    (regionSupport d s W U ⊔ regionSupport d s W V).triangEnvelope = ⊤ := by
  let P := regionSupport d s W U
  let Q := regionSupport d s W V
  let : (P ⊔ Q).Nonempty := ⟨⟨0, Or.inl P.prop_zero⟩⟩
  let R := (P ⊔ Q).triangEnvelope
  have hZV : (U : Set (TestSpace.sphere d).top)ᶜ ∩ W ⊆ V := by
    rintro x ⟨hx, hxW⟩
    have hxUV : x ∈ U ∨ x ∈ V := by
      change x ∈ (U ⊔ V : Opens (TestSpace.sphere d).top)
      rw [hcover]
      exact hxW
    exact hxUV.resolve_left hx
  have hVW : V ≤ W := by rw [← hcover]; exact le_sup_right
  apply le_antisymm le_top
  intro A _
  obtain ⟨S, hS, hSW, hAsupp⟩ := A.property
  have hAS : SupportedIn (TestSpace.sphere d).top A.obj.obj S := hAsupp
  let B := A.obj.obj ⊞ A.obj.obj⟦(1 : ℤ)⟧
  have hB : sphereObjects d s B :=
    (sphereObjects d s).ext_of_isTriangulatedClosed₂
      (binaryBiproductTriangle A.obj.obj (A.obj.obj⟦(1 : ℤ)⟧))
      (binaryBiproductTriangle_distinguished _ _) A.obj.property
      ((sphereObjects d s).le_shift 1 _ A.obj.property)
  have hBsupp : SupportedIn (TestSpace.sphere d).top B S := by
    simpa only [Set.union_self, binaryBiproductTriangle, Triangle.mk_obj₂] using
      SupportedIn.of_distinguished₂
        (binaryBiproductTriangle A.obj.obj (A.obj.obj⟦(1 : ℤ)⟧))
        (binaryBiproductTriangle_distinguished _ _) hAS (hAS.shift 1)
  let B₀ : (sphereSupport d s W).FullSubcategory := ⟨⟨B, hB⟩, S, hS, hSW, hBsupp⟩
  obtain ⟨c, hc⟩ := relative_stabilized_native_cutoffs d s W A.obj.obj
    A.obj.property ⟨S, hS, hSW, hAsupp⟩ (U : Set (TestSpace.sphere d).top)ᶜ V
    U.isOpen.isClosed_compl V.isOpen hZV
  let C : (sphereSupport d s W).FullSubcategory :=
    ⟨⟨c.obj, hc⟩, c.supp, c.isCompact_supp,
      (fun x hx => hVW (c.supp_subset hx)), c.supportedIn⟩
  let t : C ⟶ B₀ := ObjectProperty.homMk (ObjectProperty.homMk c.hom)
  obtain ⟨E, g, h, hT⟩ := distinguished_cocone_triangle t
  let J := (sphereSupport d s W).ι ⋙ (sphereObjects d s).ι
  have hTA := J.map_distinguished _ hT
  have hC : Q C := ⟨c.supp, c.isCompact_supp, c.supp_subset, c.supportedIn⟩
  have hEsupp : SupportedIn (TestSpace.sphere d).top E.obj.obj (c.supp ∪ S) :=
    SupportedIn.of_distinguished₃ _ hTA c.supportedIn hBsupp
  have hE : P E := by
    let K := (c.supp ∪ S) ∩ (c.nbhd : Set (TestSpace.sphere d).top)ᶜ
    refine ⟨K, (c.isCompact_supp.union hS).inter_right c.nbhd.isOpen.isClosed_compl, ?_, ?_⟩
    · intro x hx
      by_contra hxU
      exact hx.2 (c.subset_nbhd hxU)
    · intro x hx r
      by_cases hxN : x ∈ c.nbhd
      · exact c.stalkZero_cone _ _ hTA x hxN r
      · exact hEsupp x (fun hxS => hx ⟨hxS, hxN⟩) r
  have hCR : R C := (P ⊔ Q).le_triangEnvelope C (Or.inr hC)
  have hER : R E := (P ⊔ Q).le_triangEnvelope E (Or.inl hE)
  have hBR : R B₀ := R.ext_of_isTriangulatedClosed₂ _ hT hCR hER
  let r : Retract A B₀ :=
    { i := ObjectProperty.homMk (ObjectProperty.homMk biprod.inl)
      r := ObjectProperty.homMk (ObjectProperty.homMk biprod.fst)
      retract := by apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext; simp }
  exact R.prop_of_retract r hBR

/-- Cover cofinality for arbitrary localization models inside the native
objects compactly supported in an open subset of the sphere. -/
theorem relative_native_cover_cofinal (d : ℕ) (s : Bool)
    (U V W : Opens (TestSpace.sphere d).top) (hcover : U ⊔ V = W) :
    CoverCofinal (sphereSupport d s W).FullSubcategory
      (regionSupport d s W U) (regionSupport d s W V) := by
  intro A B _ _ L R F hL hR he
  letI := hL
  letI := hR
  letI := relative_support_leftLocalizing d s U V W hcover
  obtain ⟨e⟩ := he
  apply localization_cofinal_of_support_generation
    (regionSupport d s W V) (regionSupport d s W U) ?_ L R F e
  rw [sup_comm]
  exact relative_open_cover_generates d s U V W hcover

end
end Submission.Obl.hs304_native_open_cover_cofinality
