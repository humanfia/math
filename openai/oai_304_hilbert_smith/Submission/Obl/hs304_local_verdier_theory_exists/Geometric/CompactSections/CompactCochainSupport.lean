-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/CompactCochainSupport.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Corestriction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Additive

/-! Every compact-section cohomology class has support in one member of a compact-cofinal family. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {R : Type} [Ring R]

/-- A cycle with a middle-term preimage lifts to a homology class if the
last component of the short-complex map is injective. -/
theorem shortHomology_lift_of_cycle_preimage
    {S T : ShortComplex (ModuleCat.{0} R)} (φ : S ⟶ T)
    (hφ : Function.Injective φ.τ₃) (z : T.cycles) (y : S.X₂)
    (hy : φ.τ₂ y = T.iCycles z) :
    ∃ c : S.homology, ShortComplex.homologyMap φ c = T.homologyπ z := by
  have hcy : S.g y = 0 := by
    apply hφ
    rw [map_zero]
    rw [← ConcreteCategory.comp_apply, ← φ.comm₂₃, ConcreteCategory.comp_apply, hy]
    exact ConcreteCategory.congr_hom T.iCycles_g z
  let w : S.cycles := S.moduleCatCyclesIso.inv ⟨y, hcy⟩
  have hw : S.iCycles w = y :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles ⟨y, hcy⟩
  have hmap : ShortComplex.cyclesMap φ w = z := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i,
      ConcreteCategory.comp_apply, hw]
    exact hy
  refine ⟨S.homologyπ w, ?_⟩
  have hn := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) w
  simpa only [ConcreteCategory.comp_apply, hmap] using hn

variable {X : TopCat.{0}} [T2Space X]

local instance compactCochainAdditive (U : Opens X) :
    (compactSectionsFunctor (R := R) U).Additive := compactSectionsFunctor_additive U

/-- The actual compact corestriction, natural in the coefficient sheaf. -/
def compactCorestrictNat {U V : Opens X} (hUV : U ≤ V) :
    compactSectionsFunctor (R := R) U ⟶ compactSectionsFunctor V where
  app F := ModuleCat.ofHom (compactCorestrict F hUV)
  naturality := by
    intro F G a
    apply ModuleCat.hom_ext
    exact (compactCorestrict_naturality a hUV).symm

theorem compactCorestrictNat_id (U : Opens X) :
    compactCorestrictNat (R := R) (le_refl U) = 𝟙 (compactSectionsFunctor U) := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  exact compactCorestrict_id F U

theorem compactCorestrictNat_comp {U V W : Opens X} (hUV : U ≤ V) (hVW : V ≤ W) :
    compactCorestrictNat (R := R) hUV ≫ compactCorestrictNat hVW =
      compactCorestrictNat (hUV.trans hVW) := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  exact compactCorestrict_comp F hUV hVW

/-- Apply actual compact sections termwise to an actual sheaf cochain complex. -/
abbrev compactSectionComplex (K : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ) (U : Opens X) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  (compactSectionsFunctor U).mapHomologicalComplex (ComplexShape.up ℤ) |>.obj K

/-- The actual cochain corestriction map, with injective maps in every degree. -/
def compactCorestrictComplex (K : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ)
    {U V : Opens X} (hUV : U ≤ V) : compactSectionComplex K U ⟶ compactSectionComplex K V :=
  ((compactCorestrictNat hUV).mapHomologicalComplex (ComplexShape.up ℤ)).app K

/-- A global compact section supported inside U is literally the compact
corestriction of its restriction to U. -/
theorem compactCorestrict_preimage_of_support (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X)
    (s : compactSections F ⊤) (C : Set X) (hC : IsCompact C) (hCU : C ⊆ U)
    (hsC : s.val ∈ sectionsSupportedIn F ⊤ C) :
    ∃ t : compactSections F U, compactCorestrict F le_top t = s := by
  let t : compactSections F U :=
    ⟨F.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op s.val,
      C, hC, hCU, sectionsSupportedIn_restrict F le_top C hsC⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply compactExtension_unique F (show U ≤ ⊤ from le_top) t.val _ s.val
    (extendCompactSection_spec F le_top t)
  exact ⟨rfl, C, hC, hCU, hsC⟩

/-- No boundedness or acyclicity assumption on the coefficient complex is
needed: every actual termwise-compact cohomology class comes from one open
in any family containing a neighborhood of every compact subset. -/
theorem compactCochainClass_supported_in_open
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ)
    (P : Opens X → Prop)
    (hP : ∀ C : Set X, IsCompact C → ∃ U : Opens X, P U ∧ C ⊆ U)
    (q : ℤ) (c : (compactSectionComplex K ⊤).homology q) :
    ∃ U : Opens X, P U ∧ ∃ b : (compactSectionComplex K U).homology q,
      HomologicalComplex.homologyMap (compactCorestrictComplex K (show U ≤ ⊤ from le_top)) q b = c := by
  let L := compactSectionComplex K ⊤
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ q)).mp inferInstance c
  let s : compactSections (K.X q) ⊤ := L.iCycles q z
  obtain ⟨C, hC, hCtop, hsC⟩ := s.property
  obtain ⟨U, hPU, hCU⟩ := hP C hC
  obtain ⟨t, ht⟩ := compactCorestrict_preimage_of_support (K.X q) U s C hC hCU hsC
  let f := compactCorestrictComplex K (show U ≤ ⊤ from le_top)
  let φ := (HomologicalComplex.shortComplexFunctor _ _ q).map f
  have hφ : Function.Injective φ.τ₃ :=
    compactCorestrict_injective (K.X ((ComplexShape.up ℤ).next q)) le_top
  obtain ⟨b, hb⟩ := shortHomology_lift_of_cycle_preimage φ hφ z t ht
  exact ⟨U, hPU, b, hb.trans hz⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
