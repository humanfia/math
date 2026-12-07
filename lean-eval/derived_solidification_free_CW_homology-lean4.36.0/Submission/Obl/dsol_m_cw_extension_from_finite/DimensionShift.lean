import Mathlib
import Submission.Lib.FinitaryPresentationTools

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits Functor Pretriangulated
open Submission.Lib.FinitaryPresentationTools

universe wA wB vA vB uA uB
variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ] [F.IsTriangulated]
    {R : A ⥤ A} (p : R ⟶ 𝟭 A) [∀ M, Epi (p.app M)]

/-- The homology functor on heart inputs after a triangulated functor. -/
abbrev transformedHomology (n : ℤ) : A ⥤ B :=
  DerivedCategory.singleFunctor A 0 ⋙ F ⋙ DerivedCategory.homologyFunctor B n

/-- The triangle attached to the natural kernel presentation at an object. -/
def presentationTriangle (M : A) : Triangle (DerivedCategory B) :=
  F.mapTriangle.obj
    (((presentationShortComplex_shortExact p).map_of_exact ((evaluation A A).obj M)).singleTriangle)

theorem presentationTriangle_distinguished (M : A) :
    presentationTriangle F p M ∈ distTriang (DerivedCategory B) :=
  F.map_distinguished _
    (((presentationShortComplex_shortExact p).map_of_exact ((evaluation A A).obj M)).singleTriangle_distinguished)

/-- Naturality of the presentation triangles for a morphism in the heart. -/
def presentationTriangleMap {M N : A} (f : M ⟶ N) :
    presentationTriangle F p M ⟶ presentationTriangle F p N :=
  F.mapTriangle.map
    (ShortComplex.ShortExact.singleTriangle.map
      ((presentationShortComplex_shortExact p).map_of_exact ((evaluation A A).obj M))
      ((presentationShortComplex_shortExact p).map_of_exact ((evaluation A A).obj N))
      ((presentationShortComplex p).mapNatTrans ((evaluation A A).map f)))

/-- The natural connecting morphism used for dimension shifting. -/
def presentationConnecting (k k' : ℤ) (h : k + 1 = k') :
    transformedHomology F k ⟶ kernel p ⋙ transformedHomology F k' where
  app M := DerivedCategory.HomologySequence.δ (presentationTriangle F p M) k k' h
  naturality M N f :=
    (DerivedCategory.homologyFunctor B 0).homologySequenceδ_naturality
      (presentationTriangleMap F p f) k k' h

/-- The following morphism in the natural homology sequence. -/
def presentationKernelMap (k : ℤ) :
    kernel p ⋙ transformedHomology F k ⟶ R ⋙ transformedHomology F k :=
  whiskerRight (kernel.ι p) (transformedHomology F k)

/-- The connecting morphism and the kernel-inclusion homology map compose to zero. -/
theorem presentationConnecting_comp (k k' : ℤ) (h : k + 1 = k') :
    presentationConnecting F p k k' h ≫ presentationKernelMap F p k' = 0 := by
  ext M
  exact DerivedCategory.HomologySequence.δ_comp (presentationTriangle F p M)
    (presentationTriangle_distinguished F p M) k k' h

/-- The relevant three-term piece of the natural homology sequence. -/
def presentationHomologyShortComplex (k k' : ℤ) (h : k + 1 = k') : ShortComplex (A ⥤ B) :=
  ShortComplex.mk (presentationConnecting F p k k' h) (presentationKernelMap F p k')
    (presentationConnecting_comp F p k k' h)

/-- Exactness of the natural three-term homology sequence, in the functor category. -/
theorem presentationHomologyShortComplex_exact (k k' : ℤ) (h : k + 1 = k') :
    (presentationHomologyShortComplex F p k k' h).Exact := by
  apply (ShortComplex.exact_iff_isZero_homology _).mpr
  apply (Functor.isZero_iff _).mpr
  intro M
  have he := DerivedCategory.HomologySequence.exact₁ (presentationTriangle F p M)
    (presentationTriangle_distinguished F p M) k k' h
  apply ((ShortComplex.exact_iff_isZero_homology _).mp he).of_iso
  exact ((presentationHomologyShortComplex F p k k' h).mapHomologyIso
    ((evaluation A B).obj M)).symm

/-- Acyclicity of the cover makes the natural connecting map injective. -/
theorem presentationConnecting_mono (k k' : ℤ) (h : k + 1 = k')
    (hR : ∀ M, IsZero ((transformedHomology F k).obj (R.obj M))) :
    Mono (presentationConnecting F p k k' h) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro M
  exact (DerivedCategory.HomologySequence.exact₃ (presentationTriangle F p M)
    (presentationTriangle_distinguished F p M) k k' h).mono_g ((hR M).eq_of_src _ _)

/-- A natural kernel presentation of the next negative homology functor. -/
def presentationHomologyKernelIso (k k' : ℤ) (h : k + 1 = k')
    (hR : ∀ M, IsZero ((transformedHomology F k).obj (R.obj M))) :
    transformedHomology F k ≅ kernel (presentationKernelMap F p k') := by
  haveI : Mono (presentationHomologyShortComplex F p k k' h).f :=
    presentationConnecting_mono F p k k' h hR
  exact (presentationHomologyShortComplex_exact F p k k' h).fIsKernel.conePointUniqueUpToIso
    (limit.isLimit (parallelPair (presentationKernelMap F p k') 0))

/-- One dimension-shifting step preserves finitary homology functors. -/
theorem transformedHomology_preservesFilteredColimits_step
    [HasColimitsOfSize.{0,0} B] [AB5OfSize.{0} B]
    [PreservesFilteredColimitsOfSize.{0,0} (kernel p)]
    [PreservesFilteredColimitsOfSize.{0,0} R]
    (k k' : ℤ) (h : k + 1 = k')
    [PreservesFilteredColimitsOfSize.{0,0} (transformedHomology F k')]
    (hR : ∀ M, IsZero ((transformedHomology F k).obj (R.obj M))) :
    PreservesFilteredColimitsOfSize.{0,0} (transformedHomology F k) := by
  haveI := functorKernel_preservesFilteredColimits (presentationKernelMap F p k')
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (presentationHomologyKernelIso F p k k' h hR).symm

/-- Negative homology continuity follows by finite natural dimension shifting. -/
theorem transformedHomology_preservesFilteredColimits_nonpositive
    [HasColimitsOfSize.{0,0} B] [AB5OfSize.{0} B]
    [PreservesFilteredColimitsOfSize.{0,0} (kernel p)]
    [PreservesFilteredColimitsOfSize.{0,0} R]
    (h0 : PreservesFilteredColimitsOfSize.{0,0} (transformedHomology F 0))
    (hR : ∀ (n : ℕ) (M : A),
      IsZero ((transformedHomology F (-((n + 1 : ℕ) : ℤ))).obj (R.obj M))) :
    ∀ n : ℕ, PreservesFilteredColimitsOfSize.{0,0} (transformedHomology F (-(n : ℤ))) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    letI := ih
    exact transformedHomology_preservesFilteredColimits_step F p
      (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) (hR n)

end Submission.Obl.dsol_m_cw_extension_from_finite
