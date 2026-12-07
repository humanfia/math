import Submission.Obl.hs304_open_support_witt_image.OpenImages
import Submission.Obl.hs304_open_support_witt_image.Retracts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_support_witt_image

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_open_support_witt_image
open scoped ZeroObject

noncomputable section

local instance rightCutoffDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance rightCutoffModuleChoice : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
local instance rightCutoffTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- A right cutoff preserves an object's germ along any prescribed compact set,
and its target is an actual test object extended from the prescribed open. -/
def rightCutoff (X : TestSpace) : ObjectProperty (Ambient X.top) := fun A =>
  ∀ (O : Opens X.top) (K : Set X.top), IsCompact K → K ⊆ O →
  ∃ A' : Ambient X.top, openImage X O A' ∧ ∃ s : A ⟶ A',
    ∃ N : Opens X.top, K ⊆ N ∧
      IsIso ((derivedPullback (R := ℝ) (openInclusion N)).map s)

/-- Invertibility after restriction persists on a smaller open set. -/
theorem restriction_isIso_mono (X : TestSpace) {N V : Opens X.top} (h : V ≤ N)
    {A B : Ambient X.top} (f : A ⟶ B)
    (hf : IsIso ((derivedPullback (R := ℝ) (openInclusion N)).map f)) :
    IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map f) := by
  let k : TopCat.of V ⟶ TopCat.of N := TopCat.ofHom (ContinuousMap.inclusion h)
  let e : derivedPullback (R := ℝ) (openInclusion V) ≅
      derivedPullback (R := ℝ) (openInclusion N) ⋙ derivedPullback (R := ℝ) k :=
    derivedPullbackCompIso ℝ k (openInclusion N)
  letI := hf
  exact (NatIso.isIso_map_iff e f).mpr (by
    change IsIso ((derivedPullback (R := ℝ) k).map _)
    infer_instance)

scoped instance rightCutoff_iso (X : TestSpace) :
    (rightCutoff X).IsClosedUnderIsomorphisms where
  of_iso e h := by
    intro O K hK hKO
    obtain ⟨E, hE, s, N, hKN, hs⟩ := h O K hK hKO
    refine ⟨E, hE, e.inv ≫ s, N, hKN, ?_⟩
    letI := hs
    rw [Functor.map_comp]
    infer_instance

scoped instance rightCutoff_shift (X : TestSpace) :
    (rightCutoff X).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro A hA O K hK hKO
    obtain ⟨E, hE, s, N, hKN, hs⟩ := hA O K hK hKO
    refine ⟨E⟦n⟧, (openImage X O).le_shift n E hE,
      (shiftFunctor _ n).map s, N, hKN, ?_⟩
    let R := derivedPullback (R := ℝ) (openInclusion N)
    letI := hs
    exact (NatIso.isIso_map_iff (R.commShiftIso n) s).mpr (by
      change IsIso ((shiftFunctor _ n).map (R.map s))
      infer_instance)⟩

/-- Right cutoffs are compatible with a cone square. The smaller target cutoff
makes the needed square lift by incoming Hom bijectivity. -/
theorem rightCutoff_cone {j : ℕ} (T : Geometry j) (X : TestSpace)
    (Δ : Triangle (Ambient X.top)) (hΔ : Δ ∈ distTriang _)
    (h₁ : rightCutoff X Δ.obj₁) (h₂ : rightCutoff X Δ.obj₂) :
    rightCutoff X Δ.obj₃ := by
  haveI : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  intro O K hK hKO
  obtain ⟨A', hA', a, N, hKN, ha⟩ := h₁ O K hK hKO
  obtain ⟨B', hB', b, M, hKM, hb⟩ :=
    h₂ (O ⊓ N) K hK (fun x hx => ⟨hKO hx, hKN hx⟩)
  obtain ⟨S, hS, hSN, hBsupport⟩ :=
    (compactSupportIn_iff_cohomology X.top (O ⊓ N) B').mp
      (openImage_supported T X (O ⊓ N) B' hB')
  let R := derivedPullback (R := ℝ) (openInclusion N)
  have hR (E : Ambient X.top) : Function.Bijective (R.map : (E ⟶ B') → _) :=
    supportedEmbedding_pullback_map_bijective (K := ℝ) (openInclusion N)
      (openInclusion_isOpenEmbedding N).isEmbedding E B' S hS
      (by
        intro x hx
        exact ⟨⟨x, (hSN hx).2⟩, rfl⟩) hBsupport
  letI := ha
  obtain ⟨f, hf⟩ := (hR A').surjective
    (inv (R.map a) ≫ R.map Δ.mor₁ ≫ R.map b)
  have hsq : Δ.mor₁ ≫ b = a ≫ f := by
    apply (hR Δ.obj₁).injective
    simp only [Functor.map_comp, hf, IsIso.hom_inv_id_assoc]
  obtain ⟨C', g, h, hΔ'⟩ := distinguished_cocone_triangle f
  let Δ' := Triangle.mk f g h
  let φ : Δ ⟶ Δ' := completeDistinguishedTriangleMorphism Δ Δ' hΔ hΔ' a b hsq
  refine ⟨C', (openImage X O).ext_of_isTriangulatedClosed₃ Δ' hΔ'
    hA' (openImage_mono X inf_le_left B' hB'), φ.hom₃, N ⊓ M,
    (fun x hx => ⟨hKN hx, hKM hx⟩), ?_⟩
  let L := derivedPullback (R := ℝ) (openInclusion (N ⊓ M))
  exact isIso₃_of_isIso₁₂ (L.mapTriangle.map φ)
    (L.map_distinguished Δ hΔ) (L.map_distinguished Δ' hΔ')
    (restriction_isIso_mono X inf_le_left a ha)
    (restriction_isIso_mono X inf_le_right b hb)

/-- The cutoff assertion is triangulated before passing to retracts. -/
theorem rightCutoff_triangulated {j : ℕ} (T : Geometry j) (X : TestSpace) :
    (rightCutoff X).IsTriangulated := by
  letI : (rightCutoff X).IsTriangulatedClosed₃ :=
    ObjectProperty.IsTriangulatedClosed₃.mk' (rightCutoff_cone T X)
  exact {
    exists_zero := ⟨0, isZero_zero _, fun O K hK hKO =>
      ⟨0, (openImage X O).prop_zero, 𝟙 _, ⊤, Set.subset_univ _, by infer_instance⟩⟩
    toIsStableUnderShift := inferInstance
    toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃ }

/-- Generator cutoffs propagate through every finite construction and retract. -/
theorem testObjects_retractCutoff {j : ℕ} (T : Geometry j) (X : TestSpace)
    (hgen : generators X.top ≤ rightCutoff X) :
    testObjects X.top ≤ (rightCutoff X).retractClosure := by
  letI := rightCutoff_triangulated T X
  letI := retractClosure_triangulated (rightCutoff X)
  exact (ObjectProperty.triangEnvelope_le_iff _).mpr
    (hgen.trans (rightCutoff X).le_retractClosure)

/-- A local isomorphism on a larger object transfers a retract when the local
functor is bijective on incoming morphisms to the retract. -/
def retractAcrossLocalIso {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B E : C} (r : Retract A B) (s : B ⟶ E)
    [IsIso (F.map s)]
    (hF : ∀ M : C, Function.Bijective (F.map : (M ⟶ A) → _)) : Retract A E := by
  let p := ((hF E).surjective (inv (F.map s) ≫ F.map r.r)).choose
  have hp : F.map p = inv (F.map s) ≫ F.map r.r :=
    ((hF E).surjective (inv (F.map s) ≫ F.map r.r)).choose_spec
  refine ⟨r.i ≫ s, p, (hF A).injective ?_⟩
  simp only [Functor.map_comp, hp, Category.assoc, IsIso.hom_inv_id_assoc,
    ← F.map_comp, r.retract, F.map_id]

/-- Cutoff for a finite construction, followed by a retract, gives actual
descent for every compactly supported test object. -/
theorem object_descent_of_cutoff {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : TestCategory X.top)
    (hA : Submission.Lib.HS304SphereWittInputs.openSupport X U i A)
    (hcut : (rightCutoff X).retractClosure A.obj) :
    ∃ B : TestCategory U.top, Nonempty ((T.push U X i).functor.obj B ≅ A) := by
  haveI : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  obtain ⟨K, hK, hA⟩ := hA
  obtain ⟨E, hE, ⟨r⟩⟩ := hcut
  let O : Opens X.top := ⟨Set.range i, hi.isOpen_range⟩
  obtain ⟨E', hE', s, N, hKN, hs⟩ :=
    hE O (i '' K) (hK.image i.continuous) (Set.image_subset_range _ _)
  let F := derivedPullback (R := ℝ) (openInclusion N)
  have hF (M : Ambient X.top) : Function.Bijective (F.map : (M ⟶ A.obj) → _) :=
    supportedEmbedding_pullback_map_bijective (K := ℝ) (openInclusion N)
      (openInclusion_isOpenEmbedding N).isEmbedding M A.obj (i '' K)
      (hK.image i.continuous) (by
        intro x hx
        exact ⟨⟨x, hKN hx⟩, rfl⟩) hA
  letI := hs
  let r' := retractAcrossLocalIso F r s hF
  exact source_of_openImage T X U i hi A ((openImage X O).prop_of_retract r' hE')

/-- The full Witt-image equality reduces to cutoff only for the fixed generators. -/
theorem image_eq_of_generator_cutoff {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (hgen : generators X.top ≤ rightCutoff X) :
    (T.wittPush U X i).range = AddSubgroup.closure
      {x : WittGroup (T.duality X) | ∃ A : (T.duality X).Form,
        Submission.Lib.HS304SphereWittInputs.openSupport X U i A.obj ∧
          wittClass (T.duality X) A = x} := by
  apply image_eq_of_object_descent T X U i hi
  intro A hA
  exact object_descent_of_cutoff T X U i hi A hA
    (testObjects_retractCutoff T X hgen A.obj A.property)

end
end Submission.Obl.hs304_open_support_witt_image
