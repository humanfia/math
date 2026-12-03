import Submission.Obl.hs304_reduced_stage_chain.NativeAssembly
import Submission.Obl.hs304_reduced_stage_chain.RestrictionShift
import Submission.Obl.hs304_reduced_stage_chain.NativeWittEquivalence
import Submission.Obl.hs304_reduced_stage_chain.Verdier.CoverFunctor
import Submission.Lib.HS304TranslatedDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {C B A : Type 1} [Category.{1} C] [Category.{1} B] [Category.{1} A]
  [Preadditive C] [Preadditive B] [Preadditive A]
  [HasShift C ℤ] [HasShift B ℤ] [HasShift A ℤ]
  [HasZeroObject C] [HasZeroObject B] [HasZeroObject A]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated C] [Pretriangulated B] [Pretriangulated A]
  {D : Duality C} {E : Duality B} {H : Duality A}

/-- The accepted translated comparison also preserves the neighboring sign:
sign reversal changes neither functor objects nor pairings of this square. -/
def neighborCompatibleIso (hD : D.IsExact) (hE : E.IsExact)
    (F G : ExactDualityFunctor D E)
    (e : DualityFunctor.CompatibleIso F.toDualityFunctor G.toDualityFunctor)
    (he : letI := F.commShift; letI := G.commShift; NatTrans.CommShift e.iso.hom ℤ) :
    DualityFunctor.CompatibleIso (neighborFunctor hD hE F).toDualityFunctor
      (neighborFunctor hD hE G).toDualityFunctor where
  iso := e.iso
  coherent := (translatedCompatibleIso hD hE F G e he).coherent

/-- The accepted composition comparison retains the neighboring sign. -/
def neighborCompositionComparison (hD : D.IsExact) (hE : E.IsExact) (hH : H.IsExact)
    (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H)
    (K : ExactDualityFunctor D H)
    (e : DualityFunctor.CompositionComparison F.toDualityFunctor G.toDualityFunctor K.toDualityFunctor)
    (he : letI := F.commShift; letI := G.commShift; letI := K.commShift;
      NatTrans.CommShift e.iso.hom ℤ) :
    DualityFunctor.CompositionComparison (neighborFunctor hD hE F).toDualityFunctor
      (neighborFunctor hE hH G).toDualityFunctor (neighborFunctor hD hH K).toDualityFunctor where
  iso := e.iso
  coherent := (translatedCompositionComparison hD hE hH F G K e he).coherent

/-- Translation of the canonical exact composite has the canonical pairing
comparison with the composite of the translated functors. -/
def neighborCompositeIso (hD : D.IsExact) (hE : E.IsExact) (hH : H.IsExact)
    (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H) :
    DualityFunctor.CompatibleIso
      ((neighborFunctor hD hE F).toDualityFunctor.comp (neighborFunctor hE hH G).toDualityFunctor)
      (neighborFunctor hD hH (composeExact F G)).toDualityFunctor := by
  let e : DualityFunctor.CompositionComparison F.toDualityFunctor G.toDualityFunctor
      (composeExact F G).toDualityFunctor :=
    { iso := Iso.refl _, coherent := by intro X; simp [composeExact, DualityFunctor.comp] }
  have he : letI := F.commShift; letI := G.commShift; letI := (composeExact F G).commShift;
      NatTrans.CommShift e.iso.hom ℤ := by
    letI := F.commShift
    letI := G.commShift
    change NatTrans.CommShift (𝟙 (F.functor ⋙ G.functor)) ℤ
    infer_instance
  let c := neighborCompositionComparison hD hE hH F G (composeExact F G) e he
  exact ⟨c.iso, c.coherent⟩

section Restriction

variable [IsTriangulated C] (D : Duality C) (hD : D.IsExact)
  (P : ObjectProperty C) [P.IsTriangulated]
  (hP : ∀ X, P X → P (D.obj X))
  (hNP : ∀ X, P X → P ((neighborDuality D hD).obj X))

/-- The neighboring restricted duality and the restriction of the
neighboring ambient duality are related by an actual exact identity-carrier
functor. The original inclusion comparison is retained. -/
def restrictedNeighborFunctor :
    ExactDualityFunctor
      (neighborDuality (SupportDuality.restrictedDuality D P hP)
        (Verdier.coverRestricted_isExact D hD P hP))
      (SupportDuality.restrictedDuality (neighborDuality D hD) P hNP) :=
  reflectExact (SupportDuality.restrictedExactInclusion (neighborDuality D hD) P hNP)
    P.fullyFaithfulι (𝟭 _)
    (neighborFunctor (Verdier.coverRestricted_isExact D hD P hP) hD
      (SupportDuality.restrictedExactInclusion D P hP)) (Iso.refl _)

/-- Its square with the actual ambient neighboring inclusion is compatible
with the symmetric pairings. -/
def restrictedNeighborComparison : DualityFunctor.CompatibleIso
    ((restrictedNeighborFunctor D hD P hP hNP).toDualityFunctor.comp
      (SupportDuality.restrictedExactInclusion (neighborDuality D hD) P hNP).toDualityFunctor)
    (neighborFunctor (Verdier.coverRestricted_isExact D hD P hP) hD
      (SupportDuality.restrictedExactInclusion D P hP)).toDualityFunctor :=
  reflectDualityFunctorComparison
    (SupportDuality.restrictedExactInclusion (neighborDuality D hD) P hNP).toDualityFunctor
    P.fullyFaithfulι (𝟭 _)
    (neighborFunctor (Verdier.coverRestricted_isExact D hD P hP) hD
      (SupportDuality.restrictedExactInclusion D P hP)).toDualityFunctor (Iso.refl _)

local instance restrictedNeighborFunctor_equivalence :
    (restrictedNeighborFunctor D hD P hP hNP).functor.IsEquivalence := by
  change (𝟭 P.FullSubcategory).IsEquivalence
  infer_instance

/-- Reindexing restriction and neighbor is integral on the actual native
Witt presentations, with the original class map forward. -/
def restrictedNeighborWittEquivalence :
    WittGroup (neighborDuality (SupportDuality.restrictedDuality D P hP)
      (Verdier.coverRestricted_isExact D hD P hP)) ≃+
    WittGroup (SupportDuality.restrictedDuality (neighborDuality D hD) P hNP) :=
  nativeWittEquivalence (restrictedNeighborFunctor D hD P hP hNP)

end Restriction

section Naturality

variable [IsTriangulated C] [IsTriangulated B]
    (D : Duality C) (hD : D.IsExact) (E : Duality B) (hE : E.IsExact)
    (P : ObjectProperty C) [P.IsTriangulated] (Q : ObjectProperty B) [Q.IsTriangulated]
    (hP : ∀ X, P X → P (D.obj X)) (hQ : ∀ X, Q X → Q (E.obj X))
    (hNP : ∀ X, P X → P ((neighborDuality D hD).obj X))
    (hNQ : ∀ X, Q X → Q ((neighborDuality E hE).obj X))
    (F : ExactDualityFunctor D E) (hF : ∀ X, P X → Q (F.functor.obj X))

set_option maxHeartbeats 800000 in
/-- The actual restriction/neighbor equivalences are natural for every
exact comparison preserving the two native support properties. -/
def restrictedNeighborNaturality : DualityFunctor.CompatibleIso
    ((neighborFunctor (Verdier.coverRestricted_isExact D hD P hP)
      (Verdier.coverRestricted_isExact E hE Q hQ)
      (restrictedExactFunctor P Q D hP E hQ F hF)).toDualityFunctor.comp
        (restrictedNeighborFunctor E hE Q hQ hNQ).toDualityFunctor)
    ((restrictedNeighborFunctor D hD P hP hNP).toDualityFunctor.comp
      (restrictedExactFunctor P Q (neighborDuality D hD) hNP (neighborDuality E hE) hNQ
        (neighborFunctor hD hE F) hF).toDualityFunctor) := by
  let hDP := Verdier.coverRestricted_isExact D hD P hP
  let hEQ := Verdier.coverRestricted_isExact E hE Q hQ
  let Ip := SupportDuality.restrictedExactInclusion D P hP
  let Iq := SupportDuality.restrictedExactInclusion E Q hQ
  let Jp := SupportDuality.restrictedExactInclusion (neighborDuality D hD) P hNP
  let Jq := SupportDuality.restrictedExactInclusion (neighborDuality E hE) Q hNQ
  let Fr := restrictedExactFunctor P Q D hP E hQ F hF
  let Fn := restrictedExactFunctor P Q (neighborDuality D hD) hNP
    (neighborDuality E hE) hNQ (neighborFunctor hD hE F) hF
  let nf := (neighborFunctor hDP hEQ Fr).toDualityFunctor
  let bp := (restrictedNeighborFunctor D hD P hP hNP).toDualityFunctor
  let bq := (restrictedNeighborFunctor E hE Q hQ hNQ).toDualityFunctor
  let c := restrictedExactFunctorComparison P Q D hP E hQ F hF
  have hc := restrictedExactFunctorComparison_shift P Q D hP E hQ F hF
  let cn := restrictedExactFunctorComparison P Q (neighborDuality D hD) hNP
    (neighborDuality E hE) hNQ (neighborFunctor hD hE F) hF
  let c₁ := comparisonAssociator nf bq Jq.toDualityFunctor
  let c₂ := comparisonPrecompose nf (restrictedNeighborComparison E hE Q hQ hNQ)
  let c₃ := neighborCompositeIso hDP hEQ hE Fr Iq
  let c₄ := neighborCompatibleIso hDP hE (composeExact Fr Iq) (composeExact Ip F) c hc
  let c₅ := comparisonSymm (neighborCompositeIso hDP hD hE Ip F)
  let c₆ := comparisonPostcompose (comparisonSymm (restrictedNeighborComparison D hD P hP hNP))
    (neighborFunctor hD hE F).toDualityFunctor
  let c₇ := comparisonAssociator bp Jp.toDualityFunctor (neighborFunctor hD hE F).toDualityFunctor
  let c₈ := comparisonPrecompose bp (comparisonSymm cn)
  let c₉ := comparisonSymm (comparisonAssociator bp Fn.toDualityFunctor Jq.toDualityFunctor)
  exact cancelComparison Jq.toDualityFunctor Q.fullyFaithfulι
    (comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃ (comparisonTrans c₄
      (comparisonTrans c₅ (comparisonTrans c₆ (comparisonTrans c₇ (comparisonTrans c₈ c₉))))))))

/-- The naturality square holds on the actual integral native class maps. -/
theorem restrictedNeighborWittEquivalence_natural
    (x : WittGroup (neighborDuality (SupportDuality.restrictedDuality D P hP)
      (Verdier.coverRestricted_isExact D hD P hP))) :
    nativeMapWittGroup (restrictedExactFunctor P Q (neighborDuality D hD) hNP
      (neighborDuality E hE) hNQ (neighborFunctor hD hE F) hF)
        (restrictedNeighborWittEquivalence D hD P hP hNP x) =
      restrictedNeighborWittEquivalence E hE Q hQ hNQ
        (nativeMapWittGroup (neighborFunctor (Verdier.coverRestricted_isExact D hD P hP)
          (Verdier.coverRestricted_isExact E hE Q hQ)
          (restrictedExactFunctor P Q D hP E hQ F hF)) x) := by
  let hDP := Verdier.coverRestricted_isExact D hD P hP
  let hEQ := Verdier.coverRestricted_isExact E hE Q hQ
  let top := neighborFunctor hDP hEQ (restrictedExactFunctor P Q D hP E hQ F hF)
  let bottom := restrictedExactFunctor P Q (neighborDuality D hD) hNP
    (neighborDuality E hE) hNQ (neighborFunctor hD hE F) hF
  let left := restrictedNeighborFunctor D hD P hP hNP
  let right := restrictedNeighborFunctor E hE Q hQ hNQ
  let hsrc := neighborDuality_exact (SupportDuality.restrictedDuality D P hP) hDP
  let hmid₁ := neighborDuality_exact (SupportDuality.restrictedDuality E Q hQ) hEQ
  let hmid₂ := Verdier.coverRestricted_isExact (neighborDuality D hD)
    (neighborDuality_exact D hD) P hNP
  let htgt := Verdier.coverRestricted_isExact (neighborDuality E hE)
    (neighborDuality_exact E hE) Q hNQ
  have hcomp : nativeMapWittGroup (composeExact top right) =
      nativeMapWittGroup (composeExact left bottom) := by
    rw [nativeMap_eq_sharedMap hsrc htgt (composeExact top right),
      nativeMap_eq_sharedMap hsrc htgt (composeExact left bottom)]
    exact Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup_eq_of_compatibleIso
      hsrc htgt (composeExact top right) (composeExact left bottom)
      (restrictedNeighborNaturality D hD E hE P Q hP hQ hNP hNQ F hF)
  have hL := nativeMap_composition hsrc hmid₁ htgt top right (composeExact top right)
    { iso := Iso.refl _, coherent := by intro X; simp [composeExact, DualityFunctor.comp] }
  have hR := nativeMap_composition hsrc hmid₂ htgt left bottom (composeExact left bottom)
    { iso := Iso.refl _, coherent := by intro X; simp [composeExact, DualityFunctor.comp] }
  change nativeMapWittGroup bottom (nativeMapWittGroup left x) =
    nativeMapWittGroup right (nativeMapWittGroup top x)
  exact DFunLike.congr_fun (hR.symm.trans (hcomp.symm.trans hL)) x

end Naturality
end
end Submission.Obl.hs304_reduced_stage_chain
