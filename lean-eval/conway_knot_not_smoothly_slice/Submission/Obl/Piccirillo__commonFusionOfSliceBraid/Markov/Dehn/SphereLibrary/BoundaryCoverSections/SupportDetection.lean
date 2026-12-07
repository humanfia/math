-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/SupportDetection.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.FillingChains
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.LocalFillingAlgebra
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.PuncturedHomology

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
open CategoryTheory CategoryTheory.Limits Set Function
namespace OpenPair
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.atPoint, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:19-20, lib 73afa41051ce.
abbrev atPoint (A : ModuleCat.{0} ℤ) {U : Set X} {x : X} (hx : x ∉ U) (n : ℕ) :=
  restrictHomology A (Newman.Cyclic.Relative.subset_compl_singleton_of_notMem hx) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.atPoint_restrict, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:22-25, lib 73afa41051ce.
theorem atPoint_restrict (A : ModuleCat.{0} ℤ) {U V : Set X} (h : U ⊆ V)
    {x : X} (hx : x ∉ V) (n : ℕ) (a : relativeHomology A U n) :
    atPoint A hx n (restrictHomology A h n a) =
      atPoint A (fun hxU => hx (h hxU)) n a := restrictHomology_trans A _ _ n a

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.restriction_natural, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:27-40, lib 73afa41051ce.
/-- Naturality for nested subspaces, expressed on elements. -/
theorem restriction_natural (A : ModuleCat.{0} ℤ) (f : C(X, Y))
    {U U' : Set X} {V V' : Set Y} (hU : U ⊆ U') (hV : V ⊆ V')
    (hf : MapsTo f U V) (hf' : MapsTo f U' V') (n : ℕ)
    (a : relativeHomology A U n) :
    relativeMap A f U' V' hf' n (restrictHomology A hU n a) =
      restrictHomology A hV n (relativeMap A f U V hf n a) := by
  have h : pairMap (ContinuousMap.id X) U U' hU ≫ pairMap f U' V' hf' =
      pairMap f U V hf ≫ pairMap (ContinuousMap.id Y) V V' hV := by
    exact (pairMap_comp (ContinuousMap.id X) f U U' V' hU hf').trans
      (pairMap_comp f (ContinuousMap.id Y) U V V' hf hV).symm
  have hh := congrArg (fun m => SSetPair.homologyMap m A n) h
  simp only [SSetPair.homologyMap_comp] at hh
  exact congrArg (fun k => k.hom a) hh

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Good, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:42-44, lib 73afa41051ce.
def Good (A : ModuleCat.{0} ℤ) (U : Set X) : Prop :=
  (∀ n, 3 < n → Subsingleton (relativeHomology A U n)) ∧
    ∀ a : relativeHomology A U 3, (∀ x (hx : x ∉ U), atPoint A hx 3 a = 0) → a = 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Good.inter, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:46-63, lib 73afa41051ce.
theorem Good.inter (A : ModuleCat.{0} ℤ) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hGU : Good A U) (hGV : Good A V) (hGUV : Good A (U ∪ V)) : Good A (U ∩ V) := by
  constructor
  · intro n hn
    have hz (a : relativeHomology A (U ∩ V) n) : a = 0 :=
      mv_injective A hU hV n (hGUV.1 (n + 1) (by omega)) a
        ((hGU.1 n hn).elim _ _) ((hGV.1 n hn).elim _ _)
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  · intro a ha
    apply mv_injective A hU hV 3 (hGUV.1 4 (by omega)) a
    · apply hGU.2
      intro x hx
      rw [atPoint_restrict]
      exact ha x (fun h => hx h.1)
    · apply hGV.2
      intro x hx
      rw [atPoint_restrict]
      exact ha x (fun h => hx h.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.homology_univ_subsingleton, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:65-75, lib 73afa41051ce.
theorem homology_univ_subsingleton (A : ModuleCat.{0} ℤ) (n : ℕ) :
    Subsingleton (relativeHomology A (univ : Set X) n) := by
  have : IsIso (TopCat.ofHom (ContinuousMap.subtypeVal (univ : Set X))) := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of (univ : Set X)) (Y := TopCat.of X) (Homeomorph.Set.univ X)).hom
    infer_instance
  have : IsIso (pair (univ : Set X)).hom := by
    change IsIso (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (univ : Set X))))
    infer_instance
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.down ℕ) n).map_isZero
      ((pair (univ : Set X)).isZero_chainComplex A))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_univ, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:77-79, lib 73afa41051ce.
theorem good_univ (A : ModuleCat.{0} ℤ) : Good A (univ : Set X) :=
  ⟨fun n _ => homology_univ_subsingleton A n,
    fun a _ => (homology_univ_subsingleton A 3).elim _ _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_convex, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Good.lean:81-90, lib 73afa41051ce.
theorem good_convex (A : ModuleCat.{0} ℤ) {K : Set Space}
    (hK : Convex ℝ K) (hKc : IsCompact K) : Good A Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa only [compl_empty] using good_univ (X := Space) A
  · refine ⟨fun n hn => ?_, fun a ha => ?_⟩
    · have := point_homology_subsingleton A x (n := n) (by omega)
      exact (convex_point_bijective A hK hKc hx n).injective.subsingleton
    · apply (convex_point_bijective A hK hKc hx 3).injective
      rw [map_zero]
      exact ha x (fun h => h hx)

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits Set Function HomologicalComplex
open OpenPair
namespace SupportedHomology
namespace RelativeMayerVietoris
variable {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.RelativeMayerVietoris.exists_square, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeMayerVietoris.lean:23-107, lib 73afa41051ce.
/-- The native relative complexes admit the usual Mayer--Vietoris square,
with a comparison which induces isomorphisms on homology. -/
theorem exists_square (A : ModuleCat.{0} ℤ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) :
    ∃ (Q : Fillings.Complex)
      (u : RelativeChains.complex A U ⟶ Q)
      (v : RelativeChains.complex A V ⟶ Q)
      (t : Q ⟶ RelativeChains.complex A (U ∪ V))
      (h : RelativeChains.restriction A inter_subset_left ≫ u =
        RelativeChains.restriction A inter_subset_right ≫ v),
      (Fillings.squareSequence _ _ u v h).ShortExact ∧
      u ≫ t = RelativeChains.restriction A subset_union_left ∧
      v ≫ t = RelativeChains.restriction A subset_union_right ∧
      ∀ n, Bijective (HomologicalComplex.homologyMap t n).hom := by
  let G := coefficientChains A
  have : G.Additive := inferInstance
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  let e (W : Set X) := tensorComparison A W
  let u := (e U).inv ≫ G.map (Newman.Cyclic.Relative.toMvQuotL U V)
  let v := (e V).inv ≫ G.map (Newman.Cyclic.Relative.toMvQuotR U V)
  let t := G.map (Newman.Cyclic.Relative.mvCompare U V) ≫ (e (U ∪ V)).hom
  have hl : G.map (Newman.Cyclic.Relative.resL U V) ≫ (e U).hom =
      (e (U ∩ V)).hom ≫ RelativeChains.restriction A inter_subset_left :=
    tensorComparison_natural A (ContinuousMap.id X) (U ∩ V) U inter_subset_left
  have hr : G.map (Newman.Cyclic.Relative.resR U V) ≫ (e V).hom =
      (e (U ∩ V)).hom ≫ RelativeChains.restriction A inter_subset_right :=
    tensorComparison_natural A (ContinuousMap.id X) (U ∩ V) V inter_subset_right
  have hw : RelativeChains.restriction A inter_subset_left ≫ u =
      RelativeChains.restriction A inter_subset_right ≫ v := by
    apply (cancel_epi (e (U ∩ V)).hom).mp
    dsimp only [u, v]
    rw [← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← hr, Category.assoc, Iso.hom_inv_id_assoc,
      ← G.map_comp, ← G.map_comp, Newman.Cyclic.Relative.mv_square]
  refine ⟨G.obj (Newman.Cyclic.Relative.mvQuot U V), u, v, t, hw, ?_, ?_, ?_, ?_⟩
  · have (n : ℕ) : Projective ((Newman.Cyclic.Relative.mvQuot U V).X n) :=
      mvQuot_projective U V n
    have hE := additive_shortExact (coefficientFunctor A)
      (Newman.Cyclic.Relative.mvSeq U V) (Newman.Cyclic.Relative.mvSeq_shortExact U V)
    let em := (G.mapBiprod (Newman.Cyclic.Relative.complex U)
      (Newman.Cyclic.Relative.complex V)) ≪≫ biprod.mapIso (e U) (e V)
    apply ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := (Newman.Cyclic.Relative.mvSeq U V).map G)
        (S₂ := Fillings.squareSequence _ _ u v hw)
        (e (U ∩ V)) em (Iso.refl _) ?_ ?_) hE
    · change (e (U ∩ V)).hom ≫ biprod.lift _ _ =
        G.map (biprod.lift (Newman.Cyclic.Relative.resL U V)
          (-Newman.Cyclic.Relative.resR U V)) ≫ em.hom
      dsimp only [em, Iso.trans_hom]
      rw [← Category.assoc, biprod.map_lift_mapBiprod]
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.mapIso_hom,
          biprod.map_fst, biprod.lift_fst_assoc]
        exact hl.symm
      · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.mapIso_hom,
          biprod.map_snd, biprod.lift_snd_assoc, G.map_neg, Preadditive.comp_neg,
          Preadditive.neg_comp]
        exact congrArg Neg.neg hr.symm
    · change em.hom ≫ biprod.desc u v =
        G.map (biprod.desc (Newman.Cyclic.Relative.toMvQuotL U V)
          (Newman.Cyclic.Relative.toMvQuotR U V)) ≫ 𝟙 _
      rw [Category.comp_id]
      rw [← biprod.mapBiprod_hom_desc G _ _ _ _]
      dsimp only [em, Iso.trans_hom]
      rw [Category.assoc]
      congr 1
      apply biprod.hom_ext'
      · rw [biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc]
        exact (e U).hom_inv_id_assoc _
      · rw [biprod.mapIso_hom, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc]
        exact (e V).hom_inv_id_assoc _
  · dsimp only [u, t]
    rw [Category.assoc, ← Category.assoc (G.map _), ← G.map_comp,
      Newman.Cyclic.Relative.toMvQuotL_mvCompare]
    have hn : G.map (Newman.Cyclic.Relative.map (ContinuousMap.id X) U (U ∪ V) subset_union_left) ≫
        (e (U ∪ V)).hom = (e U).hom ≫ RelativeChains.restriction A subset_union_left :=
      tensorComparison_natural A (ContinuousMap.id X) U (U ∪ V) subset_union_left
    exact (congrArg (fun k => (e U).inv ≫ k) hn).trans ((e U).inv_hom_id_assoc _)
  · dsimp only [v, t]
    rw [Category.assoc, ← Category.assoc (G.map _), ← G.map_comp,
      Newman.Cyclic.Relative.toMvQuotR_mvCompare]
    have hn : G.map (Newman.Cyclic.Relative.map (ContinuousMap.id X) V (U ∪ V) subset_union_right) ≫
        (e (U ∪ V)).hom = (e V).hom ≫ RelativeChains.restriction A subset_union_right :=
      tensorComparison_natural A (ContinuousMap.id X) V (U ∪ V) subset_union_right
    exact (congrArg (fun k => (e V).inv ≫ k) hn).trans ((e V).inv_hom_id_assoc _)
  · intro n
    have (i : ℕ) : Projective ((Newman.Cyclic.Relative.mvQuot U V).X i) :=
      mvQuot_projective U V i
    have (i : ℕ) : Projective ((Newman.Cyclic.Relative.complex (U ∪ V)).X i) :=
      integral_complex_projective _ i
    have : QuasiIso (Newman.Cyclic.Relative.mvCompare U V) :=
      Newman.Cyclic.Relative.mvCompare_quasiIso U V hU hV
    have ht : QuasiIso (G.map (Newman.Cyclic.Relative.mvCompare U V)) :=
      additive_map_quasiIso (coefficientFunctor A) _
    have : QuasiIsoAt (G.map (Newman.Cyclic.Relative.mvCompare U V)) n := ht.quasiIsoAt n
    dsimp only [t]
    rw [HomologicalComplex.homologyMap_comp]
    exact ConcreteCategory.bijective_of_isIso _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.RelativeMayerVietoris.glue, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeMayerVietoris.lean:109-123, lib 73afa41051ce.
/-- Two fillings which agree on the overlap extend over their union of supports. -/
theorem glue (A : ModuleCat.{0} ℤ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (c : (RelativeChains.complex A (U ∩ V)).X 2)
    (a : Fillings.Filling (RelativeChains.complex A U)
      (((RelativeChains.restriction A inter_subset_left).f 2).hom c))
    (b : Fillings.Filling (RelativeChains.complex A V)
      (((RelativeChains.restriction A inter_subset_right).f 2).hom c))
    (hab : Fillings.mapOpchains (RelativeChains.restriction A subset_union_left) a.val =
      Fillings.mapOpchains (RelativeChains.restriction A subset_union_right) b.val) :
    ∃ d : Fillings.Filling (RelativeChains.complex A (U ∩ V)) c,
      Fillings.map (RelativeChains.restriction A inter_subset_left) rfl d = a ∧
      Fillings.map (RelativeChains.restriction A inter_subset_right) rfl d = b := by
  obtain ⟨Q, u, v, t, h, hS, hu, hv, ht⟩ := exists_square A U V hU hV
  exact Fillings.square_glue_of_comparison _ _ u v h hS t (ht 3).1 c a b
    (by simpa only [hu, hv] using hab)

end RelativeMayerVietoris
end SupportedHomology
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
open Mathoverflow1973 SingularMayerVietoris
open OpenPair
namespace SupportedHomology
namespace RelativeLocal
variable (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.RelativeLocal.zero_near_point, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeLocal.lean:32-85, lib 73afa41051ce.
/-- A relative class that vanishes at a point vanishes on a neighbourhood. -/
theorem zero_near_point [T2Space X] (U : Set X) (x : X) (hx : x ∉ U)
    (n : ℕ) (a : relativeHomology A U n) (ha : atPoint A hx n a = 0) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      restrictHomology A (subset_union_left : U ⊆ U ∪ Vᶜ) n a = 0 := by
  obtain ⟨z, rfl⟩ := ModuleHomology.cycleClass_surjective (RelativeChains.complex A U) n a
  obtain ⟨c, hc⟩ : ∃ c : (CompactChains.chains A X).X n,
      ((RelativeChains.projection A U).f n).hom c = z.val :=
    RelativeChains.projection_surjective A U n z.val
  let hUx : U ⊆ ({x}ᶜ : Set X) := fun y hy hyx => hx (hyx ▸ hy)
  let f := RelativeChains.restriction A hUx
  change (HomologicalComplex.homologyMap f n).hom
    (ModuleHomology.cycleClass (RelativeChains.complex A U) n z) = 0 at ha
  rw [ModuleHomology.homologyMap_cycleClass] at ha
  obtain ⟨b, hb⟩ := (ModuleHomology.cycleClass_eq_zero_iff
    (RelativeChains.complex A ({x}ᶜ)) n _).mp ha
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : (CompactChains.chains A X).X (n + 1),
      ((RelativeChains.projection A ({x}ᶜ)).f (n + 1)).hom b₀ = b :=
    RelativeChains.projection_surjective A ({x}ᶜ) (n + 1) b
  have hcomm (W : Set X) (d : (CompactChains.chains A X).X (n + 1)) :
      ((RelativeChains.projection A W).f n).hom
        (((CompactChains.chains A X).d (n + 1) n).hom d) =
      ((RelativeChains.complex A W).d (n + 1) n).hom
        (((RelativeChains.projection A W).f (n + 1)).hom d) :=
    (congrArg (fun k => k.hom d) ((RelativeChains.projection A W).comm (n + 1) n)).symm
  have he : ((CompactChains.chains A X).d (n + 1) n).hom b₀ - c ∈
      CompactChains.support A ({x}ᶜ) n := by
    erw [← RelativeChains.projection_eq_zero_iff, map_sub, hcomm, hb₀, hb,
      ModuleHomology.mapCycles_val, ← hc]
    change ((RelativeChains.restriction A hUx).f n).hom
      (((RelativeChains.projection A U).f n).hom c) -
      ((RelativeChains.projection A ({x}ᶜ)).f n).hom c = 0
    rw [RelativeChains.restriction_projection, sub_self]
  obtain ⟨K, hK, hKx, heK⟩ := CompactChains.exists_compact_support A ({x}ᶜ) n _ he
  let V := Kᶜ
  have hxV : x ∈ V := fun hk => hKx hk rfl
  refine ⟨V, hK.isClosed.isOpen_compl, hxV, ?_⟩
  let W : Set X := U ∪ Vᶜ
  let hUW : U ⊆ W := subset_union_left
  change (HomologicalComplex.homologyMap (RelativeChains.restriction A hUW) n).hom
    (ModuleHomology.cycleClass (RelativeChains.complex A U) n z) = 0
  rw [ModuleHomology.homologyMap_cycleClass]
  apply (ModuleHomology.cycleClass_eq_zero_iff (RelativeChains.complex A W) n _).mpr
  refine ⟨((RelativeChains.projection A W).f (n + 1)).hom b₀, ?_⟩
  have hKW : K ⊆ W := by
    intro k hk
    exact Or.inr (not_not.mpr hk)
  have herr : ((RelativeChains.projection A W).f n).hom
      (((CompactChains.chains A X).d (n + 1) n).hom b₀ - c) = 0 :=
    (RelativeChains.projection_eq_zero_iff A W n _).mpr
      (CompactChains.support_mono A hKW n heK)
  erw [map_sub, sub_eq_zero] at herr
  rw [← hcomm, herr, ModuleHomology.mapCycles_val, ← hc]
  exact (RelativeChains.restriction_projection A hUW n c).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.RelativeLocal.pointHomologyEquiv, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeLocal.lean:87-109, lib 73afa41051ce.
/-- The coefficient module is the local third homology of three-space. -/
def pointHomologyEquiv (x : Space) :
    relativeHomology A ({x}ᶜ : Set Space) 3 ≃ₗ[ℤ] A := by
  let P := OpenPair.pair ({x}ᶜ : Set Space)
  let C := P.chainComplex (ModuleCat.of ℤ ℤ)
  let F := coefficientFunctor A
  let G := coefficientChains A
  have (n : ℕ) : Projective (C.X n) := pairChain_projective P _ n
  have (n : ℕ) : Projective (C.homology n) := integralPoint_projective x n
  let D := DyadicCubicalAlexanderDuality.formalComplex C
  let f := DyadicCubicalAlexanderDuality.formalComparison C
  have : QuasiIso f := DyadicCubicalAlexanderDuality.formalComparison_quasiIso C
  have hf : QuasiIso (G.map f) := additive_map_quasiIso F f
  have : QuasiIsoAt (G.map f) 3 := hf.quasiIsoAt 3
  let e : (G.obj C).homology 3 ≅ F.obj (C.homology 3) :=
    (isoOfQuasiIsoAt (G.map f) 3).symm ≪≫
      DyadicCubicalAlexanderDuality.homologyIsoOfZeroDifferentials (G.obj D) 3
        (by intro i j; exact F.map_zero _ _)
  let eInt : C.homology 3 ≅ ModuleCat.of ℤ ℤ :=
    (integralPointHomologyIso x 3).symm ≪≫
      (Newman.Cyclic.Relative.pointEquiv 1 x).toModuleIso
  exact (((homologyFunctor (ModuleCat.{0} ℤ) (.down ℕ) 3).mapIso
    (relativeCoefficientIso A P)).symm ≪≫ e ≪≫ F.mapIso eInt ≪≫ ρ_ A).toLinearEquiv

end RelativeLocal
end SupportedHomology
end

section
open CategoryTheory Set Function
namespace OpenPair
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pairHomeomorph, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Transport.lean:17-33, lib 73afa41051ce.
/-- A homeomorphism carrying one subspace to another is an isomorphism of pairs. -/
def pairHomeomorph (e : X ≃ₜ Y) (U : Set X) (V : Set Y)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) : pair U ≅ pair V where
  hom := pairMap e U V (fun x hx => (h x).mp hx)
  inv := pairMap e.symm V U (fun y hy => (h (e.symm y)).mpr (by simpa using hy))
  hom_inv_id := by
    erw [pairMap_comp]
    have he : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext x
      exact e.symm_apply_apply x
    simp only [he, pairMap_id]
  inv_hom_id := by
    erw [pairMap_comp]
    have he : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext x
      exact e.apply_symm_apply x
    simp only [he, pairMap_id]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Good.of_homeomorph, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Transport.lean:35-59, lib 73afa41051ce.
theorem Good.of_homeomorph (A : ModuleCat.{0} ℤ) (e : X ≃ₜ Y)
    {U : Set X} {V : Set Y} (h : ∀ x, x ∈ U ↔ e x ∈ V) (hV : Good A V) : Good A U := by
  let hf : MapsTo (e : C(X, Y)) U V := fun x hx => (h x).mp hx
  have hinj (n : ℕ) : Injective (relativeMap A e U V hf n) :=
    ConcreteCategory.bijective_of_isIso
      ((SSetPair.homologyFunctor A n).map (pairHomeomorph e U V h).hom) |>.injective
  constructor
  · intro n hn
    have := hV.1 n hn
    exact (hinj n).subsingleton
  · intro a ha
    apply hinj 3
    rw [map_zero]
    apply hV.2
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ U := fun hx => hy ((h x).mp hx)
    have hm : MapsTo (e : C(X, Y)) ({x}ᶜ : Set X) ({e x}ᶜ : Set Y) :=
      fun z hz hez => hz (e.injective hez)
    have hn := restriction_natural A (e : C(X, Y))
      (Newman.Cyclic.Relative.subset_compl_singleton_of_notMem hx)
      (Newman.Cyclic.Relative.subset_compl_singleton_of_notMem hy) hf hm 3 a
    change relativeMap A e _ _ hm 3 (atPoint A hx 3 a) =
      atPoint A hy 3 (relativeMap A e U V hf 3 a) at hn
    rw [← hn, ha x hx, map_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.excision_bijective_of_eq, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Transport.lean:61-67, lib 73afa41051ce.
theorem excision_bijective_of_eq (A : ModuleCat.{0} ℤ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (S : Set V) (hS : S = Subtype.val ⁻¹' U)
    (hm : MapsTo (ContinuousMap.subtypeVal V) S U) (n : ℕ) :
    Bijective (relativeMap A (ContinuousMap.subtypeVal V) S U hm n) := by
  subst hS
  exact excision_bijective A U V hU hV hc n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_iff_subtype, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Transport.lean:69-134, lib 73afa41051ce.
/-- Excision transfers top detection between an ambient space and an open
subspace containing its closed support. -/
theorem good_iff_subtype (A : ModuleCat.{0} ℤ) [T1Space X]
    {O F : Set X} (hO : IsOpen O) (hF : IsClosed F) (hFO : F ⊆ O) :
    Good A Fᶜ ↔ Good A ((Subtype.val ⁻¹' F : Set O)ᶜ) := by
  let f := ContinuousMap.subtypeVal O
  have hm : MapsTo f ((Subtype.val ⁻¹' F : Set O)ᶜ) Fᶜ := fun p hp => hp
  have hc : Fᶜ ∪ O = univ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hy : y ∈ F
    · exact Or.inr (hFO hy)
    · exact Or.inl hy
  have hE (n : ℕ) : Bijective (relativeMap A f ((Subtype.val ⁻¹' F : Set O)ᶜ) Fᶜ hm n) :=
    excision_bijective_of_eq A Fᶜ O hF.isOpen_compl hO hc _ preimage_compl.symm hm n
  have hmp (p : O) : MapsTo f ({p}ᶜ : Set O) ({p.val}ᶜ : Set X) :=
    fun q hq hqp => hq (Subtype.ext hqp)
  have hsq (p : O) (hp : p ∉ ((Subtype.val ⁻¹' F : Set O)ᶜ)) (hx : p.val ∉ Fᶜ)
      (a : relativeHomology A ((Subtype.val ⁻¹' F : Set O)ᶜ) 3) :
      atPoint A hx 3 (relativeMap A f _ Fᶜ hm 3 a) =
        relativeMap A f ({p}ᶜ : Set O) ({p.val}ᶜ : Set X) (hmp p) 3
          (atPoint A hp 3 a) :=
    (restriction_natural A f
      (Newman.Cyclic.Relative.subset_compl_singleton_of_notMem hp)
      (Newman.Cyclic.Relative.subset_compl_singleton_of_notMem hx) hm (hmp p) 3 a).symm
  have hP (p : O) (n : ℕ) :
      Bijective (relativeMap A f ({p}ᶜ : Set O) ({p.val}ᶜ : Set X) (hmp p) n) := by
    have hcp : ({p.val}ᶜ : Set X) ∪ O = univ := by
      ext y
      simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
      by_cases hy : y = p.val
      · exact Or.inr (hy ▸ p.property)
      · exact Or.inl hy
    refine excision_bijective_of_eq A _ O isClosed_singleton.isOpen_compl hO hcp _ ?_ (hmp p) n
    ext q
    simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, Subtype.ext_iff]
  constructor
  · intro hG
    constructor
    · intro n hn
      have := hG.1 n hn
      exact (hE n).injective.subsingleton
    · intro a ha
      apply (hE 3).injective
      rw [map_zero]
      apply hG.2
      intro x hx
      have hxF : x ∈ F := notMem_compl_iff.mp hx
      have hp : (⟨x, hFO hxF⟩ : O) ∉ ((Subtype.val ⁻¹' F : Set O)ᶜ) :=
        notMem_compl_iff.mpr hxF
      rw [hsq ⟨x, hFO hxF⟩ hp hx a, ha _ hp, map_zero]
  · intro hG
    constructor
    · intro n hn
      have := hG.1 n hn
      exact (hE n).surjective.subsingleton
    · intro b hb
      obtain ⟨a, rfl⟩ := (hE 3).surjective b
      have ha : a = 0 := by
        apply hG.2
        intro p hp
        have hx : p.val ∉ Fᶜ := notMem_compl_iff.mpr (notMem_compl_iff.mp hp)
        apply (hP p 3).injective
        rw [map_zero, ← hsq p hp hx a]
        exact hb _ hx
      rw [ha, map_zero]

end OpenPair
end

section
open CategoryTheory Set Function Topology
open OpenPair
namespace SupportedHomology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportPatch, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalSupports.lean:18-27, lib 73afa41051ce.
/-- A compact neighbourhood on which local relative homology is constant. -/
structure SupportPatch (A : ModuleCat.{0} ℤ) (X : Type) [TopologicalSpace X] where
  support : Set X
  isCompact_support : IsCompact support
  domain : Set X
  isOpen_domain : IsOpen domain
  domain_subset : domain ⊆ support
  homologyTwo_zero : Subsingleton (relativeHomology A supportᶜ 2)
  homologyThreeEquiv : relativeHomology A supportᶜ 3 ≃ₗ[ℤ] A
  point_bijective : ∀ x (hx : x ∈ support) (n : ℕ), Bijective (pointRestriction A hx n)

end SupportedHomology
end

section
open CategoryTheory Set Function Topology
open OpenPair
namespace SupportedHomology
variable {X : Type} [TopologicalSpace X] [T2Space X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportPatch.ofEmbedding, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalSupports.lean:31-64, lib 73afa41051ce.
/-- An openly embedded closed ball is a compact local support. -/
def SupportPatch.ofEmbedding (A : ModuleCat.{0} ℤ) (d : C(Space, X))
    (hd : IsOpenEmbedding d) : SupportPatch A X := by
  let K := Metric.closedBall (0 : Space) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : IsCompact (d '' K) := hK.image d.continuous
  have h0 : (0 : Space) ∈ K := Metric.mem_closedBall_self zero_le_one
  have he (n : ℕ) : Bijective (relativeMap A d Kᶜ (d '' K)ᶜ
      (ProperCurveTopLocalVanishing.embedding_complement_mapsTo d hd K) n) := by
    exact ProperCurveTopLocalVanishing.openEmbedding_support_bijective
      A d hd K hK'.isClosed n
  have hp (n : ℕ) : Bijective (pointRestriction A h0 n) :=
    convex_point_bijective A (convex_closedBall _ _) hK h0 n
  have h2 : Subsingleton (relativeHomology A Kᶜ 2) := by
    have := point_homology_subsingleton A (0 : Space) (n := 2) (by decide)
    exact (hp 2).injective.subsingleton
  have h2' : Subsingleton (relativeHomology A (d '' K)ᶜ 2) := by
    letI := h2
    exact (he 2).surjective.subsingleton
  let e := LinearEquiv.ofBijective (relativeMap A d Kᶜ (d '' K)ᶜ
    (ProperCurveTopLocalVanishing.embedding_complement_mapsTo d hd K) 3) (he 3)
  let p := LinearEquiv.ofBijective (pointRestriction A h0 3) (hp 3)
  refine
    { support := d '' K
      isCompact_support := hK'
      domain := d '' Metric.ball (0 : Space) 1
      isOpen_domain := hd.isOpenMap _ Metric.isOpen_ball
      domain_subset := image_mono Metric.ball_subset_closedBall
      homologyTwo_zero := h2'
      homologyThreeEquiv := e.symm.trans (p.trans (RelativeLocal.pointHomologyEquiv A 0))
      point_bijective := ?_ }
  rintro _ ⟨y, hy, rfl⟩ n
  exact (ProperCurveTopLocalVanishing.pointRestriction_bijective_iff
    A d hd hK'.isClosed hy n).mp (convex_point_bijective A (convex_closedBall _ _) hK hy n)

end SupportedHomology
end

section
open CategoryTheory Set Function Topology
namespace OpenPair

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_finite_convex, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactDetection.lean:16-35, lib 73afa41051ce.
/-- Finite compact convex unions have top-degree local detection. -/
theorem good_finite_convex (A : ModuleCat.{0} ℤ) {ι : Type*} (s : Finset ι)
    (K : ι → Set Space) (hK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i)) :
    Good A (⋃ i ∈ s, K i)ᶜ := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty]
      using good_univ (X := Space) A
  | insert i s hi ih =>
    have hKi := hK i (Finset.mem_insert_self i s)
    have hKs : ∀ j ∈ s, Convex ℝ (K j) ∧ IsCompact (K j) :=
      fun j hj => hK j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, compl_union]
    apply Good.inter A hKi.2.isClosed.isOpen_compl
      (s.isCompact_biUnion fun j hj => (hKs j hj).2).isClosed.isOpen_compl
      (good_convex A hKi.1 hKi.2) (ih K hKs)
    rw [← compl_inter, inter_iUnion₂]
    exact ih (fun j => K i ∩ K j) fun j hj =>
      ⟨hKi.1.inter (hKs j hj).1, hKi.2.inter_right (hKs j hj).2.isClosed⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_compact_euclidean, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactDetection.lean:37-84, lib 73afa41051ce.
/-- Compact supports in three-space can be enlarged to a finite union of balls
without meeting the boundary carrier of a relative representative. -/
theorem good_compact_euclidean (A : ModuleCat.{0} ℤ) {K : Set Space} (hK : IsCompact K) :
    Good A Kᶜ := by
  have lift (n : ℕ) (a : relativeHomology A Kᶜ n) :
      ∃ (F : Finset Space) (r : Space → ℝ),
        (∀ x ∈ F, x ∈ K ∧ 0 < r x) ∧
        ∃ (h : (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ ⊆ Kᶜ)
          (b : relativeHomology A (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ n),
          restrictHomology A h n b = a := by
    obtain ⟨T, hT, hTK, hsupport⟩ := RelativeChains.exists_boundary_carrier A Kᶜ n a
    obtain ⟨F, r, hF, hKF, hTF⟩ :=
      Newman.Cyclic.Relative.exists_closedBalls_cover hK hT hTK
    let h := compl_subset_compl.mpr hKF
    obtain ⟨b, hb⟩ := hsupport _ h hTF
    exact ⟨F, r, hF, h, b, hb⟩
  have hballs (F : Finset Space) (r : Space → ℝ) :
      Good A (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ :=
    good_finite_convex A F _ fun x _ =>
      ⟨convex_closedBall x (r x), isCompact_closedBall x (r x)⟩
  constructor
  · intro n hn
    have hz (a : relativeHomology A Kᶜ n) : a = 0 := by
      obtain ⟨F, r, _, h, b, rfl⟩ := lift n a
      rw [((hballs F r).1 n hn).elim b 0, map_zero]
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  · intro a ha
    obtain ⟨F, r, hF, h, b, rfl⟩ := lift 3 a
    suffices hb : b = 0 by rw [hb, map_zero]
    apply (hballs F r).2
    intro y hy
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp hy)
    have hB : (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ ⊆ (Metric.closedBall x (r x))ᶜ :=
      compl_subset_compl.mpr (subset_biUnion_of_mem (u := fun x => Metric.closedBall x (r x)) hxF)
    have hxB : x ∈ Metric.closedBall x (r x) := Metric.mem_closedBall_self (hF x hxF).2.le
    have hb : restrictHomology A hB 3 b = 0 := by
      apply (convex_point_bijective A (convex_closedBall x (r x))
        (isCompact_closedBall x (r x)) hxB 3).injective
      rw [map_zero]
      change atPoint A (U := (Metric.closedBall x (r x))ᶜ) (x := x)
        (fun h => h hxB) 3 (restrictHomology A hB 3 b) = 0
      rw [atPoint_restrict]
      have hx := ha x (fun h' => h' (hF x hxF).1)
      rw [atPoint_restrict] at hx
      exact hx
    have he := atPoint_restrict A hB (x := y) (fun h' => h' hyx) 3 b
    rw [hb, map_zero] at he
    exact he.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_compact_chart, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactDetection.lean:86-104, lib 73afa41051ce.
/-- Compact support contained in one chart. -/
theorem good_compact_chart (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X] [T2Space X]
    {U : Set X} {V : Set Space} (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) : Good A Kᶜ := by
  rw [good_iff_subtype A hU hK.isClosed hKU]
  have hKU' : IsCompact (Subtype.val ⁻¹' K : Set U) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKU]
    exact hK
  have hD : IsCompact (e.symm ⁻¹' (Subtype.val ⁻¹' K) : Set V) :=
    e.symm.isCompact_preimage.mpr hKU'
  have hF : IsCompact (Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' K) : Set V) : Set Space) :=
    hD.image continuous_subtype_val
  have hFV : (Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' K) : Set V) : Set Space) ⊆ V := by
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have hG := (good_iff_subtype A hV hF.isClosed hFV).mp (good_compact_euclidean A hF)
  rw [Subtype.val_injective.preimage_image] at hG
  apply Good.of_homeomorph A e (fun x => ?_) hG
  simp only [mem_compl_iff, mem_preimage, Homeomorph.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_finite_charts, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactDetection.lean:106-127, lib 73afa41051ce.
/-- Mayer--Vietoris extends detection across finitely many chart pieces. -/
theorem good_finite_charts (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X] [T2Space X]
    {ι : Type*} (s : Finset ι) (K U : ι → Set X)
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ K i ⊆ U i ∧ IsOpen (U i) ∧
      ∃ V : Set Space, IsOpen V ∧ Nonempty (U i ≃ₜ V)) : Good A (⋃ i ∈ s, K i)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty]
      using good_univ (X := X) A
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, compl_union]
    obtain ⟨hKa, hKaU, hUa, V, hV, ⟨e⟩⟩ := hK a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, IsCompact (K i) ∧ K i ⊆ U i ∧ IsOpen (U i) ∧
        ∃ V : Set Space, IsOpen V ∧ Nonempty (U i ≃ₜ V) :=
      fun i hi => hK i (Finset.mem_insert_of_mem hi)
    have hS : IsCompact (⋃ i ∈ s, K i) := s.isCompact_biUnion fun i hi => (hs i hi).1
    apply Good.inter A hKa.isClosed.isOpen_compl hS.isClosed.isOpen_compl
      (good_compact_chart A hUa hV e hKa hKaU) (ih hs)
    rw [← compl_inter]
    exact good_compact_chart A hUa hV e (hKa.inter_right hS.isClosed)
      (inter_subset_left.trans hKaU)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.good_compact, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactDetection.lean:129-141, lib 73afa41051ce.
/-- Top relative homology supported on a compact subset of a three-manifold is
detected at its points, and relative homology vanishes above degree three. -/
theorem good_compact (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Space X] {K : Set X} (hK : IsCompact K) : Good A Kᶜ := by
  let U : X → Set X := fun x => (chartAt Space x).source
  have hU (x : X) : IsOpen (U x) := (chartAt Space x).open_source
  have hxU (x : X) : x ∈ U x := mem_chart_source Space x
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover U (fun x _ => (hU x).mem_nhds (hxU x))
  obtain ⟨L, hL, hLU, hKL⟩ := hK.finite_compact_cover s U (fun i _ => hU i) hs
  rw [hKL]
  exact good_finite_charts A s L U fun i _ =>
    ⟨hL i, hLU i, hU i, (chartAt Space i).target, (chartAt Space i).open_target,
      ⟨(chartAt Space i).toHomeomorphSourceTarget⟩⟩

end OpenPair
end

section
open CategoryTheory Set Function Topology
open OpenPair
namespace SupportedHomology
variable {X : Type} [TopologicalSpace X] [T2Space X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.exists_supportPatch, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportNeighborhoods.lean:15-24, lib 73afa41051ce.
/-- Such supports can be chosen in any prescribed open neighbourhood. -/
theorem exists_supportPatch [ChartedSpace Space X] (A : ModuleCat.{0} ℤ)
    (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ P : SupportPatch A X, x ∈ P.domain ∧ P.support ⊆ U := by
  obtain ⟨d, hd, hd0, hdU⟩ :=
    BicollarIsolatedNormalChart.exists_centered_open_embedding
      (E := Space) x hU hx
  refine ⟨SupportPatch.ofEmbedding A d hd, ?_, ?_⟩
  · exact ⟨0, Metric.mem_ball_self zero_lt_one, hd0⟩
  · exact (image_subset_range d _).trans hdU

end SupportedHomology
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
