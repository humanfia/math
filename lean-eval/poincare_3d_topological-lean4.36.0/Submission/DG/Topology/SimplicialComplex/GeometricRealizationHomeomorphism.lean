-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Category/TopCat/ClosedCover.lean, DifferentialGeometry/Topology/Category/TopCat/PushoutInjectivity.lean, DifferentialGeometry/Topology/SimplicialSet/Compactness.lean, DifferentialGeometry/Topology/SimplicialComplex/EmptyRealization.lean, DifferentialGeometry/Topology/SimplicialComplex/FiniteFaceInduction.lean, DifferentialGeometry/Topology/SimplicialComplex/OrderedMaps.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricRealizationMap.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricInclusion.lean, DifferentialGeometry/Topology/Simplex/VertexHomeomorphism.lean, DifferentialGeometry/Topology/Simplex/VertexFaces.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricFaceBoundary.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricFaceHomeomorphism.lean, DifferentialGeometry/Topology/SimplicialComplex/OrderedCellAttachment.lean, DifferentialGeometry/Topology/SimplicialComplex/OrderedGeometricCell.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricRealizationHomeomorphism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Submission.DG.Topology.Category.TopCat.PushoutClosedEmbedding
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Submission.DG.Topology.SimplicialSet.FiniteCellInduction
import Submission.DG.Topology.SimplicialComplex.OrderedSimplicialSet
import Mathlib.Order.Preorder.Finite
import Submission.DG.Topology.SimplicialComplex.MaximalFace
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.VertexMap
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.Simplex.BoundaryRetraction
import Submission.DG.Topology.Simplex.Reindex
import Submission.DG.Topology.SimplicialSet.BoundaryRealization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Category/TopCat/ClosedCover.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology Set
namespace DifferentialGeometry.TopCat
universe u
variable {X : Type u} [TopologicalSpace X]


def subspaceInclusion {A B : Set X} (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩

theorem isQuotientMap_closedUnion {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsQuotientMap (Sum.elim (Set.inclusion (subset_union_left : A ⊆ A ∪ B))
      (Set.inclusion (subset_union_right : B ⊆ A ∪ B))) := by
  apply ((IsClosedEmbedding.inclusion subset_union_left
    (hA.preimage continuous_subtype_val)).isClosedMap.sumElim
    (IsClosedEmbedding.inclusion subset_union_right
      (hB.preimage continuous_subtype_val)).isClosedMap).isQuotientMap
  · exact (continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _)
  · rintro ⟨x, hx | hx⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩

theorem closedUnion_isPushout {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsPushout (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A))
      (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))
      (subspaceInclusion (subset_union_left : A ⊆ A ∪ B))
      (subspaceInclusion (subset_union_right : B ⊆ A ∪ B)) := by
  refine ⟨⟨rfl⟩, ⟨?_⟩⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let g : C(A ⊕ B, s.pt) :=
    ⟨Sum.elim s.inl s.inr, s.inl.hom.continuous.sumElim s.inr.hom.continuous⟩
  let q : C(A ⊕ B, ↥(A ∪ B)) :=
    ⟨Sum.elim (Set.inclusion (subset_union_left : A ⊆ A ∪ B))
      (Set.inclusion (subset_union_right : B ⊆ A ∪ B)),
      (continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _)⟩
  have hf : Function.FactorsThrough g q := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact congrArg s.inl (Subtype.ext (congrArg (fun z : ↥(A ∪ B) => z.val) h))
      | inr b =>
        have he : a.val = b.val := congrArg (fun z : ↥(A ∪ B) => z.val) h
        let z : ↥(A ∩ B) := ⟨a.val, a.prop, he.symm ▸ b.prop⟩
        have hh := ConcreteCategory.congr_hom s.condition z
        change s.inl a = s.inr ⟨a.val, he.symm ▸ b.prop⟩ at hh
        exact hh.trans (congrArg s.inr (Subtype.ext he))
    | inr b =>
      cases y with
      | inl a =>
        have he : a.val = b.val := (congrArg (fun z : ↥(A ∪ B) => z.val) h).symm
        let z : ↥(A ∩ B) := ⟨a.val, a.prop, he.symm ▸ b.prop⟩
        have hh := ConcreteCategory.congr_hom s.condition z
        change s.inl a = s.inr ⟨a.val, he.symm ▸ b.prop⟩ at hh
        exact ((congrArg s.inr (Subtype.ext he)).symm.trans hh.symm)
      | inr b' => exact congrArg s.inr (Subtype.ext (congrArg (fun z : ↥(A ∪ B) => z.val) h))
  let hq := isQuotientMap_closedUnion hA hB
  let l := TopCat.ofHom (hq.lift g hf)
  have hl (z : A ⊕ B) : l (q z) = g z :=
    ContinuousMap.congr_fun (hq.lift_comp g hf) z
  refine ⟨l, ?_, ?_, ?_⟩
  · ext a
    exact hl (Sum.inl a)
  · ext b
    exact hl (Sum.inr b)
  · intro m hm hn
    ext x
    obtain ⟨z, rfl⟩ := hq.surjective x
    cases z with
    | inl a => exact (ConcreteCategory.congr_hom hm a).trans (hl (Sum.inl a)).symm
    | inr b => exact (ConcreteCategory.congr_hom hn b).trans (hl (Sum.inr b)).symm

end DifferentialGeometry.TopCat
end
end
-- ====== end DifferentialGeometry/Topology/Category/TopCat/ClosedCover.lean ======

-- ====== begin DifferentialGeometry/Topology/Category/TopCat/PushoutInjectivity.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.TopCat.Pushout
universe u
variable {A D X P Z : TopCat.{u}} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P} (h : IsPushout f g r b) (F : P ⟶ Z)

include h

theorem injective_of_cell_overlap (hD : Function.Injective (F ∘ r))
    (hX : Function.Injective (F ∘ b))
    (hoverlap : ∀ d x, F (r d) = F (b x) → d ∈ Set.range f) : Function.Injective F := by
  have hcross (d : D) (x : X) (he : F (r d) = F (b x)) : r d = b x := by
    obtain ⟨a, ha⟩ := hoverlap d x he
    have hw := ConcreteCategory.congr_hom h.w a
    change r (f a) = b (g a) at hw
    rw [ha] at hw
    have hg : g a = x := hX (by change F (b (g a)) = F (b x); rw [← hw]; exact he)
    exact hw.trans (congrArg b hg)
  intro p q hpq
  rcases jointly_surjective h p with ⟨d, rfl⟩ | ⟨x, rfl⟩
  · rcases jointly_surjective h q with ⟨e, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg r (hD hpq)
    · exact hcross d y hpq
  · rcases jointly_surjective h q with ⟨e, rfl⟩ | ⟨y, rfl⟩
    · exact (hcross e x hpq.symm).symm
    · exact congrArg b (hX hpq)

end DifferentialGeometry.TopCat.Pushout
end
end
-- ====== end DifferentialGeometry/Topology/Category/TopCat/PushoutInjectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/Compactness.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial

universe u

namespace DifferentialGeometry.SSet

private theorem compactSpace_pushout {A D X P : TopCat.{u}} {f : A ⟶ D} {g : A ⟶ X}
    {r : D ⟶ P} {b : X ⟶ P} (h : IsPushout f g r b)
    [CompactSpace D] [CompactSpace X] : CompactSpace P := by
  have hc : Continuous (Sum.elim r b) :=
    continuous_sum_dom.mpr ⟨r.hom.continuous, b.hom.continuous⟩
  apply Function.Surjective.compactSpace hc
  intro p
  rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective h p with ⟨d, hd⟩ | ⟨x, hx⟩
  · exact ⟨Sum.inl d, hd⟩
  · exact ⟨Sum.inr x, hx⟩


instance compactSpace_realization (X : _root_.SSet.{u}) [X.Finite] :
    CompactSpace (_root_.SSet.toTop.obj X) := by
  apply finite_cell_induction (fun Y ↦ CompactSpace (_root_.SSet.toTop.obj Y)) ?_ ?_ X
  · intro Y hY
    let h : IsInitial (_root_.SSet.toTop.obj Y) := hY.isInitialObj _root_.SSet.toTop
    let : IsEmpty (_root_.SSet.toTop.obj Y) :=
      ⟨fun y ↦ PEmpty.elim (h.to (TopCat.of PEmpty.{u + 1}) y)⟩
    infer_instance
  · intro n Y Z g r b h _ hY
    let : CompactSpace (_root_.SSet.toTop.obj Y) := hY
    let : CompactSpace (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u})) :=
      (SimplexCategory.toTopHomeo ⦋n⦌).symm.compactSpace
    exact compactSpace_pushout (h.map _root_.SSet.toTop)

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/Compactness.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/EmptyRealization.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι]


theorem isEmpty_orderedRealization (K : PreAbstractSimplicialComplex ι) (hK : K.faces = ∅) :
    IsEmpty (SSet.toTop.obj (orderedSimplicialSet K)) := by
  let : IsEmpty (orderedSimplicialSet K).N := ⟨fun a => by
    have ha := a.simplex.prop
    change Finset.univ.image a.simplex.val.obj ∈ K.faces at ha
    rw [hK] at ha
    exact ha⟩
  have hI := (DifferentialGeometry.SSet.isInitialOfIsEmptyNondegenerate (orderedSimplicialSet K)).isInitialObj
    SSet.toTop
  exact ⟨fun x => PEmpty.elim (hI.to (TopCat.of PEmpty.{u + 1}) x)⟩

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/EmptyRealization.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/FiniteFaceInduction.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*}

@[elab_as_elim]
theorem finite_face_induction (P : PreAbstractSimplicialComplex ι → Prop)
    (hEmpty : ∀ K, K.faces = ∅ → P K)
    (hFace : ∀ (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
      (s : Finset ι) (hs : s ∈ K), IsMax (⟨s, hs⟩ : K.faces) → P (faceCostar K s) → P K)
    (K : PreAbstractSimplicialComplex ι) [Finite K.faces] : P K := by
  generalize hn : Nat.card K.faces = n
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases he : K.faces = ∅
    · exact hEmpty K he
    · obtain ⟨s, hs⟩ := (Set.toFinite K.faces).exists_maximal (Set.nonempty_iff_ne_empty.mpr he)
      have hmax : IsMax (⟨s, hs.1⟩ : K.faces) := fun t ht ↦ hs.2 t.prop ht
      apply hFace K s hs.1 hmax
      exact ih (Nat.card (faceCostar K s).faces)
        (by rw [← hn]; exact card_faceCostar_lt K s hs.1) (faceCostar K s) rfl

section Geometry
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

@[elab_as_elim]
theorem finite_geometricFace_induction (P : Geometry.SimplicialComplex 𝕜 E → Prop)
    (hEmpty : ∀ K, K.faces = ∅ → P K)
    (hFace : ∀ (K : Geometry.SimplicialComplex 𝕜 E) [Finite K.faces]
      (s : Finset E), s ∈ K.facets → P (geometricFaceCostar K s) → P K)
    (K : Geometry.SimplicialComplex 𝕜 E) [Finite K.faces] : P K := by
  generalize hn : Nat.card K.faces = n
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases he : K.faces = ∅
    · exact hEmpty K he
    · obtain ⟨s, hs⟩ := (Set.toFinite K.faces).exists_maximal (Set.nonempty_iff_ne_empty.mpr he)
      have hfacet : s ∈ K.facets :=
        ⟨hs.1, fun _ ht hst ↦ Finset.Subset.antisymm hst (hs.2 ht hst)⟩
      apply hFace K s hfacet
      exact ih (Nat.card (geometricFaceCostar K s).faces)
        (by rw [← hn]; exact card_faceCostar_lt K.toPreAbstractSimplicialComplex s hs.1)
        (geometricFaceCostar K s) rfl

end Geometry
end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/FiniteFaceInduction.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/OrderedMaps.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι] {K L Q : PreAbstractSimplicialComplex ι}


theorem orderedNerveSubcomplex_mono (h : K ≤ L) : orderedNerveSubcomplex K ≤ orderedNerveSubcomplex L :=
  fun _ _ hx => h hx


def orderedInclusion (h : K ≤ L) : orderedSimplicialSet K ⟶ orderedSimplicialSet L :=
  SSet.Subcomplex.homOfLE (orderedNerveSubcomplex_mono h)


@[simp]
theorem orderedInclusion_app_val (h : K ≤ L) (n : SimplexCategoryᵒᵖ)
    (s : (orderedSimplicialSet K).obj n) :
    ((orderedInclusion h).app n s).val = s.val := rfl


instance mono_orderedInclusion (h : K ≤ L) : Mono (orderedInclusion h) :=
  inferInstanceAs (Mono (SSet.Subcomplex.homOfLE (orderedNerveSubcomplex_mono h)))


@[simp]
theorem orderedInclusion_comp (h : K ≤ L) (h' : L ≤ Q) :
    orderedInclusion h ≫ orderedInclusion h' = orderedInclusion (h.trans h') := rfl


@[simp]
theorem orderedInclusion_refl : orderedInclusion (le_rfl : K ≤ K) = 𝟙 (orderedSimplicialSet K) := rfl

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/OrderedMaps.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricRealizationMap.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial Opposite
open Convexity.StdSimplex
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E)


theorem geometricVertexSum_mem_space {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    DifferentialGeometry.Simplex.vertexMap s.val.obj x ∈ K.space := by
  have hs : Finset.univ.image s.val.obj ∈ K.faces := s.prop
  have hh : DifferentialGeometry.Simplex.vertexMap s.val.obj x ∈
      convexHull ℝ (↑(Finset.univ.image s.val.obj) : Set E) := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      DifferentialGeometry.Simplex.vertexMap_mem_convexHull s.val.obj x
  exact Geometry.SimplicialComplex.convexHull_subset_space (K := K) hs hh


def geometricSimplexMap {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n) :
    C(coordinateSet ℝ (Fin (n.unop.len + 1)), K.space) where
  toFun x := ⟨DifferentialGeometry.Simplex.vertexMap s.val.obj x, geometricVertexSum_mem_space K s x⟩
  continuous_toFun := (DifferentialGeometry.Simplex.vertexMap s.val.obj).continuous.subtype_mk _


@[simp]
theorem geometricSimplexMap_apply {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    (geometricSimplexMap K s x : E) = ∑ i, x.val i • s.val.obj i := rfl


theorem geometricSimplexMap_naturality {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj m)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    geometricSimplexMap K ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).map f s) x =
      geometricSimplexMap K s (coordinateMap f.unop.toOrderHom x) := by
  apply Subtype.ext
  exact (DifferentialGeometry.Simplex.vertexMap_map s.val.obj f.unop.toOrderHom x).symm

def geometricSingularMap : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
    TopCat.toSSet.obj (TopCat.of K.space) where
  app n := ↾fun s => (TopCat.toSSetObjEquiv (TopCat.of K.space) n).symm
    ((geometricSimplexMap K s).comp
      (toContinuousMap (coordinateHomeomorph ℝ (Fin (n.unop.len + 1)))))
  naturality {m n} f := by
    ext s
    apply (TopCat.toSSetObjEquiv (TopCat.of K.space) n).injective
    apply ContinuousMap.ext
    intro x
    change geometricSimplexMap K
      ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).map f s)
        (coordinateEquiv ℝ _ x) =
      geometricSimplexMap K s (coordinateEquiv ℝ _ (map f.unop.toOrderHom x))
    rw [coordinateEquiv_map]
    exact geometricSimplexMap_naturality K f s (coordinateEquiv ℝ _ x)

def geometricRealizationMap :
    SSet.toTop.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ⟶ TopCat.of K.space :=
  (sSetTopAdj.homEquiv _ _).symm (geometricSingularMap K)

theorem geometricRealizationMap_unit :
    sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ≫
      TopCat.toSSet.map (geometricRealizationMap K) = geometricSingularMap K :=
  (sSetTopAdj.homEquiv _ _).apply_symm_apply (geometricSingularMap K)

theorem geometricRealizationMap_unit_apply {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (t : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    geometricRealizationMap K
      ((TopCat.toSSetObjEquiv _ n)
        ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s)
          ((coordinateHomeomorph ℝ _).symm t)) =
      geometricSimplexMap K s t := by
  have hh := congrArg (fun f : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
      TopCat.toSSet.obj (TopCat.of K.space) => f.app n s) (geometricRealizationMap_unit K)
  have h := congrArg (fun f => TopCat.toSSetObjEquiv (TopCat.of K.space) n f
    ((coordinateHomeomorph ℝ _).symm t)) hh
  change geometricRealizationMap K
    ((TopCat.toSSetObjEquiv _ n)
      ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s)
        ((coordinateHomeomorph ℝ _).symm t)) = geometricSimplexMap K s
    ((coordinateHomeomorph ℝ _) ((coordinateHomeomorph ℝ _).symm t)) at h
  simpa only [Homeomorph.apply_symm_apply] using h

theorem geometricSimplexMap_injective {n : ℕ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).nonDegenerate n) :
    Function.Injective (geometricSimplexMap K s.val) := by
  have hs := ((orderedSimplicialSet_mem_nonDegenerate_iff K.toPreAbstractSimplicialComplex s.val).mp
    s.prop).injective
  let e : Fin (n + 1) ↪ (Finset.univ.image s.val.val.obj) :=
    ⟨fun i => ⟨s.val.val.obj i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩,
      fun _ _ h => hs (congrArg Subtype.val h)⟩
  have hv : AffineIndependent ℝ s.val.val.obj := (K.indep s.val.prop).comp_embedding e
  intro x y h
  exact DifferentialGeometry.Simplex.vertexMap_injective hv (congrArg Subtype.val h)

theorem geometricRealizationMap_surjective : Function.Surjective (geometricRealizationMap K) := by
  intro x
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop
  let n := s.card - 1
  have hn : s.card = n + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs))).symm
  let a := orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn
  have hrange : Set.range a.val.val.obj = (s : Set E) := by
    rw [← vertices_orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn]
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  have hx' : x.val ∈ Set.range (DifferentialGeometry.Simplex.vertexMap a.val.val.obj) := by
    rw [DifferentialGeometry.Simplex.range_vertexMap, hrange]
    exact hx
  obtain ⟨t, ht⟩ := hx'
  refine ⟨(TopCat.toSSetObjEquiv _ (op ⦋n⦌))
    ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app _ a.val)
      ((coordinateHomeomorph ℝ _).symm t), ?_⟩
  exact (geometricRealizationMap_unit_apply K a.val t).trans (Subtype.ext ht)

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricRealizationMap.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricInclusion.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K L : Geometry.SimplicialComplex ℝ E}

omit [LinearOrder E] in
theorem geometricSpace_mono (h : K ≤ L) : K.space ⊆ L.space := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, h hs, hx⟩


def geometricInclusion (h : K ≤ L) : TopCat.of K.space ⟶ TopCat.of L.space :=
  TopCat.ofHom ⟨Set.inclusion (geometricSpace_mono h), continuous_subtype_val.subtype_mk _⟩

omit [LinearOrder E] in
@[simp]
theorem geometricInclusion_val (h : K ≤ L) (x : K.space) :
    (geometricInclusion h x : E) = x := rfl


@[reassoc]
theorem geometricSingularMap_inclusion (h : K ≤ L) :
    orderedInclusion h ≫ geometricSingularMap L =
      geometricSingularMap K ≫ TopCat.toSSet.map (geometricInclusion h) := by
  ext n s
  apply (TopCat.toSSetObjEquiv (TopCat.of L.space) n).injective
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

@[reassoc]
theorem geometricRealizationMap_inclusion (h : K ≤ L) :
    SSet.toTop.map (orderedInclusion h) ≫ geometricRealizationMap L =
      geometricRealizationMap K ≫ geometricInclusion h := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_naturality_right]
  simp only [geometricRealizationMap, Equiv.apply_symm_apply]
  exact geometricSingularMap_inclusion h

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricInclusion.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/VertexHomeomorphism.lean ======
section


set_option autoImplicit false
noncomputable section
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]


def vertexMapToHull (v : ι → E) : C(coordinateSet ℝ ι, convexHull ℝ (Set.range v)) where
  toFun x := ⟨vertexMap v x, vertexMap_mem_convexHull v x⟩
  continuous_toFun := (vertexMap v).continuous.subtype_mk _


theorem vertexMapToHull_surjective (v : ι → E) : Function.Surjective (vertexMapToHull v) := by
  intro x
  have hx : x.val ∈ Set.range (vertexMap v) := (range_vertexMap v).symm ▸ x.prop
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩

def vertexHomeomorphism {v : ι → E} (hv : AffineIndependent ℝ v) :
    coordinateSet ℝ ι ≃ₜ convexHull ℝ (Set.range v) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (vertexMapToHull v)
    ⟨fun _ _ h => vertexMap_injective hv (congrArg Subtype.val h), vertexMapToHull_surjective v⟩)
    (vertexMapToHull v).continuous


@[simp]
theorem vertexHomeomorphism_apply {v : ι → E} (hv : AffineIndependent ℝ v)
    (x : coordinateSet ℝ ι) : (vertexHomeomorphism hv x : E) = ∑ i, x.val i • v i := rfl

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/VertexHomeomorphism.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/VertexFaces.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Finset
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertexMap_mem_convexHull_image_iff {v : ι → E} (hv : AffineIndependent ℝ v)
    (s : Set ι) (x : coordinateSet ℝ ι) :
    vertexMap v x ∈ convexHull ℝ (v '' s) ↔ ∀ i ∉ s, x.val i = 0 := by
  classical
  constructor
  · intro hx i hi
    apply hv.eq_zero_of_affineCombination_mem_affineSpan x.prop.2 (s := s)
      (i := i) _ (mem_univ i) hi
    rw [Finset.affineCombination_eq_linear_combination _ _ _ x.prop.2]
    exact convexHull_subset_affineSpan (v '' s) hx
  · intro hx
    have hs : ∑ i ∈ univ.filter (· ∈ s), x.val i = 1 := by
      rw [sum_subset (filter_subset _ _) (fun i _ hi => hx i (by simpa using hi))]
      exact x.prop.2
    have he : ∑ i ∈ univ.filter (· ∈ s), x.val i • v i = vertexMap v x := by
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      rw [hx i (by simpa using hi), zero_smul]
    rw [← he]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => x.prop.1 i) hs
      (fun i hi => subset_convexHull ℝ _ ⟨i, (mem_filter.mp hi).2, rfl⟩)


theorem vertexMap_mem_proper_face_iff {v : ι → E} (hv : AffineIndependent ℝ v)
    (x : coordinateSet ℝ ι) :
    (∃ s : Finset ι, s ≠ Finset.univ ∧ vertexMap v x ∈ convexHull ℝ (v '' (s : Set ι))) ↔
      x ∈ boundary ι := by
  classical
  constructor
  · rintro ⟨s, hs, hx⟩
    have he : ∃ i, i ∉ s := by
      by_contra h
      push Not at h
      exact hs (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨i, hi⟩ := he
    exact ⟨i, (vertexMap_mem_convexHull_image_iff hv (s : Set ι) x).mp hx i hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨Finset.univ.erase i, ?_, ?_⟩
    · exact (erase_ssubset (mem_univ i)).ne
    · apply (vertexMap_mem_convexHull_image_iff hv _ x).mpr
      intro j hj
      have hji : j = i := by simpa using hj
      simpa only [hji] using hi

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/VertexFaces.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricFaceBoundary.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Finset
open Convexity.StdSimplex

namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem image_face_inter (t : Finset E) :
    (fun i : s => (i : E)) '' {i | (i : E) ∈ t} = (s : Set E) ∩ t := by
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.prop, hi⟩
  · rintro ⟨has, hat⟩
    exact ⟨⟨a, has⟩, hat, rfl⟩

theorem vertexMap_mem_geometricFaceCostar_iff (hs : s ∈ K.faces) (x : coordinateSet ℝ s) :
    DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E)) x ∈ (geometricFaceCostar K s).space ↔
      x ∈ DifferentialGeometry.Simplex.boundary s := by
  classical
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hxs : DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E)) x ∈ convexHull ℝ (s : Set E) := by
      have hr : Set.range (fun i : s => (i : E)) = (s : Set E) := by
        ext a
        simp
      rw [← hr]
      exact DifferentialGeometry.Simplex.vertexMap_mem_convexHull (fun i : s => (i : E)) x
    have hinter := K.inter_subset_convexHull hs ht.1 ⟨hxs, hxt⟩
    rw [← image_face_inter (s := s) t] at hinter
    have hw := (DifferentialGeometry.Simplex.vertexMap_mem_convexHull_image_iff (K.indep hs) _ x).mp hinter
    have hnt : ∃ a ∈ s, a ∉ t := Finset.not_subset.mp ht.2
    obtain ⟨a, has, hat⟩ := hnt
    exact ⟨⟨a, has⟩, hw ⟨a, has⟩ hat⟩
  · rintro ⟨i, hi⟩
    have hw : ∀ j : s, (j : E) ∉ s.erase i.val → x.val j = 0 := by
      intro j hj
      have hji : j = i := by
        apply Subtype.ext
        simpa only [mem_erase, j.prop, and_true, not_not] using hj
      simpa only [hji] using hi
    have hh := (DifferentialGeometry.Simplex.vertexMap_mem_convexHull_image_iff (K.indep hs)
      {j : s | (j : E) ∈ s.erase i.val} x).mpr hw
    rw [image_face_inter] at hh
    rw [Set.inter_eq_right.mpr (show (s.erase i.val : Set E) ⊆ s from erase_subset _ _)] at hh
    have hne : (s.erase i.val).Nonempty := by
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hh⟩)
    apply Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.erase i.val, ⟨K.down_closed hs (erase_subset _ _) hne, ?_⟩, hh⟩
    intro hsub
    exact notMem_erase i.val s (hsub i.prop)

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricFaceBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricFaceHomeomorphism.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Finset
open Convexity.StdSimplex

namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}


def geometricFaceHomeomorphism (hs : s ∈ K.faces) :
    coordinateSet ℝ s ≃ₜ convexHull ℝ (s : Set E) :=
  (DifferentialGeometry.Simplex.vertexHomeomorphism (K.indep hs)).trans
    (Homeomorph.setCongr (by congr 1; ext a; simp))


@[simp]
theorem geometricFaceHomeomorphism_apply (hs : s ∈ K.faces) (x : coordinateSet ℝ s) :
    (geometricFaceHomeomorphism K hs x : E) =
      DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E)) x := rfl


def geometricFaceBoundaryMap (hs : s ∈ K.faces) :
    C(DifferentialGeometry.Simplex.boundary s,
      ↥(convexHull ℝ (s : Set E) ∩ (geometricFaceCostar K s).space)) where
  toFun x := ⟨(geometricFaceHomeomorphism K hs x.val).val,
    (geometricFaceHomeomorphism K hs x.val).prop,
    (vertexMap_mem_geometricFaceCostar_iff K hs x.val).mpr x.prop⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((geometricFaceHomeomorphism K hs).continuous.comp continuous_subtype_val)).subtype_mk _


theorem geometricFaceBoundaryMap_bijective (hs : s ∈ K.faces) :
    Function.Bijective (geometricFaceBoundaryMap K hs) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply (geometricFaceHomeomorphism K hs).injective
    have he : (geometricFaceBoundaryMap K hs x : E) = (geometricFaceBoundaryMap K hs y : E) :=
      congrArg Subtype.val h
    exact Subtype.ext he
  · intro y
    let x := (geometricFaceHomeomorphism K hs).symm ⟨y.val, y.prop.1⟩
    have he : DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E)) x = y.val :=
      congrArg Subtype.val ((geometricFaceHomeomorphism K hs).apply_symm_apply ⟨y.val, y.prop.1⟩)
    have hx : x ∈ DifferentialGeometry.Simplex.boundary s :=
      (vertexMap_mem_geometricFaceCostar_iff K hs x).mp (he.symm ▸ y.prop.2)
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩


def geometricFaceBoundaryHomeomorphism (hs : s ∈ K.faces) :
    DifferentialGeometry.Simplex.boundary s ≃ₜ
      ↥(convexHull ℝ (s : Set E) ∩ (geometricFaceCostar K s).space) := by
  let : CompactSpace (DifferentialGeometry.Simplex.boundary s) :=
    isCompact_iff_compactSpace.mp DifferentialGeometry.Simplex.isClosed_boundary.isCompact
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (geometricFaceBoundaryMap K hs) (geometricFaceBoundaryMap_bijective K hs))
    (geometricFaceBoundaryMap K hs).continuous


@[simp]
theorem geometricFaceBoundaryHomeomorphism_val (hs : s ∈ K.faces)
    (x : DifferentialGeometry.Simplex.boundary s) :
    (geometricFaceBoundaryHomeomorphism K hs x : E) =
      (geometricFaceHomeomorphism K hs x.val : E) := rfl

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricFaceHomeomorphism.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/OrderedCellAttachment.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι]


@[reassoc (attr := simp)]
theorem orderedInclusion_ι {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    orderedInclusion h ≫ (orderedNerveSubcomplex L).ι =
      (orderedNerveSubcomplex K).ι := rfl

variable (K : PreAbstractSimplicialComplex ι) (s : Finset ι) (hs : s ∈ K)
  {n : ℕ} (hn : s.card = n + 1)

theorem orderedFace_subcomplex_le_iff {m : SimplexCategoryᵒᵖ}
    (x : (orderedSimplicialSet K).obj m) :
    Subfunctor.ofSection (orderedSimplexOfFace K s hs hn).val ≤ Subfunctor.ofSection x ↔
      s ⊆ Finset.univ.image x.val.obj := by
  rw [Subfunctor.ofSection_le_iff, Subfunctor.ofSection_obj]
  constructor
  · rintro ⟨f, hf⟩ a ha
    have ha' : a ∈ Finset.univ.image (orderedSimplexOfFace K s hs hn).val.val.obj := by
      simpa only [vertices_orderedSimplexOfFace] using ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha'
    refine Finset.mem_image.mpr ⟨f.unop.toOrderHom i, Finset.mem_univ _, ?_⟩
    have hv := congrArg (fun y ↦ y.val.obj i) hf
    exact hv.trans hi
  · intro hsub
    have hpre (i : Fin (n + 1)) : ∃ j : Fin (m.unop.len + 1),
        x.val.obj j = (s.orderEmbOfFin hn) i := by
      have hi : (s.orderEmbOfFin hn) i ∈ s := by
        have hi' : (s.orderEmbOfFin hn) i ∈ Finset.univ.image (s.orderEmbOfFin hn) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        simpa only [Finset.image_orderEmbOfFin_univ] using hi'
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub hi)
      exact ⟨j, hj⟩
    let f : Fin (n + 1) → Fin (m.unop.len + 1) := fun i ↦ (hpre i).choose
    have hf (i : Fin (n + 1)) : x.val.obj (f i) = (s.orderEmbOfFin hn) i :=
      (hpre i).choose_spec
    have hfmono : StrictMono f := by
      intro i j hij
      by_contra h
      have hji := x.val.monotone (le_of_not_gt h)
      rw [hf, hf] at hji
      exact ((s.orderEmbOfFin hn).strictMono hij).not_ge hji
    let φ : ⦋n⦌ ⟶ m.unop := SimplexCategory.Hom.mk ⟨f, hfmono.monotone⟩
    refine ⟨φ.op, ?_⟩
    apply Subtype.ext
    apply nerve.ext_of_isThin
    funext i
    exact hf i

def orderedFaceN : (orderedSimplicialSet K).N :=
  _root_.SSet.N.mk (orderedSimplexOfFace K s hs hn).val (orderedSimplexOfFace K s hs hn).prop


@[simp]
theorem orderedFaceN_dim : (orderedFaceN K s hs hn).dim = n := rfl

theorem orderedFaceN_le_iff (t : (orderedSimplicialSet K).N) :
    orderedFaceN K s hs hn ≤ t ↔ s ⊆ Finset.univ.image t.simplex.val.obj :=
  orderedFace_subcomplex_le_iff K s hs hn t.simplex


theorem isMax_orderedFaceN (hmax : IsMax (⟨s, hs⟩ : K.faces)) :
    IsMax (orderedFaceN K s hs hn) := by
  intro t hst
  have hst' := (orderedFaceN_le_iff K s hs hn t).mp hst
  have hts' : Finset.univ.image t.simplex.val.obj ⊆ s :=
    hmax (show (⟨s, hs⟩ : K.faces) ≤ ⟨_, t.simplex.prop⟩ from hst')
  let a : (orderedSimplicialSet K).nonDegenerate t.dim := ⟨t.simplex, t.nonDegenerate⟩
  have he := congrArg Subtype.val ((orderedNondegenerateFaceEquiv K t.dim).left_inv a)
  change (orderedSimplexOfFace K (Finset.univ.image t.simplex.val.obj) t.simplex.prop
    (card_vertices_nondegenerate K a)).val = t.simplex at he
  change Subfunctor.ofSection t.simplex ≤
    Subfunctor.ofSection (orderedSimplexOfFace K s hs hn).val
  rw [← he]
  apply (orderedFace_subcomplex_le_iff K _ t.simplex.prop
    (card_vertices_nondegenerate K a) (orderedSimplexOfFace K s hs hn).val).mpr
  simpa only [vertices_orderedSimplexOfFace] using hts'

theorem mem_orderedFaceN_costar_iff {m : SimplexCategoryᵒᵖ}
    (x : (orderedSimplicialSet K).obj m) :
    x ∈ (DifferentialGeometry.SSet.costar (orderedFaceN K s hs hn)).obj m ↔
      ¬s ⊆ Finset.univ.image x.val.obj :=
  not_congr (orderedFace_subcomplex_le_iff K s hs hn x)

def orderedFaceCostarIso :
    orderedSimplicialSet (faceCostar K s) ≅ DifferentialGeometry.SSet.costar (orderedFaceN K s hs hn) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso {
    toFun := fun x ↦ ⟨⟨x.val, x.prop.1⟩,
      (mem_orderedFaceN_costar_iff K s hs hn _).mpr x.prop.2⟩
    invFun := fun x ↦ ⟨x.val.val, x.val.prop,
      (mem_orderedFaceN_costar_iff K s hs hn x.val).mp x.prop⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)


@[reassoc (attr := simp)]
theorem orderedFaceCostarIso_hom_inclusion :
    (orderedFaceCostarIso K s hs hn).hom ≫ (DifferentialGeometry.SSet.costar (orderedFaceN K s hs hn)).ι =
      orderedInclusion (faceCostar_le K s) := rfl

def orderedFaceCellMap : (Δ[n] : _root_.SSet.{u}) ⟶ orderedSimplicialSet K :=
  DifferentialGeometry.SSet.nondegenerateCellMap (orderedFaceN K s hs hn)

theorem orderedFaceCellMap_app {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ((orderedFaceCellMap K s hs hn).app (op ⦋m⦌)
      (_root_.SSet.stdSimplex.objEquiv.symm f)).val.obj =
        fun i ↦ (s.orderEmbOfFin hn) (f.toOrderHom i) := rfl


def orderedFaceAttachingMap : (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶
    orderedSimplicialSet (faceCostar K s) :=
  DifferentialGeometry.SSet.costarAttachingMap (orderedFaceN K s hs hn) ≫ (orderedFaceCostarIso K s hs hn).inv

@[reassoc (attr := simp)]
theorem orderedFaceAttachingMap_inclusion :
    orderedFaceAttachingMap K s hs hn ≫ orderedInclusion (faceCostar_le K s) =
      (_root_.SSet.boundary n).ι ≫ orderedFaceCellMap K s hs hn := by
  ext x
  rfl

theorem orderedFaceAttachment_isPushout (hmax : IsMax (⟨s, hs⟩ : K.faces)) :
    IsPushout (_root_.SSet.boundary n).ι (orderedFaceAttachingMap K s hs hn)
      (orderedFaceCellMap K s hs hn) (orderedInclusion (faceCostar_le K s)) := by
  apply (DifferentialGeometry.SSet.costar_cell_isPushout (orderedFaceN K s hs hn)
    (isMax_orderedFaceN K s hs hn hmax)).of_iso'
    (Iso.refl _) (Iso.refl _) (orderedFaceCostarIso K s hs hn) (Iso.refl _)
  · change (𝟙 (_root_.SSet.boundary n : _root_.SSet)) ≫ (_root_.SSet.boundary n).ι =
      (_root_.SSet.boundary n).ι ≫ (𝟙 (Δ[n] : _root_.SSet))
    simp
  · ext x
    rfl
  · ext x
    rfl
  · simp

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/OrderedCellAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/OrderedGeometricCell.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial Opposite
open Convexity.StdSimplex (coordinateHomeomorph)

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) (hs : s ∈ K.faces)
  {n : ℕ} (hn : s.card = n + 1)

def orderedFaceRealizationHomeomorph :
    SSet.toTop.obj (Δ[n] : SSet.{u}) ≃ₜ convexHull ℝ (s : Set E) :=
  (SimplexCategory.toTopHomeo ⦋n⦌).trans
    ((coordinateHomeomorph ℝ (Fin (n + 1))).trans
      ((DifferentialGeometry.Simplex.reindexHomeomorph (s.orderIsoOfFin hn).toEquiv).trans
        (geometricFaceHomeomorphism K hs)))


@[simp]
theorem orderedFaceRealizationHomeomorph_apply (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    (orderedFaceRealizationHomeomorph K s hs hn x : E) =
      ∑ i, (SimplexCategory.toTopHomeo ⦋n⦌ x).weights i • (s.orderEmbOfFin hn) i := by
  exact DifferentialGeometry.Simplex.vertexMap_reindex (s.orderIsoOfFin hn).toEquiv
    (fun i : s ↦ (i : E))
    (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo ⦋n⦌ x))

theorem orderedFaceCellMap_geometricRealizationMap_apply
    (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    geometricRealizationMap K
        (SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) =
      geometricSimplexMap K
        (orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn).val
        (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo ⦋n⦌ x)) := by
  let a := (orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn).val
  have hu : (TopCat.toSSetObjEquiv _ (op ⦋n⦌))
      ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app _ a)
        (SimplexCategory.toTopHomeo ⦋n⦌ x) =
      SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x := by
    change (((sSetTopAdj.unit.app
      (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app (op ⦋n⦌) a).down).hom
        (ULift.up (SimplexCategory.toTopHomeo ⦋n⦌ x)) = _
    rw [sSetTopAdj_unit_app_app_down]
    change SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn)
      ((SimplexCategory.toTopHomeo ⦋n⦌).symm (SimplexCategory.toTopHomeo ⦋n⦌ x)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← hu]
  simpa only [Homeomorph.symm_apply_apply] using
    geometricRealizationMap_unit_apply K a
      (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo ⦋n⦌ x))

@[reassoc]
theorem orderedFaceCellMap_geometricRealizationMap :
    SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) ≫
        geometricRealizationMap K =
      (TopCat.isoOfHomeo (orderedFaceRealizationHomeomorph K s hs hn)).hom ≫
        DifferentialGeometry.TopCat.subspaceInclusion
          (Geometry.SimplicialComplex.convexHull_subset_space hs) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change (geometricRealizationMap K
    (SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) : E) =
      (orderedFaceRealizationHomeomorph K s hs hn x : E)
  rw [orderedFaceCellMap_geometricRealizationMap_apply,
    orderedFaceRealizationHomeomorph_apply]
  rfl

theorem orderedFaceRealizationHomeomorph_mem_costar_iff
    (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    (orderedFaceRealizationHomeomorph K s hs hn x : E) ∈ (geometricFaceCostar K s).space ↔
      coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo ⦋n⦌ x) ∈
        DifferentialGeometry.Simplex.boundary (Fin (n + 1)) := by
  change DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ (i : E))
    (DifferentialGeometry.Simplex.reindexHomeomorph (s.orderIsoOfFin hn).toEquiv
      (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo ⦋n⦌ x))) ∈
        (geometricFaceCostar K s).space ↔ _
  rw [vertexMap_mem_geometricFaceCostar_iff K hs,
    DifferentialGeometry.Simplex.reindexHomeomorph_mem_boundary]

theorem orderedFaceRealizationHomeomorph_mem_costar_iff_mem_boundary_range
    (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    (orderedFaceRealizationHomeomorph K s hs hn x : E) ∈ (geometricFaceCostar K s).space ↔
      x ∈ Set.range (SSet.toTop.map (SSet.boundary n).ι) := by
  rw [orderedFaceRealizationHomeomorph_mem_costar_iff]
  have hr := DifferentialGeometry.SSet.range_toTopHomeo_boundary.{u} n
  constructor
  · intro hx
    have hx' : SimplexCategory.toTopHomeo ⦋n⦌ x ∈ Set.range
        (fun y : SSet.toTop.obj (SSet.boundary n : SSet.{u}) ↦
          SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTop.map (SSet.boundary n).ι y)) := by
      rw [hr]
      exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, (SimplexCategory.toTopHomeo ⦋n⦌).injective hy⟩
  · rintro ⟨y, rfl⟩
    have hx : SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTop.map (SSet.boundary n).ι y) ∈
        Set.range (fun y : SSet.toTop.obj (SSet.boundary n : SSet.{u}) ↦
          SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTop.map (SSet.boundary n).ι y)) := ⟨y, rfl⟩
    rwa [hr] at hx

theorem orderedFaceCellMap_geometricRealizationMap_mem_costar_iff
    (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    (geometricRealizationMap K
      (SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) : E) ∈
        (geometricFaceCostar K s).space ↔
      x ∈ Set.range (SSet.toTop.map (SSet.boundary n).ι) := by
  have he := congrArg Subtype.val
    (ConcreteCategory.congr_hom (orderedFaceCellMap_geometricRealizationMap K s hs hn) x)
  change (geometricRealizationMap K
    (SSet.toTop.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) : E) =
      (orderedFaceRealizationHomeomorph K s hs hn x : E) at he
  rw [he]
  exact orderedFaceRealizationHomeomorph_mem_costar_iff_mem_boundary_range K s hs hn x

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/OrderedGeometricCell.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricRealizationHomeomorphism.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]

theorem geometricRealizationMap_injective (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Function.Injective (geometricRealizationMap K) := by
  apply finite_geometricFace_induction
    (fun L : Geometry.SimplicialComplex ℝ E => Function.Injective (geometricRealizationMap L)) ?_ ?_ K
  · intro L hL
    let : IsEmpty (SSet.toTop.obj (orderedSimplicialSet L.toPreAbstractSimplicialComplex)) :=
      isEmpty_orderedRealization _ hL
    exact Function.injective_of_subsingleton _
  · intro L _ s hs hOld
    let n := s.card - 1
    have hn : s.card = n + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr (L.nonempty_of_mem_faces hs.1))).symm
    have hmax : IsMax (⟨s, hs.1⟩ : L.faces) := by
      intro t ht
      exact (hs.2 t.prop ht).symm.le
    have hP := (orderedFaceAttachment_isPushout L.toPreAbstractSimplicialComplex s hs.1 hn hmax).map
      SSet.toTop
    apply DifferentialGeometry.TopCat.Pushout.injective_of_cell_overlap hP (geometricRealizationMap L)
    · intro x y hxy
      apply (orderedFaceRealizationHomeomorph L s hs.1 hn).injective
      apply Subtype.ext
      have he (z : SSet.toTop.obj (Δ[n] : SSet.{u})) :=
        congrArg Subtype.val (ConcreteCategory.congr_hom
          (orderedFaceCellMap_geometricRealizationMap L s hs.1 hn) z)
      exact (he x).symm.trans ((congrArg Subtype.val hxy).trans (he y))
    · intro x y hxy
      apply hOld
      apply Subtype.ext
      have he (z : SSet.toTop.obj
          (orderedSimplicialSet (geometricFaceCostar L s).toPreAbstractSimplicialComplex)) :=
        congrArg Subtype.val (ConcreteCategory.congr_hom
          (geometricRealizationMap_inclusion (geometricFaceCostar_le L s)) z)
      exact (he x).symm.trans ((congrArg Subtype.val hxy).trans (he y))
    · intro x y hxy
      apply (orderedFaceCellMap_geometricRealizationMap_mem_costar_iff L s hs.1 hn x).mp
      have he := congrArg Subtype.val (ConcreteCategory.congr_hom
        (geometricRealizationMap_inclusion (geometricFaceCostar_le L s)) y)
      have hval := (congrArg Subtype.val hxy).trans he
      exact hval.symm ▸ (geometricRealizationMap (geometricFaceCostar L s) y).prop

def geometricRealizationHomeomorphism (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    SSet.toTop.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ≃ₜ K.space :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (geometricRealizationMap K)
      ⟨geometricRealizationMap_injective K, geometricRealizationMap_surjective K⟩)
    (geometricRealizationMap K).hom.continuous


@[simp]
theorem geometricRealizationHomeomorphism_apply (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (x : SSet.toTop.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex)) :
    geometricRealizationHomeomorphism K x = geometricRealizationMap K x := rfl

@[reassoc]
theorem geometricRealizationHomeomorphism_inclusion
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces] (h : K ≤ L) :
    SSet.toTop.map (orderedInclusion h) ≫
        (TopCat.isoOfHomeo (geometricRealizationHomeomorphism L)).hom =
      (TopCat.isoOfHomeo (geometricRealizationHomeomorphism K)).hom ≫ geometricInclusion h :=
  geometricRealizationMap_inclusion h

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricRealizationHomeomorphism.lean ======
