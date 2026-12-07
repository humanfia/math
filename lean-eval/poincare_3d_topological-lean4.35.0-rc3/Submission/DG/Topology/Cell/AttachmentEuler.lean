-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/BoundaryEuler.lean, DifferentialGeometry/Topology/Simplex/AttachmentEuler.lean, DifferentialGeometry/Topology/Category/TopCat/Adjunction.lean, DifferentialGeometry/Topology/Cell/AttachmentEuler.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.SimplicialSet.RealizationEulerCharacteristic
import Submission.DG.Topology.SimplicialComplex.Simplex
import Submission.DG.Topology.Homology.Algebra.FiniteTypeMap
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.Cell.Coordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/BoundaryEuler.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
namespace DifferentialGeometry.Simplex
open DifferentialGeometry.Topology.SimplicialComplex

private def boundaryRealizationCoordinates (n : ℕ) :
    _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet) ≃ₜ boundary (Fin (n + 1)) :=
  (DifferentialGeometry.SSet.boundaryRealizationHomeomorph n).trans
    ((Homeomorph.ulift.trans (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1)))).subtype
      (fun _ => Iff.rfl))


theorem finiteHomologyType_boundary (k : Type) [Field k] (n : ℕ) :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of (boundary (Fin (n + 1)))) :=
  (DifferentialGeometry.Homology.finiteHomologyType_iff_of_homeomorph k (boundaryRealizationCoordinates n)).mp
    (DifferentialGeometry.SSet.finiteHomologyType_realization k (_root_.SSet.boundary n : _root_.SSet))

private def boundaryNondegenerateEquiv {n d : ℕ} (hd : d < n) :
    (_root_.SSet.boundary n : _root_.SSet).nonDegenerate d ≃
      (Δ[n] : _root_.SSet).nonDegenerate d where
  toFun x := ⟨x.val.val, ((_root_.SSet.boundary n).mem_nonDegenerate_iff x.val).mp x.prop⟩
  invFun x := ⟨⟨x.val, by rw [_root_.SSet.boundary_obj_eq_univ d n hd]; trivial⟩,
    ((_root_.SSet.boundary n).mem_nonDegenerate_iff _).mpr x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem boundary_count {n d : ℕ} (hd : d < n) :
    Nat.card ((_root_.SSet.boundary n : _root_.SSet).nonDegenerate d) =
      (facesOfCard (boundarySimplex (Finset.univ : Finset (Fin (n + 1)))) (d + 1)).card := by
  rw [Nat.card_congr (boundaryNondegenerateEquiv hd),
    Nat.card_congr _root_.SSet.stdSimplex.nonDegenerateEquiv', Nat.card_eq_fintype_card]
  rw [card_facesOfCard_boundarySimplex_of_lt _ (d + 1) (by omega) (by simpa)]
  simp only [Finset.card_univ, Fintype.card_fin]
  simp


theorem eulerChar_boundary (k : Type) [Field k] (n : ℕ) :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of (boundary (Fin (n + 1)))) = 1 - (-1 : ℤ)^n := by
  rw [← DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph k (boundaryRealizationCoordinates n),
    DifferentialGeometry.SSet.eulerChar_realization_eq_sum_card_nonDegenerate k _ n]
  have hd : ∀ s ∈ boundarySimplex (Finset.univ : Finset (Fin (n + 1))), s.card ≤ n := by
    intro s hs
    have := Finset.card_lt_card hs.2
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have he := faceEulerChar_eq_sum (boundarySimplex (Finset.univ : Finset (Fin (n + 1)))) n hd
  have hχ := faceEulerChar_boundarySimplex (Finset.univ_nonempty (α := Fin (n + 1)))
  rw [he] at hχ
  simp only [Finset.card_univ, Fintype.card_fin, pow_succ] at hχ
  rw [Finset.sum_range_succ', facesOfCard_zero, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hχ
  convert hχ using 1
  · apply Finset.sum_congr rfl
    intro d hd
    rw [boundary_count (Finset.mem_range.mp hd), pow_succ]
    ring
  · ring

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/BoundaryEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/AttachmentEuler.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex.Attachment
variable (k : Type) [Field k] {n : ℕ} {X P : TopCat.{0}}
  {g : TopCat.of (boundary (Fin (n + 1))) ⟶ X}
  {r : TopCat.of (coordinateSet ℝ (Fin (n + 1))) ⟶ P} {b : X ⟶ P}
  (h : IsPushout boundaryι g r b)
include h

private theorem finite_euler_of_attachment
    (hX : DifferentialGeometry.Homology.finiteHomologyType k X) :
    DifferentialGeometry.Homology.finiteHomologyType k P ∧
      DifferentialGeometry.Homology.eulerChar k P = DifferentialGeometry.Homology.eulerChar k X + (-1 : ℤ)^n := by
  let D := TopCat.of (coordinateSet ℝ (Fin (n + 1)))
  let B := boundary (Fin (n + 1))
  let s : Set P := Set.range b
  let R := ModuleCat.of k k
  have hB := finiteHomologyType_boundary k n
  let : ContractibleSpace D := (convex_coordinateSet ℝ (Fin (n + 1))).contractibleSpace
    ⟨coordinateBarycenter, coordinateBarycenter.prop⟩
  have hD : DifferentialGeometry.Homology.finiteHomologyType k D :=
    DifferentialGeometry.Homology.finiteHomologyType_of_contractible k
  let e : X ≃ₜ TopCat.of s := (DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr h
    isClosedEmbedding_boundaryι).isEmbedding.toHomeomorph
  have hs : DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of s) := (DifferentialGeometry.Homology.finiteHomologyType_iff_of_homeomorph k e).mp hX
  have hCell := DifferentialGeometry.Homology.finiteHomologyType_relativeChainComplex D B k hB hD
  let q := cellRelativeChainMap R h
  have : QuasiIso q := quasiIso_cellRelativeChainMap R h
  have hRel : DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (DifferentialGeometry.Homology.relativeChainComplex P s R) :=
    (DifferentialGeometry.HomologicalComplex.finiteHomologyType_iff_of_quasiIso q).mp hCell
  have hP : DifferentialGeometry.Homology.finiteHomologyType k P :=
    DifferentialGeometry.HomologicalComplex.finiteHomologyType_middle
      (DifferentialGeometry.Homology.relativeShortComplex P s R)
      (DifferentialGeometry.Homology.relativeShortExact P s R) hs hRel
  have he := DifferentialGeometry.HomologicalComplex.homologyEulerChar_eq_of_quasiIso q
  change DifferentialGeometry.Homology.relativeEulerChar D B k = DifferentialGeometry.Homology.relativeEulerChar P s k at he
  rw [DifferentialGeometry.Homology.relativeEulerChar_eq_sub D B k hB hD,
    DifferentialGeometry.Homology.relativeEulerChar_eq_sub P s k hs hP] at he
  have hDχ : DifferentialGeometry.Homology.eulerChar k D = 1 := DifferentialGeometry.Homology.eulerChar_of_contractible k
  have hsχ := DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph k e
  have hBχ := eulerChar_boundary k n
  exact ⟨hP, by change DifferentialGeometry.Homology.eulerChar k (TopCat.of B) = _ at hBχ; omega⟩


theorem finiteHomologyType_of_attachment (hX : DifferentialGeometry.Homology.finiteHomologyType k X) :
    DifferentialGeometry.Homology.finiteHomologyType k P :=
  (finite_euler_of_attachment k h hX).1


theorem eulerChar_attachment (hX : DifferentialGeometry.Homology.finiteHomologyType k X) :
    DifferentialGeometry.Homology.eulerChar k P = DifferentialGeometry.Homology.eulerChar k X + (-1 : ℤ)^n :=
  (finite_euler_of_attachment k h hX).2

end DifferentialGeometry.Simplex.Attachment
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/AttachmentEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/Category/TopCat/Adjunction.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace DifferentialGeometry.TopCat.Adjunction
universe u
variable {A B X : TopCat.{u}} (i : A ⟶ B) (φ : A ⟶ X)


def cellMap : B ⟶ TopCat.of (AdjunctionSpace i φ) :=
  TopCat.ofHom ⟨adjunctionCell i φ, continuous_adjunctionCell i φ⟩


def lowerMap : X ⟶ TopCat.of (AdjunctionSpace i φ) :=
  TopCat.ofHom ⟨adjunctionLower (i := i) φ, continuous_adjunctionLower i φ⟩


theorem isPushout : IsPushout i φ (cellMap i φ) (lowerMap i φ) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · ext a
    exact adjunction_coherence i φ a
  · apply PushoutCocone.isColimitAux'
    intro s
    let f : B ⊕ X → s.pt := Sum.elim s.inl s.inr
    have hr : ∀ a b : B ⊕ X, adjunctionRel i φ a b → f a = f b := by
      rintro a b ⟨x, h | h⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ConcreteCategory.congr_hom s.condition x
      · rcases h with ⟨rfl, rfl⟩
        exact (ConcreteCategory.congr_hom s.condition x).symm
    let l : TopCat.of (AdjunctionSpace i φ) ⟶ s.pt := TopCat.ofHom
      ⟨Quot.lift f hr, continuous_adjunction_lift i φ hr
        (s.inl.hom.continuous.sumElim s.inr.hom.continuous)⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · ext x
      rfl
    · ext x
      rfl
    · intro m hm hb
      ext q
      induction q using Quot.inductionOn with
      | h v =>
        cases v with
        | inl v => exact ConcreteCategory.congr_hom hm v
        | inr v => exact ConcreteCategory.congr_hom hb v

end DifferentialGeometry.TopCat.Adjunction
end
end
-- ====== end DifferentialGeometry/Topology/Category/TopCat/Adjunction.lean ======

-- ====== begin DifferentialGeometry/Topology/Cell/AttachmentEuler.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open Convexity.StdSimplex

namespace DifferentialGeometry.Cell
variable {X : TopCat.{0}} (n : ℕ) (φ : C(CellBoundary n, X))


def boundaryInclusion : TopCat.of (CellBoundary n) ⟶ TopCat.of (ClosedCell n) :=
  TopCat.ofHom ⟨cellBoundaryInclusion n, continuous_cellBoundaryInclusion n⟩


def simplexAttachingMap : TopCat.of (DifferentialGeometry.Simplex.boundary (Fin (n + 1))) ⟶ X :=
  (TopCat.isoOfHomeo (stdSimplexCellBoundaryHomeomorph n)).hom ≫ TopCat.ofHom φ


def simplexCellMap : TopCat.of (coordinateSet ℝ (Fin (n + 1))) ⟶ TopCat.of (CellAdjunctionSpace n φ) :=
  (TopCat.isoOfHomeo (stdSimplexClosedCellHomeomorph n)).hom ≫
    DifferentialGeometry.TopCat.Adjunction.cellMap (boundaryInclusion n) (TopCat.ofHom φ)


theorem simplexAttachment_isPushout : IsPushout DifferentialGeometry.Simplex.Attachment.boundaryι
    (simplexAttachingMap n φ) (simplexCellMap n φ)
    (DifferentialGeometry.TopCat.Adjunction.lowerMap (boundaryInclusion n) (TopCat.ofHom φ)) := by
  apply (DifferentialGeometry.TopCat.Adjunction.isPushout (boundaryInclusion n) (TopCat.ofHom φ)).of_iso'
    (TopCat.isoOfHomeo (stdSimplexCellBoundaryHomeomorph n))
    (TopCat.isoOfHomeo (stdSimplexClosedCellHomeomorph n)) (Iso.refl _) (Iso.refl _)
  · ext x : 1
    exact stdSimplexCellBoundaryHomeomorph_inclusion n x
  · simp [simplexAttachingMap]
  · exact (Category.comp_id _).symm
  · simp


theorem finiteHomologyType_cellAdjunction (k : Type) [Field k]
    (hX : DifferentialGeometry.Homology.finiteHomologyType k X) :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of (CellAdjunctionSpace n φ)) :=
  DifferentialGeometry.Simplex.Attachment.finiteHomologyType_of_attachment k (simplexAttachment_isPushout n φ) hX


theorem eulerChar_cellAdjunction (k : Type) [Field k]
    (hX : DifferentialGeometry.Homology.finiteHomologyType k X) :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of (CellAdjunctionSpace n φ)) =
      DifferentialGeometry.Homology.eulerChar k X + (-1 : ℤ)^n :=
  DifferentialGeometry.Simplex.Attachment.eulerChar_attachment k (simplexAttachment_isPushout n φ) hX

end DifferentialGeometry.Cell
end
end
-- ====== end DifferentialGeometry/Topology/Cell/AttachmentEuler.lean ======
