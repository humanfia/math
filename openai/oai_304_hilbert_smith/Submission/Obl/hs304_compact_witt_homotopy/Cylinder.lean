import Mathlib
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_witt_homotopy

open Submission.Lib.HS304SheafWitt

noncomputable section

private theorem locallyClosed_euclideanModel (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Set E) (hs : IsLocallyClosed s) :
    ∃ (n : ℕ) (t : Set (EuclideanSpace ℝ (Fin n))),
      IsLocallyClosed t ∧ Nonempty (s ≃ₜ t) := by
  let n := Module.finrank ℝ E
  let e : E ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ((Module.finBasis ℝ E).equivFunL.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm).toHomeomorph
  refine ⟨n, e '' s, hs.image e.isInducing ?_, ⟨e.image s⟩⟩
  rw [e.surjective.range_eq]
  exact isClosed_univ.isLocallyClosed

/-- The interval, with its literal subtype topology, is a test space. -/
def intervalSpace : TestSpace where
  top := TopCat.of unitInterval
  euclidean := locallyClosed_euclideanModel ℝ (Set.Icc 0 1) isClosed_Icc.isLocallyClosed

/-- The literal product of two test spaces has a locally closed Euclidean model. -/
def productSpace (X Y : TestSpace) : TestSpace where
  top := TopCat.of (X.top × Y.top)
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    obtain ⟨m, t, ht, ⟨f⟩⟩ := Y.euclidean
    have hst : IsLocallyClosed (s ×ˢ t) :=
      (hs.preimage continuous_fst).inter (ht.preimage continuous_snd)
    obtain ⟨k, u, hu, ⟨g⟩⟩ := locallyClosed_euclideanModel
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (s ×ˢ t) hst
    exact ⟨k, u, hu, ⟨(e.prodCongr f).trans ((Homeomorph.Set.prod s t).symm.trans g)⟩⟩

/-- Time is the first coordinate, as in `ContinuousMap.Homotopy`. -/
def cylinderSpace (X : TestSpace) : TestSpace := productSpace intervalSpace X

/-- The actual inclusion of a time slice into the cylinder. -/
def cylinderSlice (X : TestSpace) (t : unitInterval) : C(X.top, (cylinderSpace X).top) :=
  ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩

/-- The actual cylinder projection. -/
def cylinderProjection (X : TestSpace) : C((cylinderSpace X).top, X.top) :=
  ⟨Prod.snd, continuous_snd⟩

@[simp] theorem cylinderProjection_slice (X : TestSpace) (t : unitInterval) :
    (cylinderProjection X).comp (cylinderSlice X t) = ContinuousMap.id X.top := rfl

/-- A time slice is closed, even when the spatial factor is noncompact. -/
theorem cylinderSlice_isClosedEmbedding (X : TestSpace) (t : unitInterval) :
    Topology.IsClosedEmbedding (cylinderSlice X t) :=
  ⟨isEmbedding_prodMkRight t, (isClosedMap_prodMk_left t).isClosed_range⟩

theorem cylinderSlice_isProper (X : TestSpace) (t : unitInterval) :
    IsProperMap (cylinderSlice X t) := (cylinderSlice_isClosedEmbedding X t).isProperMap

/-- Compactness of the interval makes the projection proper. -/
theorem cylinderProjection_isProper (X : TestSpace) : IsProperMap (cylinderProjection X) := by
  let : CompactSpace intervalSpace.top := inferInstanceAs (CompactSpace unitInterval)
  exact isProperMap_snd_of_compactSpace

/-- The two endpoint slices have disjoint images. -/
theorem cylinderSlices_disjoint (X : TestSpace) :
    Disjoint (Set.range (cylinderSlice X 0)) (Set.range (cylinderSlice X 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  have h01 : (1 : unitInterval) = 0 := congrArg Prod.fst h
  exact one_ne_zero h01

/-- A given homotopy is an actual continuous map on the test cylinder. -/
def homotopyMap {X Y : TestSpace} {f g : C(X.top, Y.top)} (H : f.Homotopy g) :
    C((cylinderSpace X).top, Y.top) := H.toContinuousMap

@[simp] theorem homotopyMap_zero {X Y : TestSpace} {f g : C(X.top, Y.top)}
    (H : f.Homotopy g) : (homotopyMap H).comp (cylinderSlice X 0) = f := by
  ext x
  exact H.apply_zero x

@[simp] theorem homotopyMap_one {X Y : TestSpace} {f g : C(X.top, Y.top)}
    (H : f.Homotopy g) : (homotopyMap H).comp (cylinderSlice X 1) = g := by
  ext x
  exact H.apply_one x

/-- Equality for the two cylinder slices implies homotopy invariance of a
composition-preserving family of group maps. The geometric endpoint relation
is the only hypothesis here beyond composition. -/
theorem homotopy_invariant_of_cylinderSlices
    (W : TestSpace → Type*) [∀ X, AddCommGroup (W X)]
    (w : ∀ X Y : TestSpace, C(X.top, Y.top) → (W X →+ W Y))
    (hcomp : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
      w X Z (g.comp f) = (w Y Z g).comp (w X Y f))
    (hend : ∀ X : TestSpace,
      w X (cylinderSpace X) (cylinderSlice X 0) =
        w X (cylinderSpace X) (cylinderSlice X 1))
    (X Y : TestSpace) (f g : C(X.top, Y.top)) (hfg : f.Homotopic g) :
    w X Y f = w X Y g := by
  obtain ⟨H⟩ := hfg
  calc
    w X Y f = w X Y ((homotopyMap H).comp (cylinderSlice X 0)) :=
      congrArg (w X Y) (homotopyMap_zero H).symm
    _ = (w (cylinderSpace X) Y (homotopyMap H)).comp
        (w X (cylinderSpace X) (cylinderSlice X 0)) := hcomp _ _ _ _ _
    _ = (w (cylinderSpace X) Y (homotopyMap H)).comp
        (w X (cylinderSpace X) (cylinderSlice X 1)) := by rw [hend]
    _ = w X Y ((homotopyMap H).comp (cylinderSlice X 1)) := (hcomp _ _ _ _ _).symm
    _ = w X Y g := congrArg (w X Y) (homotopyMap_one H)

end
end Submission.Obl.hs304_compact_witt_homotopy
