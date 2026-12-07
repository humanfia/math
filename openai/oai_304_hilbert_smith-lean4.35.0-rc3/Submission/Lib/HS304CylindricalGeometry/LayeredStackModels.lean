-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.LayerCoordinates
import Submission.Lib.HS304CylindricalGeometry.ClosedStacks

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace LayeredBand

variable {n k : ℕ}

/-- The common coordinates make exactly the same identifications on all prism
overlaps. Their ordering permits any number of consecutive collapsed layers. -/
theorem coordinates_compatible (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v))
    (i j : Fin k) (x : realization (layerComplex K H (A i) i))
    (y : realization (layerComplex K H (A j) j)) :
    x.val = y.val ↔
      (coordinatesHomeomorph K H (A i) i (hgap i) x).val =
        (coordinatesHomeomorph K H (A j) j (hgap j) y).val := by
  constructor
  · intro h
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun w => w.map (baseLabels H)) h)
    · exact congrArg (coefficientHeight (levelLabels H)) h
  · intro h
    have hb := congrArg (fun p => p.1.val) h
    have ht := congrArg (fun p => p.2) h
    change x.val.map (baseLabels H) = y.val.map (baseLabels H) at hb
    change coefficientHeight (levelLabels H) x.val = coefficientHeight (levelLabels H) y.val at ht
    rcases lt_trichotomy i j with hij | rfl | hji
    · apply separated_layer_point_eq K H (A i) (A j) i j (hgap i) (hgap j) _ x y hb ht
      intro v
      apply horder v
      change i.val + 1 ≤ j.val
      exact hij
    · have hh : toCoordinates K H (A i) i (hgap i) x =
          toCoordinates K H (A i) i (hgap i) y := Subtype.ext h
      exact congrArg Subtype.val (coordinates_injective K H (A i) i (hgap i) hh)
    · apply Eq.symm
      apply separated_layer_point_eq K H (A j) (A i) j i (hgap j) (hgap i) _ y x hb.symm ht.symm
      intro v
      apply horder v
      change j.val + 1 ≤ i.val
      exact hji

/-- The union of all selected relabeled staircase layers is one finite
abstract simplicial complex on the shared height labels. -/
def stackComplex (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (J : Set (Fin k)) : PreAbstractSimplicialComplex (HeightVertex H) where
  faces := ⋃ i : J, (layerComplex K H (A i.val) i.val).faces
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    refine ⟨((layerComplex K H (A i.val) i.val).isRelLowerSet_faces hi).1, ?_⟩
    intro t hts ht
    exact mem_iUnion.mpr ⟨i,
      ((layerComplex K H (A i.val) i.val).isRelLowerSet_faces hi).2 hts ht⟩

theorem realization_stackComplex (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (J : Set (Fin k)) :
    realization (stackComplex K H A J) =
      ⋃ i : J, realization (layerComplex K H (A i.val) i.val) := by
  ext w
  change w.weights.support ∈ (⋃ i : J, (layerComplex K H (A i.val) i.val).faces) ↔ _
  simp only [mem_iUnion]
  rfl

/-- Actual simultaneous triangulation of every chosen union of affine layers.
A single common vertex set glues the prism boundary models exactly. -/
def stackHomeomorph (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v)) (J : Set (Fin k)) :
    realization (stackComplex K H A J) ≃ₜ
      (⋃ i : J, closedBand (levelHeight K H i.val.castSucc) (levelHeight K H i.val.succ)) :=
  (Homeomorph.setCongr (realization_stackComplex K H A J)).trans
    (finiteClosedUnionHomeomorph _ _ (fun _ => isClosed_realization _)
      (fun _ => isClosed_closedBand _ _)
      (fun i : J => coordinatesHomeomorph K H (A i.val) i.val (hgap i.val))
      (fun i j => coordinates_compatible K H A hgap horder i.val j.val))

/-- The simultaneous layer model has the exact finite numbered coefficient
realization needed for compact fibre triangulation, including empty selections. -/
theorem exists_stack_coefficient_model (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v)) (J : Set (Fin k)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty ((⋃ i : J,
        closedBand (levelHeight K H i.val.castSucc) (levelHeight K H i.val.succ)) ≃ₜ realization L) := by
  obtain ⟨m, L, ⟨e⟩⟩ := exists_finite_coefficient_model (stackComplex K H A J) (Set.toFinite _)
  exact ⟨m, L, ⟨(stackHomeomorph K H A hgap horder J).symm.trans e⟩⟩

/-- Cumulative zero-or-one increments produce the common levels for every
family of active vertex sets. -/
def cumulativeLevels (A : Fin k → Finset (Fin n)) : Fin (k + 1) → Fin n → ℕ :=
  fun j v => Fin.partialSum (fun i => if v ∈ A i then 1 else 0) j

theorem cumulativeLevels_gap (A : Fin k → Finset (Fin n)) (j : Fin k) (v : Fin n) :
    cumulativeLevels A j.succ v = cumulativeLevels A j.castSucc v + if v ∈ A j then 1 else 0 :=
  Fin.partialSum_succ _ j

theorem cumulativeLevels_monotone (A : Fin k → Finset (Fin n)) (v : Fin n) :
    Monotone (fun j => cumulativeLevels A j v) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro j
  rw [cumulativeLevels_gap]
  omega

/-- The level data in the simultaneous model can be chosen canonically from
the active vertex sets; no additional combinatorial existence input is needed. -/
theorem exists_cumulative_stack_coefficient_model (K : PreAbstractSimplicialComplex (Fin n))
    (A : Fin k → Finset (Fin n)) (J : Set (Fin k)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty ((⋃ i : J,
        closedBand (levelHeight K (cumulativeLevels A) i.val.castSucc)
          (levelHeight K (cumulativeLevels A) i.val.succ)) ≃ₜ realization L) :=
  exists_stack_coefficient_model K (cumulativeLevels A) A
    (cumulativeLevels_gap A) (cumulativeLevels_monotone A) J

end LayeredBand

end

end Submission.Lib.HS304CylindricalGeometry
