-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.LayerRelabeling
import Submission.Lib.HS304CylindricalGeometry.ClosedBands

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace LayeredBand

variable {n k : ℕ}

/-- The affine section at one numbered vertex level. -/
def levelHeight (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (j : Fin (k + 1)) : C(realization K, ℝ) :=
  ⟨fun w => coefficientHeight (fun i => (H j i : ℝ)) w.val,
    (continuous_coefficientHeight _).comp continuous_subtype_val⟩

theorem levelHeight_gap (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0)
    (w : realization K) :
    levelHeight K H j.succ w = levelHeight K H j.castSucc w + StaircaseBand.height A w.val := by
  classical
  change (∑ i, w.val.weights i * (H j.succ i : ℝ)) =
    (∑ i, w.val.weights i * (H j.castSucc i : ℝ)) + ∑ i ∈ A, w.val.weights i
  have hpoint (i : Fin n) : w.val.weights i * (H j.succ i : ℝ) =
      w.val.weights i * (H j.castSucc i : ℝ) + if i ∈ A then w.val.weights i else 0 := by
    rw [hgap i, Nat.cast_add]
    by_cases hi : i ∈ A <;> simp [hi, mul_add]
  simp_rw [hpoint]
  simp [Finset.sum_add_distrib]

theorem layer_base_mem (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (w : realization (layerComplex K H A j)) :
    w.val.map (baseLabels H) ∈ realization K := by
  apply map_mem_realization_any (baseLabels H) (layerComplex K H A j) K _ w.property
  rintro t ⟨s, hs, rfl⟩
  have heq : (s.image (layerLabel H j)).image (baseLabels H) = s.image Prod.fst := by
    rw [Finset.image_image]
    apply Finset.image_congr
    rintro ⟨i, b⟩ hi
    cases b <;> rfl
  rw [heq]
  exact hs.2.1

/-- The common base and scalar height coordinates on a relabeled layer. -/
def toCoordinates (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0) :
    C(realization (layerComplex K H A j),
      closedBand (levelHeight K H j.castSucc) (levelHeight K H j.succ)) where
  toFun w := ⟨(⟨w.val.map (baseLabels H), layer_base_mem K H A j w⟩,
    coefficientHeight (levelLabels H) w.val), layer_height_bounds K H A j hgap w⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((StdSimplex.continuous_map ℝ (baseLabels H)).comp
      continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_coefficientHeight _).comp continuous_subtype_val)

/-- The shared coordinates do not identify different points inside one layer. -/
theorem coordinates_injective (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0) :
    Function.Injective (toCoordinates K H A j hgap) := by
  intro w z heq
  let e := layerRelabelHomeomorph K H A j hgap
  let x := e.symm w
  let y := e.symm z
  have hx : x.val.map (layerLabel H j) = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  have hy : y.val.map (layerLabel H j) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  have hbase := congrArg (fun p => p.val.1.val) heq
  have hheight := congrArg (fun p => p.val.2) heq
  change w.val.map (baseLabels H) = z.val.map (baseLabels H) at hbase
  change coefficientHeight (levelLabels H) w.val = coefficientHeight (levelLabels H) z.val at hheight
  rw [← hx, ← hy, map_base_layerLabel, map_base_layerLabel] at hbase
  rw [← hx, ← hy, height_map_layerLabel K H A j hgap,
    height_map_layerLabel K H A j hgap, hbase] at hheight
  have hu : StaircaseBand.upper x.val = StaircaseBand.upper y.val := by linarith
  have hband : StaircaseBand.toBand K A x = StaircaseBand.toBand K A y := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hbase
    · exact hu
  have hxy := StaircaseBand.toBand_injective K A hband
  exact e.symm.injective hxy

theorem coordinates_surjective (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0) :
    Function.Surjective (toCoordinates K H A j hgap) := by
  intro p
  let t := p.val.2 - levelHeight K H j.castSucc p.val.1
  have ht₀ : 0 ≤ t := sub_nonneg.mpr p.property.1
  have ht₁ : t ≤ StaircaseBand.height A p.val.1.val := by
    have h := p.property.2
    rw [levelHeight_gap K H A j hgap] at h
    dsimp [t]
    linarith
  let b : StaircaseBand.band K A := ⟨(p.val.1, t), ht₀, ht₁⟩
  let x := (StaircaseBand.homeomorph K A).symm b
  have hx : StaircaseBand.toBand K A x = b := (StaircaseBand.homeomorph K A).apply_symm_apply b
  have hbase : x.val.map Prod.fst = p.val.1.val := congrArg (fun q => q.val.1.val) hx
  have hupper : StaircaseBand.upper x.val = t := congrArg (fun q => q.val.2) hx
  let w := layerRelabelHomeomorph K H A j hgap x
  refine ⟨w, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (x.val.map (layerLabel H j)).map (baseLabels H) = p.val.1.val
    rw [map_base_layerLabel, hbase]
  · change coefficientHeight (levelLabels H) (x.val.map (layerLabel H j)) = p.val.2
    rw [height_map_layerLabel K H A j hgap, hbase, hupper]
    dsimp [t, levelHeight]
    ring

/-- A single relabeled prism is the actual affine layer, with the coordinates
that will be shared with every adjacent prism. -/
def coordinatesHomeomorph (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k)
    (hgap : ∀ i, H j.succ i = H j.castSucc i + if i ∈ A then 1 else 0) :
    realization (layerComplex K H A j) ≃ₜ
      closedBand (levelHeight K H j.castSucc) (levelHeight K H j.succ) := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  have : CompactSpace (realization (layerComplex K H A j)) :=
    compactSpace_coefficient_realization _ (Set.toFinite _)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (toCoordinates K H A j hgap)
      ⟨coordinates_injective K H A j hgap, coordinates_surjective K H A j hgap⟩)
    (toCoordinates K H A j hgap).continuous

end LayeredBand

end

end Submission.Lib.HS304CylindricalGeometry
