-- Adapted from: here:o223
-- Shared cylindrical geometry helpers; namespace and own imports renamed.
import Submission.Lib.HS304CylindricalGeometry.LayeredStackModels

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace LayeredBand

variable {n k : ℕ}

theorem layerComplex_mono {K L : PreAbstractSimplicialComplex (Fin n)} (hKL : K ≤ L)
    (H : Fin (k + 1) → Fin n → ℕ) (A : Finset (Fin n)) (j : Fin k) :
    layerComplex K H A j ≤ layerComplex L H A j := by
  rintro t ⟨s, hs, rfl⟩
  exact ⟨s, StaircaseBand.complex_mono hKL A hs, rfl⟩

/-- The common stack map has the same coordinate formula on every layer. -/
theorem stackHomeomorph_apply_layer (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v))
    (j : Fin k) (x : realization (layerComplex K H (A j) j)) :
    (stackHomeomorph K H A hgap horder Set.univ
      ⟨x.val, mem_iUnion.mpr ⟨⟨j, Set.mem_univ j⟩, x.property⟩⟩).val =
        (coordinatesHomeomorph K H (A j) j (hgap j) x).val :=
  finiteClosedUnionHomeomorph_apply_piece
    (fun i : (Set.univ : Set (Fin k)) => realization (layerComplex K H (A i.val) i.val))
    (fun i : (Set.univ : Set (Fin k)) =>
      closedBand (levelHeight K H i.val.castSucc) (levelHeight K H i.val.succ))
    (fun _ => isClosed_realization _) (fun _ => isClosed_closedBand _ _)
    (fun i => coordinatesHomeomorph K H (A i.val) i.val (hgap i.val))
    (fun i j => coordinates_compatible K H A hgap horder i.val j.val)
    ⟨j, Set.mem_univ j⟩ x

theorem stackHomeomorph_coordinates (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v))
    (w : realization (stackComplex K H A Set.univ)) :
    (stackHomeomorph K H A hgap horder Set.univ w).val.1.val = w.val.map (baseLabels H) ∧
      (stackHomeomorph K H A hgap horder Set.univ w).val.2 =
        coefficientHeight (levelLabels H) w.val := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp w.property
  have h := stackHomeomorph_apply_layer K H A hgap horder j.val ⟨w.val, hj⟩
  exact ⟨congrArg (fun p => p.1.val) h, congrArg Prod.snd h⟩

/-- Each layer may be restricted to an independently specified base subcomplex.
Their union is a subcomplex of the one common stack model. -/
def supportComplex (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (B : Fin k → PreAbstractSimplicialComplex (Fin n)) :
    PreAbstractSimplicialComplex (HeightVertex H) where
  faces := ⋃ j, (layerComplex (B j) H (A j) j).faces
  isRelLowerSet_faces := IsRelLowerSet.iUnion
    (fun j => (layerComplex (B j) H (A j) j).isRelLowerSet_faces)

theorem supportComplex_le (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (B : Fin k → PreAbstractSimplicialComplex (Fin n)) (hB : ∀ j, B j ≤ K) :
    supportComplex H A B ≤ stackComplex K H A Set.univ := by
  intro s hs
  obtain ⟨j, hj⟩ := mem_iUnion.mp hs
  exact mem_iUnion.mpr ⟨⟨j, Set.mem_univ j⟩, layerComplex_mono (hB j) H (A j) j hj⟩

/-- Base-dependent selection inside the actual affine stack. -/
def supportRegion (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ)
    (B : Fin k → PreAbstractSimplicialComplex (Fin n)) :
    Set (⋃ i : (Set.univ : Set (Fin k)),
      closedBand (levelHeight K H i.val.castSucc) (levelHeight K H i.val.succ)) :=
  {p | ∃ j : Fin k, p.val.1.val ∈ realization (B j) ∧
    p.val ∈ closedBand (levelHeight K H j.castSucc) (levelHeight K H j.succ)}

/-- The single stack homeomorphism realizes every base-dependent band selection
as a subcomplex, with no finiteness restriction on the collection of selections. -/
theorem stackHomeomorph_support_iff (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v))
    (B : Fin k → PreAbstractSimplicialComplex (Fin n)) (hB : ∀ j, B j ≤ K)
    (w : realization (stackComplex K H A Set.univ)) :
    stackHomeomorph K H A hgap horder Set.univ w ∈ supportRegion K H B ↔
      w.val ∈ realization (supportComplex H A B) := by
  let e := stackHomeomorph K H A hgap horder Set.univ
  let p := e w
  constructor
  · rintro ⟨j, hpB, hpband⟩
    let q : closedBand (levelHeight (B j) H j.castSucc) (levelHeight (B j) H j.succ) :=
      ⟨(⟨p.val.1.val, hpB⟩, p.val.2), hpband⟩
    let x := (coordinatesHomeomorph (B j) H (A j) j (hgap j)).symm q
    have hq : coordinatesHomeomorph (B j) H (A j) j (hgap j) x = q :=
      (coordinatesHomeomorph (B j) H (A j) j (hgap j)).apply_symm_apply q
    have hxb : x.val.map (baseLabels H) = p.val.1.val := congrArg (fun z => z.val.1.val) hq
    have hxt : coefficientHeight (levelLabels H) x.val = p.val.2 := congrArg (fun z => z.val.2) hq
    let xP : realization (stackComplex K H A Set.univ) :=
      ⟨x.val, mem_iUnion.mpr ⟨⟨j, Set.mem_univ j⟩,
        layerComplex_mono (hB j) H (A j) j x.property⟩⟩
    have hxc := stackHomeomorph_coordinates K H A hgap horder xP
    have heq : e xP = e w := by
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext (hxc.1.trans hxb)
      · exact hxc.2.trans hxt
    have hxw : x.val = w.val := congrArg Subtype.val (e.injective heq)
    change w.val.weights.support ∈ ⋃ j, (layerComplex (B j) H (A j) j).faces
    rw [← hxw]
    exact mem_iUnion.mpr ⟨j, x.property⟩
  · intro hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    let x : realization (layerComplex (B j) H (A j) j) := ⟨w.val, hj⟩
    have hc := stackHomeomorph_coordinates K H A hgap horder w
    refine ⟨j, ?_, ?_⟩
    · rw [hc.1]
      exact layer_base_mem (B j) H (A j) j x
    · change coefficientHeight (fun i => (H j.castSucc i : ℝ)) (e w).val.1.val ≤
        (e w).val.2 ∧ (e w).val.2 ≤
          coefficientHeight (fun i => (H j.succ i : ℝ)) (e w).val.1.val
      rw [hc.1, hc.2]
      exact layer_height_bounds (B j) H (A j) j (hgap j) x

/-- Renumbering the vertices preserves membership in every subcomplex at once. -/
theorem mem_reindexed_complex {I J : Type} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (S : PreAbstractSimplicialComplex I) (w : StdSimplex ℝ I) :
    w ∈ realization S ↔ w.map e ∈ realization (S.map e) := by
  constructor
  · exact map_mem_realization_any e S (S.map e) (fun s hs => ⟨s, hs, rfl⟩)
  · intro hw
    have hback := map_mem_realization_any e.symm (S.map e) S (by
      rintro s ⟨t, ht, rfl⟩
      simpa only [Finset.image_image, Equiv.symm_comp_self, Finset.image_id] using ht) hw
    have hid : (w.map e).map e.symm = w := by
      simp only [StdSimplex.map_map, Equiv.symm_apply_apply]
      exact StdSimplex.map_id w
    simpa only [hid] using hback

/-- One numbered finite model simultaneously realizes EVERY choice of
base-subcomplex supports as subcomplexes of that same model. This is the
simultaneous relative triangulation interface needed in source induction. -/
theorem exists_simultaneous_support_model (K : PreAbstractSimplicialComplex (Fin n))
    (H : Fin (k + 1) → Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hgap : ∀ j i, H j.succ i = H j.castSucc i + if i ∈ A j then 1 else 0)
    (horder : ∀ v, Monotone (fun j => H j v)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m))
      (e : (⋃ i : (Set.univ : Set (Fin k)),
        closedBand (levelHeight K H i.val.castSucc) (levelHeight K H i.val.succ)) ≃ₜ realization L),
      ∀ (B : Fin k → PreAbstractSimplicialComplex (Fin n)), (∀ j, B j ≤ K) →
        ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
          ∀ p, p ∈ supportRegion K H B ↔ (e p).val ∈ realization S := by
  classical
  let P := stackComplex K H A Set.univ
  let eN := Fintype.equivFin (HeightVertex H)
  let L := P.map eN
  let eP := stackHomeomorph K H A hgap horder Set.univ
  let eR := Submission.Lib.HS304SimplicialFibreGeometry.reindexHomeomorph eN P
  refine ⟨Fintype.card (HeightVertex H), L, eP.symm.trans eR, ?_⟩
  intro B hB
  let S := supportComplex H A B
  refine ⟨S.map eN, ?_, ?_⟩
  · rintro t ⟨u, hu, rfl⟩
    exact ⟨u, supportComplex_le K H A B hB hu, rfl⟩
  · intro p
    change p ∈ supportRegion K H B ↔
      (eP.symm p).val.map eN ∈ realization (S.map eN)
    rw [← mem_reindexed_complex]
    have h := stackHomeomorph_support_iff K H A hgap horder B hB (eP.symm p)
    change eP (eP.symm p) ∈ supportRegion K H B ↔
      (eP.symm p).val ∈ realization S at h
    simpa only [Homeomorph.apply_symm_apply] using h

end LayeredBand

end

end Submission.Lib.HS304CylindricalGeometry
