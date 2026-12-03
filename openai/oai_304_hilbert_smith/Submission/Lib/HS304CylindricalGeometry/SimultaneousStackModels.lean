-- Adapted from: here:o223
import Submission.Lib.HS304CylindricalGeometry.SelectedLayerModels
import Submission.Lib.HS304CylindricalGeometry.RelativeStackModels

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace BarycentricFaces

theorem numberedComplex_mono {n : ℕ} {D K : PreAbstractSimplicialComplex (Fin n)}
    (hDK : D ≤ K) : numberedComplex D ≤ numberedComplex K := by
  rintro t ⟨s, hs, rfl⟩
  exact ⟨s, ⟨hs.1, fun a ha => hDK (hs.2.1 a ha), hs.2.2⟩, rfl⟩

/-- The same numbered subdivision preserves every subcomplex, without choosing
the subdivision separately for the subcomplex. -/
theorem numberedHomeomorph_mem_subcomplex {n : ℕ}
    (K D : PreAbstractSimplicialComplex (Fin n)) (x : realization K) :
    x.val ∈ realization D ↔
      (numberedHomeomorph K x).val ∈ realization (numberedComplex D) := by
  let w := (homeomorph K).symm x
  change x.val ∈ realization D ↔
    w.val.map (numbering n) ∈ realization ((complex D).map (numbering n))
  rw [← LayeredBand.mem_reindexed_complex]
  simpa only [w, Homeomorph.apply_symm_apply] using homeomorph_mem_subcomplex K D w

end BarycentricFaces

namespace RelativeStacks

local instance {n : ℕ} : T2Space (StdSimplex ℝ (Fin n)) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space

/-- A selection of closed bands whose allowed base can depend on the band. -/
def supportRegion {n k : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(realization K, ℝ))
    (B : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)) :
    Set (closedSubstack r Set.univ) :=
  {p | ∃ j, p.val.1.val ∈ realization (B j) ∧
    p.val ∈ closedBand (r j.castSucc) (r j.succ)}

/-- The one nonlinear stack transport preserves each closed band, including
all its boundary identifications. -/
theorem transport_mem_band {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
    (r s : Fin (k + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun j => r j x)) (hs : ∀ x, Monotone (fun j => s j x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (p : closedSubstack r Set.univ) (j : Fin (k + 1)) :
    (closedSubstackHomeomorph r s hr hs heq Set.univ p).val ∈
        closedBand (s j.castSucc) (s j.succ) ↔
      p.val ∈ closedBand (r j.castSucc) (r j.succ) := by
  let e := closedSubstackHomeomorph r s hr hs heq Set.univ
  have happ (q : closedBand (r j.castSucc) (r j.succ)) :
      (e ⟨q.val, mem_iUnion.mpr ⟨⟨j, Set.mem_univ j⟩, q.property⟩⟩).val =
        (orderedBandHomeomorph r s hr hs heq j q).val :=
    closedSubstackHomeomorph_apply_band r s hr hs heq Set.univ
      ⟨j, Set.mem_univ j⟩ q
  constructor
  · intro hp
    let q := (orderedBandHomeomorph r s hr hs heq j).symm ⟨(e p).val, hp⟩
    let q' : closedSubstack r Set.univ :=
      ⟨q.val, mem_iUnion.mpr ⟨⟨j, Set.mem_univ j⟩, q.property⟩⟩
    have hqp : e q' = e p := by
      apply Subtype.ext
      exact (happ q).trans (congrArg Subtype.val
        ((orderedBandHomeomorph r s hr hs heq j).apply_symm_apply _))
    have hval : q.val = p.val := congrArg Subtype.val (e.injective hqp)
    exact hval ▸ q.property
  · intro hp
    have h := happ ⟨p.val, hp⟩
    exact h.symm ▸ (orderedBandHomeomorph r s hr hs heq j ⟨p.val, hp⟩).property

theorem transport_support_iff {n k : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (r s : Fin (k + 2) → C(realization K, ℝ))
    (hr : ∀ x, Monotone (fun j => r j x)) (hs : ∀ x, Monotone (fun j => s j x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (B : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
    (p : closedSubstack r Set.univ) :
    closedSubstackHomeomorph r s hr hs heq Set.univ p ∈ supportRegion K s B ↔
      p ∈ supportRegion K r B := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  change (∃ j, _ ∧ _) ↔ ∃ j, _ ∧ _
  simp only [closedSubstackHomeomorph_fst, transport_mem_band]

/-- Every base-dependent band selection is a subcomplex under one finite
model of a continuous weak stack with full-subcomplex collision loci. -/
theorem exists_simultaneous_model_of_full_collisions {n k : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(realization K, ℝ))
    (hr : ∀ w, Monotone (fun j => r j w))
    (A : Fin (k + 1) → Finset (Fin n))
    (hzero : ∀ j w, r j.castSucc w = r j.succ w ↔ ∀ i ∈ A j, w.val.weights i = 0) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m))
      (e : closedSubstack r Set.univ ≃ₜ realization L),
      ∀ (B : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)), (∀ j, B j ≤ K) →
        ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
          ∀ p, p ∈ supportRegion K r B ↔ (e p).val ∈ realization S := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  let H := LayeredBand.cumulativeLevels A
  let s : Fin (k + 2) → C(realization K, ℝ) := LayeredBand.levelHeight K H
  have hs : ∀ w, Monotone (fun j => s j w) := by
    intro w i j hij
    change coefficientHeight (fun v => (H i v : ℝ)) w.val ≤
      coefficientHeight (fun v => (H j v : ℝ)) w.val
    apply coefficientHeight_mono
    intro v
    exact_mod_cast LayeredBand.cumulativeLevels_monotone A v hij
  have hadj : ∀ (j : Fin (k + 1)) (w : realization K),
      r j.castSucc w = r j.succ w ↔ s j.castSucc w = s j.succ w := by
    intro j w
    have hgap : s j.succ w = s j.castSucc w + StaircaseBand.height (A j) w.val :=
      LayeredBand.levelHeight_gap K H (A j) j (LayeredBand.cumulativeLevels_gap A j) w
    have heq : s j.castSucc w = s j.succ w ↔ StaircaseBand.height (A j) w.val = 0 := by
      rw [hgap]
      constructor <;> intro h <;> linarith
    exact (hzero j w).trans (heq.trans
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.val.weights_nonneg i))).symm
  have heq : ∀ w i j, r i w = r j w ↔ s i w = s j w := by
    intro w
    exact monotone_fin_coincidences_of_adjacent (fun i => r i w) (fun i => s i w)
      (hr w) (hs w) (fun j => hadj j w)
  obtain ⟨m, L, e, hselect⟩ := LayeredBand.exists_simultaneous_support_model K H A
    (LayeredBand.cumulativeLevels_gap A) (LayeredBand.cumulativeLevels_monotone A)
  let g := closedSubstackHomeomorph r s hr hs heq Set.univ
  refine ⟨m, L, g.trans e, ?_⟩
  intro B hB
  obtain ⟨S, hSL, hS⟩ := hselect B hB
  refine ⟨S, hSL, fun p => ?_⟩
  exact (transport_support_iff K r s hr hs heq B p).symm.trans (hS (g p))

/-- One actual finite triangulation simultaneously realizes every
base-dependent closed-band selection. All adjacent endpoint collision loci
may be arbitrary subcomplexes of the original base. -/
theorem exists_simultaneous_model_of_subcomplex_collisions {n k : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(realization K, ℝ))
    (hr : ∀ w, Monotone (fun j => r j w))
    (D : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
    (hzero : ∀ j w, r j.castSucc w = r j.succ w ↔ w.val ∈ realization (D j)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m))
      (e : closedSubstack r Set.univ ≃ₜ realization L),
      ∀ (B : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)), (∀ j, B j ≤ K) →
        ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
          ∀ p, p ∈ supportRegion K r B ↔ (e p).val ∈ realization S := by
  let K' := BarycentricFaces.numberedComplex K
  let e := BarycentricFaces.numberedHomeomorph K
  let r' : Fin (k + 2) → C(realization K', ℝ) :=
    fun i => (r i).comp ⟨e.symm, e.symm.continuous⟩
  let A := fun j => BarycentricFaces.activeLabels (D j)
  have hr' : ∀ w, Monotone (fun j => r' j w) := fun w => hr (e.symm w)
  have hz' : ∀ (j : Fin (k + 1)) (w : realization K'),
      r' j.castSucc w = r' j.succ w ↔ ∀ i ∈ A j, w.val.weights i = 0 := by
    intro j w
    change r j.castSucc (e.symm w) = r j.succ (e.symm w) ↔ _
    rw [hzero j (e.symm w)]
    have hh : (e.symm w).val ∈ realization (D j) ↔ StaircaseBand.height (A j) w.val = 0 := by
      have h := BarycentricFaces.numberedHomeomorph_zero_height K (D j) (e.symm w)
      change (e.symm w).val ∈ realization (D j) ↔
        StaircaseBand.height (A j) (e (e.symm w)).val = 0 at h
      simpa only [Homeomorph.apply_symm_apply] using h
    rw [hh]
    exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.val.weights_nonneg i)
  obtain ⟨m, L, g, hg⟩ := exists_simultaneous_model_of_full_collisions K' r' hr' A hz'
  let b := baseHomeomorph e.symm r Set.univ
  refine ⟨m, L, b.symm.trans g, ?_⟩
  intro B hB
  let B' := fun j => BarycentricFaces.numberedComplex (B j)
  obtain ⟨S, hSL, hS⟩ := hg B' (fun j => BarycentricFaces.numberedComplex_mono (hB j))
  refine ⟨S, hSL, fun p => ?_⟩
  have hb : b.symm p ∈ supportRegion K' r' B' ↔ p ∈ supportRegion K r B := by
    change (∃ j, (e p.val.1).val ∈ realization (B' j) ∧
      r j.castSucc (e.symm (e p.val.1)) ≤ p.val.2 ∧
        p.val.2 ≤ r j.succ (e.symm (e p.val.1))) ↔ _
    simp only [Homeomorph.symm_apply_apply]
    exact exists_congr fun j => and_congr
      (BarycentricFaces.numberedHomeomorph_mem_subcomplex K (B j) p.val.1).symm Iff.rfl
  exact hb.symm.trans (hS (b.symm p))

end RelativeStacks

end

end Submission.Lib.HS304CylindricalGeometry
