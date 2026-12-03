-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/FiniteHalfspaces.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/FiniteHalfspaces.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/FiniteHalfspaces.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolyhedralCutoff
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolyhedralSets

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

/-- A finite family of closed linear halfspaces, with arbitrary real bounds. -/
def HasFiniteHalfspaces {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ),
    S = {x | ∀ i, a i x ≤ c i}

theorem HasFiniteHalfspaces.inter {E : Type} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hS : HasFiniteHalfspaces S) (hT : HasFiniteHalfspaces T) :
    HasFiniteHalfspaces (S ∩ T) := by
  obtain ⟨ι, hι, a, c, rfl⟩ := hS
  obtain ⟨κ, hκ, b, d, rfl⟩ := hT
  let : Fintype ι := hι
  let : Fintype κ := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim c d, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem hasFiniteHalfspaces_empty {E : Type} [AddCommGroup E] [Module ℝ E] :
    HasFiniteHalfspaces (∅ : Set E) := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => -1, ?_⟩
  ext x
  simp

/-- The affine-coordinate description of a simplex face consists only of
finitely many linear halfspaces, including lower-dimensional faces. -/
theorem affineBasis_face_hasFiniteHalfspaces {n : ℕ} {ι : Type} [Fintype ι]
    (b : AffineBasis ι ℝ (Fin n → ℝ)) (s : Finset ι) :
    HasFiniteHalfspaces (convexHull ℝ (b '' (s : Set ι))) := by
  classical
  let a : ι × Bool → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i =>
    if i.2 then (if i.1 ∈ s then 0 else (b.coord i.1).linear) else -(b.coord i.1).linear
  let c : ι × Bool → ℝ := fun i =>
    if i.2 then (if i.1 ∈ s then 0 else -(b.coord i.1) 0) else (b.coord i.1) 0
  refine ⟨ι × Bool, inferInstance, a, c, ?_⟩
  rw [affineBasis_face_hull b s]
  ext x
  change ((∀ i, 0 ≤ (b.coord i) x) ∧ ∀ i, i ∉ s → (b.coord i) x = 0) ↔
    ∀ i, a i x ≤ c i
  have hcoord : ∀ i, (b.coord i) x = (b.coord i).linear x + (b.coord i) 0 :=
    fun i => congrFun (b.coord i).decomp x
  constructor
  · rintro ⟨hpos, hzero⟩ ⟨i, v⟩
    cases v
    · change -(b.coord i).linear x ≤ (b.coord i) 0
      linarith [hcoord i, hpos i]
    · by_cases hi : i ∈ s
      · simp only [a, c, hi, ite_true, LinearMap.zero_apply, le_refl]
      · simp only [a, c, hi, ite_true, ite_false]
        linarith [hcoord i, hzero i hi]
  · intro h
    have hpos : ∀ i, 0 ≤ (b.coord i) x := by
      intro i
      have hlow := h (i, false)
      change -(b.coord i).linear x ≤ (b.coord i) 0 at hlow
      linarith [hcoord i]
    refine ⟨hpos, ?_⟩
    intro i hi
    have hupp := h (i, true)
    simp only [a, c, hi, ite_true, ite_false] at hupp
    linarith [hcoord i, hpos i]

/-- Mathlib's affine-basis extension and the accepted exact face formula
give finite halfspace descriptions of all finite simplices. -/
theorem simplex_hasFiniteHalfspaces {n : ℕ} (s : Finset (Fin n → ℝ))
    (hs : AffineIndependent ℝ ((↑) : s → (Fin n → ℝ))) :
    HasFiniteHalfspaces (convexHull ℝ (s : Set (Fin n → ℝ))) := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ (Fin n → ℝ) :=
    ⟨Subtype.val, ht, by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hspan⟩
  have : Finite t := b.finite
  let : Fintype t := Fintype.ofFinite t
  let u : Finset t := Finset.univ.filter (fun i => i.val ∈ s)
  have hu : b '' (u : Set t) = (s : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      exact ⟨⟨x, hst hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rw [← hu]
  exact affineBasis_face_hasFiniteHalfspaces b u

theorem hasFiniteHalfspaces_closedCell {n : ℕ} {ι κ : Type} [Fintype κ]
    (s : Set (Fin n → ℝ)) (hs : HasFiniteHalfspaces s)
    (a : ι → κ → (Fin n → ℝ) →L[ℝ] ℝ) (c : ι → κ → ℝ) (i : ι) :
    HasFiniteHalfspaces (Cutoff.closedCell s a c i) := by
  refine hs.inter ⟨κ, inferInstance, fun k => (a i k).toLinearMap, c i, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, ContinuousLinearMap.coe_coe]

theorem hasFiniteHalfspaces_boundaryCell {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : Set (Fin n → ℝ)) (hs : HasFiniteHalfspaces s)
    (a : ι → κ → (Fin n → ℝ) →L[ℝ] ℝ) (c : ι → κ → ℝ) (i : ι) (w : ι → κ) :
    HasFiniteHalfspaces (Cutoff.boundaryCell s a c i w) := by
  refine (hasFiniteHalfspaces_closedCell s hs a c i).inter
    ⟨ι, inferInstance, fun j => -(a j (w j)).toLinearMap, fun j => -c j (w j), ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
    neg_le_neg_iff]

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
