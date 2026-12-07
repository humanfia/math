-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/AmbientDomain.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.LocalDegree

/-!
# Relatively compact subdomains in ambient Euclidean space

Compactness ensures that taking the closure inside an open subspace gives
the same compact set as taking its image and then closing in ambient space.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Set E}

abbrev ambientSet (W : Set A) : Set E := Subtype.val '' W

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mem_ambientSet (W : Set A) (x : A) : (x : E) ∈ ambientSet W ↔ x ∈ W :=
  Subtype.val_injective.mem_set_image

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma isOpen_ambientSet (hA : IsOpen A) {W : Set A} (hW : IsOpen W) :
    IsOpen (ambientSet W) := hA.isOpenEmbedding_subtypeVal.isOpenMap W hW

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma closure_ambientSet (W : Set A) (hK : IsCompact (closure W)) :
    closure (ambientSet W) = Subtype.val '' closure W := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure) (hK.image continuous_subtype_val).isClosed
  · exact image_closure_subset_closure_image continuous_subtype_val

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma isCompact_closure_ambientSet (W : Set A) (hK : IsCompact (closure W)) :
    IsCompact (closure (ambientSet W)) := by
  rw [closure_ambientSet W hK]
  exact hK.image continuous_subtype_val

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma closure_ambientSet_subset (W : Set A) (hK : IsCompact (closure W)) :
    closure (ambientSet W) ⊆ A := by
  rw [closure_ambientSet W hK]
  rintro x ⟨z, _, rfl⟩
  exact z.property

/-- An ambient point of the compact closure still lies in the original domain. -/
@[expose] def ambientClosureLift (W : Set A) (hK : IsCompact (closure W))
    (x : closure (ambientSet W)) : A :=
  ⟨x.val, closure_ambientSet_subset W hK x.property⟩

lemma continuous_ambientClosureLift (W : Set A) (hK : IsCompact (closure W)) :
    Continuous (ambientClosureLift W hK) := by
  unfold ambientClosureLift
  fun_prop

lemma ambientClosureLift_mem_closure (W : Set A) (hK : IsCompact (closure W))
    (x : closure (ambientSet W)) : ambientClosureLift W hK x ∈ closure W := by
  have hx := (Set.ext_iff.mp (closure_ambientSet W hK) x.val).mp x.property
  obtain ⟨z, hz, hzx⟩ := hx
  exact (show z = ambientClosureLift W hK x from Subtype.ext hzx) ▸ hz

lemma ambientClosureLift_mem_iff (W : Set A) (hK : IsCompact (closure W))
    (x : closure (ambientSet W)) : ambientClosureLift W hK x ∈ W ↔ x.val ∈ ambientSet W :=
  (mem_ambientSet W (ambientClosureLift W hK x)).symm

/-- Restrict a continuous map on the original domain to its ambient compact closure. -/
@[expose] def ambientClosureMap (W : Set A) (hK : IsCompact (closure W))
    (f : C(A, E)) : C(closure (ambientSet W), E) :=
  ⟨fun x => f (ambientClosureLift W hK x), f.continuous.comp (continuous_ambientClosureLift W hK)⟩

lemma ambientClosureMap_boundary_avoids (W : Set A) (hK : IsCompact (closure W))
    (f : C(A, E)) (y : E) (hy : y ∉ f '' frontier W) :
    ∀ x : closure (ambientSet W), x.val ∉ ambientSet W → ambientClosureMap W hK f x ≠ y := by
  intro x hx hfx
  apply hy
  refine ⟨ambientClosureLift W hK x, ?_, hfx⟩
  refine ⟨ambientClosureLift_mem_closure W hK x, ?_⟩
  intro hi
  exact hx ((ambientClosureLift_mem_iff W hK x).mp (interior_subset hi))

theorem nonempty_compactifiedLocalMap_ambient (hA : IsOpen A) (W : Set A)
    (hW : IsOpen W) (hK : IsCompact (closure W)) (f : C(A, E)) (y : E)
    (hy : y ∉ f '' frontier W) :
    Nonempty (CompactifiedLocalMap (ambientSet W) (ambientClosureMap W hK f) y) :=
  nonempty_compactifiedLocalMap (ambientSet W) (isOpen_ambientSet hA hW)
    (isCompact_closure_ambientSet W hK) (ambientClosureMap W hK f) y
    (ambientClosureMap_boundary_avoids W hK f y hy)

end Submission.Seed.HSPort.hs_newman
