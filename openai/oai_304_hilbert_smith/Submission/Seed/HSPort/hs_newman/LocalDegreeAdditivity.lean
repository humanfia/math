-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/LocalDegreeAdditivity.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.LocalDegree

/-!
# Excision and additivity of normalized local degree
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Function Metric
open scoped BigOperators

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι]

namespace CompactifiedLocalMap

/-- If compactifications agree on disjoint open pieces covering the fiber,
their normalized degrees add. -/
theorem degree_sum_of_eqOn {W : Set E} {f : C(closure W, E)} {y : E}
    (D : CompactifiedLocalMap W f y) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Disjoint on U)) (fU : ∀ i, C(closure (U i), E))
    (DU : ∀ i, CompactifiedLocalMap (U i) (fU i) y)
    (hcover : ∀ x : closure W, (x : E) ∈ W → f x = y → ∃ i, (x : E) ∈ U i)
    (heq : ∀ i x, x ∈ U i → (DU i).map (x : OnePoint E) = D.map (x : OnePoint E))
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 1)) :
    D.degree e = ∑ i, (DU i).degree e := by
  let V : ι → Set (OnePoint E) := fun i => ((↑) : E → OnePoint E) '' U i
  have hV : ∀ i, IsOpen (V i) := fun i => OnePoint.isOpen_image_coe.mpr (hU i)
  have hdV : Pairwise (Disjoint on V) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    have hx'x : x' = x := OnePoint.coe_injective he
    exact disjoint_left.mp (hd hij) hx (hx'x ▸ hx')
  have hcV : ∀ x, D.map x = ((0 : E) : OnePoint E) → ∃ i, x ∈ V i := by
    intro x hx
    have hx' : x ∈ D.map ⁻¹' {((0 : E) : OnePoint E)} := hx
    rw [D.zero_fiber] at hx'
    obtain ⟨z, ⟨hz, hzW, hfz⟩, rfl⟩ := hx'
    obtain ⟨i, hi⟩ := hcover ⟨z, hz⟩ hzW hfz
    exact ⟨i, z, hi, rfl⟩
  have hdeg := homologicalDegree_sum_of_disjoint_open_supports D.map (fun i => (DU i).map)
    V hV hdV hcV (by
      intro i z hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact heq i x hx) (fun i => (DU i).map_off) k e e
  unfold degree
  rw [hdeg, Finset.mul_sum]

/-- A convenient compatibility condition for maps constructed with the same
collapse radius. -/
theorem degree_sum_of_common_radius {W : Set E} {f : C(closure W, E)} {y : E}
    (D : CompactifiedLocalMap W f y) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hUW : ∀ i, U i ⊆ W) (hd : Pairwise (Disjoint on U))
    (fU : ∀ i, C(closure (U i), E)) (DU : ∀ i, CompactifiedLocalMap (U i) (fU i) y)
    (hcompat : ∀ i (x : closure (U i)),
      fU i x = f ⟨x.val, closure_mono (hUW i) x.property⟩)
    (hr : ∀ i, (DU i).radius = D.radius)
    (hcover : ∀ x : closure W, (x : E) ∈ W → f x = y → ∃ i, (x : E) ∈ U i)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 1)) :
    D.degree e = ∑ i, (DU i).degree e := by
  apply D.degree_sum_of_eqOn U hU hd fU DU hcover _ k e
  intro i x hx
  rw [(DU i).map_coe ⟨x, subset_closure hx⟩,
    D.map_coe ⟨x, subset_closure (hUW i hx)⟩, hcompat, hr]

/-- Additivity is independent of all choices of collapse radius. The source
pieces may be disconnected and have arbitrary boundaries. -/
theorem degree_sum {W : Set E} {f : C(closure W, E)} {y : E}
    (D : CompactifiedLocalMap W f y) (hW : IsOpen W) (hK : IsCompact (closure W))
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hUW : ∀ i, U i ⊆ W)
    (hd : Pairwise (Disjoint on U)) (fU : ∀ i, C(closure (U i), E))
    (DU : ∀ i, CompactifiedLocalMap (U i) (fU i) y)
    (hcompat : ∀ i (x : closure (U i)),
      fU i x = f ⟨x.val, closure_mono (hUW i) x.property⟩)
    (hcover : ∀ x : closure W, (x : E) ∈ W → f x = y → ∃ i, (x : E) ∈ U i)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 1)) :
    D.degree e = ∑ i, (DU i).degree e := by
  classical
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.mp hK
  let B : Set (closure W) := {x | x.val ∉ ⋃ i, U i}
  have hB : IsClosed B := (isOpen_iUnion hU).isClosed_compl.preimage continuous_subtype_val
  have himage : IsClosed (f '' B) := (hB.isCompact.image f.continuous).isClosed
  have havoid : y ∈ (f '' B)ᶜ := by
    rintro ⟨x, hx, hfx⟩
    by_cases hxW : x.val ∈ W
    · exact hx (mem_iUnion.mpr (hcover x hxW hfx))
    · have hh := D.boundary_gap x hxW
      rw [hfx, dist_self] at hh
      exact (not_le.mpr D.radius_pos) hh
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himage.isOpen_compl y havoid
  have hgap : ∀ x : closure W, x.val ∉ ⋃ i, U i → r ≤ dist (f x) y := by
    intro x hx
    by_contra hdist
    exact hball (lt_of_not_ge hdist) ⟨x, hx, rfl⟩
  have hgapW : ∀ x : closure W, x.val ∉ W → r ≤ dist (f x) y := by
    intro x hx
    apply hgap x
    intro hxU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    exact hx (hUW i hi)
  have hKU : ∀ i, IsCompact (closure (U i)) := fun i =>
    hK.of_isClosed_subset isClosed_closure (closure_mono (hUW i))
  have hgapU : ∀ i (x : closure (U i)), x.val ∉ U i → r ≤ dist (fU i x) y := by
    intro i x hx
    rw [hcompat]
    apply hgap
    intro hx'
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
    by_cases hji : j = i
    · exact hx (hji ▸ hj)
    · exact disjoint_left.mp ((hd (Ne.symm hji)).closure_left (hU j)) x.property hj
  obtain ⟨G, hG, hout⟩ := exists_compactified_ball_map W hW hK f y r hr hgapW
  choose GU hGU hGUout using fun i =>
    exists_compactified_ball_map (U i) (hU i) (hKU i) (fU i) y r hr (hgapU i)
  let D' : CompactifiedLocalMap W f y := ⟨r, hr, hgapW, G, hG, hout⟩
  let DU' : ∀ i, CompactifiedLocalMap (U i) (fU i) y := fun i =>
    ⟨r, hr, hgapU i, GU i, hGU i, hGUout i⟩
  rw [D.degree_eq D' hW hK]
  calc
    D'.degree e = ∑ i, (DU' i).degree e :=
      D'.degree_sum_of_common_radius U hU hUW hd fU DU' hcompat (fun _ => rfl) hcover k e
    _ = ∑ i, (DU i).degree e := by
      apply Finset.sum_congr rfl
      intro i _
      exact (DU' i).degree_eq (DU i) (hU i) (hKU i) e

end CompactifiedLocalMap

end

end Submission.Seed.HSPort.hs_newman
