-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/GraphPositions.lean.
-- Adapted from o150/x0392 at 715ed45, GraphPositions.lean.
-- Adapted from this LOT tree, o088/x0304, GraphPositions.lean at 739bae6.
import Mathlib
import ChallengeDeps

open Set LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- A free vertex can be placed in any open neighborhood while avoiding
every point, line and plane spanned by at most three previously placed vertices. -/
theorem choose_graph_vertex {ι : Type*} (p : ι → R3) (placed : Finset ι) {U : Set R3}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ s ⊆ placed, s.card ≤ 3 → z ∉ affineSpan ℝ (p '' (s : Set ι)) := by
  classical
  let T := placed.powerset.filter (fun s => s.card ≤ 3)
  let D (s : T) := affineSpan ℝ (p '' (s.val : Set ι))
  have proper (s : T) : D s ≠ ⊤ := by
    apply affineSpan_image_ne_top_of_encard_le_finrank
    rw [Set.encard_coe_eq_coe_finsetCard, show Module.finrank ℝ R3 = 3 by simp [R3]]
    exact_mod_cast (Finset.mem_filter.mp s.prop).2
  have hd (s : T) : Dense ((D s : Set R3)ᶜ) := by
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hm
    apply proper s
    have hh := isOpen_interior.affineSpan_eq_top hm
    exact top_unique (hh ▸ (affineSpan_le.mpr (interior_subset (s := (D s : Set R3)))))
  obtain ⟨z,hz,avoid⟩ := (dense_iInter_of_isOpen
    (fun s : T => (D s).isClosed_of_finiteDimensional.isOpen_compl) hd).inter_open_nonempty U ho hne
  exact ⟨z,hz,fun s hs hc => mem_iInter.mp avoid ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hc⟩⟩⟩

private theorem separating_coordinate (D : AffineSubspace ℝ R3) {z : R3} (hz : z ∉ D) :
    ∃ L : R3 →ᵃ[ℝ] ℝ, L z = 1 ∧ ∀ x ∈ D, L x = 0 := by
  obtain rfl | ⟨a,ha⟩ := D.eq_bot_or_nonempty
  · exact ⟨AffineMap.const ℝ R3 1,rfl,fun _ hx => False.elim hx⟩
  have hn : z - a ∉ D.direction := fun h => hz ((D.vsub_right_mem_direction_iff_mem ha z).mp h)
  obtain ⟨f,hn,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let L := (f (z-a))⁻¹ • (f.toAffineMap - AffineMap.const ℝ R3 (f a))
  have hL (x : R3) : L x = (f (z-a))⁻¹ * f (x-a) := by simp [L]
  refine ⟨L,by rw [hL,inv_mul_cancel₀ hn],fun x hx => ?_⟩
  have zero : f (x-a) = 0 := hker (D.vsub_mem_direction hx ha)
  rw [hL,zero,mul_zero]

/-- Every scalar affine test on the fixed vertices of a set of at most four
vertices extends across its free vertices, with arbitrary prescribed values. -/
def InterpolatesGraphVertices {ι : Type*} (p : ι → R3) (fixed placed : Finset ι) : Prop :=
  ∀ s ⊆ placed, s.card ≤ 4 → ∀ w : ι → ℝ,
    (∃ A : R3 →ᵃ[ℝ] ℝ, ∀ j ∈ s, j ∈ fixed → A (p j) = w j) →
    ∃ B : R3 →ᵃ[ℝ] ℝ, ∀ j ∈ s, B (p j) = w j

/-- Relative general position for finite graphs. The initial vertex
positions on the fixed subgraph may satisfy arbitrary affine dependencies. -/
theorem position_graph_vertices {ι : Type*} [DecidableEq ι] (fixed free : Finset ι)
    (p : ι → R3) (U : ι → Set R3) (ho : ∀ i ∈ free, IsOpen (U i))
    (hne : ∀ i ∈ free, (U i).Nonempty) (dis : Disjoint fixed free) :
    ∃ q : ι → R3, (∀ i ∈ fixed, q i = p i) ∧ (∀ i ∈ free, q i ∈ U i) ∧
      InterpolatesGraphVertices q fixed (fixed ∪ free) := by
  classical
  induction free using Finset.induction_on with
  | empty =>
    refine ⟨p,by simp,by simp,?_⟩
    intro s hs _ w marked
    obtain ⟨A,hA⟩ := marked
    exact ⟨A,fun j hj => hA j hj (by simpa using hs hj)⟩
  | @insert i t hi ih =>
    have incl : t ⊆ insert i t := Finset.subset_insert _ _
    obtain ⟨q,hfix,hU,hinterp⟩ := ih (fun j hj => ho j (incl hj))
      (fun j hj => hne j (incl hj)) (dis.mono_right incl)
    let old := fixed ∪ t
    have ni : i ∉ fixed := fun h => Finset.disjoint_left.mp dis h (Finset.mem_insert_self ..)
    have no : i ∉ old := fun h => (Finset.mem_union.mp h).elim ni hi
    obtain ⟨z,hz,avoid⟩ := choose_graph_vertex q old (ho i (Finset.mem_insert_self ..))
      (hne i (Finset.mem_insert_self ..))
    let q' := Function.update q i z
    have here : q' i = z := Function.update_self ..
    have same {j} (hj : j ∈ old) : q' j = q j := Function.update_of_ne (show j ≠ i from fun e => no (e ▸ hj)) ..
    refine ⟨q',fun j hj => (same (Finset.mem_union_left _ hj)).trans (hfix j hj),?_,?_⟩
    · intro j hj
      obtain rfl | h := Finset.mem_insert.mp hj
      · exact here ▸ hz
      · exact same (Finset.mem_union_right _ h) ▸ hU j h
    intro s hs hc w marked
    have oldmem {j} (hj : j ∈ s) (hn : j ≠ i) : j ∈ old := by
      rcases Finset.mem_union.mp (hs hj) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ ((Finset.mem_insert.mp h).resolve_left hn)
    obtain ⟨A,hA⟩ := marked
    by_cases mem : i ∈ s
    · let r := s.erase i
      have sub : r ⊆ old := fun j hj => oldmem (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
      have small : r.card ≤ 3 := by
        dsimp [r]
        rw [Finset.card_erase_of_mem mem]
        omega
      obtain ⟨B,hB⟩ := hinterp r sub (by omega) w ⟨A,fun j hj h => by
        rw [← same (sub hj)]
        exact hA j (Finset.mem_erase.mp hj).2 h⟩
      obtain ⟨L,one,zero⟩ := separating_coordinate _ (avoid r sub small)
      refine ⟨B + (w i - B z) • L,fun j hj => ?_⟩
      by_cases eq : j = i
      · subst j
        simp [here,one]
      · have hj' : j ∈ r := Finset.mem_erase.mpr ⟨eq,hj⟩
        have hz' := zero (q j) (mem_affineSpan ℝ (mem_image_of_mem q (show j ∈ (r : Set ι) from hj')))
        simp [same (sub hj'),hB j hj',hz']
    · have sub : s ⊆ old := fun j hj => oldmem hj (fun e => mem (e ▸ hj))
      obtain ⟨B,hB⟩ := hinterp s sub hc w ⟨A,fun j hj h => same (sub hj) ▸ hA j hj h⟩
      exact ⟨B,fun j hj => (congrArg B (same (sub hj))).trans (hB j hj)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
