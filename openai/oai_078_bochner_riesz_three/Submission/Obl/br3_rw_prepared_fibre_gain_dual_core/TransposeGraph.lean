/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/TransposeGraph.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Lib.BR3PreparedDualGain

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PreparedDualGain

/-- A subgraph of the reflected reverse graph transposes back to a
subgraph of the actual original assignments. -/
theorem transpose_subset_original (P Z : Finset Plane) (F V : Plane → Finset Plane)
    (hV : ∀ y ∈ Z, V y ⊆ Submission.Lib.BR3PreparedDualGain.dualFamily P F y) :
    ∀ x : Plane, Submission.Lib.BR3PreparedDualGain.dualFamily Z V x ⊆ F x := by
  classical
  intro x l hl
  obtain ⟨y, hy, hyl⟩ := mem_image.mp hl
  obtain ⟨hyZ, hxy⟩ := mem_filter.mp hy
  obtain ⟨v, hv, hvx⟩ := mem_image.mp (hV y hyZ hxy)
  have hvx' : v = x := dual_injective hvx
  subst v
  have hlF := (mem_filter.mp hv).2
  rwa [hyl] at hlF

/-- Every primal reverse fibre is contained in the reflection of its
actual dual row. Consequently every prefix covering bound is inherited
by all subsequent primal subgraphs. -/
theorem transpose_reverse_subset (P Z : Finset Plane) (V : Plane → Finset Plane) (l : Plane) :
    reverseFibre P (Submission.Lib.BR3PreparedDualGain.dualFamily Z V) l ⊆
      (V (dual l)).image dual := by
  classical
  intro x hx
  obtain ⟨_, hl⟩ := mem_filter.mp hx
  obtain ⟨y, hy, hyl⟩ := mem_image.mp hl
  obtain ⟨_, hxy⟩ := mem_filter.mp hy
  have hy : y = dual l := by rw [← hyl, dual_dual]
  subst y
  exact mem_image.mpr ⟨dual x, hxy, dual_dual x⟩

/-- Transposing preserves the entire edge population when the original
point set contains every dual fibre. No balancing or separation is used. -/
theorem transpose_mass (P Z : Finset Plane) (V : Plane → Finset Plane)
    (hV : ∀ y ∈ Z, V y ⊆ P.image dual) :
    (∑ x ∈ P, ((Submission.Lib.BR3PreparedDualGain.dualFamily Z V x).card : ℝ)) =
      ∑ y ∈ Z, ((V y).card : ℝ) := by
  classical
  simp only [Submission.Lib.BR3PreparedDualGain.dualFamily, dual_card]
  calc
    _ = ∑ x ∈ P.image dual, ((reverseFibre Z V x).card : ℝ) := by
      rw [sum_image (fun x _ y _ h => dual_injective h)]
    _ = ∑ y ∈ Z, ((V y ∩ P.image dual).card : ℝ) := reverse_mass_eq Z (P.image dual) V
    _ = _ := sum_congr rfl (fun y hy => by rw [inter_eq_left.mpr (hV y hy)])

/-- Every line in the transposed graph is the reflection of an actual
selected dual vertex. -/
theorem transpose_union_subset (P Z : Finset Plane) (V : Plane → Finset Plane) :
    P.biUnion (Submission.Lib.BR3PreparedDualGain.dualFamily Z V) ⊆ Z.image dual := by
  classical
  intro l hl
  obtain ⟨x, _, hl⟩ := mem_biUnion.mp hl
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hl
  exact mem_image_of_mem dual (mem_filter.mp hy).1

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
