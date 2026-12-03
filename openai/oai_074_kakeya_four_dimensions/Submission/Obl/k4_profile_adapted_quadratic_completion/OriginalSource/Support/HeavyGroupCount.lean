/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/HeavyGroupCount.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/HeavyGroupCount.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/HeavyGroupCount.lean. Existing attributions are retained below.
import Submission.Lib.K4OriginalGeometricReference.PotentialGroups
import Mathlib

/-!
# The heavy intercept group, in terms of events

Events of a source carry an intercept group label and a joint (base cell, signal bin) code. If
every occupied joint code is shared by at most `D` groups, the occupied codes number at most
`V / mesh³`, and every group of positive mass occupies at least `θ / (Kfill mesh³)` codes (base
filling), then some group carries at least `sourceMass θ / (Kfill D V)` of the mass
(accepted lib `exists_heavy_positive_potential_group_from_base_filling`). The group's own mass
cancels: no floor on a later selected group is assumed.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

noncomputable section

open MeasureTheory Set
open scoped Classical

/-- **Heavy group from codes.** -/
theorem heavy_group_of_codes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω)
    (grp : Ω → ℤ) (I₀ : Finset ℤ) (hI₀ : ∀ p ∈ S, grp p ∈ I₀)
    (code : Ω → Fin 4 → ℤ) (Sj : Finset (Fin 4 → ℤ)) (hSj : ∀ p ∈ S, code p ∈ Sj)
    {D θ Kfill mesh V : ℝ} (hD0 : 0 < D) (hθ : 0 < θ) (hK : 0 < Kfill) (hmesh : 0 < mesh)
    (hV : 0 < V)
    (hlists : ∀ J ∈ Sj, ((I₀.filter (fun i => ∃ p ∈ S, grp p = i ∧ code p = J)).card : ℝ) ≤ D)
    (hfill : ∀ i ∈ I₀, 0 < (μ (S ∩ grp ⁻¹' {i})).toReal →
      θ ≤ ((Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).card : ℝ) * Kfill * mesh ^ 3)
    (hjoint : (Sj.card : ℝ) * mesh ^ 3 ≤ V)
    {sourceMass : ℝ} (hsrc : 0 < sourceMass)
    (hsum : sourceMass ≤ ∑ i ∈ I₀, (μ (S ∩ grp ⁻¹' {i})).toReal) :
    ∃ i ∈ I₀, 0 < (μ (S ∩ grp ⁻¹' {i})).toReal ∧
      sourceMass * θ / (Kfill * D * V) ≤ (μ (S ∩ grp ⁻¹' {i})).toReal := by
  classical
  let I := {i // i ∈ I₀}
  let mass : I → ℝ := fun i => (μ (S ∩ grp ⁻¹' {i.1})).toReal
  let cells : I → Finset (Fin 4 → ℤ) := fun i => Sj.filter (fun J => ∃ p ∈ S, grp p = i.1 ∧ code p = J)
  let lists : (Fin 4 → ℤ) → Finset I := fun J =>
    Finset.univ.filter (fun i : I => ∃ p ∈ S, grp p = i.1 ∧ code p = J)
  have hmass : ∀ i, 0 ≤ mass i := fun _ => ENNReal.toReal_nonneg
  have hsum' : sourceMass ≤ ∑ i, mass i := by
    have : ∑ i : I, mass i = ∑ i ∈ I₀, (μ (S ∩ grp ⁻¹' {i})).toReal := by
      rw [← Finset.sum_coe_sort I₀]
    rw [this]; exact hsum
  have hsub : ∀ i, cells i ⊆ Sj := fun i => Finset.filter_subset _ _
  have hlistsMem : ∀ i J, J ∈ cells i → i ∈ lists J := by
    intro i J hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hJ).2⟩
  have hD : ∀ J ∈ Sj, ((lists J).card : ℝ) ≤ D := by
    intro J hJ
    refine le_trans ?_ (hlists J hJ)
    have hinj : (lists J).card ≤ (I₀.filter (fun i => ∃ p ∈ S, grp p = i ∧ code p = J)).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (by
          intro i hi
          exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
        (by intro i _ i' _ h; exact Subtype.ext h)
    exact_mod_cast hinj
  have hfilling : ∀ i, 0 < mass i → θ ≤ ((cells i).card : ℝ) * Kfill * mesh ^ 3 :=
    fun i hi => hfill i.1 i.2 hi
  obtain ⟨i, hi, hbound⟩ := Submission.Lib.K4OriginalGeometricReference.exists_heavy_positive_potential_group_from_base_filling
    Sj cells lists mass hθ hK hD0 hmesh hV hsrc hmass hsum' hsub hlistsMem hD hfilling hjoint
  exact ⟨i.1, i.2, hi, hbound⟩

/-- Distinct base codes of a group come from distinct joint codes, so base filling bounds the
group's joint-code count. -/
theorem card_base_le_card_joint {Ω : Type*} (S : Set Ω) (grp : Ω → ℤ) (i : ℤ)
    (code : Ω → Fin 4 → ℤ) (Sj : Finset (Fin 4 → ℤ)) (hSj : ∀ p ∈ S, code p ∈ Sj)
    (Sb : Finset (Fin 3 → ℤ)) (hSb : ∀ k ∈ Sb, ∃ p ∈ S, grp p = i ∧ Fin.init (code p) = k) :
    Sb.card ≤ (Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).card := by
  have hsub : Sb ⊆ (Sj.filter (fun J => ∃ p ∈ S, grp p = i ∧ code p = J)).image Fin.init := by
    intro k hk
    obtain ⟨p, hp, hg, hk'⟩ := hSb k hk
    exact Finset.mem_image.mpr ⟨code p, Finset.mem_filter.mpr ⟨hSj p hp, p, hp, hg, rfl⟩, hk'⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
