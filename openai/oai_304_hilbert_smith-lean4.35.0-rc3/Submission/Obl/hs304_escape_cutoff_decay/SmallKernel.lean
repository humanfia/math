import Mathlib

/-!
# A small symmetric continuous Haar kernel

Choose a compact symmetric identity neighbourhood whose triple product lies in
any prescribed identity neighbourhood, then symmetrize a Urysohn cutoff in it.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology
open scoped Pointwise

/-- The topological kernel choices for the variational construction. -/
theorem exists_small_symmetric_kernel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (K : Set G) (hK : K ∈ nhds (1 : G)) :
    ∃ (S : Set G) (v : G → ℝ), IsCompact S ∧ S ∈ nhds (1 : G) ∧ S⁻¹ = S ∧
      (S⁻¹ * S) * S ⊆ K ∧ Continuous v ∧ HasCompactSupport v ∧ v 1 = 1 ∧
      (∀ x : G, v x⁻¹ = v x) ∧ (∀ x : G, 0 ≤ v x) ∧ (∀ x : G, v x ≤ 1) ∧
      Function.support v ⊆ S := by
  obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨U, hUn, hUc, hUinv, hUU⟩ :=
    exists_closed_nhds_one_inv_eq_mul_subset (inter_mem hK hCn)
  obtain ⟨S, hSn, hSc, hSinv, hSS⟩ := exists_closed_nhds_one_inv_eq_mul_subset hUn
  have h1U : (1 : G) ∈ U := mem_of_mem_nhds hUn
  have h1S : (1 : G) ∈ S := mem_of_mem_nhds hSn
  have hSU : S ⊆ U := fun x hx => hSS ⟨x, hx, 1, h1S, by simp⟩
  have hUC : U ⊆ C := fun x hx => (hUU ⟨x, hx, 1, h1U, by simp⟩).2
  have hScompact : IsCompact S := hCc.of_isClosed_subset hSc (hSU.trans hUC)
  have hsmall : (S⁻¹ * S) * S ⊆ K := by
    rw [hSinv]
    exact (Set.mul_subset_mul hSS hSU).trans (fun x hx => (hUU hx).1)
  have h1int : (1 : G) ∈ interior S := mem_interior_iff_mem_nhds.mpr hSn
  obtain ⟨b, hb1, hbc, hbs, hbbound⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (K := ({1} : Set G)) (V := interior S) isCompact_singleton isOpen_interior
      (Set.singleton_subset_iff.mpr h1int)
  have hb_one : b 1 = 1 := hb1 (Set.mem_singleton 1)
  have hbzero : ∀ x : G, x ∉ S → b x = 0 := by
    intro x hx
    by_contra h
    exact hx (interior_subset (hbs (subset_tsupport b h)))
  have hinv : ∀ x : G, x⁻¹ ∈ S → x ∈ S := by
    intro x hx
    have hh : (x⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hx
    simpa only [inv_inv, hSinv] using hh
  let v : G → ℝ := fun x => (b x + b x⁻¹) / 2
  have hvs : Function.support v ⊆ S := by
    intro x hx
    by_contra h
    have hz1 := hbzero x h
    have hz2 := hbzero x⁻¹ (fun hx' => h (hinv x hx'))
    exact hx (by simp [v, hz1, hz2])
  refine ⟨S, v, hScompact, hSn, hSinv, hsmall, ?_,
    HasCompactSupport.of_support_subset_isCompact hScompact hvs, ?_, ?_, ?_, ?_, hvs⟩
  · exact (b.continuous.add (b.continuous.comp continuous_inv)).div_const 2
  · simp [v, hb_one]
  · intro x
    simp only [v, inv_inv, add_comm]
  · intro x
    dsimp [v]
    linarith [(hbbound x).1, (hbbound x⁻¹).1]
  · intro x
    dsimp [v]
    linarith [(hbbound x).2, (hbbound x⁻¹).2]

open MeasureTheory MeasureTheory.Measure in
/-- A continuous kernel equal to one at the identity has a compact trial set of
positive finite Haar measure on whose pair differences it exceeds `3/4`. -/
theorem exists_kernel_trial_set
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ]
    {S : Set G} (hSc : IsCompact S) (hSn : S ∈ nhds (1 : G))
    {v : G → ℝ} (hv : Continuous v) (hv1 : v 1 = 1) :
    ∃ W : Set G, IsCompact W ∧ W ∈ nhds (1 : G) ∧ W ⊆ S ∧
      (∀ s ∈ W, ∀ t ∈ W, (3 / 4 : ℝ) < v (s⁻¹ * t)) ∧ 0 < μ.real W := by
  have hpeak : (3 / 4 : ℝ) < v 1 := by rw [hv1]; norm_num
  have hUn : {x : G | (3 / 4 : ℝ) < v x} ∈ nhds (1 : G) :=
    hv.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpeak)
  obtain ⟨W, hWn, hWc, hWinv, hWW⟩ :=
    exists_closed_nhds_one_inv_eq_mul_subset (inter_mem hUn hSn)
  have h1W : (1 : G) ∈ W := mem_of_mem_nhds hWn
  have hWS : W ⊆ S := fun x hx => (hWW ⟨x, hx, 1, h1W, by simp⟩).2
  have hWcomp : IsCompact W := hSc.of_isClosed_subset hWc hWS
  refine ⟨W, hWcomp, hWn, hWS, ?_, ?_⟩
  · intro s hs t ht
    have hsi : s⁻¹ ∈ W := by
      have hh : s⁻¹ ∈ W⁻¹ := Set.inv_mem_inv.mpr hs
      simpa only [hWinv] using hh
    exact (hWW ⟨s⁻¹, hsi, t, ht, rfl⟩).1
  · have hpos : 0 < μ W := measure_pos_of_mem_nhds (μ := μ) hWn
    exact ENNReal.toReal_pos hpos.ne' hWcomp.measure_ne_top

end Submission.Obl.hs304_escape_cutoff_decay
