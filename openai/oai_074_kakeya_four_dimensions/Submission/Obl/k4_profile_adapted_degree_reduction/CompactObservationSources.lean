import Submission.Obl.k4_profile_adapted_degree_reduction.CompactCellMenus

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Classical

noncomputable section

/-- Compactify a finite family of ACTUAL observation images, charging
only an arbitrarily small original-law omission. Together with the
compact-menu lemma this retains pointwise list multiplicity on every
sufficiently fine actual native cell. -/
theorem compactify_finite_observation_sources
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ]
    (O : X → CompactGridCensus.Observation) (hO : Measurable O)
    (F : ι → Set X) (hF : ∀ i, MeasurableSet (F i))
    (hImage : ∀ i, MeasurableSet (O '' F i)) (n : ℕ)
    (hpoint : ∀ x, (Finset.univ.filter (fun i => x ∈ O '' F i)).card ≤ n)
    {loss : ENNReal} (hloss : loss ≠ 0) :
    ∃ K : ι → Set CompactGridCensus.Observation, ∃ bad : Set X,
      MeasurableSet bad ∧ μ bad ≤ loss ∧
      (∀ i, K i ⊆ O '' F i ∧ IsCompact (K i) ∧
        ∀ x ∈ F i, x ∉ bad → O x ∈ K i) ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∀ code : CompactGridCensus.Code,
          (Finset.univ.filter (fun i => (CompactGridCensus.cell mesh code ∩ K i).Nonempty)).card ≤ n := by
  let denom : ENNReal := (Fintype.card ι : ENNReal)+1
  let ε := loss/denom
  have hdenom : denom ≠ 0 := by positivity
  have hdenomTop : denom ≠ ⊤ := by finiteness
  have hε : ε ≠ 0 := by simp only [ε,ne_eq,ENNReal.div_eq_zero_iff]; tauto
  have hchoose (i : ι) : ∃ K, K ⊆ O '' F i ∧ IsCompact K ∧
      ((μ.restrict (F i)).map O) ((O '' F i) \ K) < ε :=
    (hImage i).exists_isCompact_sdiff_lt (measure_ne_top _ _) hε
  choose K hKsub hK hKloss using hchoose
  let omitted (i : ι) := F i \ O ⁻¹' K i
  have hOm (i : ι) : MeasurableSet (omitted i) := (hF i).diff ((hK i).measurableSet.preimage hO)
  have hOriginal (i : ι) : μ (omitted i) ≤ ε := by
    have heq : ((μ.restrict (F i)).map O) ((O '' F i) \ K i) = μ (omitted i) := by
      rw [Measure.map_apply hO ((hImage i).diff (hK i).measurableSet),
        Measure.restrict_apply (((hImage i).diff (hK i).measurableSet).preimage hO)]
      congr 1
      ext x
      change (O x ∈ O '' F i ∧ O x ∉ K i) ∧ x ∈ F i ↔ x ∈ F i ∧ O x ∉ K i
      constructor
      · exact fun hx => ⟨hx.2,hx.1.2⟩
      · exact fun hx => ⟨⟨mem_image_of_mem O hx.1,hx.2⟩,hx.1⟩
    have hh := hKloss i
    rw [heq] at hh
    exact hh.le
  let bad := ⋃ i, omitted i
  have hbad : MeasurableSet bad := MeasurableSet.iUnion hOm
  have hbudget : μ bad ≤ loss := by
    calc
      _ ≤ ∑ i, μ (omitted i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : ι, ε := Finset.sum_le_sum (fun i _ => hOriginal i)
      _ = (Fintype.card ι : ENNReal)*ε := by simp
      _ ≤ denom*ε := mul_le_mul' (by dsimp [denom]; exact le_add_right le_rfl) le_rfl
      _ = loss := by dsimp [ε]; exact ENNReal.mul_div_cancel hdenom hdenomTop
  have hpointK : ∀ x, (Finset.univ.filter (fun i => x ∈ K i)).card ≤ n := by
    intro x
    apply (Finset.card_le_card ?_).trans (hpoint x)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hKsub i (Finset.mem_filter.mp hi).2⟩
  obtain ⟨meshMax,hmax,hgrid⟩ := compact_grid_small_cell_multiplicity K hK n hpointK
  refine ⟨K,bad,hbad,hbudget,?_,meshMax,hmax,hgrid⟩
  intro i
  refine ⟨hKsub i,hK i,?_⟩
  intro x hx hnot
  by_contra hn
  exact hnot (mem_iUnion.mpr ⟨i,hx,hn⟩)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
