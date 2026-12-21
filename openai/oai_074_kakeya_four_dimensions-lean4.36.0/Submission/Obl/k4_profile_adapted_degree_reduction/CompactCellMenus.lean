import Submission.Obl.k4_profile_adapted_degree_reduction.CompactGridCensus

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set Metric Classical

noncomputable section

/-- For a FINITE compact family, bounded pointwise multiplicity persists
on every sufficiently small cell. The mesh may depend on the family;
there is no quantitative lower bound or cardinality cost. -/
theorem compact_family_small_cell_multiplicity
    {X ι : Type*} [MetricSpace X] [Fintype ι]
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    (hpoint : ∀ x : X, (Finset.univ.filter (fun i => x ∈ K i)).card ≤ n) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ Cell : Set X,
      (∀ x ∈ Cell, ∀ y ∈ Cell, dist x y < radius) →
      (Finset.univ.filter (fun i => (Cell ∩ K i).Nonempty)).card ≤ n := by
  classical
  let Menus := {J : Finset ι // J.card ≤ n}
  let U : Menus → Set X := fun J => ⋂ i ∈ (Finset.univ \ J.val), (K i)ᶜ
  have hU (J : Menus) : IsOpen (U J) :=
    isOpen_biInter_finset (fun i _ => (hK i).isClosed.isOpen_compl)
  have hcover : (⋃ i, K i) ⊆ ⋃ J : Menus, U J := by
    intro x _
    let J := Finset.univ.filter (fun i => x ∈ K i)
    refine mem_iUnion.mpr ⟨⟨J,hpoint x⟩,?_⟩
    apply mem_iInter₂.mpr
    intro i hi
    have hn : i ∉ J := (Finset.mem_sdiff.mp hi).2
    change x ∉ K i
    simpa only [J,Finset.mem_filter,Finset.mem_univ,true_and] using hn
  obtain ⟨radius,hradius,hsmall⟩ := lebesgue_number_lemma_of_metric
    (isCompact_iUnion hK) hU hcover
  refine ⟨radius,hradius,?_⟩
  intro Cell hdiam
  let touched := Finset.univ.filter (fun i => (Cell ∩ K i).Nonempty)
  change touched.card ≤ n
  by_cases hempty : touched = ∅
  · simpa only [hempty,Finset.card_empty] using (Nat.zero_le n)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨x,hxCell,hxK⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨J,hball⟩ := hsmall x (mem_iUnion.mpr ⟨i,hxK⟩)
  apply (Finset.card_le_card (show touched ⊆ J.val from ?_)).trans J.property
  intro i hi
  obtain ⟨y,hyCell,hyK⟩ := (Finset.mem_filter.mp hi).2
  by_contra hn
  have hyU := hball (show y ∈ ball x radius from by
    rw [mem_ball,dist_comm]
    exact hdiam x hxCell y hyCell)
  have hyNot : y ∉ K i := mem_iInter₂.mp hyU i
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  exact hyNot hyK

/-- Apply compact multiplicity to the actual native base mesh, keeping
the SAME original discrete hidden code. -/
theorem compact_grid_small_cell_multiplicity
    {ι : Type*} [Fintype ι]
    (K : ι → Set CompactGridCensus.Observation) (hK : ∀ i, IsCompact (K i)) (n : ℕ)
    (hpoint : ∀ x, (Finset.univ.filter (fun i => x ∈ K i)).card ≤ n) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ code : CompactGridCensus.Code,
        (Finset.univ.filter (fun i => (CompactGridCensus.cell mesh code ∩ K i).Nonempty)).card ≤ n := by
  obtain ⟨radius,hradius,hcells⟩ := compact_family_small_cell_multiplicity K hK n hpoint
  refine ⟨radius/2,by positivity,?_⟩
  intro mesh hmesh hsmall code
  apply hcells
  intro x hx y hy
  have hxcode := (CompactGridCensus.mem_cell_iff mesh code x).mp hx
  have hycode := (CompactGridCensus.mem_cell_iff mesh code y).mp hy
  have hbase : dist x.1 y.1 ≤ mesh := by
    rw [dist_pi_le_iff hmesh.le]
    intro i
    rw [Real.dist_eq]
    exact Submission.Lib.K4AffineMeshCaps.meshBox_coordinate_distance hmesh
      (congrArg Prod.fst hxcode) (congrArg Prod.fst hycode) i
  have hint : x.2 = y.2 := (congrArg Prod.snd hxcode).trans (congrArg Prod.snd hycode).symm
  rw [Prod.dist_eq,hint,dist_self,max_eq_left dist_nonneg]
  exact hbase.trans_lt (by linarith)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
