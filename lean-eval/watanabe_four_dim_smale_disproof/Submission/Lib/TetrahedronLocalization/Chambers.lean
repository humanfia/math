import Submission.Lib.TetrahedronLocalization.Relabelling

/-!
# Integrating over configurations which meet all four surgery pieces

The pieces can vary over the square. The regions indexed by vertex bijections
give a measurable partition of the configurations that visit every piece.
-/

namespace Submission.Lib.TetrahedronLocalization

open Equiv Set MeasureTheory Function
open Submission.Lib.TetrahedronIntegral

noncomputable section

private theorem continuous_parameter : Continuous parameter := by
  delta parameter
  fun_prop

private theorem continuous_vertex (i : Fin 4) : Continuous (fun z ↦ vertex z i) := by
  delta vertex
  fun_prop

theorem measurableSet_configurations : MeasurableSet configurations := by
  change MeasurableSet ((parameter ⁻¹' square) ∩ {z | Injective (vertex z)})
  apply MeasurableSet.inter ((measurableSet_Icc.prod measurableSet_Icc).preimage continuous_parameter.measurable)
  change MeasurableSet {z : Total | ∀ (i j : Fin 4), vertex z i = vertex z j → i = j}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, imp_false]
    exact (measurableSet_eq_fun (continuous_vertex i).measurable
      (continuous_vertex j).measurable).compl

/-- In a labelled chamber, vertex `i` lies in piece `π i`. -/
def chamber (U : Fin 4 → Set (Base × E)) (π : Perm (Fin 4)) : Set Total :=
  {z | z ∈ configurations ∧ ∀ i, (parameter z, vertex z i) ∈ U (π i)}

/-- The configurations in which each of the four pieces receives a point. -/
def allPieces (U : Fin 4 → Set (Base × E)) : Set Total :=
  {z | z ∈ configurations ∧ ∀ j, ∃ i, (parameter z, vertex z i) ∈ U j}

theorem measurableSet_chamber {U : Fin 4 → Set (Base × E)} (hU : ∀ j, MeasurableSet (U j))
    (π : Perm (Fin 4)) : MeasurableSet (chamber U π) := by
  change MeasurableSet (configurations ∩ {z | ∀ i, (parameter z, vertex z i) ∈ U (π i)})
  refine measurableSet_configurations.inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ (hU (π i)).preimage (continuous_parameter.prodMk (continuous_vertex i)).measurable

private theorem chamber_pairwise {U : Fin 4 → Set (Base × E)} (hU : Pairwise (onFun Disjoint U)) :
    Pairwise (onFun Disjoint (chamber U)) := by
  intro π τ h
  obtain ⟨i, hi⟩ := not_forall.mp (mt Perm.ext h)
  exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (hU hi) (hx.2 i) (hy.2 i)

theorem allPieces_eq_union {U : Fin 4 → Set (Base × E)} (hU : Pairwise (onFun Disjoint U)) :
    allPieces U = ⋃ π, chamber U π := by
  classical
  ext z
  constructor
  · rintro ⟨hz, h⟩
    choose f hf using h
    have hinj : Injective f := by
      intro a b he
      by_contra hab
      exact Set.disjoint_left.mp (hU hab) (hf a) (he ▸ hf b)
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine Set.mem_iUnion.mpr ⟨e.symm, hz, fun i ↦ ?_⟩
    have hfi : f (e.symm i) = i := e.apply_symm_apply i
    simpa only [hfi] using hf (e.symm i)
  · intro h
    obtain ⟨π, hc, hπ⟩ := Set.mem_iUnion.mp h
    exact ⟨hc, fun j ↦ ⟨π.symm j, by simpa only [π.apply_symm_apply] using hπ (π.symm j)⟩⟩

private theorem preimage_chamber (U : Fin 4 → Set (Base × E)) (π : Perm (Fin 4)) :
    relabelVertices π ⁻¹' chamber U π = chamber U 1 := by
  ext z
  change (relabelVertices π z ∈ configurations ∧ ∀ i,
    (parameter (relabelVertices π z), vertex (relabelVertices π z) i) ∈ U (π i)) ↔ _
  simp only [relabelVertices_mem_configurations, parameter_relabelVertices, vertex_relabelVertices,
    chamber, Set.mem_ofPred_eq, Perm.one_apply]
  apply and_congr_right
  intro _
  exact ⟨fun h i ↦ by simpa only [π.apply_symm_apply] using h (π.symm i), fun h i ↦ h (π i)⟩

theorem integral_chamber {p : SmoothLoop} (w : Propagator p)
    {U : Fin 4 → Set (Base × E)} (hU : ∀ j, MeasurableSet (U j)) (π : Perm (Fin 4)) :
    (∫ z in chamber U π, density w.form z) = ∫ z in chamber U 1, density w.form z := by
  have h := (relabelVertices π).measurePreserving.setIntegral_preimage_emb
    (relabelVertices π).toHomeomorph.measurableEmbedding (density w.form) (chamber U π)
  rw [preimage_chamber] at h
  exact h.symm.trans (setIntegral_congr_fun (measurableSet_chamber hU 1)
    (fun _ hz ↦ density_relabelVertices w π hz.1))

/-- Each of the 24 ways of visiting disjoint pieces contributes equally, with positive sign.
Only integrability on the region where all pieces are visited is needed. -/
theorem integral_allPieces {p : SmoothLoop} (w : Propagator p)
    {U : Fin 4 → Set (Base × E)} (hU : ∀ j, MeasurableSet (U j)) (hd : Pairwise (onFun Disjoint U))
    (hint : IntegrableOn (density w.form) (allPieces U)) :
    (∫ z in allPieces U, density w.form z) = 24 * ∫ z in chamber U 1, density w.form z := by
  rw [allPieces_eq_union hd] at hint ⊢
  rw [integral_iUnion_fintype (measurableSet_chamber hU) (chamber_pairwise hd)
    (fun π ↦ hint.mono_set (Set.subset_iUnion _ π))]
  simp only [integral_chamber w hU, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

end

end Submission.Lib.TetrahedronLocalization
