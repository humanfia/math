import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.Factors

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory Set Submission.Lib.RankedDilation
open scoped ENNReal Topology ProbabilityTheory
noncomputable section

private local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private def occupied (c : Bool) (I : Set ℝ) : Set Entry := {u | u.1.1 ∈ I ∧ u.2.1 = c}

private theorem measurableSet_occupied (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (occupied c I) :=
  (measurable_fst.fst hI).inter (measurable_snd.fst (measurableSet_singleton _))

private def bandDensity (P : Law) (μ : Measure Phase) (c : Bool) (I : Set ℝ) :=
  (bandRanks P c I).fst.rnDeriv μ

private theorem bandRanks_mono (P : Law) (c : Bool) {I J : Set ℝ} (hIJ : I ⊆ J) :
    bandRanks P c I ≤ bandRanks P c J :=
  Measure.map_mono (Measure.restrict_mono_set _ fun _ h ↦ ⟨hIJ h.1, h.2⟩) (by fun_prop)

private theorem fst_bandRanks (P : Law) (c : Bool) (I : Set ℝ) :
    (bandRanks P c I).fst =
      ((P : Measure Entry).restrict (occupied c I)).map (fun u ↦ u.1.2) := by
  change Measure.map Prod.fst (Measure.map _ _) = _
  rw [Measure.map_map measurable_fst (measurable_fst.snd.prodMk measurable_snd.snd)]
  rfl

private theorem ae_common_of_subset {P : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    (c : Bool) {I J : Set ℝ} (hIJ : I ⊆ J) :
    ∀ᵐ s ∂μ, s ∈ common P μ c J → 0 < bandDensity P μ c I s → s ∈ common P μ c I := by
  let ρ := bandRanks P c I
  let τ := bandRanks P c J
  have hac : ρ ≪ τ := Measure.absolutelyContinuous_of_le (bandRanks_mono _ _ hIJ)
  have hdis : ρ.fst ⊗ₘ ρ.condKernel ≪ τ.fst ⊗ₘ τ.condKernel := by
    rwa [Measure.disintegrate, Measure.disintegrate]
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hdis.kernel_of_compProd]
    with s hs hcommon hpos
  obtain ⟨r, hr⟩ := hcommon.2
  exact ⟨hpos, r, (hs hpos.ne').ae_le hr⟩

/-- Nested intervals of ratio greater than eight covering the whole positive axis. -/
private def wideBand (n : ℕ) : Set ℝ := Ioo (1 / ((n : ℝ) + 1)) (n + 10)

private theorem wideBand_mono : Monotone wideBand := by
  intro m n h
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Ioo_subset_Ioo (one_div_le_one_div_of_le (by positivity) (by linarith)) (by linarith)

private theorem exists_mem_wideBand {x : ℝ} (hx : 0 < x) : ∃ n, x ∈ wideBand n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max x x⁻¹)
  have hl := lt_of_le_of_lt (le_max_right x x⁻¹) hn
  have hu := lt_of_le_of_lt (le_max_left x x⁻¹) hn
  refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr ?_, by linarith⟩
  have h := mul_lt_mul_of_pos_left hl hx
  rw [mul_inv_cancel₀ hx.ne'] at h
  linarith

private theorem ae_positive_some_band {P : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    (hphase : (P : Measure Entry).map (fun u ↦ u.1.2) = μ) (c : Bool) :
    ∀ᵐ s ∂μ, 0 < bandDensity P μ c (Ioi 0) s →
      ∀ᶠ n in atTop, 0 < bandDensity P μ c (wideBand n) s := by
  let pos (n : ℕ) (s : Phase) := 0 < bandDensity P μ c (wideBand n) s
  have hm (n : ℕ) : MeasurableSet {s | pos n s} :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hp (n : ℕ) : ∀ᵐ u ∂(P : Measure Entry), u ∈ occupied c (wideBand n) → pos n u.1.2 := by
    have hac : (bandRanks P c (wideBand n)).fst ≪ μ := by
      rw [fst_bandRanks, ← hphase]
      exact Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self
        measurable_fst.snd)
    have h : ∀ᵐ s ∂(bandRanks P c (wideBand n)).fst, pos n s := Measure.rnDeriv_pos hac
    rw [fst_bandRanks] at h
    exact (ae_restrict_iff' (measurableSet_occupied _ measurableSet_Ioo)).mp
      (ae_of_ae_map measurable_fst.snd.aemeasurable h)
  suffices h : ∀ᵐ s ∂(bandRanks P c (Ioi 0)).fst, ∀ᶠ n in atTop, pos n s from
    (Measure.ae_rnDeriv_ne_zero_imp_of_ae μ h).mono fun _ h hp ↦ h hp.ne'
  rw [fst_bandRanks, ae_map_iff measurable_fst.snd.aemeasurable]
  · apply (ae_restrict_iff' (measurableSet_occupied _ measurableSet_Ioi)).mpr
    filter_upwards [ae_all_iff.mpr hp] with u hu humem
    obtain ⟨N, hN⟩ := exists_mem_wideBand humem.1
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hu n ⟨wideBand_mono hn hN, humem.2⟩⟩
  · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion (fun n ↦ MeasurableSet.iInter (fun m ↦
      MeasurableSet.iInter (fun _ : n ≤ m ↦ hm m)))

/-- Common ranks with positive mass on the full positive axis restrict to a single
wide band for both colours at almost every residue with both such ranks. -/
theorem global_common_inter_null {P : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    (hphase : (P : Measure Entry).map (fun u ↦ u.1.2) = μ)
    (hw : ∀ a b : ℝ, 0 < a → 8 * a < b →
      μ (common P μ false (Ioo a b) ∩ common P μ true (Ioo a b)) = 0) :
    μ (common P μ false (Ioi 0) ∩ common P μ true (Ioi 0)) = 0 := by
  have small (c : Bool) (n : ℕ) : ∀ᵐ s ∂μ, s ∈ common P μ c (Ioi 0) →
      0 < bandDensity P μ c (wideBand n) s → s ∈ common P μ c (wideBand n) :=
    ae_common_of_subset c (fun _ h ↦ lt_trans (by positivity) h.1)
  have excl (n : ℕ) : ∀ᵐ s ∂μ, s ∉ common P μ false (wideBand n) ∩ common P μ true (wideBand n) := by
    apply measure_eq_zero_iff_ae_notMem.mp
    apply hw _ _ (by positivity)
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_positive_some_band hphase false, ae_positive_some_band hphase true,
    ae_all_iff.mpr (small false), ae_all_iff.mpr (small true), ae_all_iff.mpr excl]
    with s hf ht hf' ht' he hs
  obtain ⟨n, hn, hn'⟩ := ((hf hs.1.1).and (ht hs.2.1)).exists
  exact he n ⟨hf' n hs.1 hn, ht' n hs.2 hn'⟩

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
