import Submission.Lib.ProjectedRankPersistence
import Submission.Lib.OrdinaryProjectionModel

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open Submission.Lib.OrdinaryProjectionModel
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

noncomputable section

theorem origin_stable_to_axis {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e)
    (hreg : d.Regular) :
    let Q := projectLaw d.ordinaryCoordinate d.law
    let H := d.ordinaryHaar
    ∀ᵐ s ∂H, ∀ (c : Bool) (b : ℚ), 0 < b → s ∈ stable Q H c (Ioo 0 (b:ℝ)) →
      s ∈ stable Q H c (Ioi 0) := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _⟩ := hd
  let : IsProbabilityMeasure d.haar := ⟨hprob⟩
  let H := d.ordinaryHaar
  let : IsFiniteMeasure H := d.haar.isFiniteMeasure_map _
  let Q := projectLaw d.ordinaryCoordinate d.law
  have hphase := phase_marginal_of_base hbase
  have hphase' : Measure.map (fun u : Entry ↦ u.1.2) Q = H := by
    exact (phase_projectLaw _ _).trans (congrArg (Measure.map _) hphase)
  have hπ : MeasurePreserving (project d.ordinaryCoordinate) d.haar H :=
    ⟨measurable_project _, rfl⟩
  refine ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun b ↦ ?_
  by_cases hb : 0 < b
  · have h := Submission.Lib.ProjectedRankPersistence.inherits_projectLaw hphase hπ measurableSet_Ioo (hreg.1 b hb) c
    filter_upwards [h, (domains_antitone (c := c) (subset_univ (Ioi 0)) measurableSet_Ioi .univ hphase').2]
      with s hs hs' _ hstable
    exact hs' (hs.2 hstable)
  · exact Eventually.of_forall fun _ hb' ↦ (hb hb').elim

private def wide (n : ℕ) := Ioo (1 / ((n:ℝ)+1)) ((n:ℝ)+10)

private theorem wide_mono : Monotone wide := by
  intro m n h
  have h' : (m:ℝ) ≤ n := by exact_mod_cast h
  exact Ioo_subset_Ioo (one_div_le_one_div_of_le (by positivity) (by linarith)) (by linarith)

private theorem exists_mem_wide {x : ℝ} (hx : 0 < x) : ∃ n, x ∈ wide n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max x x⁻¹)
  have h₁ := (le_max_right x x⁻¹).trans_lt hn
  have h₂ := (le_max_left x x⁻¹).trans_lt hn
  refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr ?_, by linarith⟩
  have h₃ := mul_lt_mul_of_pos_left h₁ hx
  rw [mul_inv_cancel₀ hx.ne'] at h₃
  linarith

private theorem ae_nonabsent_wide {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hphase : Measure.map (fun u : Entry ↦ u.1.2) Q = H) (c : Bool) :
    ∀ᵐ s ∂H, s ∉ absent Q H c (Ioi 0) → ∃ n, s ∉ absent Q H c (wide n) := by
  let A := ⋂ n, absent Q H c (wide n)
  have hA : MeasurableSet A := MeasurableSet.iInter fun _ ↦ measurableSet_absent
  have hsub (n : ℕ) : A ≤ᵐ[H] absent Q H c (wide n) :=
    Eventually.of_forall fun _ h ↦ mem_iInter.mp h n
  have hz n := (absent_on_iff hA (I := wide n) measurableSet_Ioo hphase).mp (hsub n)
  have haxis : A ≤ᵐ[H] absent Q H c (Ioi 0) := by
    apply (absent_on_iff hA measurableSet_Ioi hphase).mpr
    filter_upwards [ae_all_iff.mpr hz] with u hu h
    obtain ⟨n,hn⟩ := exists_mem_wide h.1
    exact hu n ⟨hn,h.2⟩
  filter_upwards [haxis] with s hs hnot
  by_contra! hn
  exact hnot (hs (mem_iInter.mpr hn))

/-- If both colours were globally common, each would have positive mass on the
same sufficiently large member of a countable exhaustion by wide bands. -/
theorem ae_not_both_common {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e)
    (hex : d.WideBandExclusion) :
    let Q := projectLaw d.ordinaryCoordinate d.law
    let H := d.ordinaryHaar
    ∀ᵐ s ∂H, ∀ c : Bool, s ∈ common Q H c (Ioi 0) → s ∉ common Q H (!c) (Ioi 0) := by
  obtain ⟨_,_,_,_, hm,_,_,_,_,_,hbase,_⟩ := hd
  let : IsProbabilityMeasure d.haar := ⟨hm⟩
  let Q := projectLaw d.ordinaryCoordinate d.law
  let H := d.ordinaryHaar
  let : IsFiniteMeasure H := d.haar.isFiniteMeasure_map _
  have hphase : Measure.map (fun u : Entry ↦ u.1.2) Q = H := by
    exact (phase_projectLaw _ _).trans (congrArg (Measure.map _) (phase_marginal_of_base hbase))
  have hnot (n : ℕ) : ∀ᵐ s ∂H, s ∉ common Q H false (wide n) ∩ common Q H true (wide n) := by
    apply measure_eq_zero_iff_ae_notMem.mp
    apply hex _ _ (by positivity)
    have hl : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf (c : Bool) : ∀ᵐ s ∂H, s ∈ common Q H c (Ioi 0) →
      ∀ᶠ n in atTop, s ∈ common Q H c (wide n) := by
    have hnest (m n : ℕ) : absent Q H c (wide n) ≤ᵐ[H] absent Q H c (wide m) ∨ n < m := by
      rcases le_or_gt m n with h | h
      · exact Or.inl (domains_antitone (wide_mono h) measurableSet_Ioo measurableSet_Ioo hphase).1
      · exact Or.inr h
    have hn (m n : ℕ) : ∀ᵐ s ∂H, m ≤ n → s ∈ absent Q H c (wide n) → s ∈ absent Q H c (wide m) := by
      rcases hnest m n with h | h
      · exact h.mono fun _ hs _ ↦ hs
      · exact Eventually.of_forall fun _ hle ↦ (h.not_ge hle).elim
    have hst (n : ℕ) : stable Q H c (Ioi 0) ≤ᵐ[H] stable Q H c (wide n) :=
      (domains_antitone (I := wide n) (fun _ h ↦ (by positivity : (0:ℝ)<1/((n:ℝ)+1)).trans h.1)
        measurableSet_Ioo measurableSet_Ioi hphase).2
    filter_upwards [ae_nonabsent_wide hphase c, ae_all_iff.mpr hst,
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hn m)] with s hp hs hn hcom
    obtain ⟨m,hm⟩ := hp hcom.1.ne'
    filter_upwards [eventually_ge_atTop m] with n hle
    exact (hs n (Or.inr hcom)).resolve_left (fun ha ↦ hm (hn m n hle ha))
  filter_upwards [hf false, hf true, ae_all_iff.mpr hnot] with s h₀ h₁ hnot c hc hc'
  have both : s ∈ common Q H false (Ioi 0) ∧ s ∈ common Q H true (Ioi 0) := by
    cases c
    · exact ⟨hc, hc'⟩
    · exact ⟨hc', hc⟩
  obtain ⟨n,hn⟩ := ((h₀ both.1).and (h₁ both.2)).exists
  exact hnot n hn

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
