import Submission.Obl.E197__realizes_countable_phase_tower.Laws
import Submission.Obl.E197__realizes_backward_limit_on_retained_phases.FixedScale

namespace Submission.Obl.E197__realizes_countable_phase_tower

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation
open Submission.Obl.E197__realizes_backward_limit_on_retained_phases
open Filter Set Function MeasureTheory TopologicalSpace
open scoped Topology

noncomputable section

private theorem iterated_limit {X : Type*} [TopologicalSpace X] {f : ℕ × ℕ → X} {g : ℕ → X} {x : X}
    (hrow : ∀ n, Tendsto (fun j ↦ f (n,j)) atTop (𝓝 (g n))) (hg : Tendsto g atTop (𝓝 x)) :
    Tendsto f (atTop.curry atTop) (𝓝 x) := by
  apply tendsto_nhds.mpr
  intro U hU hx
  apply eventually_curry_iff.mpr
  filter_upwards [hg.eventually (hU.mem_nhds hx)] with n hn
  exact (hrow n).eventually (hU.mem_nhds hn)

private theorem neBot_rows : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
  constructor
  intro h
  have hf : ∀ᶠ _ : ℕ × ℕ in atTop.curry atTop, False := by simp [h]
  obtain ⟨n, hn⟩ := (eventually_curry_iff.mp hf).exists
  exact hn.exists.elim fun _ hfalse ↦ hfalse

private def rateFilter (G : AddSubgroup Phase) (γ : ℕ →₀ ℤ) : Filter ℝ := by
  classical
  exact if ∀ z ∈ G, characterValue γ z = 0 then 𝓝 0 else atTop

private theorem pull_character (γ : ℕ →₀ ℤ) (i : ℕ → ℕ) (z : Phase) :
    characterValue (γ.mapDomain i) z = characterValue γ (project i z) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

namespace Tower

variable {e : Bool → ℕ → ℕ} (T : Tower e)

private theorem pad_rates (γ : ℕ →₀ ℤ) :
    ∀ᶠ n in atTop, Tendsto (fun j ↦ (T.stage n).scale j *
      ‖characterValue γ (project (T.pad n) ((T.stage n).frequency j))‖)
      atTop (rateFilter T.group γ) := by
  classical
  filter_upwards [T.vanishes_iff γ] with n hγ
  obtain ⟨-, -, -, -, -, -, -, -, -, hrate, -⟩ := T.realizes n
  have h := hrate (γ.mapDomain (T.pad n))
  simp only [pull_character] at h
  by_cases hz : ∀ x ∈ T.group, characterValue γ x = 0
  · simpa only [rateFilter, ite_eq_left hz] using h.1 (hγ.mp hz)
  · have hn := mt hγ.mpr hz
    push Not at hn
    simpa only [rateFilter, ite_eq_right hz] using h.2 hn

/-- The empirical measure of a row, expressed in joint coordinates. -/
private def sample (he : AvoidingPartition e) (n j : ℕ) : FiniteMeasure Entry :=
  (empiricalFinite he ((T.realizes n).1 j) ((T.stage n).frequency j)).map
    (projectEntry (T.pad n))

private theorem sample_limit (he : AvoidingPartition e) (n : ℕ) :
    Tendsto (T.sample he n) atTop (𝓝 (T.padLaw n).toFiniteMeasure) :=
  FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (empirical_limit_of_realizes he (T.realizes n)) (continuous_projectEntry _)

private theorem sample_integral (he : AvoidingPartition e) (n j : ℕ) (f : BoundedContinuousFunction Entry ℝ) :
    (∫ u, f u ∂(T.sample he n j : Measure Entry)) =
      (∑' a : Bool × ℕ, Real.exp (-((e a.1 a.2 : ℝ)/(T.stage n).scale j)) *
        f (entryAt e ((T.stage n).scale j) (project (T.pad n) ((T.stage n).frequency j)) a)) /
          (T.stage n).scale j := by
  rw [sample, FiniteMeasure.toMeasure_map, integral_map (continuous_projectEntry _).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  exact integral_empirical e ((T.realizes n).1 j) ((T.stage n).frequency j)
    (fun u ↦ f (projectEntry (T.pad n) u))

/-- Select a single sequence from the two indices. All row limits first hold
along the iterated filter. Their countably many convergence requirements
generate a coarser filter that admits a sequence. -/
theorem realizes_limit (he : AvoidingPartition e) {P : Law} {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (hP : Tendsto (T.padLaw ∘ s) atTop (𝓝 P))
    (hn : P ∈ normalized (phaseMarginal P)) :
    ∃ (scale : ℕ → ℝ) (freq : ℕ → Phase),
      (⟨scale, freq, T.group, T.shift, phaseMarginal P, P, ordinary⟩ : Model).Realizes e ∧
      ∀ j, ∃ k : ℕ, scale j = (2 : ℝ)^k := by
  classical
  let N (t : ℕ × ℕ) := (T.stage (s t.1)).scale t.2
  let v (t : ℕ × ℕ) := project (T.pad (s t.1)) ((T.stage (s t.1)).frequency t.2)
  let R (t : ℕ × ℕ) := T.sample he (s t.1) t.2
  let rate (γ : ℕ →₀ ℤ) (t : ℕ × ℕ) := N t * ‖characterValue γ (v t)‖
  let rows := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  have hN : Tendsto N rows atTop :=
    Tendsto.curry (.of_forall fun n ↦ (T.realizes (s n)).2.1)
  have hv : Tendsto v rows (𝓝 T.shift) := by
    apply iterated_limit (g := fun n ↦ project (T.pad (s n)) (T.stage (s n)).shift) _ (T.tendsto_pad_shift.comp hs)
    intro n
    obtain ⟨-, -, -, -, -, -, -, hfreq, -⟩ := T.realizes (s n)
    exact (continuous_coords _).continuousAt.tendsto.comp hfreq
  have hrates (γ : ℕ →₀ ℤ) : Tendsto (rate γ) rows (rateFilter T.group γ) :=
    Tendsto.curry (hs.eventually (T.pad_rates γ))
  have hR : Tendsto R rows (𝓝 P.toFiniteMeasure) := iterated_limit (fun n ↦ T.sample_limit he (s n))
    ((ProbabilityMeasure.toFiniteMeasure_isEmbedding Entry).continuous.continuousAt.tendsto.comp hP)
  let F := comap N atTop ⊓ (comap v (𝓝 T.shift) ⊓
    (comap (fun t ↦ (R t).normalize) (𝓝 P.toFiniteMeasure.normalize) ⊓
    (comap (fun t ↦ (R t).mass) (𝓝 P.toFiniteMeasure.mass) ⊓
    ⨅ γ, comap (rate γ) (rateFilter T.group γ))))
  have hrows : rows.NeBot := neBot_rows
  have hle : rows ≤ F := by
    obtain ⟨hnorm, hmass⟩ := (FiniteMeasure.tendsto_normalize_iff_tendsto P.toFiniteMeasure_ne_zero).mpr hR
    exact le_inf (tendsto_iff_comap.mp hN) (le_inf (tendsto_iff_comap.mp hv)
      (le_inf (tendsto_iff_comap.mp hnorm) (le_inf (tendsto_iff_comap.mp hmass)
        (le_iInf fun γ ↦ tendsto_iff_comap.mp (hrates γ)))))
  have : F.NeBot := neBot_of_le hle
  have (γ : ℕ →₀ ℤ) : (rateFilter T.group γ).IsCountablyGenerated := by
    unfold rateFilter
    split <;> infer_instance
  have : F.IsCountablyGenerated := by dsimp only [F]; infer_instance
  obtain ⟨sel, hsel⟩ := F.exists_seq_tendsto
  simp only [F, tendsto_inf, tendsto_iInf, tendsto_comap_iff] at hsel
  obtain ⟨hscale, hfreq, hnorm, hmass, hrate⟩ := hsel
  have hemp : Tendsto (R ∘ sel) atTop (𝓝 P.toFiniteMeasure) :=
    (FiniteMeasure.tendsto_normalize_iff_tendsto P.toFiniteMeasure_ne_zero).mp ⟨hnorm, hmass⟩
  refine ⟨N ∘ sel, v ∘ sel, ?_, fun j ↦ T.dyadic _ _⟩
  refine ⟨fun j ↦ (T.realizes _).1 _, hscale, T.closed_group, T.shift_mem, measure_univ,
    T.limit_supported hs hP, fun x hx ↦ T.limit_invariant hs hP hx, hfreq, ?_,
    fun γ ↦ ⟨?_, ?_⟩, hn.1, hn.2, fun f ↦ ?_⟩
  · intro j d
    change (T.stage (s (sel j).1)).frequency _ (T.pad _ (ordinary d)) = _
    rw [pad_ordinary]
    obtain ⟨-, -, -, -, -, -, -, -, ho, -⟩ := T.realizes (s (sel j).1)
    exact ho _ _
  · intro hz
    simpa only [rateFilter, ite_eq_left hz, comp_def, rate] using hrate γ
  · rintro ⟨x, hx, hne⟩
    have hnonzero : ¬ ∀ y ∈ T.group, characterValue γ y = 0 := fun h ↦ hne (h x hx)
    simpa only [rateFilter, ite_eq_right hnonzero, comp_def, rate] using hrate γ
  · exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hemp f).congr'
      (.of_forall fun j ↦ T.sample_integral he _ _ f)

end Tower
end
end Submission.Obl.E197__realizes_countable_phase_tower
