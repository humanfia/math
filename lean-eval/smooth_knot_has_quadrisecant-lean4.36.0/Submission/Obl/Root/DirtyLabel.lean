import Submission.Seed.Quadrisecant.DirtySet

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.Root

noncomputable def dirtyLabel (r : ℝ → Space) (δ t₀ : ℝ) (p : ℝ × ℝ) : ℤ :=
  ⌊(hit r δ p - t₀) / period⌋

lemma hit_sub_div_not_int {r : ℝ → Space} (hr : IsSmoothKnot r)
    {δ t₀ : ℝ} (hδ : 0 < δ) (hmax : ∀ t, ‖r t‖ ≤ ‖r t₀‖)
    {p : ℝ × ℝ} (hp : p ∈ dirtySet r δ) (n : ℤ) :
    (hit r δ p - t₀) / period ≠ (n : ℝ) := by
  intro heq
  have hhit : hit r δ p = t₀ + n * period := by
    have := (div_eq_iff (ne_of_gt period_pos)).mp heq
    linarith
  have hmem := hit_mem_openSegment hp
  rw [hhit, Knot.apply_add_int_mul hr] at hmem
  apply farthest_not_mem_openSegment hmax ?_ hmem
  exact Knot.apply_ne_of_lt hr (by linarith [hp.1.1]) (by linarith [hp.1.2])

lemma continuousOn_dirtyLabel_cast {r : ℝ → Space} (hr : IsSmoothKnot r)
    (hq : ¬ HasQuadrisecant r) {δ t₀ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ t, ‖r t‖ ≤ ‖r t₀‖) :
    ContinuousOn (fun p => (dirtyLabel r δ t₀ p : ℝ)) (dirtySet r δ) := by
  intro p hp
  have hc : ContinuousOn (fun p => (hit r δ p - t₀) / period) (dirtySet r δ) :=
    ((continuousOn_hit hr hq hδ).sub continuousOn_const).div_const period
  have hne := hit_sub_div_not_int hr hδ hmax hp
  have hf : ContinuousAt (fun x : ℝ => (⌊x⌋ : ℝ)) ((hit r δ p - t₀) / period) := by
    apply (continuousOn_floor ⌊(hit r δ p - t₀) / period⌋).continuousAt
    apply Ico_mem_nhds
    · exact lt_of_le_of_ne (Int.floor_le _) (hne _).symm
    · exact Int.lt_floor_add_one _
  exact hf.comp_continuousWithinAt (f := fun p => (hit r δ p - t₀) / period) (hc p hp)

lemma dirtyLabel_eq_of_close_on_compact {r : ℝ → Space} (hr : IsSmoothKnot r)
    (hq : ¬ HasQuadrisecant r) {δ t₀ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ t, ‖r t‖ ≤ ‖r t₀‖) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKD : K ⊆ dirtySet r δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, ∀ q ∈ K,
      dist p q < η → dirtyLabel r δ t₀ p = dirtyLabel r δ t₀ q := by
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous
      ((continuousOn_dirtyLabel_cast hr hq hδ hmax).mono hKD)) 1 zero_lt_one
  refine ⟨η, hη, fun p hp q hq hpq => ?_⟩
  have hdist := hu p hp q hq hpq
  rw [Real.dist_eq, abs_lt] at hdist
  have hi : (-1 : ℤ) < dirtyLabel r δ t₀ p - dirtyLabel r δ t₀ q ∧
      dirtyLabel r δ t₀ p - dirtyLabel r δ t₀ q < 1 := by
    exact_mod_cast hdist
  omega

lemma first_coord_bounds_of_dirtyLabel {r : ℝ → Space} {δ t₀ : ℝ} (hδ : 0 < δ)
    {p : ℝ × ℝ} (hp : p ∈ dirtySet r δ) :
    t₀ + ((dirtyLabel r δ t₀ p : ℝ) - 1) * period < p.1 ∧
      p.1 < t₀ + ((dirtyLabel r δ t₀ p : ℝ) + 1) * period := by
  have hfloor := Int.floor_le ((hit r δ p - t₀) / period)
  have hceil := Int.lt_floor_add_one ((hit r δ p - t₀) / period)
  change (dirtyLabel r δ t₀ p : ℝ) ≤ _ at hfloor
  change _ < (dirtyLabel r δ t₀ p : ℝ) + 1 at hceil
  have hlo := (le_div_iff₀ period_pos).mp hfloor
  have hhi := (div_lt_iff₀ period_pos).mp hceil
  have hhit := hit_mem_Icc hp
  constructor <;> nlinarith [hp.1.2, hhit.1, hhit.2]

lemma first_coord_sub_lt_of_dirtyLabel_eq {r : ℝ → Space} {δ t₀ : ℝ}
    (hδ : 0 < δ) {p q : ℝ × ℝ} (hp : p ∈ dirtySet r δ) (hq : q ∈ dirtySet r δ)
    (heq : dirtyLabel r δ t₀ p = dirtyLabel r δ t₀ q) :
    q.1 - p.1 < 2 * period := by
  have h1 := (first_coord_bounds_of_dirtyLabel (t₀ := t₀) hδ hp).1
  have h2 := (first_coord_bounds_of_dirtyLabel (t₀ := t₀) hδ hq).2
  rw [heq] at h1
  nlinarith

end Submission.Obl.Root
