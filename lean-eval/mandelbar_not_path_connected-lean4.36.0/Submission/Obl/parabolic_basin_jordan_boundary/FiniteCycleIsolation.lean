import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.ParabolicIsolation

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_jordan_boundary

lemma finite_positive_common_bound {ι : Type*} (s : Finset ι) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ (r a), lt_min hδ (hr a (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

/-- A sufficiently small neighborhood of a finite fixed set has no transitions
between its distinct fixed-point neighborhoods. -/
lemma finite_fixed_set_no_jumps {X : Type*} [MetricSpace X] {F : X → X} {S : Set X}
    (hS : S.Finite) (hF : Continuous F) (hfixed : ∀ a ∈ S, F a = a) {R : ℝ}
    (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ w : X,
      (∀ n : ℕ, ∃ a ∈ S, F^[n] w ∈ closedBall a r) →
      ∃ a ∈ S, ∀ n : ℕ, F^[n] w ∈ closedBall a r := by
  classical
  let pairs := hS.offDiag.toFinset
  obtain ⟨d, hd, hdsep⟩ := finite_positive_common_bound pairs
    (r := fun ab : X × X => dist ab.1 ab.2) (by
      intro ab hab
      have hne := (hS.offDiag.mem_toFinset.mp hab).2.2
      exact dist_pos.mpr hne)
  have hsep {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : d ≤ dist a b :=
    hdsep (a, b) (hS.offDiag.mem_toFinset.mpr ⟨ha, hb, hab⟩)
  have hlocal : ∀ a : S, ∃ ρ : ℝ, 0 < ρ ∧
      MapsTo F (closedBall (a : X) ρ) (ball (a : X) (d / 3)) := by
    intro a
    have hn : F ⁻¹' ball (a : X) (d / 3) ∈ 𝓝 (a : X) := by
      have hh := (hF.tendsto (a : X)).eventually (ball_mem_nhds (F (a : X)) (by positivity : 0 < d / 3))
      change ∀ᶠ x in 𝓝 (a : X), dist (F x) (a : X) < d / 3
      simpa only [hfixed a a.property] using hh
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hn
    exact ⟨ρ / 2, half_pos hρ,
      (closedBall_subset_ball (half_lt_self hρ)).trans hball⟩
  choose ρ hρ hmap using hlocal
  let := hS.fintype
  obtain ⟨t, ht, htle⟩ := finite_positive_common_bound (Finset.univ : Finset S)
    (r := ρ) (fun a _ => hρ a)
  let r := min R (min t (d / 3))
  have hr : 0 < r := lt_min hR (lt_min ht (by positivity))
  have hrR : r ≤ R := min_le_left _ _
  have hrt : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hrd : r ≤ d / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, hrR, fun w hw => ?_⟩
  obtain ⟨a, ha, hwa⟩ := hw 0
  refine ⟨a, ha, fun n => ?_⟩
  induction n with
  | zero => exact hwa
  | succ n ih =>
    obtain ⟨b, hb, hwb⟩ := hw (n + 1)
    have hFa : F (F^[n] w) ∈ ball a (d / 3) :=
      hmap ⟨a, ha⟩ (closedBall_subset_closedBall
        (hrt.trans (htle ⟨a, ha⟩ (Finset.mem_univ _))) ih)
    have hab : a = b := by
      by_contra hne
      have h₁ := mem_ball.mp hFa
      have h₂ := mem_closedBall.mp hwb
      rw [Function.iterate_succ_apply'] at h₂
      have htri := dist_triangle a (F (F^[n] w)) b
      rw [dist_comm a (F (F^[n] w))] at htri
      have h₃ := hsep ha hb hne
      linarith
    simpa only [hab] using hwb

end Submission.Obl.parabolic_basin_jordan_boundary
