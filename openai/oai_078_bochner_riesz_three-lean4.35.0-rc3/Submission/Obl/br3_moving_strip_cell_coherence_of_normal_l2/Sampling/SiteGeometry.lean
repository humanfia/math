-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/SiteGeometry.lean. Namespace and imports adapted.
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

open Set Finset MeasureTheory
open scoped BigOperators

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

abbrev SitePlane := EuclideanSpace ℝ (Fin 2)

/- Adapted from this LOT, o060 session x0227, CellCount.lean
(source commit c028bdb). The packing theorem it uses is imported from accepted o043. -/
/-- Packing at separate velocity and position spacings, with fixed colors. -/
theorem colored_phase_space_count_le {ι κ : Type*} [Fintype κ]
    (S : Finset ι) (V X : ι → SitePlane) (col : ι → κ)
    {s δ K T : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ δ ≤ ‖X i - X j‖)
    (v x : SitePlane) (hV : ∀ i ∈ S, ‖V i - v‖ ≤ K * s)
    (hX : ∀ i ∈ S, ‖X i - x‖ ≤ T * δ) :
    (S.card : ℝ) ≤ Fintype.card κ * ((8 * K + 2) ^ 2 * (8 * T + 2) ^ 2) := by
  classical
  have hnorm (a : ℝ) (ha : 0 < a) (p q : SitePlane) :
      ‖a⁻¹ • p - a⁻¹ • q‖ = ‖p - q‖ / a := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    ring
  have hcolor (k : κ) : ((S.filter (fun i => col i = k)).card : ℝ) ≤
      (8 * K + 2) ^ 2 * (8 * T + 2) ^ 2 := by
    refine Submission.Obl.br3_restricted_root_packet_bounds.phase_space_count_le
      (S.filter (fun i => col i = k)) (fun i => s⁻¹ • V i) (fun i => δ⁻¹ • X i)
      ?_ (s⁻¹ • v) (δ⁻¹ • x) hK hT ?_ ?_
    · intro i hi j hj hij
      have hi' := mem_filter.mp hi
      have hj' := mem_filter.mp hj
      simp only [hnorm s hs, hnorm δ hδ]
      rcases hsep i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm) with hv | hx
      · exact Or.inl ((one_le_div hs).mpr hv)
      · exact Or.inr ((one_le_div hδ).mpr hx)
    · intro i hi
      rw [hnorm s hs]
      exact (div_le_iff₀ hs).mpr (hV i (mem_filter.mp hi).1)
    · intro i hi
      rw [hnorm δ hδ]
      exact (div_le_iff₀ hδ).mpr (hX i (mem_filter.mp hi).1)
  calc
    _ = ∑ i ∈ S, (1 : ℝ) := by simp
    _ = ∑ k : κ, ∑ i ∈ S.filter (fun i => col i = k), (1 : ℝ) :=
      (sum_fiberwise S col (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ _k : κ, (8 * K + 2) ^ 2 * (8 * T + 2) ^ 2 := by
      apply sum_le_sum
      intro k _
      simpa only [sum_const, nsmul_eq_mul, mul_one] using hcolor k
    _ = _ := by simp

/-- Parameter square with normal coordinate first and tangent coordinate second. -/
def localSiteBox (δ n t : ℝ) : Set (ℝ × ℝ) :=
  Icc (n - δ / 2) (n + δ / 2) ×ˢ Icc (t - δ / 2) (t + δ / 2)

theorem measurableSet_localSiteBox (δ n t : ℝ) : MeasurableSet (localSiteBox δ n t) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem volume_localSiteBox {δ : ℝ} (hδ : 0 ≤ δ) (n t : ℝ) :
    volume (localSiteBox δ n t) = ENNReal.ofReal (δ ^ 2) := by
  unfold localSiteBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : n + δ / 2 - (n - δ / 2) = δ := by ring
  have h2 : t + δ / 2 - (t - δ / 2) = δ := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul hδ, pow_two]

noncomputable def stripPosition (x0 τ ν : SitePlane) (p : ℝ × ℝ) : SitePlane :=
  x0 + p.1 • ν + p.2 • τ

theorem norm_stripPosition_sub_site_le (x0 τ ν : SitePlane) (hτ : ‖τ‖ = 1) (hν : ‖ν‖ = 1)
    {δ n t : ℝ} {p : ℝ × ℝ} (hp : p ∈ localSiteBox δ n t) :
    ‖stripPosition x0 τ ν p - stripPosition x0 τ ν (n,t)‖ ≤ δ := by
  have hn : |p.1 - n| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have ht : |p.2 - t| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have heq : stripPosition x0 τ ν p - stripPosition x0 τ ν (n,t) =
      (p.1 - n) • ν + (p.2 - t) • τ := by
    simp only [stripPosition, sub_smul]
    abel
  rw [heq]
  calc
    _ ≤ ‖(p.1 - n) • ν‖ + ‖(p.2 - t) • τ‖ := norm_add_le _ _
    _ = |p.1 - n| + |p.2 - t| := by rw [norm_smul, norm_smul, hν, hτ, Real.norm_eq_abs, Real.norm_eq_abs]; ring
    _ ≤ δ := by linarith

theorem localSiteBox_subset_strip {δ s K n t : ℝ} (hδ : 0 ≤ δ) (hδs : δ ≤ s)
    (hn : |n| ≤ K * δ) (ht : |t| ≤ K * s) :
    localSiteBox δ n t ⊆ Icc (-(K + 1) * δ) ((K + 1) * δ) ×ˢ Icc (-(K + 1) * s) ((K + 1) * s) := by
  intro p hp
  have hn' := abs_le.mp hn
  have ht' := abs_le.mp ht
  rcases hp with ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩
  constructor <;> constructor <;> nlinarith

/-- The small output squares have bounded overlap as a consequence of the
actual colored phase-space separation, including independent velocity sites. -/
theorem localSiteBox_overlap_le {m J : ℕ} (V : Fin m → SitePlane)
    (normal tangent : Fin m → ℝ) (col : Fin m → Fin J)
    (x0 τ ν v0 : SitePlane) (hτ : ‖τ‖ = 1) (hν : ‖ν‖ = 1)
    {ρ δ D : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ δ ≤ ‖stripPosition x0 τ ν (normal i, tangent i) -
        stripPosition x0 τ ν (normal j, tangent j)‖)
    (hV : ∀ i, ‖V i - v0‖ ≤ D * ρ) (p : ℝ × ℝ) :
    (∑ i, (localSiteBox δ (normal i) (tangent i)).indicator (fun _ => (1 : ℝ)) p) ≤
      J * ((8 * D + 2) ^ 2 * 100) := by
  classical
  let S : Finset (Fin m) := univ.filter (fun i => p ∈ localSiteBox δ (normal i) (tangent i))
  have hcount := colored_phase_space_count_le S V
    (fun i => stripPosition x0 τ ν (normal i, tangent i)) col hρ hδ hD zero_le_one
    (fun i _ j _ hij hc => hsep i j hij hc) v0 (stripPosition x0 τ ν p)
    (fun i _ => hV i) (fun i hi => by
      rw [one_mul, norm_sub_rev]
      exact norm_stripPosition_sub_site_le x0 τ ν hτ hν (mem_filter.mp hi).2)
  have hsum : (∑ i, (localSiteBox δ (normal i) (tangent i)).indicator (fun _ => (1 : ℝ)) p) =
      (S.card : ℝ) := by
    dsimp only [S]
    rw [card_eq_sum_ones]
    rw [sum_filter]
    push_cast
    apply sum_congr rfl
    intro i hi
    by_cases hp : p ∈ localSiteBox δ (normal i) (tangent i)
    · simp only [Set.indicator_of_mem hp, ite_eq_left hp]
    · simp only [Set.indicator_of_notMem hp, ite_eq_right hp]
  rw [hsum]
  simpa only [Fintype.card_fin, show (8 * (1 : ℝ) + 2) ^ 2 = 100 by norm_num] using hcount

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
