import Submission.Obl.iharm_barycentric_subsolution.SeparatedRule
import Submission.Obl.iharm_barycentric_subsolution.Penalization
import Submission.Obl.iharm_barycentric_subsolution.CommonTimeContinuity
import Submission.Obl.iharm_visc_stability.StrictTest

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

open Submission.Seed.IHarm Submission.Lib.IHarmCalculus Sync

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lemma 5.2: synchronize the independent-time contacts using a nonnegative penalty. -/
theorem common_time_subsolution_from_penalty (hSR : SumRule)
    (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ)
    (hd : ∀ L, d L = ((InnerProductSpace.toDual ℝ E).symm
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1))
    (f : E × ℝ → ℝ) (hf : Continuous f) (hsub : IsDirSubsolution d Set.univ f)
    {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, 0 < θ i)
    (Φ : (Fin n → E) × ℝ → ℝ) (Z₀ : (Fin n → E) × ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ Z₀)
    (hmax : ∀ᶠ W in 𝓝 Z₀, (∑ i, θ i * f (W.1 i, W.2)) - Φ W ≤
      (∑ i, θ i * f (Z₀.1 i, Z₀.2)) - Φ Z₀) :
    0 ≤ fderiv ℝ (fderiv ℝ Φ) Z₀ (commonDir θ (fderiv ℝ Φ Z₀))
      (commonDir θ (fderiv ℝ Φ Z₀)) := by
  by_cases hn : n = 0
  · subst n
    have hmin : IsLocalMin Φ Z₀ := by
      filter_upwards [hmax] with W hW
      simpa using hW
    exact fderiv2_nonneg_of_localMin hΦ hmin _
  obtain ⟨r, hrC, hr₀, hr_nonneg, hr_zero, hrD, hrH⟩ :=
    Submission.Obl.iharm_visc_stability.exists_strict_perturbation Z₀
  let Φs : (Fin n → E) × ℝ → ℝ := fun W => Φ W + r W
  have hr₂ : ContDiffAt ℝ 2 r Z₀ := (hrC.of_le (by norm_num)).contDiffAt
  have hΦs : ContDiffAt ℝ 2 Φs Z₀ := hΦ.add hr₂
  have hnear : ∀ᶠ W in 𝓝 Z₀,
      ((∑ i, θ i * f (W.1 i, W.2)) - Φ W ≤
        (∑ i, θ i * f (Z₀.1 i, Z₀.2)) - Φ Z₀) ∧ ContDiffAt ℝ 2 Φs W :=
    hmax.and (hΦs.eventually (by norm_num))
  let X₀ : Fin n → E × ℝ := diagonalEmbed n Z₀
  have hPX₀ : commonProjection n X₀ = Z₀ := commonProjection_diagonal hn Z₀
  have hPT : Tendsto (commonProjection n : (Fin n → E × ℝ) → (Fin n → E) × ℝ)
      (𝓝 X₀) (𝓝 Z₀) := by
    simpa only [hPX₀] using
      (commonProjection n : (Fin n → E × ℝ) →L[ℝ] (Fin n → E) × ℝ).continuous.tendsto X₀
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hPT.eventually hnear)
  let a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  let K : Set (Fin n → E × ℝ) := Metric.closedBall X₀ a
  let S : Set (Fin n → E × ℝ) := Metric.ball X₀ a
  have hK : IsCompact K := isCompact_closedBall X₀ a
  have hX₀ : X₀ ∈ K := Metric.mem_closedBall_self ha.le
  have hS : S ∈ 𝓝 X₀ := Metric.ball_mem_nhds _ ha
  have hdata (X : Fin n → E × ℝ) (hX : X ∈ K) :
      ((∑ i, θ i * f ((commonProjection n X).1 i, (commonProjection n X).2)) -
        Φ (commonProjection n X) ≤ (∑ i, θ i * f (Z₀.1 i, Z₀.2)) - Φ Z₀) ∧
        ContDiffAt ℝ 2 Φs (commonProjection n X) := by
    apply hδsub
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hX).trans_lt (by dsimp [a]; linarith)
  let F : (Fin n → E × ℝ) → ℝ := fun X =>
    (∑ i, θ i * f (X i)) - Φs (commonProjection n X)
  have hV : Continuous (fun X : Fin n → E × ℝ => ∑ i, θ i * f (X i)) := by fun_prop
  have hF : ContinuousOn F K := by
    intro X hX
    exact (hV.continuousAt.sub ((hdata X hX).2.continuousAt.comp
      (commonProjection n : (Fin n → E × ℝ) →L[ℝ] (Fin n → E) × ℝ).continuous.continuousAt)).continuousWithinAt
  have hF₀ : F X₀ = (∑ i, θ i * f (Z₀.1 i, Z₀.2)) - Φ Z₀ := by
    dsimp only [F]
    rw [hPX₀]
    simp [X₀, Φs, hr₀]
  have hstrict (X : Fin n → E × ℝ) (hX : X ∈ K) (hq : syncPenalty X = 0)
      (hne : X ≠ X₀) : F X < F X₀ := by
    let W : (Fin n → E) × ℝ := commonProjection n X
    have hdiag : diagonalEmbed n W = X := diagonal_of_syncPenalty_zero X hq
    have hWne : W ≠ Z₀ := by
      intro heq
      apply hne
      rw [← hdiag, heq]
    have hrnz : r W ≠ 0 := fun h => hWne (hr_zero W h)
    have hrpos : 0 < r W := lt_of_le_of_ne (hr_nonneg W) hrnz.symm
    have hcoord (i : Fin n) : X i = (W.1 i, W.2) := by
      simpa only [diagonalEmbed_apply] using (congrFun hdiag i).symm
    have hFX : F X = (∑ i, θ i * f (W.1 i, W.2)) - Φ W - r W := by
      dsimp only [F, Φs]
      simp only [hcoord]
      change (∑ i, θ i * f (W.1 i, W.2)) - (Φ W + r W) = _
      ring
    rw [hFX, hF₀]
    have hb := (hdata X hX).1
    change (∑ i, θ i * f (W.1 i, W.2)) - Φ W ≤ _ at hb
    linarith
  obtain ⟨k, hk, X, hXmem, hXmax, hXlim⟩ := compact_penalized_maximizers_subseq hK hX₀ hS hF
    (syncPenalty_contDiff.continuous.continuousOn) (fun X _ => syncPenalty_nonneg X)
    (syncPenalty_diagonal hn Z₀) hstrict
  have hloc (j : ℕ) : ∀ᶠ W in 𝓝 (X j), (∑ i, θ i * f (W i)) -
      separatedTest ((k j : ℝ) + 1) Φs W ≤
      (∑ i, θ i * f (X j i)) - separatedTest ((k j : ℝ) + 1) Φs (X j) := by
    have hKnhds : K ∈ 𝓝 (X j) := Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (hXmem j).2) Metric.ball_subset_closedBall
    filter_upwards [hKnhds] with W hW
    have hb : F W - ((k j : ℝ) + 1) * syncPenalty W ≤
        F (X j) - ((k j : ℝ) + 1) * syncPenalty (X j) := hXmax j hW
    dsimp only [F, separatedTest] at *
    linarith
  have hineq (j : ℕ) : 0 ≤ fderiv ℝ (fderiv ℝ Φs) (commonProjection n (X j))
      (commonDir θ (fderiv ℝ Φs (commonProjection n (X j))))
      (commonDir θ (fderiv ℝ Φs (commonProjection n (X j)))) :=
    separated_sum_rule hSR d hd f hf hsub hn θ hθ ((k j : ℝ) + 1) Φs (X j)
      (hdata _ (hXmem j).1).2 (hloc j)
  have hPXlim : Tendsto (fun j => commonProjection n (X j)) atTop (𝓝 Z₀) := by
    simpa only [hPX₀, Function.comp_def] using
      ((commonProjection n : (Fin n → E × ℝ) →L[ℝ] (Fin n → E) × ℝ).continuous.tendsto X₀).comp hXlim
  have hh : 0 ≤ fderiv ℝ (fderiv ℝ Φs) Z₀ (commonDir θ (fderiv ℝ Φs Z₀))
      (commonDir θ (fderiv ℝ Φs Z₀)) :=
    ge_of_tendsto ((common_hessian_continuousAt hΦs θ).tendsto.comp hPXlim) (.of_forall hineq)
  have hD : fderiv ℝ Φs Z₀ = fderiv ℝ Φ Z₀ := by
    dsimp only [Φs]
    rw [fderiv_fun_add (hΦ.differentiableAt (by norm_num)) (hr₂.differentiableAt (by norm_num)), hrD, add_zero]
  have hH : fderiv ℝ (fderiv ℝ Φs) Z₀ = fderiv ℝ (fderiv ℝ Φ) Z₀ := by
    simpa only [one_smul, hrH, smul_zero, add_zero] using
      Submission.Obl.iharm_sum_regularization.perturbation_fderiv2 hΦ hr₂ (1 : ℝ)
  rw [hD, hH] at hh
  exact hh

end Submission.Obl.iharm_barycentric_subsolution
