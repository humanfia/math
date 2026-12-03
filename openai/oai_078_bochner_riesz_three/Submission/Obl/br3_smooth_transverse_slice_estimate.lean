import Mathlib
import ChallengeDeps
import Submission.Obl.br3_smooth_transverse_slice_estimate.Geometry
import Submission.Obl.br3_smooth_transverse_slice_estimate.Segment
set_option linter.unusedVariables false

/-!
# `Submission.br3_smooth_transverse_slice_estimate`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_smooth_transverse_slice_estimate`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_smooth_transverse_slice_estimate/`
belong to this obligation.
-/

theorem Submission.br3_smooth_transverse_slice_estimate : ∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ d:Fin (n+1) → ℝ,(∀ α,0 ≤ d α) → ∀ W:Set (ℝ × ℝ),W = {q | q.2 ∈ Set.Ioo (0:ℝ) 1} → ∀ P:(ℝ × ℝ) → Fin (n+1) → ℝ,P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → ∀ (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ∃ (Q':Set (ℝ × ℝ)) (M:ℝ),IsCompact Q' ∧ Q ⊆ interior Q' ∧ Q' ⊆ W ∧ 0 ≤ M ∧ ∀ (u:(Fin (n+1) → ℝ) → ℝ),ContDiff ℝ 2 u → ∀ (α:Fin (n+1)) (η θ:Fin (n+1) → ℝ),η α = θ α → (∀ s:ℝ,s ∈ Set.Icc (0:ℝ) 1 → ∀ q ∈ Q',(∀ β,0 ≤ (fderiv ℝ u (P q+((1-s) • η+s • θ))) (Pi.single β 1) ∧ (fderiv ℝ u (P q+((1-s) • η+s • θ))) (Pi.single β 1) ≤ d β) ∧ (∀ β γ:Fin (n+1),β ≠ γ → (fderiv ℝ (fun z => (fderiv ℝ u z) (Pi.single β 1)) (P q+((1-s) • η+s • θ))) (Pi.single γ 1) ≤ 0)) → (∫ q in Q,|(fderiv ℝ u (P q+η)) (Pi.single α 1)-(fderiv ℝ u (P q+θ)) (Pi.single α 1)|) ≤ M*‖η-θ‖ := by
  intro n hn c hc d hd W hW P hP Q hQ hQW
  have hWo : IsOpen W := by
    rw [hW]
    exact isOpen_Ioo.preimage continuous_snd
  obtain ⟨Q', χ, hQ'c, hQQ', hQ'W, hχ, hχcompact, hχpos, hχone, hχsupp⟩ :=
    Submission.Obl.br3_smooth_transverse_slice_estimate.exists_collar_cutoff hQ hWo hQW
  obtain ⟨C, δ, hC, hδ, hsep⟩ :=
    Submission.Obl.br3_smooth_transverse_slice_estimate.exists_clock_constants hn c hc
  let ν : ℝ := min (1 / 2) (δ ^ 2 / 2)
  have hν : 0 < ν := lt_min (by norm_num) (half_pos (sq_pos_of_pos hδ))
  let D : ℝ := ∑ β, d β
  have hD : 0 ≤ D := Finset.sum_nonneg (fun β _ => hd β)
  have hdD (β : Fin (n + 1)) : d β ≤ D :=
    Finset.single_le_sum (fun γ _ => hd γ) (Finset.mem_univ β)
  let B : ℝ := (D * ∑ i : Fin n, (1 + C - c i) * ∫ q : ℝ × ℝ,
    |fderiv ℝ χ q (-c i, 1)|) / ν
  have hB : 0 ≤ B := by
    apply div_nonneg (mul_nonneg hD _) hν.le
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by linarith [hC i]) (MeasureTheory.integral_nonneg (fun _ => abs_nonneg _))
  refine ⟨Q', B, hQ'c, hQQ', hQ'W, hB, ?_⟩
  intro u hu α η θ hfix htube
  have hPmap : P = Submission.Lib.BR3CharacteristicTools.planeMap c := by
    funext q
    rw [hP, Submission.Lib.BR3CharacteristicTools.planeMap_eq_snoc]
  change (∫ q in Q,
    |Submission.Lib.BR3CharacteristicTools.coordinateDerivative u α (P q + η) -
      Submission.Lib.BR3CharacteristicTools.coordinateDerivative u α (P q + θ)|) ≤ B * ‖η - θ‖
  apply Submission.Obl.br3_smooth_transverse_slice_estimate.smooth_segment_L1_bound hu
    (by rw [hPmap]; exact (Submission.Lib.BR3CharacteristicTools.planeMap c).continuous)
    hQ α η θ hfix B
  intro s hs
  have hoff : η + s • (θ - η) = (1 - s) • η + s • θ := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hpath (q : ℝ × ℝ) : P q + η + s • (θ - η) =
      Submission.Lib.BR3CharacteristicTools.planeMap c q + ((1 - s) • η + s • θ) := by
    rw [hPmap, add_assoc, hoff]
  simp_rw [hpath]
  rw [hPmap] at htube
  apply Submission.Obl.br3_smooth_transverse_slice_estimate.smooth_mixed_mass_bound
    c C δ ν D hQ χ hC hδ.le hsep hν (min_le_left _ _) (min_le_right _ _)
    hD hχ hχcompact hχpos hχone hu ((1 - s) • η + s • θ)
  · intro β q hq
    have hb := (htube s hs q (hχsupp hq)).1 β
    change |fderiv ℝ u _ (Pi.single β 1)| ≤ D
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (hdD β)
  · intro β γ q hq hβγ
    exact (htube s hs q (hχsupp hq)).2 β γ hβγ
