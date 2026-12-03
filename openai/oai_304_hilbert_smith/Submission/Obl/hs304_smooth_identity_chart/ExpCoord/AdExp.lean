import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.C1
import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.ParamIntegral

/-!
# `Ad (exp W) = exp (ad W)` and the smoothness of `Ψ`

Near `0`, `α W v = Ad (exp W) v = mu (mu W v) (-W)`, so `α` is `C¹` near `0` because `mu` is.
Its derivative `ad = Dα(0)` is linear, and `t ↦ α (t • W)` is a one-parameter group with
derivative `α (t • W) * ad W`, hence `α W = exp (ad W)` (Banach-algebra exponential). Then
`Ψ W = ∫₀¹ exp (-s • ad W) ds` is `C^∞`.
-/

open Filter Topology Metric Set
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

/-- The exponential of a complete normed algebra is smooth. -/
lemma contDiff_normedSpace_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContDiff ℝ ∞ (NormedSpace.exp : 𝔸 → 𝔸) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx : x ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  exact (NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) x hx).contDiffAt

/-- `exp (x + y) = exp x * exp y` for commuting `x, y` in a real Banach algebra. -/
lemma exp_add_of_commute' {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {x y : 𝔸} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  have hr : ∀ z : 𝔸, z ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
    intro z; rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h (hr x) (hr y)

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ L]
variable (E : LocalExp L G)

lemma norm_mu_le {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) :
    ‖E.mu X Y‖ ≤ ‖X‖ + ‖Y‖ + ‖Y‖ / 4 := by
  have hspec := E.mu_spec hX hY
  have h1 : ‖E.mu X Y‖ ≤ ‖E.mu X Y - X - Y‖ + ‖X‖ + ‖Y‖ := by
    calc ‖E.mu X Y‖ = ‖(E.mu X Y - X - Y) + X + Y‖ := by abel_nf
      _ ≤ ‖(E.mu X Y - X - Y) + X‖ + ‖Y‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have h2 : E.C * ‖X‖ * ‖Y‖ ≤ ‖Y‖ / 4 := by
    have : E.C * ‖X‖ ≤ E.C * E.δ := by gcongr; exact E.C_pos.le
    have := E.C_mul_δ_le
    nlinarith [norm_nonneg Y]
  linarith [hspec.2.2]

/-- `α W v = mu (mu W v) (-W)` for small `W, v`. -/
lemma alpha_apply_eq_mu {W v : L} (hW : ‖W‖ < E.δ / 4) (hv : ‖v‖ < E.δ / 4) :
    E.alpha W v = E.mu (E.mu W v) (-W) := by
  have hδ := E.δ_pos
  have hδr := E.δ_le
  have hr := E.r_pos
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ‖E.mu (E.mu W (s • v)) (-W)‖ < E.δ ∧
      E.exp (E.mu (E.mu W (s • v)) (-W)) = E.exp (s • E.alpha W v) := by
    intro s hs
    have hsv : ‖s • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; exact hs.2
        _ = ‖v‖ := one_mul _
    have hWδ : ‖W‖ < E.δ := by linarith
    have hsvδ : ‖s • v‖ < E.δ := by linarith
    have h1 := E.norm_mu_le hWδ hsvδ
    have h1' : ‖E.mu W (s • v)‖ < E.δ := by linarith
    have hnW : ‖-W‖ < E.δ := by rwa [norm_neg]
    have h2 := E.norm_mu_le h1' hnW
    rw [norm_neg] at h2
    refine ⟨by linarith, ?_⟩
    rw [E.exp_mu h1' hnW, E.exp_mu hWδ hsvδ, E.exp_neg, ← map_smul]
    exact E.conj_exp_Ad _ _
  have hnorm : ‖E.alpha W v‖ < E.r / 2 := by
    refine E.norm_lt_of_forall_exp_smul_mem (fun s hs => ⟨_, ?_, (key s hs).2⟩)
    rw [mem_ball, dist_zero_right]; linarith [(key s hs).1]
  have h1 := key 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul, one_smul] at h1
  exact E.eq_of_exp_eq (by linarith) (by linarith [h1.1]) h1.2.symm

/-- The radius on which `α` is shown to be `C¹`. -/
noncomputable def ηα : ℝ := E.η / 3

lemma ηα_pos : 0 < E.ηα := by have := E.η_pos; rw [ηα]; positivity

lemma ηα_le_δ : E.ηα ≤ E.δ / 36 := by
  have h1 := E.η_le
  have h2 := E.ρ₁_le
  rw [ηα]; linarith

lemma contDiffOn_alpha : ContDiffOn ℝ 1 E.alpha (ball 0 E.ηα) := by
  have hδ := E.δ_pos
  have hη := E.η_pos
  have hηδ := E.ηα_le_δ
  have hηα : E.ηα = E.η / 3 := rfl
  rw [contDiffOn_clm_apply]
  intro v
  set t : ℝ := E.ηα / (‖v‖ + 1) with ht
  have ht0 : 0 < t := by have := E.ηα_pos; positivity
  have htv : ‖t • v‖ < E.ηα := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    have := E.ηα_pos
    nlinarith [norm_nonneg v]
  -- `W ↦ (W, t • v)` and `W ↦ (mu W (t • v), -W)` map the ball into `Ω`
  have hmaps1 : MapsTo (fun W : L => (W, t • v)) (ball 0 E.ηα) E.Ω := by
    intro W hW
    rw [mem_ball, dist_zero_right] at hW
    rw [E.mem_Ω]; constructor <;> simp only <;> linarith
  have h1 : ContDiffOn ℝ 1 (fun W : L => E.mu W (t • v)) (ball 0 E.ηα) :=
    E.contDiffOn_mu_one.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmaps1
  have hmaps2 : MapsTo (fun W : L => (E.mu W (t • v), -W)) (ball 0 E.ηα) E.Ω := by
    intro W hW
    rw [mem_ball, dist_zero_right] at hW
    rw [E.mem_Ω]
    have h := E.norm_mu_le (X := W) (Y := t • v) (by linarith) (by linarith)
    constructor
    · simp only; linarith
    · simp only [norm_neg]; linarith
  have h2 : ContDiffOn ℝ 1 (fun W : L => E.mu (E.mu W (t • v)) (-W)) (ball 0 E.ηα) :=
    E.contDiffOn_mu_one.comp (h1.prodMk contDiff_neg.contDiffOn) hmaps2
  refine (h2.const_smul t⁻¹).congr fun W hW => ?_
  rw [mem_ball, dist_zero_right] at hW
  rw [← E.alpha_apply_eq_mu (by linarith) (by linarith), map_smul, smul_smul,
    inv_mul_cancel₀ ht0.ne', one_smul]

/-- `ad = Dα(0)`. -/
noncomputable def ad : L →L[ℝ] (L →L[ℝ] L) := fderiv ℝ E.alpha 0

lemma hasFDerivAt_alpha_zero : HasFDerivAt E.alpha E.ad 0 := by
  have h := (E.contDiffOn_alpha.differentiableOn one_ne_zero) 0 (mem_ball_self E.ηα_pos)
  exact (h.differentiableAt (ball_mem_nhds _ E.ηα_pos)).hasFDerivAt

lemma hasDerivAt_alpha_smul (W : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => E.alpha (s • W)) (E.alpha (t • W) * E.ad W) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s - t) • W) W t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const W
  have h2 : HasDerivAt (fun s : ℝ => E.alpha ((s - t) • W)) (E.ad W) t := by
    have h := E.hasFDerivAt_alpha_zero
    rw [show (0 : L) = (t - t) • W by simp] at h
    exact h.comp_hasDerivAt t h1
  have h3 := h2.const_mul (E.alpha (t • W))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only
  rw [← E.alpha_add_smul, add_sub_cancel]

/-- **`Ad (exp W) = exp (ad W)`.** -/
theorem alpha_eq_exp (W : L) : E.alpha W = NormedSpace.exp (E.ad W) := by
  set x := E.ad W with hx
  set g : ℝ → (L →L[ℝ] L) := fun t => E.alpha (t • W) * NormedSpace.exp (t • (-x)) with hg
  have hderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 := E.hasDerivAt_alpha_smul W t
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) t
    have h3 := h1.fun_mul h2
    convert h3 using 1
    have hc : Commute x (NormedSpace.exp (t • (-x))) :=
      (((Commute.refl x).neg_right).smul_right t).exp_right
    rw [mul_neg, mul_assoc, hc.eq, mul_neg]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv)
  have hg0 : g 0 = 1 := by simp [hg, E.alpha_zero]
  have hg1 : g 1 = 1 := (hconst 1 0).trans hg0
  simp only [hg, one_smul] at hg1
  have hinv : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
    rw [← exp_add_of_commute' ((Commute.refl x).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  calc E.alpha W = E.alpha W * (NormedSpace.exp (-x) * NormedSpace.exp x) := by rw [hinv, mul_one]
    _ = (E.alpha W * NormedSpace.exp (-x)) * NormedSpace.exp x := by rw [mul_assoc]
    _ = NormedSpace.exp x := by rw [hg1, one_mul]

lemma alpha_smul_eq (W : L) (s : ℝ) : E.alpha (s • W) = NormedSpace.exp (s • E.ad W) := by
  rw [E.alpha_eq_exp, map_smul]

lemma Psi_eq (W : L) : E.Psi W = ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • E.ad W) := by
  simp only [Psi, E.alpha_smul_eq]

/-- **`Ψ` is smooth.** -/
theorem contDiff_Psi : ContDiff ℝ ∞ E.Psi := by
  rw [show E.Psi = fun W => ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • E.ad W) from
    funext E.Psi_eq]
  apply contDiff_intervalIntegral
  exact contDiff_normedSpace_exp.comp ((contDiff_snd.neg).smul (E.ad.contDiff.comp contDiff_fst))

end LocalExp

end Submission.Obl.hs304_smooth_identity_chart
