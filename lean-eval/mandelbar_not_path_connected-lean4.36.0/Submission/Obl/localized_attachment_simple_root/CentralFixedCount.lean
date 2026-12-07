import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.CentralCount
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000
/-! **Four central fixed points.** For `‖a - cW‖ ≤ 19/2000` and `‖f_a^5 0‖ ≤ 1/20`, the tenth
return `f_a^10` has exactly four fixed points in `ball 0 (21/200)`, counted with multiplicity.

`P*` has exactly two zeros `ζ₁, ζ₂` in `ball 0 (8/25)`, so `P* = (X - ζ₁) (X - ζ₂) S` with `S`
zero-free there. Both zeros are close to `P 0`, so each `P - ζᵢ` has two zeros in the critical
disk, and `f_a^10 = P* ∘ P = (P - ζ₁) (P - ζ₂) (S ∘ P)` has four. Rouché against `f_a^10`
transfers the count to `f_a^10 - id`. -/

open Complex Function Polynomial Metric Filter Topology Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_simple_root

lemma ballCount_sub_const {ζ : ℂ} {ρ : ℝ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
    (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => u - ζ) z) = 1 := by
  have hf : AnalyticOnNhd ℂ (fun u : ℂ => u - ζ) (closedBall 0 ρ) := fun z _ =>
    analyticAt_id.sub analyticAt_const
  rw [ballCount_eq_single hf hζ fun z _ hz => sub_ne_zero.mpr hz]
  have h1 : analyticOrderAt (fun u : ℂ => u - ζ) ζ = 1 := analyticOrderAt_id_sub_const_self
  simp [analyticOrderNatAt, h1]

lemma exists_root_of_ballCount_ne_zero {q : ℂ[X]} {ρ : ℝ}
    (h : (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => q.eval u) z) ≠ 0) :
    ∃ ζ ∈ ball (0 : ℂ) ρ, q.eval ζ = 0 := by
  by_contra hne
  push Not at hne
  exact h (ballCount_eq_zero (analyticOnNhd_poly q _) hne)

/-- Peel one root off a polynomial whose roots are counted on a disk. -/
lemma peel_root {q : ℂ[X]} {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ)
    (hq : q.eval ζ = 0) (hs : ∀ u ∈ sphere (0 : ℂ) ρ, q.eval u ≠ 0) :
    (∀ u, q.eval u = (u - ζ) * (q /ₘ (X - C ζ)).eval u) ∧
      (∀ u ∈ sphere (0 : ℂ) ρ, (q /ₘ (X - C ζ)).eval u ≠ 0) ∧
      (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => q.eval u) z) =
        1 + ∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => (q /ₘ (X - C ζ)).eval u) z := by
  set R := q /ₘ (X - C ζ) with hR
  have hfac : (X - C ζ) * R = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hq
  have heval : ∀ u, q.eval u = (u - ζ) * R.eval u := by
    intro u
    rw [← hfac, eval_mul, eval_sub, eval_X, eval_C]
  have hRs : ∀ u ∈ sphere (0 : ℂ) ρ, R.eval u ≠ 0 := by
    intro u hu h0
    exact hs u hu (by rw [heval, h0, mul_zero])
  have hlin : ∀ u ∈ sphere (0 : ℂ) ρ, u - ζ ≠ 0 := by
    intro u hu h0
    rw [sub_eq_zero] at h0
    subst h0
    rw [mem_sphere_zero_iff_norm] at hu
    rw [mem_ball_zero_iff] at hζ
    linarith
  refine ⟨heval, hRs, ?_⟩
  have hfun : (fun u => q.eval u) = fun u => (u - ζ) * R.eval u := funext heval
  have hA : AnalyticOnNhd ℂ (fun u : ℂ => u - ζ) (closedBall 0 ρ) := fun z _ =>
    analyticAt_id.sub analyticAt_const
  have e : (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => (u - ζ) * R.eval u) z) =
      (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => u - ζ) z) +
        ∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => R.eval u) z :=
    ballCount_mul hρ.le hA (analyticOnNhd_poly R _) hlin hRs
  rw [hfun, e, ballCount_sub_const hζ]

/-- A polynomial with exactly two roots (with multiplicity) in a disk factors through them. -/
theorem exists_two_root_factor {p : ℂ[X]} {ρ : ℝ} (hρ : 0 < ρ)
    (hcount : (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => p.eval u) z) = 2)
    (hs : ∀ u ∈ sphere (0 : ℂ) ρ, p.eval u ≠ 0) :
    ∃ ζ₁ ζ₂ : ℂ, ∃ S : ℂ[X], ζ₁ ∈ ball (0 : ℂ) ρ ∧ ζ₂ ∈ ball (0 : ℂ) ρ ∧
      (∀ u, p.eval u = (u - ζ₁) * ((u - ζ₂) * S.eval u)) ∧
      ∀ u ∈ ball (0 : ℂ) ρ, S.eval u ≠ 0 := by
  obtain ⟨ζ₁, hζ₁, h₁⟩ := exists_root_of_ballCount_ne_zero (q := p) (ρ := ρ) (by rw [hcount]; norm_num)
  obtain ⟨he₁, hs₁, hc₁⟩ := peel_root hρ hζ₁ h₁ hs
  set R₁ := p /ₘ (X - C ζ₁)
  have hc₁' : (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => R₁.eval u) z) = 1 := by
    omega
  obtain ⟨ζ₂, hζ₂, h₂⟩ := exists_root_of_ballCount_ne_zero (q := R₁) (ρ := ρ) (by rw [hc₁']; norm_num)
  obtain ⟨he₂, hs₂, hc₂⟩ := peel_root hρ hζ₂ h₂ hs₁
  set S := R₁ /ₘ (X - C ζ₂)
  have hc₂' : (∑ᶠ z ∈ ball (0 : ℂ) ρ, analyticOrderNatAt (fun u => S.eval u) z) = 0 := by
    omega
  have hρmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    simp [abs_of_pos hρ]
  have hSne := (Submission.Seed.TauCeti.finsum_analyticOrderNatAt_ball_eq_zero_iff
    (analyticOnNhd_poly S (closedBall (0 : ℂ) ρ))
    ⟨(ρ : ℂ), sphere_subset_closedBall hρmem, hs₂ _ hρmem⟩).1 hc₂'
  refine ⟨ζ₁, ζ₂, S, hζ₁, hζ₂, fun u => ?_, hSne⟩
  rw [he₁ u, he₂ u]

/-- Zeros of `P*` in `ball 0 (8/25)` lie in `ball 0 (12/100)`. -/
lemma fiveStar_root_small {a ζ : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20)
    (hζ : ζ ∈ ball (0 : ℂ) (8 / 25)) (h0 : (fiveStar a).eval ζ = 0) : ‖ζ‖ < 12 / 100 := by
  have hζ' : ‖ζ‖ ≤ 8 / 25 := (mem_ball_zero_iff.mp hζ).le
  have hlow := fine_lower_c hM (w := conj ζ) (by rwa [Complex.norm_conj])
  rw [Complex.norm_conj, ← norm_fiveStar_sub, h0, zero_sub, norm_neg, fiveStar_eval,
    map_zero] at hlow
  by_contra hcon
  push Not at hcon
  have h1 : (12 / 100 : ℝ) ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hcon 2
  nlinarith

/-- **Four zeros of the tenth return** in the critical disk. -/
theorem count_ten {a : ℂ} (hM : FineModuli a) (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20) :
    (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200), analyticOrderNatAt (fun p => (Tantibar a)^[10] p) z) = 4 := by
  set P := holomorphicFive a with hP
  set Ps := fiveStar a with hPs
  have hr : (0 : ℝ) < 21 / 200 := by norm_num
  have hρ : (0 : ℝ) < 8 / 25 := by norm_num
  -- `P*` is zero-free on the circle of radius `8/25`
  have hPs0 : ‖Ps.eval 0‖ ≤ 1 / 20 := by rw [hPs, fiveStar_eval, map_zero]; exact hg
  have hsph : ∀ u ∈ sphere (0 : ℂ) (8 / 25), Ps.eval u ≠ 0 := by
    intro u hu h0
    have hu' : ‖u‖ = 8 / 25 := by simpa using hu
    have hlow := fine_lower_c hM (w := conj u) (by rw [Complex.norm_conj, hu'])
    rw [Complex.norm_conj, ← norm_fiveStar_sub, ← hPs, h0, zero_sub, norm_neg, hu'] at hlow
    norm_num at hlow
    linarith
  obtain ⟨ζ₁, ζ₂, S, hζ₁, hζ₂, hfac, hS⟩ := exists_two_root_factor hρ (count_fiveStar hM hg) hsph
  have hroot₁ : Ps.eval ζ₁ = 0 := by rw [hfac]; ring
  have hroot₂ : Ps.eval ζ₂ = 0 := by rw [hfac]; ring
  have hs₁ := fiveStar_root_small hM hg hζ₁ hroot₁
  have hs₂ := fiveStar_root_small hM hg hζ₂ hroot₂
  have hP0 : ‖P.eval 0‖ ≤ 1 / 20 := by
    rw [hP, holomorphicFive_eval, Complex.norm_conj]; exact hg
  have hnear : ∀ ζ : ℂ, ‖ζ‖ < 12 / 100 →
      ‖ζ - P.eval 0‖ < (21 / 200) ^ 2 * (33 / 2) := by
    intro ζ hζ
    calc ‖ζ - P.eval 0‖ ≤ ‖ζ‖ + ‖P.eval 0‖ := norm_sub_le _ _
      _ < 12 / 100 + 1 / 20 := by linarith
      _ ≤ (21 / 200) ^ 2 * (33 / 2) := by norm_num
  have hc₁ := count_holomorphicFive_sub hM (hnear ζ₁ hs₁)
  have hc₂ := count_holomorphicFive_sub hM (hnear ζ₂ hs₂)
  -- `P` maps the closed critical disk into `ball 0 (8/25)`
  have hPin : ∀ p : ℂ, ‖p‖ ≤ 21 / 200 → P.eval p ∈ ball (0 : ℂ) (8 / 25) := by
    intro p hp
    rw [mem_ball_zero_iff, hP, holomorphicFive_eval, Complex.norm_conj]
    have hu := fine_upper_r hM hp
    have h1 := norm_le_norm_add_norm_sub' ((Tantibar a)^[5] p) ((Tantibar a)^[5] 0)
    have h2 : ‖p‖ ^ 2 ≤ (21 / 200) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    nlinarith
  have hcirc : ∀ p ∈ sphere (0 : ℂ) (21 / 200), ∀ ζ : ℂ, ‖ζ‖ < 12 / 100 → P.eval p - ζ ≠ 0 := by
    intro p hp ζ hζ h0
    have hp' : ‖p‖ = 21 / 200 := by simpa using hp
    have hlow := fine_lower_r hM hp'.le
    rw [← norm_holomorphicFive_sub, ← hP, hp', sub_eq_zero.mp h0] at hlow
    have := hnear ζ hζ
    linarith
  have hfun : (fun p => (Tantibar a)^[10] p) =
      fun p => (P.eval p - ζ₁) * ((P.eval p - ζ₂) * S.eval (P.eval p)) := by
    funext p
    rw [ten_eq_fiveStar_comp, ← hP, ← hPs, hfac]
  have hA1 : AnalyticOnNhd ℂ (fun p => P.eval p - ζ₁) (closedBall 0 (21 / 200)) :=
    fun z _ => ((Polynomial.differentiable P).sub_const _).analyticAt z
  have hA2 : AnalyticOnNhd ℂ (fun p => P.eval p - ζ₂) (closedBall 0 (21 / 200)) :=
    fun z _ => ((Polynomial.differentiable P).sub_const _).analyticAt z
  have hA3 : AnalyticOnNhd ℂ (fun p => S.eval (P.eval p)) (closedBall 0 (21 / 200)) :=
    fun z _ => ((Polynomial.differentiable S).comp (Polynomial.differentiable P)).analyticAt z
  have hS3 : ∀ p ∈ sphere (0 : ℂ) (21 / 200), S.eval (P.eval p) ≠ 0 := fun p hp =>
    hS _ (hPin p (by rw [mem_sphere_zero_iff_norm] at hp; exact hp.le))
  have hc3 : (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200),
      analyticOrderNatAt (fun p => S.eval (P.eval p)) z) = 0 :=
    ballCount_eq_zero hA3 fun p hp => hS _ (hPin p (mem_ball_zero_iff.mp hp).le)
  rw [← hP] at hc₁ hc₂
  have e1 : (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200), analyticOrderNatAt
        (fun p => (P.eval p - ζ₁) * ((P.eval p - ζ₂) * S.eval (P.eval p))) z) =
      (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200), analyticOrderNatAt (fun p => P.eval p - ζ₁) z) +
        ∑ᶠ z ∈ ball (0 : ℂ) (21 / 200),
          analyticOrderNatAt (fun p => (P.eval p - ζ₂) * S.eval (P.eval p)) z :=
    ballCount_mul hr.le hA1 (fun z hz => (hA2 z hz).mul (hA3 z hz))
      (fun p hp => hcirc p hp ζ₁ hs₁)
      (fun p hp => mul_ne_zero (hcirc p hp ζ₂ hs₂) (hS3 p hp))
  have e2 : (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200),
        analyticOrderNatAt (fun p => (P.eval p - ζ₂) * S.eval (P.eval p)) z) =
      (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200), analyticOrderNatAt (fun p => P.eval p - ζ₂) z) +
        ∑ᶠ z ∈ ball (0 : ℂ) (21 / 200), analyticOrderNatAt (fun p => S.eval (P.eval p)) z :=
    ballCount_mul hr.le hA2 hA3 (fun p hp => hcirc p hp ζ₂ hs₂) hS3
  rw [hfun, e1, e2, hc₁, hc₂, hc3]

lemma differentiable_ten_central (a : ℂ) : Differentiable ℂ (fun p => (Tantibar a)^[10] p) := by
  have h : (fun p => (Tantibar a)^[10] p) = fun p => (fiveStar a).eval ((holomorphicFive a).eval p) :=
    funext (ten_eq_fiveStar_comp a)
  rw [h]
  exact (Polynomial.differentiable (fiveStar a)).comp (Polynomial.differentiable (holomorphicFive a))

/-- **Four central fixed points**: for `‖a - cW‖ ≤ 19/2000` and `‖f_a^5 0‖ ≤ 1/20`, the tenth
return has exactly four fixed points in `ball 0 (21/200)`, counted with multiplicity. -/
theorem central_fixed_count {a : ℂ} (ha : ‖a - cW‖ ≤ 19 / 2000)
    (hg : ‖(Tantibar a)^[5] 0‖ ≤ 1 / 20) :
    (∑ᶠ z ∈ ball (0 : ℂ) (21 / 200),
      analyticOrderNatAt (fun p => (Tantibar a)^[10] p - p) z) = 4 := by
  have hM : FineModuli a := criticalModuli_fine ha hg
  have hr : (0 : ℝ) < 21 / 200 := by norm_num
  have hF : AnalyticOnNhd ℂ (fun p => (Tantibar a)^[10] p) (closedBall 0 (21 / 200)) :=
    fun z _ => (differentiable_ten_central a).analyticAt z
  have hF' : AnalyticOnNhd ℂ (fun p => (Tantibar a)^[10] p - p) (closedBall 0 (21 / 200)) :=
    fun z _ => ((differentiable_ten_central a).sub differentiable_id).analyticAt z
  have hR := Submission.Seed.TauCeti.rouche hr hF hF' fun z hz => by
    have hz' : ‖z‖ = 21 / 200 := by simpa using hz
    show ‖(Tantibar a)^[10] z - ((Tantibar a)^[10] z - z)‖ < ‖(Tantibar a)^[10] z‖
    rw [sub_sub_cancel, hz']
    exact fine_ten_circle hM hg hz'
  rw [← hR]
  exact count_ten hM hg

end Submission.Obl.localized_attachment_simple_root
