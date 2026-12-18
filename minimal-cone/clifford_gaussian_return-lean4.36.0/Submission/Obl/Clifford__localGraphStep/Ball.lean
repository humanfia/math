import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordJets
import Submission.Obl.Clifford__radialParametrizations.Ball
import Submission.Lib.CliffordStationary.Covariance

/-! # Uniform margin in the signed graph ball

Adapted from x0046 on o021, Ball.lean at fbbf9ca.
-/
open CliffordGaussianReturn Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__localGraphStep

open Submission.Lib.CliffordJets
open Submission.Lib.CliffordPolynomial (embed)
open Submission.Obl.Clifford__radialParametrizations (ball ballGeom)

variable {H V W : Profile} {δ : ℝ}

theorem section_compact : IsCompact unitSection := by
  have he : unitSection = embed '' ball 1 := by
    ext ⟨x,s⟩
    constructor
    · rintro ⟨hs,hx⟩
      change 0 ≤ s at hs
      change dot x x + s = 1 at hx
      exact ⟨x,show dot x x ≤ 1 by linarith, Prod.ext rfl (show 1 - dot x x = s by linarith)⟩
    · rintro ⟨y,hy,h⟩
      rw [← h]
      exact ⟨sub_nonneg.mpr hy,add_sub_cancel _ _⟩
  rw [he]
  exact (ballGeom zero_le_one).1.image cont_embed

theorem section_ne {p : Point} (hp : p ∈ unitSection) : p ≠ 0 := by
  rintro rfl
  have he : dot (0 : X) 0 + 0 = 1 := hp.2
  rw [(dot_eq_zero _).mpr rfl, add_zero] at he
  exact zero_ne_one he

theorem ball_perturb (hv : InBall H δ V) (hs : StrictBall V) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ W, InBall H δ W → InBall H δ (V + s • W) := by
  have hsmall : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j ∈ Iic (3:ℕ), ∀ p ∈ unitSection,
      ‖iteratedFDeriv ℝ j V p‖ + |s| < 1 := by
    refine (finite_Iic _).eventually_all.mpr ?_
    intro j hj
    apply Submission.Obl.Clifford__radialParametrizations.tube section_compact
    intro p hp
    have hc := (hv.1.1.contDiffAt
      (isOpen_compl_singleton.mem_nhds (section_ne hp))).continuousAt_iteratedFDeriv
        (k := j) (by simp)
    exact ((hc.tendsto.comp tendsto_snd).norm.add tendsto_fst.abs).eventually_lt_const
      (by simpa using hs j hj p hp)
  filter_upwards [hsmall] with s h W hw
  refine ⟨Submission.Lib.CliffordStationary.variation_add_smul hv.1 hw.1 s, ?_, ?_, ?_⟩
  · intro q hq hz r hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv.2.1 q hq hz r hr,
      hw.2.1 q hq hz r hr]
    ring
  · intro p hp hn
    by_cases hV : V p = 0
    · exact hw.2.2.1 p hp (fun hW => hn (by simp [hV,hW]))
    exact hv.2.2.1 p hp hV
  · intro j hj p hp
    have hm := isOpen_compl_singleton.mem_nhds (section_ne hp)
    have hV := (hv.1.1.contDiffAt hm).of_le (show (j : WithTop ℕ∞) ≤ ∞ by simp)
    have hW := (hw.1.1.contDiffAt hm).of_le (show (j : WithTop ℕ∞) ≤ ∞ by simp)
    rw [iteratedFDeriv_add_apply (g := s • W) hV (hW.const_smul s), iteratedFDeriv_const_smul_apply hW]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg s)
      (hw.2.2.2 j hj p hp))).trans (h j hj p hp).le

end Submission.Obl.Clifford__localGraphStep
