import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.Lift
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

-- v4.36 port: noncomputable section
noncomputable section


open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

abbrev HP (S : ℝ) : Set ℂ := {z | S < z.re}

lemma halfPlane_norm_identity (S t : ℝ) (z : ℂ) :
    ‖z + ((t - 2 * S : ℝ) : ℂ)‖ ^ 2 - ‖z - (t : ℂ)‖ ^ 2 =
      4 * (t - S) * (z.re - S) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]
  ring

lemma halfPlane_chart (S t : ℝ) (ht : S < t) :
    ∃ r : Bihol (HP S) D, r.f (t : ℂ) = 0 ∧
      ∀ z : ℂ, r.f (conj z) = conj (r.f z) := by
  let f : ℂ → ℂ := fun z => (z - (t : ℂ)) / (z + ((t - 2 * S : ℝ) : ℂ))
  let g : ℂ → ℂ := fun w => ((t : ℂ) + ((t - 2 * S : ℝ) : ℂ) * w) / (1 - w)
  have hd : ∀ z ∈ HP S, z + ((t - 2 * S : ℝ) : ℂ) ≠ 0 := by
    intro z hz he
    have he' := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he'
    change S < z.re at hz
    linarith
  have hw1 : ∀ w ∈ D, (1 : ℂ) - w ≠ 0 := by
    intro w hw he
    have he' : w = 1 := (sub_eq_zero.mp he).symm
    simp [he'] at hw
  have ht0 : (2 * (t - S) : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact sub_ne_zero.mpr (by exact_mod_cast ht.ne')
  have hgd : ∀ w ∈ D, g w + ((t - 2 * S : ℝ) : ℂ) ≠ 0 := by
    intro w hw
    have he : g w + ((t - 2 * S : ℝ) : ℂ) = 2 * ((t : ℂ) - S) / (1 - w) := by
      dsimp [g]
      push_cast
      field_simp [hw1 w hw]
      ring
    rw [he]
    exact div_ne_zero ht0 (hw1 w hw)
  have hfg : ∀ w ∈ D, f (g w) = w := by
    intro w hw
    change (g w - (t : ℂ)) / (g w + ((t - 2 * S : ℝ) : ℂ)) = w
    apply (div_eq_iff (hgd w hw)).mpr
    dsimp [g]
    field_simp [hw1 w hw]
    ring
  have hgf : ∀ z ∈ HP S, g (f z) = z := by
    intro z hz
    have h1f : 1 - f z ≠ 0 := by
      intro he
      have he' : (z + ((t - 2 * S : ℝ) : ℂ)) - (z - (t : ℂ)) = 0 := by
        apply (div_eq_zero_iff.mp ?_).resolve_right (hd z hz)
        rw [sub_div, div_self (hd z hz)]
        exact he
      push_cast at he'
      apply ht0
      linear_combination he'
    change ((t : ℂ) + ((t - 2 * S : ℝ) : ℂ) * f z) / (1 - f z) = z
    apply (div_eq_iff h1f).mpr
    have hm : f z * (z + ((t - 2 * S : ℝ) : ℂ)) = z - (t : ℂ) :=
      div_mul_cancel₀ _ (hd z hz)
    linear_combination hm
  have hfm : MapsTo f (HP S) D := by
    intro z hz
    have hi := halfPlane_norm_identity S t z
    have hpos : 0 < 4 * (t - S) * (z.re - S) := by
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr ht)) (sub_pos.mpr hz)
    have hlt : ‖z - (t : ℂ)‖ < ‖z + ((t - 2 * S : ℝ) : ℂ)‖ := by
      nlinarith [norm_nonneg (z - (t : ℂ)), norm_nonneg (z + ((t - 2 * S : ℝ) : ℂ))]
    simpa only [f, mem_ball_zero_iff, norm_div] using
      (div_lt_one (norm_pos_iff.mpr (hd z hz))).mpr hlt
  have hgm : MapsTo g D (HP S) := by
    intro w hw
    have hlt : ‖g w - (t : ℂ)‖ < ‖g w + ((t - 2 * S : ℝ) : ℂ)‖ := by
      apply (div_lt_one (norm_pos_iff.mpr (hgd w hw))).mp
      rw [← norm_div]
      change ‖f (g w)‖ < 1
      rw [hfg w hw]
      exact mem_ball_zero_iff.mp hw
    have hi := halfPlane_norm_identity S t (g w)
    have hsq : ‖g w - (t : ℂ)‖ ^ 2 < ‖g w + ((t - 2 * S : ℝ) : ℂ)‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt
    change S < (g w).re
    nlinarith
  refine ⟨⟨f, g, isOpen_lt continuous_const Complex.continuous_re, isOpen_ball,
    hfm, hgm, hgf, hfg, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact (analyticAt_id.sub analyticAt_const).div
      (analyticAt_id.add analyticAt_const) (hd z hz)
  · intro w hw
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (hw1 w hw)
  · dsimp [f]; simp
  · intro z
    dsimp [f]
    simp only [map_div₀, map_sub, map_add, Complex.conj_ofReal]

end Submission.Obl.antiquadratic_petal_reflection_extension
