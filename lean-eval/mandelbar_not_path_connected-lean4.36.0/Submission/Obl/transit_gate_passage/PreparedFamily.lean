import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.RootNormalization
import Submission.Obl.transit_gate_passage.UnitNormalization

/-! The prepared actual return map and its continuously extended normalized parameters. -/

open Complex Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_passage

structure PreparedFamily (c z q : ℂ) (β : ℝ) where
  U : ℂ → ℂ → ℂ
  s : ℂ → ℂ
  t : ℂ → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  s_zero : s c = z
  t_zero : t c = z
  s_cont : ContinuousAt s c
  t_cont : ContinuousAt t c
  factor : ∀ a w, dist a c < radius → dist w z < radius →
    (Tantibar a)^[10] w - w = U a w * ((w - s a) * (w - t a))
  unit : ∀ a w, dist a c < radius → dist w z < radius →
    U a w ≠ 0 ∧ DifferentiableAt ℂ (U a) w
  unit_zero : U c z = q
  residue_zero : 1 + deriv (fun w => (U c w)⁻¹) z = (β : ℂ)
  reciprocal_cont : ContinuousAt (fun p : ℂ × ℂ => (U p.1 p.2)⁻¹) (c, z)
  derivative_cont : ContinuousAt (fun p : ℂ × ℂ => deriv (fun w => (U p.1 w)⁻¹) p.2) (c, z)
  gate : ∀ ρ > 0, ∃ δ > 0, ∀ a, dist a c < δ →
    (∀ v, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
    s a ≠ t a ∧
    residueWeight (deriv ((Tantibar a)^[10]) (t a)) =
      conj (residueWeight (deriv ((Tantibar a)^[10]) (s a))) ∧
    (residueWeight (deriv ((Tantibar a)^[10]) (s a))).im < 0 ∧
    residueWeight (deriv ((Tantibar a)^[10]) (s a)) =
      (U a (s a))⁻¹ / (s a - t a) + 1 / 2 ∧
    residueWeight (deriv ((Tantibar a)^[10]) (t a)) =
      -(U a (t a))⁻¹ / (s a - t a) + 1 / 2

set_option maxHeartbeats 800000 in
/-- The accepted local preparation supplies all data required by the normalized passage argument. -/
theorem exists_preparedFamily (c z q : ℂ) (β : ℝ)
    (hfix : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hdd : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hq : q = deriv (deriv ((Tantibar c)^[10])) z / 2)
    (hβ : (β : ℂ) = 1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * q ^ 2)) :
    Nonempty (PreparedFamily c z q β) := by
  obtain ⟨B₀, B₁, U, r, K, hr, hB₀, hB₁, hB₀0, hB₁0, hfac, hU, hLip, hcont, hloc, hlocD⟩ :=
    exists_continuous_preparation c z hfix hd hdd
  obtain ⟨s, t, hs0, ht0, hs, ht, hquad, horder⟩ := exists_ordered_quadratic_roots B₀ B₁
    (fun a w => residueWeight (deriv ((Tantibar a)^[10]) w)) c z hB₀ hB₁ hB₀0 hB₁0
  have hdiff : DifferentiableOn ℂ (U c) (ball z r) :=
    fun w hw => (hU c w (by simpa only [dist_self] using hr) hw).2.differentiableWithinAt
  have hUa : AnalyticAt ℂ (U c) z := hdiff.analyticAt (ball_mem_nhds z hr)
  have hU0 : U c z ≠ 0 := (hU c z (by simpa only [dist_self] using hr)
    (by simpa only [dist_self] using hr)).1
  have hFa : AnalyticAt ℂ ((Tantibar c)^[10]) z := by
    rw [Submission.Obl.transit_gate_root_pair.ten_eq]
    exact Submission.Obl.transit_gate_root_pair.analytic_f c (conj c) z (Set.mem_univ z)
  have hfact0 : (fun w => (Tantibar c)^[10] w - w) =ᶠ[𝓝 z] (fun w => U c w * (w - z) ^ 2) := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    simpa only [hB₀0, hB₁0, zero_mul, add_zero] using hfac c w (by simpa using hr) hw
  obtain ⟨hUq, hRb⟩ := quadratic_unit_normalization hFa hUa hU0 hfact0 hq hβ
  have hRc := hUa.inv hU0
  have hDc : ContinuousAt (fun p : ℂ × ℂ => deriv (fun w => (U p.1 w)⁻¹) p.2) (c, z) :=
    joint_continuousAt_of_locally_uniform isOpen_ball (mem_ball_self hr) hlocD hRc.deriv.continuousAt
  refine ⟨{
    U := U, s := s, t := t, radius := r, radius_pos := hr
    s_zero := hs0, t_zero := ht0, s_cont := hs, t_cont := ht
    factor := fun a w ha hw => by rw [hfac a w ha hw, hquad]
    unit := hU, unit_zero := hUq, residue_zero := hRb
    reciprocal_cont := hcont z (mem_ball_self hr), derivative_cont := hDc
    gate := ?_ }⟩
  intro ρ hρ
  obtain ⟨δ, hδ, hp⟩ := ordered_roots_in_gate hr K.coe_nonneg hs0 ht0 hs ht hfix hd
    hquad hfac hU hLip horder ρ hρ
  refine ⟨δ, hδ, ?_⟩
  intro a ha hg
  obtain ⟨_, _, hst, _, _, hconj, _, hnegative, _, hds, hdt⟩ := hp a ha hg
  refine ⟨hst, by rw [hconj, residueWeight_conj], hnegative, ?_, ?_⟩
  · rw [residueWeight, hds]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, inv_neg]
    ring
  · rw [residueWeight, hdt]
    have he : t a - s a = -(s a - t a) := by ring
    rw [he]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, inv_neg]
    ring

namespace PreparedFamily

variable {c z q : ℂ} {β : ℝ}

noncomputable def scale (p : PreparedFamily c z q β) (a : ℂ) : ℂ :=
  2 / ((p.U a (p.s a))⁻¹ + (p.U a (p.t a))⁻¹)

noncomputable def center (p : PreparedFamily c z q β) (a : ℂ) : ℂ := (p.s a + p.t a) / 2

noncomputable def height (p : PreparedFamily c z q β) (a : ℂ) : ℝ :=
  ‖p.scale a * (p.s a - p.t a)‖ / 2

noncomputable def residue (p : PreparedFamily c z q β) (a : ℂ) : ℝ :=
  (1 + dslope (fun w => (p.U a w)⁻¹) (p.s a) (p.t a)).re / 2

noncomputable def chart (p : PreparedFamily c z q β) (a w : ℂ) : ℂ :=
  p.scale a * (w - p.center a)

noncomputable def unchart (p : PreparedFamily c z q β) (a v : ℂ) : ℂ :=
  p.center a + v / p.scale a

noncomputable def normalizedUnit (p : PreparedFamily c z q β) (a v : ℂ) : ℂ :=
  p.U a (p.unchart a v) / p.scale a

theorem scale_zero (p : PreparedFamily c z q β) (hq : q ≠ 0) : p.scale c = q := by
  simp only [scale, p.s_zero, p.t_zero, p.unit_zero]
  field_simp
  ring

theorem center_zero (p : PreparedFamily c z q β) : p.center c = z := by
  simp only [center, p.s_zero, p.t_zero]
  ring

theorem height_zero (p : PreparedFamily c z q β) : p.height c = 0 := by
  simp [height, p.s_zero, p.t_zero]

theorem residue_zero' (p : PreparedFamily c z q β) : p.residue c = β / 2 := by
  simp only [residue, p.s_zero, p.t_zero, dslope_same, p.residue_zero, Complex.ofReal_re]

theorem scale_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) : ContinuousAt p.scale c := by
  have hs := p.reciprocal_cont.comp_of_eq
    (f := fun a : ℂ => (a, p.s a)) (continuousAt_id.prodMk p.s_cont) (by simp [p.s_zero])
  have ht := p.reciprocal_cont.comp_of_eq
    (f := fun a : ℂ => (a, p.t a)) (continuousAt_id.prodMk p.t_cont) (by simp [p.t_zero])
  change ContinuousAt (fun a => (2 : ℂ) / ((p.U a (p.s a))⁻¹ + (p.U a (p.t a))⁻¹)) c
  apply continuousAt_const.div (hs.add ht)
  change (p.U c (p.s c))⁻¹ + (p.U c (p.t c))⁻¹ ≠ 0
  simp only [p.s_zero, p.t_zero, p.unit_zero, ← two_mul]
  exact mul_ne_zero (by norm_num) (inv_ne_zero hq)

theorem center_cont (p : PreparedFamily c z q β) : ContinuousAt p.center c :=
  (p.s_cont.add p.t_cont).div_const 2

theorem height_cont (p : PreparedFamily c z q β) (hq : q ≠ 0) : ContinuousAt p.height c :=
  ((p.scale_cont hq).mul (p.s_cont.sub p.t_cont)).norm.div_const 2

theorem reciprocal_differentiable (p : PreparedFamily c z q β) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (c, z), DifferentiableAt ℂ (fun w => (p.U x.1 w)⁻¹) x.2 := by
  filter_upwards [continuousAt_fst.eventually (ball_mem_nhds c p.radius_pos),
    continuousAt_snd.eventually (ball_mem_nhds z p.radius_pos)] with x ha hw
  exact ((p.unit x.1 x.2 ha hw).2.inv (p.unit x.1 x.2 ha hw).1)

theorem residue_cont (p : PreparedFamily c z q β) : ContinuousAt p.residue c := by
  have hd := continuousAt_family_dslope_of_eventually (f := fun a w => (p.U a w)⁻¹)
    (c := c) (z := z) p.reciprocal_differentiable p.derivative_cont
  have hs := hd.comp_of_eq (f := fun a : ℂ => (a, p.s a, p.t a))
    (continuousAt_id.prodMk (p.s_cont.prodMk p.t_cont)) (by simp [p.s_zero, p.t_zero])
  exact (Complex.continuous_re.continuousAt.comp
    ((continuousAt_const (y := (1 : ℂ))).add hs)).div_const 2

end PreparedFamily
end Submission.Obl.transit_gate_passage
