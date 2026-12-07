import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_root_pair.Main
import Submission.Obl.transit_gate_passage.SymmetricPhase

/-! Consistent root functions, ordered by the imaginary parts of their residues. -/

open Filter Topology Metric Complex
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_passage

/-- Any choice of a root of a coalescing quadratic is continuous at the double root. -/
theorem continuousAt_quadratic_root {A B v : ℂ → ℂ} {c z : ℂ}
    (hA : ContinuousAt A c) (hB : ContinuousAt B c) (hA0 : A c = 0) (hB0 : B c = 0)
    (hv : ∀ a, (v a - z) ^ 2 + B a * (v a - z) + A a = 0) :
    v c = z ∧ ContinuousAt v c := by
  have hv0 : v c = z := by
    have hh := hv c
    simp only [hA0, hB0, zero_mul, add_zero] at hh
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)
  refine ⟨hv0, Metric.continuousAt_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨dA, hdA, hdA'⟩ := Metric.continuousAt_iff.mp hA (ε ^ 2 / 2) (by positivity)
  obtain ⟨dB, hdB, hdB'⟩ := Metric.continuousAt_iff.mp hB (ε / 2) (by positivity)
  refine ⟨min dA dB, lt_min hdA hdB, ?_⟩
  intro a ha
  rw [hv0, dist_eq_norm]
  apply Submission.Obl.transit_gate_root_pair.norm_quadratic_root_lt hε
  · simpa [hA0] using hdA' (ha.trans_le (min_le_left _ _))
  · simpa [hB0] using hdB' (ha.trans_le (min_le_right _ _))
  · exact hv a

/-- Root ordering need not be continuous away from the coalescing parameter. -/
theorem exists_ordered_quadratic_roots (A B : ℂ → ℂ) (L : ℂ → ℂ → ℂ) (c z : ℂ)
    (hA : ContinuousAt A c) (hB : ContinuousAt B c) (hA0 : A c = 0) (hB0 : B c = 0) :
    ∃ s t : ℂ → ℂ, s c = z ∧ t c = z ∧ ContinuousAt s c ∧ ContinuousAt t c ∧
      (∀ a w, (w - z) ^ 2 + B a * (w - z) + A a = (w - s a) * (w - t a)) ∧
      ∀ a, (L a (s a)).im ≤ (L a (t a)).im := by
  classical
  choose x y hxy using fun a => Submission.Obl.transit_gate_root_pair.quadratic_split (A a) (B a)
  let s := fun a => if (L a (z + x a)).im ≤ (L a (z + y a)).im then z + x a else z + y a
  let t := fun a => if (L a (z + x a)).im ≤ (L a (z + y a)).im then z + y a else z + x a
  have hfac (a w : ℂ) : (w - z) ^ 2 + B a * (w - z) + A a = (w - s a) * (w - t a) := by
    rw [hxy]
    dsimp [s, t]
    split_ifs <;> ring
  have hs := continuousAt_quadratic_root hA hB hA0 hB0
    (fun a => by rw [hfac]; simp : ∀ a, (s a - z) ^ 2 + B a * (s a - z) + A a = 0)
  have ht := continuousAt_quadratic_root hA hB hA0 hB0
    (fun a => by rw [hfac]; simp : ∀ a, (t a - z) ^ 2 + B a * (t a - z) + A a = 0)
  refine ⟨s, t, hs.1, ht.1, hs.2, ht.2, hfac, ?_⟩
  intro a
  dsimp [s, t]
  split_ifs with h
  · exact h
  · exact (lt_of_not_ge h).le

/-- A small nonzero multiplier displacement with bounded real reciprocal has nonreal residue. -/
theorem residue_im_ne_zero {lam : ℂ} {K : ℝ} (hK : 0 ≤ K) (hlam : lam ≠ 1)
    (hsmall : ‖lam - 1‖ < 1 / (K + 1))
    (hbound : ‖(lam - 1)⁻¹ + conj ((lam - 1)⁻¹)‖ ≤ K) :
    (residueWeight lam).im ≠ 0 := by
  intro him
  have hi : ((lam - 1)⁻¹).im = 0 := by
    simpa [residueWeight, div_eq_mul_inv] using him
  have hc : conj ((lam - 1)⁻¹) = (lam - 1)⁻¹ := Complex.conj_eq_iff_im.mpr hi
  rw [hc, ← two_mul, norm_mul] at hbound
  norm_num at hbound
  have hp : 0 < ‖lam - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hlam)
  have hn : ‖(lam - 1)⁻¹‖ * ‖lam - 1‖ = 1 := by
    rw [← norm_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hlam), norm_one]
  have hs : (K + 1) * ‖lam - 1‖ < 1 := by
    simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hsmall
  rw [norm_inv] at hn
  nlinarith [mul_le_mul_of_nonneg_right hbound hp.le]

set_option maxHeartbeats 800000 in
/-- The selected quadratic roots are exchanged in every sufficiently small open gate.
The multiplier ordering makes the first corrected residue have negative imaginary part. -/
theorem ordered_roots_in_gate {A B : ℂ → ℂ} {U : ℂ → ℂ → ℂ}
    {s t : ℂ → ℂ} {c z : ℂ} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hsc : s c = z) (htc : t c = z)
    (hs : ContinuousAt s c) (ht : ContinuousAt t c)
    (hfix : (Tantibar c)^[5] z = z) (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hquad : ∀ a w, (w - z) ^ 2 + B a * (w - z) + A a = (w - s a) * (w - t a))
    (hfac : ∀ a w, dist a c < r → dist w z < r →
      (Tantibar a)^[10] w - w = U a w * ((w - z) ^ 2 + B a * (w - z) + A a))
    (hU : ∀ a w, dist a c < r → dist w z < r → U a w ≠ 0 ∧ DifferentiableAt ℂ (U a) w)
    (hLip : ∀ a v w, dist a c < r → dist v z < r → dist w z < r →
      ‖(U a v)⁻¹ - (U a w)⁻¹‖ ≤ K * ‖v - w‖)
    (horder : ∀ a, (residueWeight (deriv ((Tantibar a)^[10]) (s a))).im ≤
      (residueWeight (deriv ((Tantibar a)^[10]) (t a))).im) :
    ∀ ρ > 0, ∃ δ > 0, ∀ a, dist a c < δ →
      (∀ v, dist v z < ρ → (Tantibar a)^[5] v ≠ v) →
      dist (s a) z < min ρ r ∧ dist (t a) z < min ρ r ∧ s a ≠ t a ∧
      (Tantibar a)^[5] (s a) = t a ∧ (Tantibar a)^[5] (t a) = s a ∧
      deriv ((Tantibar a)^[10]) (t a) = conj (deriv ((Tantibar a)^[10]) (s a)) ∧
      deriv ((Tantibar a)^[10]) (s a) ≠ 1 ∧
      (residueWeight (deriv ((Tantibar a)^[10]) (s a))).im < 0 ∧
      (∀ w, dist w z < r → (Tantibar a)^[10] w - w = U a w * ((w - s a) * (w - t a))) ∧
      deriv ((Tantibar a)^[10]) (s a) - 1 = U a (s a) * (s a - t a) ∧
      deriv ((Tantibar a)^[10]) (t a) - 1 = U a (t a) * (t a - s a) := by
  intro ρ hρ
  have hgs : ContinuousAt (fun a => (Tantibar a)^[5] (s a)) c :=
    Submission.Obl.transit_gate_root_pair.continuous_five.continuousAt.comp
      (f := fun a : ℂ => (a, s a)) (continuousAt_id.prodMk hs)
  have hls : ContinuousAt (fun a => deriv ((Tantibar a)^[10]) (s a)) c :=
    Submission.Obl.transit_gate_root_pair.continuous_ten_deriv.continuousAt.comp
      (f := fun a : ℂ => (a, s a)) (continuousAt_id.prodMk hs)
  have hall : ∀ᶠ a in 𝓝 c,
      dist a c < r ∧ dist (s a) z < min ρ r ∧ dist (t a) z < min ρ r ∧
      dist ((Tantibar a)^[5] (s a)) z < r ∧
      ‖deriv ((Tantibar a)^[10]) (s a) - 1‖ < 1 / (K + 1) := by
    have h₁ := hs.eventually (ball_mem_nhds (s c) (lt_min hρ hr))
    have h₂ := ht.eventually (ball_mem_nhds (t c) (lt_min hρ hr))
    have h₃ := hgs.eventually (ball_mem_nhds ((Tantibar c)^[5] (s c)) hr)
    have h₄ := hls.eventually (ball_mem_nhds (deriv ((Tantibar c)^[10]) (s c))
      (by positivity : 0 < 1 / (K + 1)))
    filter_upwards [ball_mem_nhds c hr, h₁, h₂, h₃, h₄] with a ha h₁ h₂ h₃ h₄
    exact ⟨ha, by simpa only [mem_ball, hsc] using h₁, by simpa only [mem_ball, htc] using h₂,
      by simpa only [mem_ball, hsc, hfix] using h₃, by simpa only [mem_ball, hsc, hd, dist_eq_norm] using h₄⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ, hδ, ?_⟩
  intro a ha hg
  obtain ⟨har, hsrho, htrho, hgsr, hsmall⟩ := hδ' ha
  have hsr := hsrho.trans_le (min_le_right _ _)
  have htr := htrho.trans_le (min_le_right _ _)
  have hfac' (w : ℂ) (hw : dist w z < r) :
      (Tantibar a)^[10] w - w = U a w * ((w - s a) * (w - t a)) := by
    rw [hfac a w har hw, hquad]
  have hroots (w : ℂ) (hw : dist w z < r) :
      (Tantibar a)^[10] w = w ↔ w = s a ∨ w = t a := by
    rw [← sub_eq_zero, hfac' w hw, mul_eq_zero]
    simp only [(hU a w har hw).1, false_or, mul_eq_zero, sub_eq_zero]
  have hFs := (hroots (s a) hsr).mpr (Or.inl rfl)
  have hFgs : (Tantibar a)^[10] ((Tantibar a)^[5] (s a)) = (Tantibar a)^[5] (s a) := by
    rw [← Function.iterate_add_apply, show (10 + 5 : ℕ) = 5 + 10 from rfl,
      Function.iterate_add_apply, hFs]
  have hgs : (Tantibar a)^[5] (s a) = t a :=
    ((hroots _ hgsr).mp hFgs).resolve_left (hg _ (hsrho.trans_le (min_le_left _ _)))
  have hst : s a ≠ t a := by
    intro he
    exact hg _ (hsrho.trans_le (min_le_left _ _)) (hgs.trans he.symm)
  have hgt : (Tantibar a)^[5] (t a) = s a := by
    rw [← hgs, ← Function.iterate_add_apply]
    exact hFs
  have hds : deriv ((Tantibar a)^[10]) (s a) - 1 = U a (s a) * (s a - t a) := by
    apply Submission.Obl.transit_gate_root_pair.derivative_at_factor_root
    · rw [Submission.Obl.transit_gate_root_pair.ten_eq]
      exact (Submission.Obl.transit_gate_root_pair.analytic_f a (conj a) _ (Set.mem_univ _)).differentiableAt
    · exact (hU a _ har hsr).2
    · filter_upwards [isOpen_ball.mem_nhds hsr] with w hw
      exact hfac' w hw
  have hdt : deriv ((Tantibar a)^[10]) (t a) - 1 = U a (t a) * (t a - s a) := by
    apply Submission.Obl.transit_gate_root_pair.derivative_at_factor_root
    · rw [Submission.Obl.transit_gate_root_pair.ten_eq]
      exact (Submission.Obl.transit_gate_root_pair.analytic_f a (conj a) _ (Set.mem_univ _)).differentiableAt
    · exact (hU a _ har htr).2
    · filter_upwards [isOpen_ball.mem_nhds htr] with w hw
      simpa only [mul_comm (w - s a) (w - t a)] using hfac' w hw
  have hconj := Submission.Obl.transit_gate_root_pair.exchanged_multipliers a (s a) (t a) hgs hgt
  obtain ⟨hne, hb⟩ := Submission.Obl.transit_gate_root_pair.reciprocal_pair_bound hst
    (hU a _ har hsr).1 (hU a _ har htr).1 hds hdt (hLip a _ _ har hsr htr)
  have himne : (residueWeight (deriv ((Tantibar a)^[10]) (s a))).im ≠ 0 := by
    apply residue_im_ne_zero hK hne hsmall
    simpa only [hconj, map_inv₀, map_sub, map_one] using hb
  have hwconj : residueWeight (deriv ((Tantibar a)^[10]) (t a)) =
      conj (residueWeight (deriv ((Tantibar a)^[10]) (s a))) := by
    rw [hconj, residueWeight_conj]
  have hord := horder a
  rw [hwconj, Complex.conj_im] at hord
  exact ⟨hsrho, htrho, hst, hgs, hgt, hconj, hne,
    lt_of_le_of_ne (by linarith) himne, hfac', hds, hdt⟩

end Submission.Obl.transit_gate_passage
