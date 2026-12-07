import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_root_pair.Basic
import Submission.LeanPool.LocalComplexGeometry.ClassicalComplexWPT.Main

noncomputable section
set_option maxHeartbeats 200000
open Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_root_pair

/-- Preparation with a uniform Lipschitz bound on the reciprocal unit. -/
theorem exists_preparation (c z : ℂ)
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hdd : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ (A B : ℂ → ℂ) (U : ℂ → ℂ → ℂ) (r : ℝ) (K : NNReal),
      0 < r ∧ ContinuousAt A c ∧ ContinuousAt B c ∧ A c = 0 ∧ B c = 0 ∧
      (∀ a w : ℂ, dist a c < r → dist w z < r →
        (Tantibar a)^[10] w - w = U a w * ((w - z) ^ 2 + B a * (w - z) + A a)) ∧
      (∀ a w : ℂ, dist a c < r → dist w z < r →
        U a w ≠ 0 ∧ DifferentiableAt ℂ (U a) w) ∧
      (∀ a s t : ℂ, dist a c < r → dist s z < r → dist t z < r →
        ‖(U a s)⁻¹ - (U a t)⁻¹‖ ≤ K * ‖s - t‖) := by
  let G : ℂ → ℂ := fun w => f c (conj c) w - w
  have hf : Differentiable ℂ (f c (conj c)) :=
    fun w => (analytic_f c (conj c) w (Set.mem_univ w)).differentiableAt
  have hG : deriv G = fun w => deriv (f c (conj c)) w - 1 := by
    funext w
    exact (hf w).hasDerivAt.sub (hasDerivAt_id w) |>.deriv
  have hG0 : G z = 0 := by
    have hz : (Tantibar c)^[10] z = z := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
    simpa [G, ← ten_eq, sub_eq_zero] using hz
  have hG1 : deriv G z = 0 := by
    rw [hG]
    change deriv (f c (conj c)) z - 1 = 0
    rw [← ten_eq, hd, sub_self]
  have hG2 : deriv (deriv G) z ≠ 0 := by
    simpa only [hG, deriv_sub_const, ← ten_eq] using hdd
  let H : ClassicalComplexWPT.Ambient 2 → ℂ :=
    fun p => f (c + p.1 0) (conj c + p.1 1) (z + p.2) - (z + p.2)
  have hH : AnalyticAt ℂ H 0 := by
    have ha : AnalyticAt ℂ (fun p : ClassicalComplexWPT.Ambient 2 => c + p.1 0) 0 :=
      analyticAt_const.add (((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 2 => ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ)).analyticAt 0)
    have hb : AnalyticAt ℂ (fun p : ClassicalComplexWPT.Ambient 2 => conj c + p.1 1) 0 :=
      analyticAt_const.add (((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 2 => ℂ) 1).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ)).analyticAt 0)
    have hw : AnalyticAt ℂ (fun p : ClassicalComplexWPT.Ambient 2 => z + p.2) 0 :=
      analyticAt_const.add analyticAt_snd
    exact ((((((((((hw.pow 2).add hb).pow 2).add ha).pow 2).add hb).pow 2).add ha).pow 2).add hb |>
      fun h => (((((((((h.pow 2).add ha).pow 2).add hb).pow 2).add ha).pow 2).add hb).pow 2).add ha |>
      fun h => h.sub hw)
  have hslice : ClassicalComplexWPT.lastSlice H = fun w => G (z + w) := by
    funext w
    simp [ClassicalComplexWPT.lastSlice, H, G]
  have hord : ClassicalComplexWPT.ExactOrderInLastVariable H 2 := by
    unfold ClassicalComplexWPT.ExactOrderInLastVariable
    rw [hslice]
    constructor
    · intro k hk
      interval_cases k
      · rw [iteratedDeriv_zero, add_zero]
        exact hG0
      · rw [iteratedDeriv_one, deriv_comp_const_add, add_zero]
        exact hG1
    · rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      have hshift : deriv (fun w => G (z + w)) = fun w => deriv G (z + w) :=
        funext (fun w => deriv_comp_const_add G z w)
      rw [hshift, deriv_comp_const_add, add_zero]
      exact hG2
  obtain ⟨coeff, u, hprep, _⟩ :=
    ClassicalComplexWPT.classicalComplexWeierstrassPreparation 2 2 H hH hord
  have huan : AnalyticAt ℂ u 0 := hprep.2.2.1
  have hu0 : u 0 ≠ 0 := hprep.2.2.2.1
  obtain ⟨K, V, hV, hLip⟩ :=
    (huan.inv hu0).contDiffAt (n := 1) |>.exists_lipschitzOnWith
  have hev : ∀ᶠ p in 𝓝 (0 : ClassicalComplexWPT.Ambient 2),
      p ∈ V ∧ u p ≠ 0 ∧ AnalyticAt ℂ u p ∧
      H p = u p * ClassicalComplexWPT.preparedPolynomial 2 coeff p := by
    filter_upwards [hV, huan.continuousAt.eventually_ne hu0,
      huan.eventually_analyticAt, hprep.2.2.2.2] with p hp hn ha he
    exact ⟨hp, hn, ha, he⟩
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1 hev
  let base : ℂ → ClassicalComplexWPT.Base 2 := fun a => ![a - c, conj a - conj c]
  have hbase : Continuous base := by
    dsimp [base]
    fun_prop
  have hbase0 : base c = 0 := by ext i; fin_cases i <;> simp [base]
  let point : ℂ → ℂ → ClassicalComplexWPT.Ambient 2 := fun a w => (base a, w - z)
  have hpdist (a w : ℂ) (ha : dist a c < r) (hw : dist w z < r) :
      dist (point a w) 0 < r := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · rw [pi_norm_lt_iff hr]
      intro i
      fin_cases i
      · simpa [point, base, dist_eq_norm] using ha
      · simpa [point, base, ← map_sub, Complex.norm_conj, dist_eq_norm] using ha
    · simpa [point, dist_eq_norm] using hw
  refine ⟨fun a => coeff 0 (base a), fun a => coeff 1 (base a),
    fun a w => u (point a w), r, K, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousAt (coeff 0) (base c) := by
      rw [hbase0]
      exact (hprep.1 0).continuousAt
    exact hc.comp (hbase.continuousAt (x := c))
  · have hc : ContinuousAt (coeff 1) (base c) := by
      rw [hbase0]
      exact (hprep.1 1).continuousAt
    exact hc.comp (hbase.continuousAt (x := c))
  · change coeff 0 (base c) = 0
    rw [hbase0]; exact hprep.2.1 0
  · change coeff 1 (base c) = 0
    rw [hbase0]; exact hprep.2.1 1
  · intro a w ha hw
    have he := (hrball (hpdist a w ha hw)).2.2.2
    change f (c + (base a) 0) (conj c + (base a) 1) (z + (w - z)) - (z + (w - z)) =
      u (point a w) * ((w - z) ^ 2 + ∑ i : Fin 2, coeff i (base a) * (w - z) ^ (i : ℕ)) at he
    have hba0 : c + (base a) 0 = a := by simp [base]
    have hba1 : conj c + (base a) 1 = conj a := by simp [base]
    have hzw : z + (w - z) = w := by ring
    rw [hba0, hba1, hzw, ← ten_eq] at he
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at he
    convert he using 1 <;> ring
  · intro a w ha hw
    obtain ⟨_, hn, han, _⟩ := hrball (hpdist a w ha hw)
    refine ⟨hn, ?_⟩
    exact (han.comp (by dsimp [point]; fun_prop)).differentiableAt
  · intro a s t ha hs ht
    have hh := hLip.norm_sub_le (hrball (hpdist a s ha hs)).1
      (hrball (hpdist a t ha ht)).1
    simpa [point, Prod.norm_def] using hh

end Submission.Obl.transit_gate_root_pair
