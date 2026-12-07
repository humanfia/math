import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_root_pair.Basic
import Submission.LeanPool.LocalComplexGeometry.ClassicalComplexWPT.Main

/-! Cubic preparation of the tenth return at an ordinary cusp. -/

noncomputable section
open Complex Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.transit_gate_root_pair

namespace Submission.Obl.localized_attachment_neutral_data

theorem exists_cubic_preparation (c z : ℂ)
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z = 0)
    (hd3 : deriv (deriv (deriv ((Tantibar c)^[10]))) z ≠ 0) :
    ∃ (A B C : ℂ → ℂ) (U : ℂ → ℂ → ℂ) (θ : ℂ) (r : ℝ),
      0 < r ∧ ContinuousAt A c ∧ ContinuousAt B c ∧ ContinuousAt C c ∧
      A c = 0 ∧ B c = 0 ∧ C c = 0 ∧
      (∀ a w : ℂ, dist a c < r → dist w z < r →
        (Tantibar a)^[10] w - w =
          U a w * ((w - z) ^ 3 + C a * (w - z) ^ 2 + B a * (w - z) + A a)) ∧
      (∀ a w : ℂ, dist a c < r → dist w z < r →
        0 < (θ * U a w).re ∧ DifferentiableAt ℂ (U a) w) := by
  let G : ℂ → ℂ := fun w => f c (conj c) w - w
  have hf : Differentiable ℂ (f c (conj c)) :=
    fun w => (analytic_f c (conj c) w (Set.mem_univ w)).differentiableAt
  have hG : deriv G = fun w => deriv (f c (conj c)) w - 1 := by
    funext w
    exact ((hf w).hasDerivAt.sub (hasDerivAt_id w)).deriv
  have hG0 : G z = 0 := by
    have hz : (Tantibar c)^[10] z = z := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
    simpa [G, ← ten_eq, sub_eq_zero] using hz
  have hG1 : deriv G z = 0 := by
    simp only [hG, ← ten_eq, hd1, sub_self]
  have hG2 : deriv (deriv G) z = 0 := by
    simpa only [hG, deriv_sub_const, ← ten_eq] using hd2
  have hG3 : deriv (deriv (deriv G)) z ≠ 0 := by
    have he : deriv (deriv G) = deriv (deriv (f c (conj c))) := by
      funext w
      simp only [hG, deriv_sub_const]
    simpa only [he, ← ten_eq] using hd3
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
  have hshift (K : ℂ → ℂ) : deriv (fun w => K (z + w)) = fun w => deriv K (z + w) :=
    funext (fun w => deriv_comp_const_add K z w)
  have hord : ClassicalComplexWPT.ExactOrderInLastVariable H 3 := by
    unfold ClassicalComplexWPT.ExactOrderInLastVariable
    rw [hslice]
    constructor
    · intro k hk
      interval_cases k
      · simpa only [iteratedDeriv_zero, add_zero] using hG0
      · simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hshift, add_zero] using hG1
      · simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hshift, add_zero] using hG2
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hshift, add_zero] using hG3
  obtain ⟨coeff, u, hprep, _⟩ :=
    ClassicalComplexWPT.classicalComplexWeierstrassPreparation 2 3 H hH hord
  have hu : AnalyticAt ℂ u 0 := hprep.2.2.1
  have hu0 : u 0 ≠ 0 := hprep.2.2.2.1
  have hpos : 0 < ((u 0)⁻¹ * u 0).re := by simp [hu0]
  have hcon : ContinuousAt (fun p => ((u 0)⁻¹ * u p).re) 0 :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hu.continuousAt)
  have hev : ∀ᶠ p in 𝓝 (0 : ClassicalComplexWPT.Ambient 2),
      0 < ((u 0)⁻¹ * u p).re ∧ AnalyticAt ℂ u p ∧
      H p = u p * ClassicalComplexWPT.preparedPolynomial 3 coeff p := by
    filter_upwards [hcon.eventually (eventually_gt_nhds hpos),
      hu.eventually_analyticAt, hprep.2.2.2.2] with p hp ha he
    exact ⟨hp, ha, he⟩
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1 hev
  let base : ℂ → ClassicalComplexWPT.Base 2 := fun a => ![a - c, conj a - conj c]
  have hbase : Continuous base := by dsimp [base]; fun_prop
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
  have hcoeff (i : Fin 3) : ContinuousAt (fun a => coeff i (base a)) c := by
    apply ContinuousAt.comp _ hbase.continuousAt
    rw [hbase0]
    exact (hprep.1 i).continuousAt
  refine ⟨fun a => coeff 0 (base a), fun a => coeff 1 (base a),
    fun a => coeff 2 (base a), fun a w => u (point a w), (u 0)⁻¹, r,
    hr, hcoeff 0, hcoeff 1, hcoeff 2, ?_, ?_, ?_, ?_, ?_⟩
  · change coeff 0 (base c) = 0
    rw [hbase0]; exact hprep.2.1 0
  · change coeff 1 (base c) = 0
    rw [hbase0]; exact hprep.2.1 1
  · change coeff 2 (base c) = 0
    rw [hbase0]; exact hprep.2.1 2
  · intro a w ha hw
    have he := (hrball (hpdist a w ha hw)).2.2
    change f (c + (base a) 0) (conj c + (base a) 1) (z + (w - z)) - (z + (w - z)) =
      u (point a w) * ((w - z) ^ 3 + ∑ i : Fin 3, coeff i (base a) * (w - z) ^ (i : ℕ)) at he
    have hba0 : c + (base a) 0 = a := by simp [base]
    have hba1 : conj c + (base a) 1 = conj a := by simp [base]
    have hzw : z + (w - z) = w := by ring
    rw [hba0, hba1, hzw, ← ten_eq] at he
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, mul_one] at he
    convert he using 1 <;> ring
  · intro a w ha hw
    obtain ⟨hp, han, _⟩ := hrball (hpdist a w ha hw)
    exact ⟨hp, (han.comp (by dsimp [point]; fun_prop)).differentiableAt⟩

end Submission.Obl.localized_attachment_neutral_data
