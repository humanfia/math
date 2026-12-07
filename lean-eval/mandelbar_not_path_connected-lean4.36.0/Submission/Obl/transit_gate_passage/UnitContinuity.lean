import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_root_pair.Preparation

/-!
# Continuity of the prepared unit at the double root

The factorization determines the unit away from the double root. A uniform
Lipschitz bound fills in the missing parameter continuity at that root.
-/

open Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_passage

/-- Uniform spatial Lipschitz control extends parameter continuity across a missing point. -/
theorem continuousAt_of_uniform_lipschitz_of_punctured
    {f : ℂ → ℂ → ℂ} {c z : ℂ} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hLip : ∀ a s t, dist a c < R → dist s z < R → dist t z < R →
      dist (f a s) (f a t) ≤ K * dist s t)
    (hcont : ∀ v, dist v z < R → v ≠ z → ContinuousAt (fun a => f a v) c) :
    ContinuousAt (fun p : ℂ × ℂ => f p.1 p.2) (c, z) := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let d := min (R / 2) (ε / (8 * (K + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdR : d < R := (min_le_left _ _).trans_lt (by linarith)
  have hdε : 8 * (K + 1) * d ≤ ε := by
    have := min_le_right (R / 2) (ε / (8 * (K + 1)))
    have hp : 0 < 8 * (K + 1) := by positivity
    simpa only [d, mul_comm] using (le_div_iff₀ hp).mp this
  let v : ℂ := z + (d : ℂ)
  have hv : dist v z = d := by simp [v, dist_eq_norm, hd.le]
  have hvne : v ≠ z := by
    intro heq
    rw [heq, dist_self] at hv
    linarith
  obtain ⟨δ, hδ, hδcont⟩ :=
    Metric.continuousAt_iff.mp (hcont v (hv ▸ hdR) hvne) (ε / 4) (by positivity)
  refine ⟨min δ d, lt_min hδ hd, ?_⟩
  rintro ⟨a, w⟩ hp
  have ha : dist a c < δ :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hp (min_le_left _ _))
  have hw : dist w z < d :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le hp (min_le_right _ _))
  have haR : dist a c < R :=
    ((le_max_left _ _).trans_lt (lt_of_lt_of_le hp (min_le_right _ _))).trans hdR
  have hwv : dist w v ≤ dist w z + d := by
    simpa only [dist_comm z v, hv] using dist_triangle w z v
  have h₁ := hLip a w v haR (hw.trans hdR) (hv ▸ hdR)
  have h₂ := hδcont ha
  have h₃ := hLip c v z (by simpa using hR) (hv ▸ hdR) (by simpa using hR)
  have ht := dist_triangle4 (f a w) (f a v) (f c v) (f c z)
  have hm := mul_le_mul_of_nonneg_left hwv hK
  have hk := mul_le_mul_of_nonneg_left hw.le hK
  rw [hv] at h₃
  dsimp at ht ⊢
  nlinarith

/-- The reciprocal unit in a quadratic preparation is jointly continuous at its double root. -/
theorem prepared_reciprocal_continuousAt
    {F U : ℂ → ℂ → ℂ} {A B : ℂ → ℂ} {c z : ℂ} {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (hF : Continuous (fun p : ℂ × ℂ => F p.1 p.2))
    (hA : ContinuousAt A c) (hB : ContinuousAt B c) (hA0 : A c = 0) (hB0 : B c = 0)
    (hfac : ∀ a w, dist a c < R → dist w z < R →
      F a w - w = U a w * ((w - z) ^ 2 + B a * (w - z) + A a))
    (hLip : ∀ a s t, dist a c < R → dist s z < R → dist t z < R →
      ‖(U a s)⁻¹ - (U a t)⁻¹‖ ≤ K * ‖s - t‖)
    (hU : ∀ a w, dist a c < R → dist w z < R → U a w ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => (U p.1 p.2)⁻¹) (c, z) := by
  apply continuousAt_of_uniform_lipschitz_of_punctured
    (f := fun a w => (U a w)⁻¹) (c := c) (z := z) hR hK
  · intro a s t ha hs ht
    simpa only [dist_eq_norm] using hLip a s t ha hs ht
  · intro v hv hvne
    let P : ℂ → ℂ := fun a => (v - z) ^ 2 + B a * (v - z) + A a
    have hP : ContinuousAt P c := (continuousAt_const.add (hB.mul_const _)).add hA
    have hPc : P c ≠ 0 := by
      simpa [P, hA0, hB0] using pow_ne_zero 2 (sub_ne_zero.mpr hvne)
    have hFc : F c v - v ≠ 0 := by
      rw [hfac c v (by simpa using hR) hv]
      exact mul_ne_zero (hU c v (by simpa using hR) hv) hPc
    have hFccont : ContinuousAt (fun a => F a v - v) c :=
      (hF.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)).sub_const _
    have hratio := hP.div hFccont hFc
    apply hratio.congr
    filter_upwards [Metric.ball_mem_nhds c hR, hP.eventually_ne hPc] with a ha hPa
    change P a / (F a v - v) = (U a v)⁻¹
    rw [hfac a v ha hv]
    change P a / (U a v * P a) = (U a v)⁻¹
    field_simp

/-- Away from the double root the factorization is an ordinary quotient of continuous functions. -/
theorem prepared_reciprocal_continuousAt_of_ne
    {F U : ℂ → ℂ → ℂ} {A B : ℂ → ℂ} {c z v : ℂ} {R : ℝ}
    (hR : 0 < R) (hv : dist v z < R) (hvne : v ≠ z)
    (hF : Continuous (fun p : ℂ × ℂ => F p.1 p.2))
    (hA : ContinuousAt A c) (hB : ContinuousAt B c) (hA0 : A c = 0) (hB0 : B c = 0)
    (hfac : ∀ a w, dist a c < R → dist w z < R →
      F a w - w = U a w * ((w - z) ^ 2 + B a * (w - z) + A a))
    (hU : U c v ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => (U p.1 p.2)⁻¹) (c, v) := by
  let P : ℂ × ℂ → ℂ := fun p => (p.2 - z) ^ 2 + B p.1 * (p.2 - z) + A p.1
  have hP : ContinuousAt P (c, v) :=
    (((continuousAt_snd.sub_const _).pow 2).add
      ((hB.comp continuousAt_fst).mul (continuousAt_snd.sub_const _))).add
        (hA.comp continuousAt_fst)
  have hP0 : P (c, v) ≠ 0 := by
    simpa [P, hA0, hB0] using pow_ne_zero 2 (sub_ne_zero.mpr hvne)
  have hF0 : F c v - v ≠ 0 := by
    rw [hfac c v (by simpa using hR) hv]
    exact mul_ne_zero hU hP0
  apply (hP.div (hF.continuousAt.sub continuousAt_snd) hF0).congr
  filter_upwards [continuousAt_fst.eventually (Metric.ball_mem_nhds c hR),
    continuousAt_snd.eventually (Metric.isOpen_ball.mem_nhds hv), hP.eventually_ne hP0]
      with p ha hw hp
  change P p / (F p.1 p.2 - p.2) = (U p.1 p.2)⁻¹
  rw [hfac p.1 p.2 ha hw]
  change P p / (U p.1 p.2 * P p) = (U p.1 p.2)⁻¹
  field_simp

/-- Joint continuity along the limiting parameter implies locally uniform convergence. -/
theorem locally_uniform_of_joint_continuousAt {P : Type*} [PseudoMetricSpace P]
    {f : P → ℂ → ℂ} {c : P} {S : Set ℂ}
    (hS : IsOpen S) (hf : ∀ w ∈ S, ContinuousAt (fun p : P × ℂ => f p.1 p.2) (c, w)) :
    TendstoLocallyUniformlyOn f (f c) (𝓝 c) S := by
  rw [hS.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro w hw
  rw [← nhds_prod_eq]
  have hslice : ContinuousAt (f c) w :=
    (hf w hw).comp (continuousAt_const.prodMk continuousAt_id)
  have h₁ : ContinuousAt (fun p : P × ℂ => f c p.2) (c, w) :=
    hslice.comp continuousAt_snd
  exact (h₁.prodMk (hf w hw)).tendsto.mono_right (nhds_le_uniformity _)

/-- Locally uniform convergence and continuity of the limit give joint continuity at that parameter. -/
theorem joint_continuousAt_of_locally_uniform {P : Type*} [PseudoMetricSpace P]
    {f : P → ℂ → ℂ} {c : P} {w : ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hw : w ∈ S) (hf : TendstoLocallyUniformlyOn f (f c) (𝓝 c) S)
    (hlim : ContinuousAt (f c) w) :
    ContinuousAt (fun p : P × ℂ => f p.1 p.2) (c, w) := by
  have ht := hS.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hf w hw
  rw [← nhds_prod_eq] at ht
  exact (hlim.comp continuousAt_snd).tendsto.congr_uniformity ht

/-- The root-pair preparation has locally uniform convergence of the reciprocal unit and its derivative. -/
theorem exists_continuous_preparation (c z : ℂ)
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
        ‖(U a s)⁻¹ - (U a t)⁻¹‖ ≤ K * ‖s - t‖) ∧
      (∀ v ∈ Metric.ball z r,
        ContinuousAt (fun p : ℂ × ℂ => (U p.1 p.2)⁻¹) (c, v)) ∧
      TendstoLocallyUniformlyOn (fun a w => (U a w)⁻¹) (fun w => (U c w)⁻¹)
        (𝓝 c) (Metric.ball z r) ∧
      TendstoLocallyUniformlyOn (fun a => deriv (fun w => (U a w)⁻¹))
        (deriv (fun w => (U c w)⁻¹)) (𝓝 c) (Metric.ball z r) := by
  obtain ⟨A, B, U, r, K, hr, hA, hB, hA0, hB0, hfac, hU, hLip⟩ :=
    Submission.Obl.transit_gate_root_pair.exists_preparation c z hfix hd hdd
  have hc := Submission.Obl.transit_gate_root_pair.continuous_f.comp
    (show Continuous (fun p : ℂ × ℂ => ((p.1, starRingEnd ℂ p.1), p.2)) by fun_prop)
  have hF : Continuous (fun p : ℂ × ℂ => (Tantibar p.1)^[10] p.2) :=
    hc.congr (fun p => congrFun (Submission.Obl.transit_gate_root_pair.ten_eq p.1).symm p.2)
  have hcont : ∀ v ∈ Metric.ball z r,
      ContinuousAt (fun p : ℂ × ℂ => (U p.1 p.2)⁻¹) (c, v) := by
    intro v hv
    by_cases hvz : v = z
    · subst v
      exact prepared_reciprocal_continuousAt (F := fun a => (Tantibar a)^[10])
        (U := U) (A := A) (B := B) hr K.coe_nonneg hF hA hB hA0 hB0 hfac hLip
          (fun a w ha hw => (hU a w ha hw).1)
    · exact prepared_reciprocal_continuousAt_of_ne (F := fun a => (Tantibar a)^[10])
        (U := U) (A := A) (B := B) hr hv hvz hF hA hB hA0 hB0 hfac
          (hU c v (by simpa using hr) hv).1
  have hloc := locally_uniform_of_joint_continuousAt
    (f := fun a w => (U a w)⁻¹) (c := c) (S := Metric.ball z r) Metric.isOpen_ball hcont
  refine ⟨A, B, U, r, K, hr, hA, hB, hA0, hB0, hfac, hU, hLip, hcont, hloc, ?_⟩
  apply hloc.deriv ?_ Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds c hr] with a ha
  intro w hw
  exact ((hU a w ha hw).2.inv (hU a w ha hw).1).differentiableWithinAt

end Submission.Obl.transit_gate_passage
