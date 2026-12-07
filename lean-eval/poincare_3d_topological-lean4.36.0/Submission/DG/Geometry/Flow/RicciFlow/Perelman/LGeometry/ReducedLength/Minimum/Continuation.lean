-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/TimeExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/TimeRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Monotonicity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Continuation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Joining
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.WeakBarrier
import Submission.DG.Analysis.Calculus.UpperSupport.Monotonicity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CompactSublevel

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/TimeExtension.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman
variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [UniformSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {D : RealTimeInterval}

omit [I.Boundaryless] in
theorem continuousOn_lRegularizedAction_end_time_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b) (η : ℝ → M)
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc a b))
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier) :
    ContinuousOn (fun t => lRegularizedAction S T η a t) (Icc a b) := by
  have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hMet hSc T a b hab η hη hclock
  simpa only [uIcc_of_le hab, lRegularizedAction] using intervalIntegral.continuousOn_primitive_interval' hint
    (show a ∈ uIcc a b from left_mem_uIcc)

omit [I.Boundaryless] in
theorem eventually_lRegularizedAction_lt_of_carrier
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b) (η : ℝ → M)
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc a b))
    (hclock : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier)
    (L : ℝ → ℝ) (hL : ContinuousOn L (Icc a b)) {v : ℝ} (hv : v ∈ Icc a b)
    (hact : lRegularizedAction S T η a v < L v) :
    ∀ᶠ t in 𝓝[Icc a b] v, lRegularizedAction S T η a t < L t :=
  ((continuousOn_lRegularizedAction_end_time_of_carrier S hMet hSc T hab η hη hclock v hv).sub
    (hL v hv)).eventually (Iio_mem_nhds (sub_neg.mpr hact)) |>.mono
      (fun _ ht => sub_neg.mp ht)

theorem exists_lRegularizedAction_extension_bound_on_compact
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T bmax : ℝ) (Q : Set M) (hQ : IsCompact Q)
    (hclock : ∀ t ∈ Icc 0 bmax, T - t ^ 2 ∈ D.carrier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ bmax →
      ∀ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η → η a ∈ Q →
      ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = η 0 ∧ γ b = η a ∧
        lRegularizedAction S T γ 0 b < lRegularizedAction S T η 0 a + C * (b - a) + ε := by
  have hcont : ContinuousOn (fun z : ℝ × M => 2 * z.1 ^ 2 * S.scalar (T - z.1 ^ 2) z.2)
      (Icc 0 bmax ×ˢ Q) := by
    apply ContinuousOn.fun_mul
    · exact (continuous_const.fun_mul (continuous_fst.fun_pow 2)).continuousOn
    · exact hSc.scalar_continuousOn.comp (f := fun z : ℝ × M => (T - z.1 ^ 2, z.2))
        ((continuous_const.fun_sub (continuous_fst.fun_pow 2)).prodMk continuous_snd).continuousOn
        (fun z hz => ⟨hclock z.1 hz.1, mem_univ z.2⟩)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hQ).bddAbove_image hcont
  let C := max 0 K
  refine ⟨C, le_max_left _ _, ?_⟩
  intro a b ha hab hb η hη hηQ ε hε
  have htime : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier :=
    fun t ht => hclock t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hMet hSc T a b hab (fun _ => η a) contMDiff_const.contMDiffOn htime
  have hbound : lRegularizedAction S T (fun _ => η a) a b ≤ C * (b - a) := by
    have hh := intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (c := C))
      (fun t ht => by
        have hv : lVelocity (I := I) (fun _ : ℝ => η a) t = 0 := by
          simp only [lVelocity, mfderiv_const]
          rfl
        simp only [lRegularizedLagrangian, hv, map_zero, mul_zero, zero_add]
        exact (hK ⟨(t,η a), ⟨⟨ha.trans ht.1, ht.2.trans hb⟩,hηQ⟩, rfl⟩).trans (le_max_right _ _))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, lRegularizedAction] using hh
  obtain ⟨γ, hγ, hγ0, hγb, hact⟩ := exists_lRegularizedAction_join_lt_on_carrier_of_contMDiff
    S hMet hSc T 0 a b ha hab η (fun _ => η a) hη contMDiff_const rfl
      (fun t ht => hclock t ⟨ht.1, ht.2.trans hb⟩) hε
  exact ⟨γ, hγ, hγ0, hγb, hact.trans_le (by linarith)⟩


theorem exists_lRegularizedAction_lt_of_tendsto_time
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T b : ℝ) (Q : Set M) (hQ : IsCompact Q)
    (hclock : ∀ t ∈ Icc 0 b, T - t ^ 2 ∈ D.carrier)
    (time : ℕ → ℝ) (htime : ∀ n, time n ∈ Icc 0 b) (hlim : Tendsto time atTop (𝓝 b))
    (η : ℕ → ℝ → M) (hη : ∀ n, ContMDiff 𝓘(ℝ, ℝ) I 1 (η n))
    (x : M) (hstart : ∀ n, η n 0 = x) (hend : ∀ n, η n (time n) ∈ Q)
    {A L : ℝ} (hAL : A < L)
    (hact : ∀ n, lRegularizedAction S T (η n) 0 (time n) ≤ A) :
    ∃ (n : ℕ) (γ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧ γ b = η n (time n) ∧
      lRegularizedAction S T γ 0 b < L := by
  obtain ⟨C, _, hC⟩ := exists_lRegularizedAction_extension_bound_on_compact S hMet hSc T b Q hQ hclock
  have htail : Tendsto (fun n => C * (b - time n)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b)).sub hlim).const_mul C
  have heps : 0 < (L - A) / 2 := half_pos (sub_pos.mpr hAL)
  obtain ⟨n, hn⟩ := (htail.eventually (Iio_mem_nhds heps)).exists
  obtain ⟨γ, hγ, hγ0, hγb, hγact⟩ := hC (time n) b (htime n).1 (htime n).2 le_rfl
    (η n) (hη n) (hend n) ((L - A) / 2) heps
  refine ⟨n, γ, hγ, hγ0.trans (hstart n), hγb, ?_⟩
  linarith [hact n]


theorem exists_lRegularizedAction_lt_linear_of_tendsto_time
    (S : SolutionOn (I := I) (M := M) D)
    (hMet : MetricFamilySmoothOn (I := I) (M := M) D S.family.metric)
    (hSc : ScalarSTContOn (I := I) (M := M) S)
    (T b : ℝ) (Q : Set M) (hQ : IsCompact Q)
    (hclock : ∀ t ∈ Icc 0 b, T - t ^ 2 ∈ D.carrier)
    (time : ℕ → ℝ) (htime : ∀ n, time n ∈ Ioc 0 b) (hlim : Tendsto time atTop (𝓝 b))
    (η : ℕ → ℝ → M) (hη : ∀ n, ContMDiff 𝓘(ℝ, ℝ) I 1 (η n))
    (x : M) (hstart : ∀ n, η n 0 = x) (hend : ∀ n, η n (time n) ∈ Q)
    {c κ : ℝ} (hc : 0 ≤ c) (hκ : κ < 0)
    (hact : ∀ n, 2 * time n * lRegularizedAction S T (η n) 0 (time n) -
      2 * c * (time n) ^ 2 ≤ κ) :
    ∃ (n : ℕ) (γ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧ γ b = η n (time n) ∧
      lRegularizedAction S T γ 0 b < c * b := by
  have hb : 0 < b := (htime 0).1.trans_le (htime 0).2
  apply exists_lRegularizedAction_lt_of_tendsto_time S hMet hSc T b Q hQ hclock
    time (fun n => ⟨(htime n).1.le, (htime n).2⟩) hlim η hη x hstart hend
    (A := c * b + κ / (2 * b)) (by have := div_neg_of_neg_of_pos hκ (by positivity : 0 < 2 * b); linarith)
  intro n
  have ha : 0 < 2 * time n := mul_pos (by norm_num) (htime n).1
  have hlocal : lRegularizedAction S T (η n) 0 (time n) ≤ c * time n + κ / (2 * time n) := by
    have hh := hact n
    have heq : c * time n + κ / (2 * time n) = (2 * c * (time n) ^ 2 + κ) / (2 * time n) := by
      field_simp
    rw [heq]
    exact (le_div_iff₀ ha).mpr (by nlinarith)
  have hfrac : κ / (2 * time n) ≤ κ / (2 * b) := by
    have hh := div_le_div_of_nonneg_left (neg_nonneg.mpr hκ.le) ha
      (mul_le_mul_of_nonneg_left (htime n).2 (by norm_num : (0:ℝ) ≤ 2))
    simpa only [neg_div, neg_le_neg_iff] using hh
  exact hlocal.trans (add_le_add (mul_le_mul_of_nonneg_left (htime n).2 hc) hfrac)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Estimates/TimeExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/TimeRegularity.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}

private theorem action_minimum_le_join_of_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (x : M)
    (hclock : ∀ s ∈ Icc 0 b, T - s ^ 2 ∈ D.carrier)
    (hmin : ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
      c ≤ lRegularizedAction S T δ 0 b)
    (α β : ℝ → M) (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc 0 a))
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 β (Icc a b))
    (hnode : α a = β a) (hstart : α 0 = x) :
    c ≤ lRegularizedAction S T α 0 a + lRegularizedAction S T β a b := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨γ, hγ, hγ0, _, hact⟩ := exists_lRegularizedAction_join_lt_on_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T 0 a b ha hab α β hα hβ hnode hclock hε
  exact (hmin γ hγ (hγ0.trans hstart)).trans hact.le


private theorem action_minimum_time_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {a b b₁ K : ℝ} (ha : 0 < a) (hab : a < b) (hbb : b ≤ b₁) (hK : 0 ≤ K)
    (hclock : ∀ s ∈ Icc 0 b, T - s ^ 2 ∈ D.carrier)
    (Q : Set M) (hscalar : ∀ s ∈ Icc a b, ∀ y ∈ Q, |S.scalar (T - s ^ 2) y| ≤ K)
    (x : M) (α β : ℝ → M)
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 1 α) (hβ : ContMDiff 𝓘(ℝ, ℝ) I 1 β)
    (hα0 : α 0 = x) (hβ0 : β 0 = x)
    (hαQ : α a ∈ Q) (hβQ : MapsTo β (Icc a b) Q)
    (hminα : ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
      lRegularizedAction S T α 0 a ≤ lRegularizedAction S T δ 0 a)
    (hminβ : ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
      lRegularizedAction S T β 0 b ≤ lRegularizedAction S T δ 0 b) :
    |lRegularizedAction S T β 0 b - lRegularizedAction S T α 0 a| ≤
      (2 * b₁ ^ 2 * K) * (b-a) := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let P := 2 * b₁ ^ 2 * K
  have htailClock : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier :=
    fun s hs => hclock s ⟨ha.le.trans hs.1, hs.2⟩
  have hconstInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T a b hab.le (fun _ => α a)
      contMDiff_const.contMDiffOn htailClock
  have hconstBound : lRegularizedAction S T (fun _ => α a) a b ≤ P*(b-a) := by
    have hle : lRegularizedAction S T (fun _ => α a) a b ≤ ∫ _ in a..b, P := by
      apply intervalIntegral.integral_mono_on hab.le hconstInt intervalIntegrable_const
      intro s hs
      have hSc := (le_abs_self _).trans (hscalar s hs (α a) hαQ)
      have hs0 : 0 ≤ s := ha.le.trans hs.1
      have hsb : s ≤ b₁ := hs.2.trans hbb
      have hs2 := pow_le_pow_left₀ hs0 hsb 2
      have hv : lVelocity (I := I) (fun _ : ℝ => α a) s = 0 := by
        simp only [lVelocity, mfderiv_const]
        rfl
      simp only [lRegularizedLagrangian, hv, map_zero, mul_zero, zero_add]
      change 2*s^2*S.scalar (T - s ^ 2) (α a) ≤ _
      exact (mul_le_mul_of_nonneg_left hSc (by positivity)).trans
        (by dsimp [P]; nlinarith [mul_le_mul_of_nonneg_right hs2 hK])
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  have hup := (action_minimum_le_join_of_carrier S hS T ha hab x hclock hminβ
    α (fun _ => α a) hα.contMDiffOn contMDiff_const.contMDiffOn rfl hα0).trans
      (add_le_add_right hconstBound _)
  have hβhead := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T 0 a ha.le β hβ.contMDiffOn
      (fun s hs => hclock s ⟨hs.1, hs.2.trans hab.le⟩)
  have hβtail := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T a b hab.le β hβ.contMDiffOn htailClock
  have htailBound : -P*(b-a) ≤ lRegularizedAction S T β a b := by
    have hle : (∫ _ in a..b, -P) ≤ lRegularizedAction S T β a b := by
      apply intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hβtail
      intro s hs
      have hSc := (abs_le.mp (hscalar s hs (β s) (hβQ hs))).1
      have hs0 : 0 ≤ s := ha.le.trans hs.1
      have hsb : s ≤ b₁ := hs.2.trans hbb
      have hs2 := pow_le_pow_left₀ hs0 hsb 2
      have hpot := mul_le_mul_of_nonneg_left hSc (by positivity : 0 ≤ 2*s^2)
      have hspeed := lRegularizedSpeedSq_nonneg S T β s
      dsimp only [lRegularizedSpeedSq] at hspeed
      dsimp only [lRegularizedLagrangian, P]
      nlinarith [mul_le_mul_of_nonneg_right hs2 hK]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  have hhead := hminα β hβ hβ0
  have hadd := lRegularizedAction_add S T β 0 a b hβhead hβtail
  rw [abs_le]
  constructor <;> dsimp only [P] at * <;> linarith


theorem exists_lipschitzOnWith_action_of_compact_free_endpoint_minimizers
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hclock : ∀ s ∈ Icc 0 b₁, T - s ^ 2 ∈ D.carrier)
    (x : M) (η : ℝ → ℝ → M) (Q : Set M) (hQ : IsCompact Q)
    (hη : ∀ b ∈ Icc b₀ b₁, ContMDiff 𝓘(ℝ, ℝ) I 1 (η b))
    (hstart : ∀ b ∈ Icc b₀ b₁, η b 0 = x)
    (hconf : ∀ b ∈ Icc b₀ b₁, MapsTo (η b) (Icc 0 b) Q)
    (hmin : ∀ b ∈ Icc b₀ b₁, ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
      lRegularizedAction S T (η b) 0 b ≤ lRegularizedAction S T δ 0 b) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun b => lRegularizedAction S T (η b) 0 b) (Icc b₀ b₁) := by
  have hcont : ContinuousOn (fun z : ℝ × M => |S.scalar (T - z.1 ^ 2) z.2|) (Icc 0 b₁ ×ˢ Q) := by
    apply ContinuousOn.abs
    exact hS.scalarCont.comp (f := fun z : ℝ × M => (T-z.1^2,z.2))
      (by fun_prop) (fun z hz => ⟨hclock z.1 hz.1, mem_univ z.2⟩)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod hQ).bddAbove_image hcont
  let K := max 0 K₀
  have hK : 0 ≤ K := le_max_left _ _
  have hscalar : ∀ s ∈ Icc 0 b₁, ∀ y ∈ Q, |S.scalar (T - s ^ 2) y| ≤ K := by
    intro s hs y hy
    exact (hK₀ ⟨(s,y),⟨hs,hy⟩,rfl⟩).trans (le_max_right _ _)
  let C := 2 * b₁ ^ 2 * K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C,hC⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb'
  have hord {a b : ℝ} (ha : a ∈ Icc b₀ b₁) (hb' : b ∈ Icc b₀ b₁) (hab : a < b) :
      |lRegularizedAction S T (η b) 0 b - lRegularizedAction S T (η a) 0 a| ≤ C * (b-a) := by
    exact action_minimum_time_bound S hS T (hb₀.trans_le ha.1) hab hb'.2 hK
      (fun s hs => hclock s ⟨hs.1,hs.2.trans hb'.2⟩) Q
      (fun s hs y hy => hscalar s ⟨(hb₀.trans_le ha.1).le.trans hs.1,hs.2.trans hb'.2⟩ y hy)
      x (η a) (η b) (hη a ha) (hη b hb') (hstart a ha) (hstart b hb')
      (hconf a ha ⟨(hb₀.trans_le ha.1).le,le_rfl⟩)
      (fun s hs => hconf b hb' ⟨(hb₀.trans_le ha.1).le.trans hs.1,hs.2⟩)
      (hmin a ha) (hmin b hb')
  change dist (lRegularizedAction S T (η a) 0 a) (lRegularizedAction S T (η b) 0 b) ≤ C * dist a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hab), neg_sub, abs_sub_comm]
    exact hord ha hb' hab
  · simp only [dist_self, mul_zero, le_refl]
  · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hba)]
    exact hord hb' ha hba

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/TimeRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Monotonicity.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem antitoneOn_scaled_action_sub_dim_mul_sq_of_compact_free_endpoint_minimizers
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hreg : Icc (T - b₁ ^ 2) T ⊆ D.regular)
    (x : M) (η : ℝ → ℝ → M) (Q : Set M) (hQ : IsCompact Q)
    (hη : ∀ b ∈ Icc b₀ b₁, ContMDiff 𝓘(ℝ, ℝ) I 1 (η b))
    (hstart : ∀ b ∈ Icc b₀ b₁, η b 0 = x)
    (hconf : ∀ b ∈ Icc b₀ b₁, MapsTo (η b) (Icc 0 b) Q)
    (hmin : ∀ b ∈ Icc b₀ b₁, ∀ δ : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
      lRegularizedAction S T (η b) 0 b ≤ lRegularizedAction S T δ 0 b) :
    AntitoneOn
      (fun b => 2 * b * lRegularizedAction S T (η b) 0 b -
        2 * (Module.finrank ℝ E : ℝ) * b ^ 2) (Icc b₀ b₁) := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  by_cases hband : b₀ ≤ b₁
  swap
  · intro a ha
    exact False.elim (hband (ha.1.trans ha.2))
  have hb₁ : 0 < b₁ := hb₀.trans_le hband
  have hclock : ∀ s ∈ Icc 0 b₁, T - s ^ 2 ∈ D.carrier := by
    intro s hs
    exact D.regular_subset (hreg
      ⟨sub_le_sub_left (pow_le_pow_left₀ hs.1 hs.2 2) T, sub_le_self _ (sq_nonneg s)⟩)
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_action_of_compact_free_endpoint_minimizers
    S hS T hb₀ hclock x η Q hQ hη hstart hconf hmin
  have hsqrt : MapsTo Real.sqrt (Icc (b₀ ^ 2) (b₁ ^ 2)) (Icc b₀ b₁) := by
    intro rho hrho
    exact ⟨Real.le_sqrt_of_sq_le hrho.1, (Real.sqrt_le_iff).mpr ⟨hb₁.le, hrho.2⟩⟩
  let q := fun rho =>
    2 * Real.sqrt rho * lRegularizedAction S T (η (Real.sqrt rho)) 0 (Real.sqrt rho) -
      2 * (Module.finrank ℝ E : ℝ) * rho
  have hq : ContinuousOn q (Icc (b₀ ^ 2) (b₁ ^ 2)) := by
    exact ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul
      (hC.continuousOn.comp Real.continuous_sqrt.continuousOn hsqrt)).sub
        (continuousOn_const.mul continuousOn_id)
  have hanti : AntitoneOn q (Icc (b₀ ^ 2) (b₁ ^ 2)) := by
    apply DifferentialGeometry.antitoneOn_of_deriv_upper_support_le_pos hq
    intro tau htau eps heps
    have hVsub : Ioo (b₀ ^ 2) (b₁ ^ 2) ⊆ Ioo 0 (b₁ ^ 2) := by
      intro rho hrho
      exact ⟨(sq_pos_of_pos hb₀).trans hrho.1, hrho.2⟩
    obtain ⟨f, d, hupper, hcontact, hderiv, hd⟩ :=
      exists_time_upper_support_of_free_endpoint_minimizers_on S hS T (b₁ ^ 2) tau
        (Ioo (b₀ ^ 2) (b₁ ^ 2)) isOpen_Ioo htau hVsub hreg x
        (fun rho => η (Real.sqrt rho))
        (fun rho hrho => hη (Real.sqrt rho) (hsqrt (Ioo_subset_Icc_self hrho)))
        (fun rho hrho => hstart (Real.sqrt rho) (hsqrt (Ioo_subset_Icc_self hrho)))
        (fun rho hrho => hmin (Real.sqrt rho) (hsqrt (Ioo_subset_Icc_self hrho))) eps heps
    exact ⟨f, d, hcontact, hupper.filter_mono nhdsWithin_le_nhds,
      hderiv.hasDerivWithinAt, hd⟩
  intro a ha b hb hab
  have ha0 : 0 ≤ a := hb₀.le.trans ha.1
  have hb0 : 0 ≤ b := hb₀.le.trans hb.1
  have hasq : a ^ 2 ∈ Icc (b₀ ^ 2) (b₁ ^ 2) :=
    ⟨pow_le_pow_left₀ hb₀.le ha.1 2, pow_le_pow_left₀ ha0 ha.2 2⟩
  have hbsq : b ^ 2 ∈ Icc (b₀ ^ 2) (b₁ ^ 2) :=
    ⟨pow_le_pow_left₀ hb₀.le hb.1 2, pow_le_pow_left₀ hb0 hb.2 2⟩
  simpa only [q, Real.sqrt_sq ha0, Real.sqrt_sq hb0] using
    hanti hasq hbsq (pow_le_pow_left₀ ha0 hab 2)

theorem antitoneOn_scaled_action_sub_dim_mul_sq_on_Ioc_of_compact_free_endpoint_minimizers
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {b₀ b₁ : ℝ} (hb₀ : 0 ≤ b₀)
    (hreg : Icc (T - b₁ ^ 2) T ⊆ D.regular)
    (x : M) (η : ℝ → ℝ → M) (Q : Set M) (hQ : IsCompact Q)
    (hη : ∀ b ∈ Ioc b₀ b₁, ContMDiff 𝓘(ℝ, ℝ) I 1 (η b))
    (hstart : ∀ b ∈ Ioc b₀ b₁, η b 0 = x)
    (hconf : ∀ b ∈ Ioc b₀ b₁, MapsTo (η b) (Icc 0 b) Q)
    (hmin : ∀ b ∈ Ioc b₀ b₁, ∀ δ : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
      lRegularizedAction S T (η b) 0 b ≤ lRegularizedAction S T δ 0 b) :
    AntitoneOn
      (fun b => 2 * b * lRegularizedAction S T (η b) 0 b -
        2 * (Module.finrank ℝ E : ℝ) * b ^ 2) (Ioc b₀ b₁) := by
  intro a ha b hb hab
  have ha0 : 0 < a := hb₀.trans_lt ha.1
  have hb0 : 0 ≤ b := hb₀.trans hb.1.le
  have hreg' : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro t ht
    exact hreg ⟨(sub_le_sub_left (pow_le_pow_left₀ hb0 hb.2 2) T).trans ht.1, ht.2⟩
  have hsub : Icc a b ⊆ Ioc b₀ b₁ := by
    intro c hc
    exact ⟨ha.1.trans_le hc.1, hc.2.trans hb.2⟩
  have hanti := antitoneOn_scaled_action_sub_dim_mul_sq_of_compact_free_endpoint_minimizers
    S hS T ha0 hreg' x η Q hQ
    (fun c hc => hη c (hsub hc)) (fun c hc => hstart c (hsub hc))
    (fun c hc => hconf c (hsub hc)) (fun c hc => hmin c (hsub hc))
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Monotonicity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Continuation.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_free_endpoint_minimizers_of_compact_linear_action_sublevels
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hreg : Icc (T - b₁ ^ 2) T ⊆ D.regular)
    (x : M) (Q : Set M) (hQ : IsCompact Q)
    (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀) (hα₀start : α₀ 0 = x)
    (hα₀act : lRegularizedAction S T α₀ 0 b₀ < (Module.finrank ℝ E : ℝ) * b₀)
    (hconf : ∀ b ∈ Icc b₀ b₁, ∀ α : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 α → α 0 = x →
      lRegularizedAction S T α 0 b < (Module.finrank ℝ E : ℝ) * b →
      MapsTo α (Icc 0 b) Q) :
    ∃ η : ℝ → ℝ → M, ∀ b ∈ Icc b₀ b₁,
      ContMDiff 𝓘(ℝ, ℝ) I 1 (η b) ∧ η b 0 = x ∧ MapsTo (η b) (Icc 0 b) Q ∧
      (∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
        lRegularizedAction S T (η b) 0 b ≤ lRegularizedAction S T δ 0 b) ∧
      2 * b * lRegularizedAction S T (η b) 0 b - 2 * (Module.finrank ℝ E : ℝ) * b ^ 2 ≤
        2 * b₀ * lRegularizedAction S T α₀ 0 b₀ - 2 * (Module.finrank ℝ E : ℝ) * b₀ ^ 2 ∧
      2 * b * lRegularizedAction S T (η b) 0 b - 2 * (Module.finrank ℝ E : ℝ) * b ^ 2 < 0 := by
  classical
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  by_cases hband : b₀ ≤ b₁
  swap
  · exact ⟨fun _ _ => x, fun b hb => False.elim (hband (hb.1.trans hb.2))⟩
  let n : ℝ := Module.finrank ℝ E
  let q₀ : ℝ := 2 * b₀ * lRegularizedAction S T α₀ 0 b₀ - 2 * n * b₀ ^ 2
  have hq₀ : q₀ < 0 := by
    dsimp only [q₀, n]
    nlinarith [mul_pos hb₀ (sub_pos.mpr hα₀act)]
  have hslab {b : ℝ} (hb : b ∈ Icc b₀ b₁) : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro t ht
    exact hreg ⟨(sub_le_sub_left (pow_le_pow_left₀ (hb₀.le.trans hb.1) hb.2 2) T).trans ht.1, ht.2⟩
  have hclock {b : ℝ} (hb : b ∈ Icc b₀ b₁) : ∀ t ∈ Icc 0 b, T - t ^ 2 ∈ D.regular := by
    intro t ht
    exact hslab hb ⟨sub_le_sub_left (pow_le_pow_left₀ ht.1 ht.2 2) T, sub_le_self _ (sq_nonneg t)⟩
  let Seed : ℝ → Prop := fun b => ∃ α : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α 0 = x ∧ lRegularizedAction S T α 0 b < n * b
  have hseed₀ : Seed b₀ := ⟨α₀, hα₀, hα₀start, hα₀act⟩
  have hminSeed (b : ℝ) (hb : b ∈ Icc b₀ b₁) (hs : Seed b) :
      ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η 0 = x ∧ MapsTo η (Icc 0 b) Q ∧
        ∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
          lRegularizedAction S T η 0 b ≤ lRegularizedAction S T δ 0 b := by
    obtain ⟨α, hα, hα0, hαact⟩ := hs
    exact exists_lRegularizedMinC1_free_endpoint_of_compact_action_sublevel
      S hS T (hb₀.trans_le hb.1) (hclock hb) x α hα hα0 Q hQ
      (fun β hβ hβ0 hact => hconf b hb β hβ hβ0 (hact.trans_lt hαact))
  have hbounded (b : ℝ) (hb : b ∈ Icc b₀ b₁) (hs : ∀ c ∈ Icc b₀ b, Seed c) :
      ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η 0 = x ∧ MapsTo η (Icc 0 b) Q ∧
        (∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
          lRegularizedAction S T η 0 b ≤ lRegularizedAction S T δ 0 b) ∧
        2 * b * lRegularizedAction S T η 0 b - 2 * n * b ^ 2 ≤ q₀ := by
    have hfamily (c : ℝ) (hc : c ∈ Icc b₀ b) :=
      hminSeed c ⟨hc.1, hc.2.trans hb.2⟩ (hs c hc)
    choose η hη hη0 hηQ hηmin using hfamily
    let family : ℝ → ℝ → M := fun c => if hc : c ∈ Icc b₀ b then η c hc else fun _ => x
    have heq (c : ℝ) (hc : c ∈ Icc b₀ b) : family c = η c hc := dite_eq_left hc
    have hanti := antitoneOn_scaled_action_sub_dim_mul_sq_of_compact_free_endpoint_minimizers
      S hS T hb₀ (hslab hb) x family Q hQ
      (fun c hc => by rw [heq c hc]; exact hη c hc)
      (fun c hc => by rw [heq c hc]; exact hη0 c hc)
      (fun c hc => by rw [heq c hc]; exact hηQ c hc)
      (fun c hc => by rw [heq c hc]; exact hηmin c hc)
    have hb0 : b₀ ∈ Icc b₀ b := ⟨le_rfl, hb.1⟩
    have hbb : b ∈ Icc b₀ b := ⟨hb.1, le_rfl⟩
    have hstartBound := mul_le_mul_of_nonneg_left (hηmin b₀ hb0 α₀ hα₀ hα₀start)
      (by positivity : 0 ≤ 2 * b₀)
    refine ⟨η b hbb, hη b hbb, hη0 b hbb, hηQ b hbb, hηmin b hbb, ?_⟩
    have hh := hanti hb0 hbb hb.1
    dsimp only at hh
    rw [heq b hbb, heq b₀ hb0] at hh
    exact hh.trans (sub_le_sub_right hstartBound _)
  let P : Set ℝ := {b | ∀ c ∈ Icc b₀ b, Seed c}
  have hP0 : b₀ ∈ P := by
    intro c hc
    have heq : c = b₀ := le_antisymm hc.2 hc.1
    exact heq.symm ▸ hseed₀
  have hPclosed : IsClosed (P ∩ Icc b₀ b₁) := by
    apply IsSeqClosed.isClosed
    intro time t htime hlim
    have ht : t ∈ Icc b₀ b₁ := isClosed_Icc.mem_of_tendsto hlim
      (Eventually.of_forall fun k => (htime k).2)
    refine ⟨?_, ht⟩
    have hbefore (c : ℝ) (hc : c ∈ Ico b₀ t) : Seed c := by
      obtain ⟨k, hk⟩ := (hlim.eventually (Ioi_mem_nhds hc.2)).exists
      exact (htime k).1 c ⟨hc.1, hk.le⟩
    let times := fun k => min (time k) t
    have htimes (k : ℕ) : times k ∈ Icc b₀ t :=
      ⟨le_min (htime k).2.1 ht.1, min_le_right _ _⟩
    have htimesBand (k : ℕ) : times k ∈ Icc b₀ b₁ :=
      ⟨(htimes k).1, (htimes k).2.trans ht.2⟩
    have htimesPrefix (k : ℕ) : ∀ c ∈ Icc b₀ (times k), Seed c := by
      intro c hc
      exact (htime k).1 c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
    choose η hη hη0 hηQ hηmin hηbound using
      fun k => hbounded (times k) (htimesBand k) (htimesPrefix k)
    have htimesLim : Tendsto times atTop (𝓝 t) := by
      simpa only [min_self] using hlim.min
        (show Tendsto (fun _ : ℕ => t) atTop (𝓝 t) from tendsto_const_nhds)
    obtain ⟨_, γ, hγ, hγ0, _, hγact⟩ := exists_lRegularizedAction_lt_linear_of_tendsto_time
      S hS.smoothMetric ⟨hS.scalarCont⟩ T t Q hQ
      (fun r hr => D.regular_subset (hclock ht r hr)) times
      (fun k => ⟨hb₀.trans_le (htimes k).1, (htimes k).2⟩) htimesLim η hη x hη0
      (fun k => hηQ k ⟨(hb₀.trans_le (htimes k).1).le, le_rfl⟩)
      (show 0 ≤ n from Nat.cast_nonneg _) hq₀ hηbound
    intro c hc
    rcases hc.2.eq_or_lt with heq | hct
    · exact heq.symm ▸ (show Seed t from ⟨γ, hγ, hγ0, hγact⟩)
    · exact hbefore c ⟨hc.1, hct⟩
  have hall : Icc b₀ b₁ ⊆ P := by
    apply hPclosed.Icc_subset_of_forall_mem_nhdsWithin hP0
    intro b hb
    obtain ⟨α, hα, hα0, hαact⟩ := hb.1 b ⟨hb.2.1, le_rfl⟩
    have hcont := continuousOn_lRegularizedAction_end_time_of_carrier
      S hS.smoothMetric ⟨hS.scalarCont⟩ T (show (0 : ℝ) ≤ b₁ from hb₀.le.trans hband)
      α hα.contMDiffOn (fun r hr => D.regular_subset (hclock ⟨hband, le_rfl⟩ r hr))
    have hactNear : ∀ᶠ c in 𝓝 b, lRegularizedAction S T α 0 c < n * c := by
      have hc := (hcont b ⟨(hb₀.trans_le hb.2.1).le, hb.2.2.le⟩).continuousAt
        (Icc_mem_nhds (hb₀.trans_le hb.2.1) hb.2.2)
      exact (hc.sub (continuousAt_const.mul continuousAt_id)).eventually
        (Iio_mem_nhds (sub_neg.mpr hαact)) |>.mono fun _ hc => sub_neg.mp hc
    have hseedNear : {c | Seed c} ∈ 𝓝[>] b := by
      filter_upwards [hactNear.filter_mono nhdsWithin_le_nhds] with c hc
      exact ⟨α, hα, hα0, hc⟩
    obtain ⟨d, hbd, hd⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hb.2.2).mp hseedNear
    filter_upwards [Ioo_mem_nhdsGT hbd] with c hc
    intro r hr
    rcases le_or_gt r b with hrb | hbr
    · exact hb.1 r ⟨hr.1, hrb⟩
    · exact hd ⟨hbr, hr.2.trans_lt hc.2⟩
  choose η hη hη0 hηQ hηmin hηbound using fun b hb => hbounded b hb (hall hb)
  let family : ℝ → ℝ → M := fun b => if hb : b ∈ Icc b₀ b₁ then η b hb else fun _ => x
  refine ⟨family, ?_⟩
  intro b hb
  have heq : family b = η b hb := dite_eq_left hb
  rw [heq]
  exact ⟨hη b hb, hη0 b hb, hηQ b hb, hηmin b hb, hηbound b hb,
    (hηbound b hb).trans_lt hq₀⟩

theorem exists_lRegularizedAction_lt_linear_at_carrier_endpoint_of_compact_action_sublevels
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hband : b₀ < b₁)
    (hclock : ∀ t ∈ Icc 0 b₁, T - t ^ 2 ∈ D.carrier)
    (hreg : ∀ t ∈ Ico 0 b₁, T - t ^ 2 ∈ D.regular)
    (x : M) (Q : Set M) (hQ : IsCompact Q)
    (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀) (hα₀start : α₀ 0 = x)
    (hα₀act : lRegularizedAction S T α₀ 0 b₀ < (Module.finrank ℝ E : ℝ) * b₀)
    (hconf : ∀ b ∈ Ico b₀ b₁, ∀ α : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 α → α 0 = x →
      lRegularizedAction S T α 0 b < (Module.finrank ℝ E : ℝ) * b →
      MapsTo α (Icc 0 b) Q) :
    ∃ b ∈ Ioo b₀ b₁, ∃ η : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 η ∧ η 0 = x ∧ MapsTo η (Icc 0 b) Q ∧
      (∀ δ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 δ → δ 0 = x →
        lRegularizedAction S T η 0 b ≤ lRegularizedAction S T δ 0 b) ∧
      2 * b * lRegularizedAction S T η 0 b - 2 * (Module.finrank ℝ E : ℝ) * b ^ 2 ≤
        2 * b₀ * lRegularizedAction S T α₀ 0 b₀ - 2 * (Module.finrank ℝ E : ℝ) * b₀ ^ 2 ∧
      ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧ γ b₁ = η b ∧
        lRegularizedAction S T γ 0 b₁ < (Module.finrank ℝ E : ℝ) * b₁ := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨time, _, htime, hlim⟩ := exists_seq_strictMono_tendsto' hband
  have hslab (b : ℝ) (hb : b ∈ Ioo b₀ b₁) : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro t ht
    have htT : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hroot : Real.sqrt (T - t) ≤ b :=
      (Real.sqrt_le_iff).mpr ⟨(hb₀.trans hb.1).le, by linarith [ht.1]⟩
    have hh := hreg (Real.sqrt (T - t)) ⟨Real.sqrt_nonneg _, hroot.trans_lt hb.2⟩
    simpa only [Real.sq_sqrt htT, sub_sub_cancel] using hh
  have hfamily (k : ℕ) := exists_free_endpoint_minimizers_of_compact_linear_action_sublevels
    S hS T hb₀ (hslab (time k) (htime k)) x Q hQ α₀ hα₀ hα₀start hα₀act
    (fun b hb => hconf b ⟨hb.1, hb.2.trans_lt (htime k).2⟩)
  choose η hη using hfamily
  have hdata (k : ℕ) := hη k (time k) ⟨(htime k).1.le, le_rfl⟩
  let κ := 2 * b₀ * lRegularizedAction S T α₀ 0 b₀ - 2 * (Module.finrank ℝ E : ℝ) * b₀ ^ 2
  have hκ : κ < 0 := by
    dsimp only [κ]
    nlinarith [mul_pos hb₀ (sub_pos.mpr hα₀act)]
  obtain ⟨k, γ, hγ, hγ0, hγend, hγact⟩ := exists_lRegularizedAction_lt_linear_of_tendsto_time
    S hS.smoothMetric ⟨hS.scalarCont⟩ T b₁ Q hQ hclock time
    (fun k => ⟨hb₀.trans (htime k).1, (htime k).2.le⟩) hlim
    (fun k => η k (time k)) (fun k => (hdata k).1) x (fun k => (hdata k).2.1)
    (fun k => (hdata k).2.2.1 ⟨(hb₀.trans (htime k).1).le, le_rfl⟩)
    (Nat.cast_nonneg (Module.finrank ℝ E)) hκ (fun k => (hdata k).2.2.2.2.1)
  exact ⟨time k, htime k, η k (time k), (hdata k).1, (hdata k).2.1, (hdata k).2.2.1,
    (hdata k).2.2.2.1, (hdata k).2.2.2.2.1, γ, hγ, hγ0, hγend, hγact⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/Minimum/Continuation.lean ======
