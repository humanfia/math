-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/BallExhaustion.lean, DifferentialGeometry/Analysis/Integration/Measure/CountableAEConvergence.lean, DifferentialGeometry/Topology/Compactness/CountableSubsequence.lean, DifferentialGeometry/Analysis/Integration/Lp/CountableCompactness.lean, DifferentialGeometry/Topology/MetricSpace/DistanceConvergence.lean, DifferentialGeometry/Analysis/Integration/Measure/MetricTargetConvergence.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/LipschitzCutoff.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/ComplexCutoff.lean, DifferentialGeometry/Analysis/Sobolev/MetricTarget/Compactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Submission.DG.Analysis.Sobolev.Euclidean.LipschitzWitness
import Submission.DG.External.DeGiorgi.SobolevSpace.Approximation
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuant
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/BallExhaustion.lean ======
section


section

open Filter Set Metric
open scoped ContDiff Topology NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_contDiff_cutoff_sequence_ball (c : E) (R : ℝ) :
    ∃ η : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧
        tsupport (η j) ⊆ ball c R ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧
        ∃ L : ℝ≥0, LipschitzWith L (η j)) ∧
      ∀ x ∈ ball c R, ∀ᶠ j in atTop, η j x = 1 := by
  by_cases hR : 0 < R
  · obtain ⟨r, hrMono, hr, hrLim⟩ := exists_seq_strictMono_tendsto' hR
    let b (j : ℕ) : ContDiffBump c :=
      ⟨r j, r (j + 1), (hr j).1, hrMono (Nat.lt_succ_self j)⟩
    refine ⟨fun j ↦ (b j : E → ℝ), ?_, ?_⟩
    · intro j
      refine ⟨(b j).contDiff, (b j).hasCompactSupport, ?_, ?_, ?_⟩
      · rw [(b j).tsupport_eq]
        exact closedBall_subset_ball (hr (j + 1)).2
      · intro x
        exact ⟨(b j).nonneg, (b j).le_one⟩
      · exact ContDiff.lipschitzWith_of_hasCompactSupport (b j).hasCompactSupport
          ((b j).contDiff : ContDiff ℝ ∞ (b j : E → ℝ)) (by simp)
    · intro x hx
      filter_upwards [hrLim.eventually (eventually_gt_nhds (mem_ball.mp hx))] with j hj
      exact (b j).one_of_mem_closedBall (mem_closedBall.mpr hj.le)
  · refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
    · intro j
      refine ⟨contDiff_const, HasCompactSupport.zero, ?_, ?_, 0, LipschitzWith.const 0⟩
      · simp
      · intro x
        exact ⟨le_rfl, zero_le_one⟩
    · intro x hx
      exact ((not_lt_of_ge (le_of_not_gt hR))
        (dist_nonneg.trans_lt (mem_ball.mp hx))).elim

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/BallExhaustion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/CountableAEConvergence.lean ======
section


section

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem exists_seq_tendsto_ae_nat
    {A : Type*} {X : ℕ → Type*} [MeasurableSpace A] [∀ i, PseudoEMetricSpace (X i)]
    {μ : Measure A} {f : ℕ → ∀ i, A → X i} {g : ∀ i, A → X i}
    (hfg : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => f (φ n) i z) atTop (𝓝 (g i z)) := by
  classical
  let N : ℕ → ℕ → ℕ := fun i => ExistsSeqTendstoAe.seqTendstoAeSeq (hfg i)
  let T : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup (fun i => N i n)
  let φ : ℕ → ℕ := Nat.rec (T 0) (fun n k => max (T (n + 1)) (k + 1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (lt_add_one (φ n)).trans_le (le_max_right _ _)
  have hT : ∀ n, T n ≤ φ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hN : ∀ i n, i ≤ n → N i n ≤ φ n := by
    intro i n hin
    exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).trans (hT n)
  refine ⟨φ, hφ, ae_all_iff.mpr fun i => ?_⟩
  let S : ℕ → Set A := fun n =>
    {z | (2 : ℝ≥0∞)⁻¹ ^ (n + i) ≤ edist (f (φ (n + i)) i z) (g i z)}
  have hS : ∀ n, μ (S n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hb := ExistsSeqTendstoAe.seqTendstoAeSeq_spec (hfg i) (n + i)
      (φ (n + i)) (hN i (n + i) (Nat.le_add_left i n))
    refine hb.trans ?_
    rw [pow_add]
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by norm_num))
  have hsum : (∑' n, μ (S n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hS)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      ENNReal.ofNat_ne_top (n := 2)
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (n + i)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1)).comp
      (tendsto_add_atTop_nat i)
  filter_upwards [ae_eventually_notMem hsum] with z hz
  apply (tendsto_add_atTop_iff_nat i).mp
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz, hpow.eventually (Iio_mem_nhds hε)] with n hn hεn
  exact (lt_of_not_ge hn).trans hεn

theorem MeasureTheory.exists_seq_tendsto_ae_of_countable_tendstoInMeasure
    {A I : Type*} {X : I → Type*} [MeasurableSpace A] [Countable I]
    [∀ i, PseudoEMetricSpace (X i)]
    {μ : Measure A} {f : ℕ → ∀ i, A → X i} {g : ∀ i, A → X i}
    (hfg : ∀ i, TendstoInMeasure μ (fun n => f n i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => f (φ n) i z) atTop (𝓝 (g i z)) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    exact ⟨id, strictMono_id, Filter.Eventually.of_forall fun _ i => isEmptyElim i⟩
  | inr hI =>
    let : Encodable I := Encodable.ofCountable I
    let i₀ : I := Classical.choice hI
    let e : ℕ → I := fun n => (Encodable.decode n).getD i₀
    have he : Function.Surjective e := Encodable.surjective_decode_getD I i₀
    obtain ⟨φ, hφ, hlim⟩ := exists_seq_tendsto_ae_nat (fun n => hfg (e n))
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [hlim] with z hz i
    obtain ⟨n, rfl⟩ := he i
    exact hz n

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/CountableAEConvergence.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/CountableSubsequence.lean ======
section


section

open Filter
open scoped Topology

private theorem exists_subseq_tendsto_nat
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] (f : ℕ → ∀ i, X i)
    (hf : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ x : X i, Tendsto (fun n => f (σ (τ n)) i) atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, ∃ x : X i, Tendsto (fun n => f (φ n) i) atTop (𝓝 x) := by
  classical
  let S := {σ : ℕ → ℕ // StrictMono σ}
  let step : ℕ → S → S := fun i σ =>
    ⟨σ.val ∘ (hf i σ.val σ.property).choose,
      σ.property.comp (hf i σ.val σ.property).choose_spec.1⟩
  let state : ℕ → S := Nat.rec ⟨id, strictMono_id⟩ step
  let φ : ℕ → ℕ := fun n => (state n).val n
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply (state n).property
    exact (Nat.lt_succ_self n).trans_le
      ((hf n (state n).val (state n).property).choose_spec.1.id_le (n + 1))
  have htail : ∀ i n, i ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (state n).val = (state i).val ∘ τ := by
    intro i n hin
    induction n, hin using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n hin ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      let ρ := (hf n (state n).val (state n).property).choose
      have hρ : StrictMono ρ := (hf n (state n).val (state n).property).choose_spec.1
      refine ⟨τ ∘ ρ, hτ.comp hρ, ?_⟩
      change (state n).val ∘ ρ = (state i).val ∘ (τ ∘ ρ)
      rw [heq]
      rfl
  refine ⟨φ, hφ, fun i => ?_⟩
  obtain ⟨x, hx⟩ := (hf i (state i).val (state i).property).choose_spec.2
  have hlim : Tendsto (fun n => f ((state (i + 1)).val n) i) atTop (𝓝 x) := hx
  refine ⟨x, tendsto_def.mpr fun U hU => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hU)
  apply eventually_atTop.mpr
  refine ⟨max (i + 1) N, fun n hn => ?_⟩
  obtain ⟨τ, hτ, heq⟩ := htail (i + 1) n ((le_max_left _ _).trans hn)
  have hφeq : φ n = (state (i + 1)).val (τ n) := congrFun heq n
  change f (φ n) i ∈ U
  rw [hφeq]
  exact hN (τ n) (((le_max_right _ _).trans hn).trans (hτ.id_le n))

theorem exists_subseq_tendsto_of_countable_coordinatewise_subseq
    {I : Type*} {X : I → Type*} [Countable I] [∀ i, TopologicalSpace (X i)]
    (f : ℕ → ∀ i, X i)
    (hf : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ x : X i, Tendsto (fun n => f (σ (τ n)) i) atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, ∃ x : X i, Tendsto (fun n => f (φ n) i) atTop (𝓝 x) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    exact ⟨id, strictMono_id, fun i => isEmptyElim i⟩
  | inr hI =>
    let : Encodable I := Encodable.ofCountable I
    let i₀ : I := Classical.choice hI
    let e : ℕ → I := fun n => (Encodable.decode n).getD i₀
    have he : Function.Surjective e := Encodable.surjective_decode_getD I i₀
    obtain ⟨φ, hφ, hlim⟩ := exists_subseq_tendsto_nat
      (fun n i => f n (e i)) (fun i => hf (e i))
    refine ⟨φ, hφ, fun i => ?_⟩
    obtain ⟨n, rfl⟩ := he i
    exact hlim n

end
end
-- ====== end DifferentialGeometry/Topology/Compactness/CountableSubsequence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/CountableCompactness.lean ======
section


section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

theorem exists_seq_tendsto_ae_of_countable_Lp_subseq
    {A I : Type*} {E : I → Type*} [MeasurableSpace A] [Countable I]
    [∀ i, NormedAddCommGroup (E i)] {μ : Measure A} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f : ℕ → ∀ i, A → E i)
    (hf : ∀ n i, MemLp (f n i) p μ)
    (hcompact : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ g : A → E i, MemLp g p μ ∧
        Tendsto (fun n => eLpNorm (f (σ (τ n)) i - g) p μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : ∀ i, A → E i), StrictMono φ ∧
      (∀ i, MemLp (g i) p μ) ∧
      ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => f (φ n) i z) atTop (𝓝 (g i z)) := by
  classical
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let F : ℕ → ∀ i, Lp (E i) p μ := fun n i => (hf n i).toLp (f n i)
  have hF : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ v : Lp (E i) p μ,
        Tendsto (fun n => F (σ (τ n)) i) atTop (𝓝 v) := by
    intro i σ hσ
    obtain ⟨τ, hτ, g, hg, hlim⟩ := hcompact i σ hσ
    refine ⟨τ, hτ, hg.toLp g, ?_⟩
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => f (σ (τ n)) i) (fun n => hf (σ (τ n)) i) g hg).mpr hlim
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_tendsto_of_countable_coordinatewise_subseq F hF
  choose v hv using hlim
  let g : ∀ i, A → E i := fun i => v i
  have hraw : ∀ i, TendstoInMeasure μ (fun n => f (φ n) i) atTop (g i) := by
    intro i
    exact TendstoInMeasure.congr
      (fun n => (hf (φ n) i).coeFn_toLp) Filter.EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp (hv i))
  obtain ⟨ψ, hψ, hae⟩ := exists_seq_tendsto_ae_of_countable_tendstoInMeasure hraw
  refine ⟨φ ∘ ψ, g, hφ.comp hψ, fun i => Lp.memLp (v i), ?_⟩
  exact hae

end MeasureTheory

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/CountableCompactness.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/DistanceConvergence.lean ======
section


section

open Filter Metric Set
open scoped Topology

theorem DenseRange.tendsto_of_tendsto_dist
    {A I X : Type*} [PseudoMetricSpace X] {a : I → X} (ha : DenseRange a)
    {l : Filter A} {u : A → X} {x : X}
    (hu : ∀ i, Tendsto (fun n => dist (u n) (a i)) l (𝓝 (dist x (a i)))) :
    Tendsto u l (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i, hi⟩ := ha.exists_dist_lt x (half_pos hε)
  have hnear : ∀ᶠ n in l, dist (u n) (a i) < ε - dist x (a i) :=
    (hu i).eventually (Iio_mem_nhds (by linarith : dist x (a i) < ε - dist x (a i)))
  filter_upwards [hnear] with n hn
  exact (dist_triangle_right (u n) x (a i)).trans_lt (by linarith)

theorem DenseRange.exists_tendsto_of_tendsto_dist
    {I X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {a : I → X} (ha : DenseRange a) {u : ℕ → X}
    (hu : ∀ i, ∃ r : ℝ, Tendsto (fun n => dist (u n) (a i)) atTop (𝓝 r)) :
    ∃ x : X, Tendsto u atTop (𝓝 x) := by
  obtain ⟨i, _⟩ := ha.exists_dist_lt (u 0) zero_lt_one
  obtain ⟨r, hr⟩ := hu i
  have hbounded : ∀ᶠ n in atTop, u n ∈ closedBall (a i) (r + 1) := by
    have hlt : ∀ᶠ n in atTop, dist (u n) (a i) < r + 1 :=
      hr.eventually (Iio_mem_nhds (lt_add_one r))
    filter_upwards [hlt] with n hn
    exact hn.le
  obtain ⟨x, _, φ, hφ, hx⟩ :=
    (isCompact_closedBall (a i) (r + 1)).tendsto_subseq' hbounded.frequently
  refine ⟨x, ha.tendsto_of_tendsto_dist ?_⟩
  intro j
  obtain ⟨s, hs⟩ := hu j
  have hsub : Tendsto (fun n => dist (u (φ n)) (a j)) atTop (𝓝 (dist x (a j))) :=
    hx.dist tendsto_const_nhds
  have heq : s = dist x (a j) := tendsto_nhds_unique (hs.comp hφ.tendsto_atTop) hsub
  rwa [heq] at hs

end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/DistanceConvergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/MetricTargetConvergence.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology

theorem DenseRange.exists_ae_tendsto_of_ae_tendsto_dist
    {A I X : Type*} [MeasurableSpace A] [Countable I]
    [PseudoMetricSpace X] [ProperSpace X]
    {a : I → X} (ha : DenseRange a) (μ : Measure A) (u : ℕ → A → X)
    (hu : ∀ i, ∀ᵐ z ∂μ, ∃ r : ℝ,
      Tendsto (fun n => dist (u n z) (a i)) atTop (𝓝 r)) :
    ∃ v : A → X, ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)) := by
  classical
  let P : A → Prop := fun z => ∃ x : X,
    Tendsto (fun n => u n z) atTop (𝓝 x)
  have hP : ∀ᵐ z ∂μ, P z := by
    filter_upwards [ae_all_iff.mpr hu] with z hz
    exact ha.exists_tendsto_of_tendsto_dist hz
  let v : A → X := fun z => if h : P z then h.choose else u 0 z
  refine ⟨v, ?_⟩
  filter_upwards [hP] with z hz
  simpa only [v, dite_eq_left hz] using hz.choose_spec

theorem DenseRange.exists_aemeasurable_ae_tendsto_of_ae_tendsto_dist
    {A I X : Type*} [MeasurableSpace A] [Countable I]
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {a : I → X} (ha : DenseRange a) (μ : Measure A) (u : ℕ → A → X)
    (hum : ∀ n, AEMeasurable (u n) μ)
    (hu : ∀ i, ∀ᵐ z ∂μ, ∃ r : ℝ,
      Tendsto (fun n => dist (u n z) (a i)) atTop (𝓝 r)) :
    ∃ v : A → X, AEMeasurable v μ ∧
      ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)) := by
  obtain ⟨v, hv⟩ := ha.exists_ae_tendsto_of_ae_tendsto_dist μ u hu
  exact ⟨v, aemeasurable_of_tendsto_metrizable_ae' hum hv, hv⟩

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/MetricTargetConvergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/LipschitzCutoff.lean ======
section


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_memW01p_smooth_mul_bounds_of_lipschitz
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ} {K : ℝ≥0} {A B : ℝ},
      LipschitzWith K f → (∫ x in Ω, f x ^ 2) ≤ A →
      (∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2) ≤ B →
        DeGiorgi.MemW01p 2 (fun x => η x * f x) Ω ∧
        eLpNorm (fun x => η x * f x) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) ∧
        ∀ hw : DeGiorgi.MemW1pWitness 2 (fun x => η x * f x) Ω, ∀ i : Fin d,
          eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict Ω) ≤
            ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) := by
  obtain ⟨C₀, hC₀⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨C₁, hC₁⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hηc.fderiv (𝕜 := ℝ))
  let C := max 0 (max C₀ C₁)
  have hC : 0 ≤ C := le_max_left _ _
  have hηbound : ∀ x, |η x| ≤ C := fun x => by
    simpa only [Real.norm_eq_abs] using
      (hC₀ x).trans ((le_max_left C₀ C₁).trans (le_max_right 0 _))
  have hdηbound : ∀ x, ‖fderiv ℝ η x‖ ≤ C := fun x =>
    (hC₁ x).trans ((le_max_right C₀ C₁).trans (le_max_right 0 _))
  refine ⟨C, hC, ?_⟩
  intro f K A B hf hA hB
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩbdd.measure_lt_top.ne
  obtain ⟨F, hF⟩ := hΩbdd.isCompact_closure.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hfm : MemLp f 2 (volume.restrict Ω) := by
    refine MemLp.of_bound hf.continuous.aestronglyMeasurable F ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hF x (subset_closure hx)
  have hdfm : MemLp (fderiv ℝ f) 2 (volume.restrict Ω) :=
    MemLp.of_bound
      ((measurable_fderiv ℝ f).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      K (Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hf)
  obtain ⟨hu, hrep, _⟩ := exists_memW1pWitness_fderiv_of_lipschitz hf hfm hdfm
  let hv := hu.mulSmoothBoundedP (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ hη hC hC hηbound hdηbound
  have hvcompact : HasCompactSupport (fun x => η x * f x) := hηc.mul_right
  have hvsupport : tsupport (fun x => η x * f x) ⊆ Ω :=
    tsupport_mul_subset_left.trans hηΩ
  have hvzero : DeGiorgi.MemW01p 2 (fun x => η x * f x) Ω := by
    by_cases hd : d = 0
    · subst d
      have hconst : (fun x => η x * f x) = fun _ => η 0 * f 0 := by
        funext x
        rw [Subsingleton.elim x 0]
      refine ⟨hv.memW1p, hv, fun _ => (fun x => η x * f x), ?_,
        fun _ => hvcompact, fun _ => hvsupport, ?_, ?_⟩
      · intro n
        rw [hconst]
        exact contDiff_const
      · simp
      · exact fun i => Fin.elim0 i
    · let : NeZero d := ⟨hd⟩
      simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
        hΩ (p := 2) (by norm_num) (by simpa using hv.memW1p) hvcompact hvsupport
  have hfun : eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal (Real.sqrt A) := by
    apply DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le hfm
    simpa only [Real.norm_eq_abs, sq_abs] using hA
  have hderiv : eLpNorm (fderiv ℝ f) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt B) :=
    DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le hdfm hB
  have hpartial (i : Fin d) : eLpNorm (fun x => hu.weakGrad x i) 2
      (volume.restrict Ω) ≤ ENNReal.ofReal (Real.sqrt B) := by
    refine (eLpNorm_mono (hu.weakGrad_component_memLp i).aestronglyMeasurable
      fun x => ?_).trans hderiv
    rw [hrep x i]
    simpa using (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  have hfactor : ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) =
      ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt A) + ENNReal.ofReal (Real.sqrt B)) := by
    rw [ENNReal.ofReal_mul hC,
      ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ⟨hvzero, ?_, ?_⟩
  · rw [hfactor]
    refine (eLpNorm_eta_mul_le hΩ
      (fun x _ => by simpa only [Real.norm_eq_abs] using hηbound x) f
      (hη.continuous.aestronglyMeasurable.mul hfm.aestronglyMeasurable)).trans ?_
    exact mul_le_mul_right (hfun.trans (le_self_add)) _
  · intro hw i
    let : NeZero d := ⟨fun hd => by simpa [hd] using i.isLt⟩
    have hae : (fun x => hw.weakGrad x i) =ᵐ[volume.restrict Ω]
        (fun x => hv.weakGrad x i) := by
      filter_upwards [DeGiorgi.MemW1pWitness.ae_eq hΩ hw hv] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae, hfactor]
    have heq : (fun x => hv.weakGrad x i) =
        (fun x => η x * hu.weakGrad x i) +
          (fun x => fderiv ℝ η x (EuclideanSpace.single i 1) * f x) := by
      funext x
      rfl
    rw [heq]
    have hfirst : AEStronglyMeasurable (fun x => η x * hu.weakGrad x i)
        (volume.restrict Ω) :=
      hη.continuous.aestronglyMeasurable.mul (hu.weakGrad_component_memLp i).aestronglyMeasurable
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    have hleft := (eLpNorm_eta_mul_le hΩ
      (fun x _ => by simpa only [Real.norm_eq_abs] using hηbound x)
      (fun x => hu.weakGrad x i) hfirst).trans (mul_le_mul_right (hpartial i) _)
    have hright := (eLpNorm_partial_eta_mul_le hΩ (fun x _ => hdηbound x) i f).trans
      (mul_le_mul_right hfun _)
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt B) +
          ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt A) := add_le_add hleft hright
      _ = _ := by rw [← mul_add, add_comm (ENNReal.ofReal (Real.sqrt B))]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_memW01p_complex_cutoff_bounds_of_lipschitz
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηball : tsupport η ⊆ ball (0 : ℂ) 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℂ → ℝ} {K : ℝ≥0} {A B : ℝ},
      LipschitzWith K f → (∫ z in ball (0 : ℂ) 1, f z ^ 2) ≤ A →
      (∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ≤ B →
        DeGiorgi.MemW01p 2 (fun x => η (e x) * f (e x)) (ball 0 1) ∧
        eLpNorm (fun x => η (e x) * f (e x)) 2 (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) ∧
        ∀ hw : DeGiorgi.MemW1pWitness 2 (fun x => η (e x) * f (e x)) (ball 0 1),
          ∀ i : Fin 2, eLpNorm (fun x => hw.weakGrad x i) 2
            (volume.restrict (ball 0 1)) ≤
              ENNReal.ofReal (C * (Real.sqrt A + Real.sqrt B)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hball : e ⁻¹' ball (0 : ℂ) 1 = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, e.norm_map]
  have hint (q : ℂ → ℝ) :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, q (e x)) =
        ∫ z in ball (0 : ℂ) 1, q z := by
    simpa only [hball] using e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding q (ball (0 : ℂ) 1)
  have hηe : ContDiff ℝ ∞ (η ∘ e) := hη.comp e.toContinuousLinearEquiv.contDiff
  have hηec : HasCompactSupport (η ∘ e) := hηc.comp_homeomorph e.toHomeomorph
  have hηeb : tsupport (η ∘ e) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← hball]
    exact (tsupport_comp_subset_preimage η e.continuous).trans (preimage_mono hηball)
  obtain ⟨C, hC, hcut⟩ := Euclidean.exists_memW01p_smooth_mul_bounds_of_lipschitz
    isOpen_ball isBounded_ball hηe hηec hηeb
  refine ⟨C, hC, ?_⟩
  intro f K A B hf hA hB
  have hfe : LipschitzWith K (f ∘ e) := by
    simpa only [mul_one] using hf.comp e.lipschitzWith
  have hAe : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (f ∘ e) x ^ 2) ≤ A := by
    change (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f (e x) ^ 2) ≤ A
    rw [hint (fun z => f z ^ 2)]
    exact hA
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
    change ‖fderiv ℝ (f ∘ (e.toContinuousLinearEquiv : _ → _)) x‖ = _
    rw [e.toContinuousLinearEquiv.comp_right_fderiv]
    exact (fderiv ℝ f (e x)).opNorm_comp_linearIsometryEquiv e
  have hBe : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ (f ∘ e) x‖ ^ 2) ≤ B := by
    simp_rw [hnorm]
    rw [hint (fun z => ‖fderiv ℝ f z‖ ^ 2)]
    exact hB
  exact hcut hfe hAe hBe

end DifferentialGeometry.Analysis.Sobolev

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/LipschitzCutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/ComplexCutoff.lean ======
section


section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

theorem rellich_kondrachov_seq_complex_cutoff_of_lipschitz
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηball : tsupport η ⊆ ball (0 : ℂ) 1)
    (f : ℕ → ℂ → ℝ) (hf : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n))
    {A B : ℝ} (hA : ∀ n, (∫ z in ball (0 : ℂ) 1, f n z ^ 2) ≤ A)
    (hB : ∀ n, (∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤ B) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
      StrictMono φ ∧ MemLp v 2 (volume.restrict (ball 0 1)) ∧
      Tendsto (fun n => eLpNorm (fun x => η (e x) * f (φ n) (e x) - v x)
        2 (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x => η (e x) * f n (e x)
  obtain ⟨C, hC, hcut⟩ := exists_memW01p_complex_cutoff_bounds_of_lipschitz hη hηc hηball
  let D := C * (Real.sqrt A + Real.sqrt B)
  have hD : 0 ≤ D := mul_nonneg hC (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hu (n : ℕ) :
      DeGiorgi.MemW01p 2 (u n) (ball 0 1) ∧
      eLpNorm (u n) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal D ∧
      ∀ hw : DeGiorgi.MemW1pWitness 2 (u n) (ball 0 1), ∀ i : Fin 2,
        eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal D := by
    obtain ⟨K, hK⟩ := hf n
    exact hcut hK (hA n) (hB n)
  have hmem (n : ℕ) : DeGiorgi.MemW01p 2 (u n) (ball 0 1) := (hu n).1
  have hfun (n : ℕ) :
      eLpNorm (u n) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (2 * D) :=
    (hu n).2.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hgrad (n : ℕ) :
      ∑ i : Fin 2,
        eLpNorm (fun x => (Classical.choose (hmem n).2).weakGrad x i)
          2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (2 * D) := by
    calc
      _ ≤ ∑ _i : Fin 2, ENNReal.ofReal D :=
        Finset.sum_le_sum fun i _ => (hu n).2.2 (Classical.choose (hmem n).2) i
      _ = _ := by
        simp only [Fin.sum_univ_two]
        rw [two_mul, ENNReal.ofReal_add hD hD]
  obtain ⟨φ, hφ, v, hv, hlim⟩ := rellich_kondrachov_W01p_seq
    isOpen_ball isBounded_ball (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem hfun hgrad
  exact ⟨φ, v, hφ, hv, hlim⟩

end DifferentialGeometry.Analysis.Sobolev

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/ComplexCutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/MetricTarget/Compactness.lean ======
section


section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_ae_tendsto_subseq_of_dist_energy_bounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {a : ℕ → X} (ha : DenseRange a) (U : ℕ → ℂ → X)
    (hU : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (fun z => dist (U n z) (a i)))
    {A B : ℕ → ℝ}
    (hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ A i)
    (hB : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ B i) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → X), StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict (ball 0 1),
        Tendsto (fun n => U (φ n) (e x)) atTop (𝓝 (v x)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (ball 0 1)
  obtain ⟨η, hη, hηone⟩ := exists_contDiff_cutoff_sequence_ball (0 : ℂ) 1
  let f : ℕ → ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n i x => η i.2 (e x) * dist (U n (e x)) (a i.1)
  have hf : ∀ n i, MemLp (f n i) 2 μ := by
    intro n i
    obtain ⟨K, hK⟩ := hU n i.1
    have hcont : Continuous (f n i) :=
      ((hη i.2).1.continuous.comp e.continuous).mul (hK.continuous.comp e.continuous)
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hcont.continuousOn
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx => hC x (ball_subset_closedBall hx))
  have hcompact : ∀ i (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemLp g 2 μ ∧
        Tendsto (fun n => eLpNorm (f (σ (τ n)) i - g) 2 μ) atTop (𝓝 0) := by
    intro i σ _
    obtain ⟨τ, g, hτ, hg, hlim⟩ := rellich_kondrachov_seq_complex_cutoff_of_lipschitz
      (hη i.2).1 (hη i.2).2.1 (hη i.2).2.2.1
      (fun n z => dist (U (σ n) z) (a i.1))
      (fun n => hU (σ n) i.1) (fun n => hA (σ n) i.1) (fun n => hB (σ n) i.1)
    exact ⟨τ, hτ, g, hg, hlim⟩
  obtain ⟨φ, g, hφ, _, hfg⟩ := exists_seq_tendsto_ae_of_countable_Lp_subseq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) f hf hcompact
  have hdist : ∀ i, ∀ᵐ x ∂μ, ∃ r : ℝ,
      Tendsto (fun n => dist (U (φ n) (e x)) (a i)) atTop (𝓝 r) := by
    intro i
    filter_upwards [hfg, ae_restrict_mem measurableSet_ball] with x hx hxball
    have hex : e x ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball_zero_iff, e.norm_map] using hxball
    obtain ⟨j, hj⟩ := (hηone (e x) hex).exists
    refine ⟨g (i, j) x, ?_⟩
    simpa only [f, hj, one_mul] using hx (i, j)
  obtain ⟨v, hv⟩ := ha.exists_ae_tendsto_of_ae_tendsto_dist μ
    (fun n x => U (φ n) (e x)) hdist
  exact ⟨φ, v, hφ, hv⟩

theorem exists_aemeasurable_ae_tendsto_subseq_of_dist_energy_bounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {a : ℕ → X} (ha : DenseRange a) (U : ℕ → ℂ → X)
    (hU : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (fun z => dist (U n z) (a i)))
    {A B : ℕ → ℝ}
    (hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ A i)
    (hB : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ B i) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → X), StrictMono φ ∧
      AEMeasurable v (volume.restrict (ball 0 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball 0 1),
        Tendsto (fun n => U (φ n) (e x)) atTop (𝓝 (v x)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨φ, v, hφ, hv⟩ := exists_ae_tendsto_subseq_of_dist_energy_bounded ha U hU hA hB
  have hcont : ∀ n, Continuous (U n) := by
    intro n
    apply continuous_iff_continuousAt.mpr
    intro z
    apply ha.tendsto_of_tendsto_dist
    intro i
    obtain ⟨K, hK⟩ := hU n i
    exact hK.continuous.continuousAt
  have hum : ∀ n, AEMeasurable (fun x => U (φ n) (e x)) (volume.restrict (ball 0 1)) :=
    fun n => ((hcont (φ n)).comp e.continuous).measurable.aemeasurable
  exact ⟨φ, v, hφ, aemeasurable_of_tendsto_metrizable_ae' hum hv, hv⟩

end DifferentialGeometry.Analysis.Sobolev

end

section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_aemeasurable_ae_tendsto_subseq_complex_of_dist_energy_bounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {a : ℕ → X} (ha : DenseRange a) (U : ℕ → ℂ → X)
    (hU : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (fun z => dist (U n z) (a i)))
    {A B : ℕ → ℝ}
    (hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ A i)
    (hB : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ B i) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → X), StrictMono φ ∧
      AEMeasurable v (volume.restrict (ball (0 : ℂ) 1)) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun n => U (φ n) z) atTop (𝓝 (v z)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨φ, w, hφ, hwm, hw⟩ :=
    exists_aemeasurable_ae_tendsto_subseq_of_dist_energy_bounded ha U hU hA hB
  have hball : e.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, e.symm.norm_map]
  have he : MeasurePreserving e.symm (volume.restrict (ball (0 : ℂ) 1))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    simpa only [hball] using e.symm.measurePreserving.restrict_preimage
      (s := ball (0 : EuclideanSpace ℝ (Fin 2)) 1) measurableSet_ball
  refine ⟨φ, w ∘ e.symm, hφ, hwm.comp_quasiMeasurePreserving he.quasiMeasurePreserving, ?_⟩
  change ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
    Tendsto (fun n => U (φ n) (e x)) atTop (𝓝 (w x)) at hw
  simpa only [Function.comp_apply, e.apply_symm_apply] using he.quasiMeasurePreserving.ae hw

end DifferentialGeometry.Analysis.Sobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/MetricTarget/Compactness.lean ======
