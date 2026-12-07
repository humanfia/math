import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Equivalence

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Polarization bounds mixed metric coefficients by diagonal ones. -/
lemma metric_pairing_le_diagonal (g : RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (v w : TangentSpace I x) :
    |g.inner x v w| ≤ g.inner x v v + g.inner x w w := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  change |inner ℝ v w| ≤ inner ℝ v v + inner ℝ w w
  have h := abs_real_inner_le_norm v w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖v‖-‖w‖)]

/-- Uniform metric equivalence gives a uniform global bound for the pairing of
two fixed fields whose initial squared lengths are continuous. -/
lemma uniform_pairing_bound [CompactSpace M]
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (X Y : (x : M) → TangentSpace I x)
    (hX : Continuous (fun x => (g 0).inner x (X x) (X x)))
    (hY : Continuous (fun x => (g 0).inner x (Y x) (Y x)))
    {L : ℝ} (hL : 0 ≤ L)
    (hcomp : ∀ t ∈ Ici (0 : ℝ), ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L*(g 0).inner x v v) :
    ∃ B : ℝ, ∀ t ∈ Ici (0 : ℝ), ∀ x : M, |(g t).inner x (X x) (Y x)| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ : IsCompact (univ : Set M)).exists_bound_of_continuousOn
    (hX.add hY).continuousOn
  refine ⟨L*B, fun t ht x => ?_⟩
  have hsum : (g 0).inner x (X x) (X x) + (g 0).inner x (Y x) (Y x) ≤ B :=
    (le_abs_self _).trans (by simpa using hB x (mem_univ x))
  calc
    |(g t).inner x (X x) (Y x)| ≤ (g t).inner x (X x) (X x) + (g t).inner x (Y x) (Y x) :=
      metric_pairing_le_diagonal (g t) x (X x) (Y x)
    _ ≤ L*((g 0).inner x (X x) (X x) + (g 0).inner x (Y x) (Y x)) := by
      nlinarith [hcomp t ht x (X x), hcomp t ht x (Y x)]
    _ ≤ L*B := mul_le_mul_of_nonneg_left hsum hL

/-- The zeroth chart jet is uniformly bounded once the metrics are uniformly
comparable to the initial metric. -/
lemma uniform_zero_metric_jet [CompactSpace M]
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (X Y : (x : M) → TangentSpace I x)
    (hX : Continuous (fun x => (g 0).inner x (X x) (X x)))
    (hY : Continuous (fun x => (g 0).inner x (Y x) (Y x)))
    {L : ℝ} (hL : 0 ≤ L)
    (hcomp : ∀ t ∈ Ici (0 : ℝ), ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L*(g 0).inner x v v) (x₀ : M) :
    ∃ B : ℝ, ∀ t ∈ Ici (0 : ℝ), ∀ y : M,
      ‖iteratedFDeriv ℝ 0 (fun z : E => (g t).inner ((extChartAt I x₀).symm z)
        (X ((extChartAt I x₀).symm z)) (Y ((extChartAt I x₀).symm z))) (extChartAt I x₀ y)‖ ≤ B := by
  obtain ⟨B,hB⟩ := uniform_pairing_bound (I := I) g X Y hX hY hL hcomp
  refine ⟨B, fun t ht y => ?_⟩
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  exact hB t ht ((extChartAt I x₀).symm (extChartAt I x₀ y))

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
