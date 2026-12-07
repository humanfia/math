import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.MetricBounds
import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.BilinearLimit

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Bundle Set Filter
open scoped Topology
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

variable {T B : ℝ}
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Scalar convergence of every quadratic metric coefficient, including the zero vector. -/
lemma exists_quadratic_limit (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (x : M) (v : TangentSpace I x) :
    ∃ a : ℝ, Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 a) := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simpa only [map_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] T) (𝓝 0))⟩
  · obtain ⟨a, _, ha⟩ := exists_pos_quadratic_limit hF hT hB hb x v hv
    exact ⟨a, ha⟩

/-- Polarization gives convergence of every bilinear metric coefficient. -/
lemma exists_inner_limit (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (x : M) (u v : TangentSpace I x) :
    ∃ a : ℝ, Tendsto (fun t => (g t).inner x u v) (𝓝[<] T) (𝓝 a) := by
  obtain ⟨a, ha⟩ := exists_quadratic_limit hF hT hB hb x (u + v)
  obtain ⟨b, hb'⟩ := exists_quadratic_limit hF hT hB hb x u
  obtain ⟨d, hd⟩ := exists_quadratic_limit hF hT hB hb x v
  refine ⟨(a - b - d) / 2, ?_⟩
  convert ((ha.sub hb').sub hd).div_const 2 using 1
  ext t
  simp only [map_add, add_apply]
  rw [(g t).symm x v u]
  ring

/-- Bounded Ricci gives a positive definite endpoint metric with pointwise convergence of
all coefficients. This is a metric in the bundle sense; smoothness is a further requirement. -/
lemma exists_endpoint_metric (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) :
    ∃ gT : RiemannianMetric (TangentSpace I : M → Type _),
      (∀ x (u v : TangentSpace I x),
        Tendsto (fun t => (g t).inner x u v) (𝓝[<] T) (𝓝 (gT.inner x u v))) ∧
      ∀ x (v : TangentSpace I x),
        Real.exp (-(2 * B * T)) * (g 0).inner x v v ≤ gT.inner x v v := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
  have hlim (x : M) := exists_bilinear_limit (fun t => (g t).inner x)
    (exists_inner_limit hF hT hB hb x)
  choose A hA using hlim
  have hevent : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_ge_nhds hT)] with t ht ht0
    exact ⟨ht0, ht⟩
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hq0 (x : M) (v : TangentSpace I x) : 0 ≤ (g 0).inner x v v := by
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  have hlower (x : M) (v : TangentSpace I x) :
      Real.exp (-(2 * B * T)) * (g 0).inner x v v ≤ A x v v := by
    apply ge_of_tendsto (hA x v v)
    filter_upwards [hevent] with t ht
    have h := (quadratic_comparison hF hb h0 ht x v).1
    rw [sub_zero, abs_of_nonneg ht.1] at h
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ (hq0 x v)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2.le (by positivity)))
  have hsymm (x : M) (u v : TangentSpace I x) : A x u v = A x v u :=
    tendsto_nhds_unique (hA x u v) (by
      simpa only [(g _).symm x u v] using hA x v u)
  have hpos (x : M) (v : TangentSpace I x) (hv : v ≠ 0) : 0 < A x v v :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) ((g 0).pos x v hv)) (hlower x v)
  have hbounded (x : M) : Bornology.IsVonNBounded ℝ {v | A x v v < 1} := by
    let L : TangentSpace I x →L[ℝ] TangentSpace I x :=
      Real.exp (B * T) • ContinuousLinearMap.id ℝ _
    apply (((g 0).isVonNBounded x).image L).subset
    intro v hv
    refine ⟨Real.exp (-(B * T)) • v, ?_, ?_⟩
    · have hexp : Real.exp (-(B * T)) * Real.exp (-(B * T)) =
          Real.exp (-(2 * B * T)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change (g 0).inner x (Real.exp (-(B * T)) • v)
        (Real.exp (-(B * T)) • v) < 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, hexp]
      exact lt_of_le_of_lt (hlower x v) hv
    · change Real.exp (B * T) • (Real.exp (-(B * T)) • v) = v
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  let gT : RiemannianMetric (TangentSpace I : M → Type _) :=
    { inner := A
      symm := hsymm
      pos := hpos
      continuousAt := fun x => by fun_prop
      isVonNBounded := hbounded }
  exact ⟨gT, hA, hlower⟩

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
