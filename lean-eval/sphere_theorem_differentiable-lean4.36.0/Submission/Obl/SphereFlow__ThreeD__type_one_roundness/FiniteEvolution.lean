import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.FlowEvolution

/-! The scalar minimum evolution inequality for the supplied finite-time flow. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

theorem reparam_hasDerivAt (T s : ℝ) :
    HasDerivAt (reparam T) (T * Real.exp (-s)) s := by
  convert (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_sub 1).const_mul T using 1
  · rfl
  · ring

theorem reciprocal_speed_mul {T : ℝ} (hT : 0 < T) (s : ℝ) :
    (Real.exp s / T) * (T * Real.exp (-s)) = 1 := by
  have h1 : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (Real.exp s / T) * (T * Real.exp (-s))
      = (Real.exp s * Real.exp (-s)) * (T / T) := by ring
    _ = 1 := by rw [h1, div_self hT.ne', one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The geometric hypotheses are preserved by the smooth parametrization of `[0,T)`. -/
theorem FlowGeometry.toIci (F : FlowGeometry T g c R) (hT : 0 < T) :
    IciGeometry (fun s => g (reparam T s)) (fun s => c (reparam T s))
      (fun s => R (reparam T s)) := by
  have hmem := fun s hs => reparam_mem hT (s := s) hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hm : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
        ((modelWithCornersSelf ℝ ℝ).prod I) ∞
        (fun p : ℝ × M => (reparam T p.1, p.2)) :=
      ((reparam_contDiff T).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact F.smooth.comp hm.contMDiffOn (fun p hp => ⟨hmem p.1 hp.1, mem_univ _⟩)
  · exact fun s hs => (F.connection _ (hmem s hs)).1
  · exact fun s hs => (F.connection _ (hmem s hs)).2.1
  · exact fun s hs => (F.connection _ (hmem s hs)).2.2.1
  · exact fun s hs => (F.connection _ (hmem s hs)).2.2.2

/-- The scalar trace has an ordinary time derivative at each positive interior time. -/
theorem FlowGeometry.scalar_differentiableAt
    (F : FlowGeometry T g c R) (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    DifferentiableAt ℝ (fun s => scalarTrace (g s) (R s) x) t := by
  have hs := F.scalar_smooth hT
  have hcomp := hs.comp (contMDiff_id.prodMk (contMDiff_const (c := x))).contMDiffOn
    (show MapsTo (fun s : ℝ => (s, x)) (Ico 0 T) (Ico 0 T ×ˢ univ) from
      fun s hs => ⟨hs, mem_univ x⟩)
  have hcd : ContDiffOn ℝ ∞ (fun s => scalarTrace (g s) (R s) x) (Ico 0 T) :=
    contMDiffOn_iff_contDiffOn.mp hcomp
  exact (hcd.contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt (by simp)

/-- The supplied Ricci-flow equation implies the sharp scalar minimum inequality. -/
theorem FlowGeometry.scalar_minimum
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmin : ∀ y, scalarTrace (g t) (R t) x ≤ scalarTrace (g t) (R t) y) :
    ∃ d, HasDerivWithinAt (fun s => scalarTrace (g s) (R s) x) d (Ico 0 T) t ∧
      (2 / 3 : ℝ) * scalarTrace (g t) (R t) x ^ 2 ≤ d := by
  let a : ℝ → ℝ := fun s => Real.exp s / T
  have ha : ContDiff ℝ ∞ a := Real.contDiff_exp.div_const T
  have hnew : ∀ s, 0 ≤ s → ∀ y (v : TangentSpace I y), ∃ d,
      HasDerivWithinAt (fun r => (g (reparam T r)).inner y v v) d (Ici 0) s ∧
        a s * d = -2 * LinearMap.trace ℝ E (((R (reparam T s) y).flip v).flip v) := by
    intro s hs y v
    let q := LinearMap.trace ℝ E (((R (reparam T s) y).flip v).flip v)
    refine ⟨(-2 * q) * (T * Real.exp (-s)), ?_, ?_⟩
    · exact (hev _ (reparam_mem hT hs) y v).comp s
        (reparam_hasDerivAt T s).hasDerivWithinAt (fun z hz => reparam_mem hT hz)
    · have hspeed := reciprocal_speed_mul hT s
      change a s * (T * Real.exp (-s)) = 1 at hspeed
      calc
        _ = (-2 * q) * (a s * (T * Real.exp (-s))) := by ring
        _ = _ := by rw [hspeed, mul_one]
  let s := unparam T t
  have hback : reparam T s = t := reparam_unparam hT ht.2
  have hs0 : 0 ≤ s := unparam_nonneg hT ⟨ht.1.le, ht.2⟩
  have hs : 0 < s := by
    by_contra h
    have hs' : s = 0 := le_antisymm (le_of_not_gt h) hs0
    have ht' : t = 0 := by simpa [hs', reparam] using hback.symm
    linarith [ht.1]
  have hmin' : ∀ y, scalarTrace (g (reparam T s)) (R (reparam T s)) x ≤
      scalarTrace (g (reparam T s)) (R (reparam T s)) y := by simpa only [hback] using hmin
  obtain ⟨d, hd, hbound⟩ := (F.toIci hT).scalar_minimum a ha hnew hdim hs x hmin'
  have horig := (F.scalar_differentiableAt hT ht x).hasDerivAt
  have horig' : HasDerivAt (fun r => scalarTrace (g r) (R r) x)
      (deriv (fun r => scalarTrace (g r) (R r) x) t) (reparam T s) := by
    simpa only [hback] using horig
  have hcomp := horig'.comp s (reparam_hasDerivAt T s)
  have heq := hd.unique hcomp
  have hspeed : a s * (T * Real.exp (-s)) = 1 := reciprocal_speed_mul hT s
  refine ⟨_, horig.hasDerivWithinAt, ?_⟩
  rw [hback] at hbound
  calc
    _ ≤ a s * d := hbound
    _ = deriv (fun r => scalarTrace (g r) (R r) x) t := by
      rw [heq]
      calc a s * (deriv (fun r => scalarTrace (g r) (R r) x) t * (T * Real.exp (-s)))
          = deriv (fun r => scalarTrace (g r) (R r) x) t * (a s * (T * Real.exp (-s))) := by ring
        _ = _ := by rw [hspeed, mul_one]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
