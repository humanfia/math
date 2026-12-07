import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MaxFinite
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ScalarPinching
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MaximumBlowup

/-! Unconditional scalar bounds for the supplied positively pinched Ricci flow. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Positive scalar curvature at time zero stays bounded below by a positive constant. -/
theorem FlowGeometry.scalar_uniform_positive
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hpos : ∀ x, 0 < scalarTrace (g 0) (R 0) x) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Ico 0 T, ∀ x, m ≤ scalarTrace (g t) (R t) x := by
  let S : ℝ → M → ℝ := fun t x => scalarTrace (g t) (R t) x
  have hc : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) :=
    (F.scalar_smooth hT).continuousOn
  have hc0 : Continuous (S 0) := by
    apply continuousOn_univ.mp
    exact hc.comp (f := fun x : M => ((0 : ℝ), x))
      ((continuous_const.prodMk continuous_id).continuousOn (s := (univ : Set M)))
      (fun x _ => show ((0 : ℝ), x) ∈ Ico 0 T ×ˢ (univ : Set M) from
        ⟨⟨le_rfl, hT⟩, mem_univ x⟩)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  refine ⟨S 0 x₀, hpos x₀, ?_⟩
  intro t ht x
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  apply compact_minimum S ht.1 (hc.mono (prod_mono hsub subset_rfl))
  · intro s hs y hy
    obtain ⟨d, hd, hbound⟩ := F.scalar_minimum hT hdim hev
      ⟨hs.1, hs.2.trans_lt ht.2⟩ y hy
    exact ⟨d, hd.mono hsub, (by positivity : 0 ≤ (2 / 3 : ℝ) * S s y ^ 2).trans hbound⟩
  · exact fun y => hx₀ (mem_univ y)

/-- A fixed Ricci pinching constant gives a coarse quadratic upper evolution bound at
scalar maxima. This estimate does not use the sublinear part of pinching. -/
theorem FlowGeometry.scalar_maximum_quadratic
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hx : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x) :
    ∃ d, HasDerivWithinAt (fun s => scalarTrace (g s) (R s) x) d (Ico 0 T) t ∧
      d ≤ ((2 / 3 : ℝ) + 2 / κ ^ 2) * scalarTrace (g t) (R t) x ^ 2 := by
  have htT : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  let S := scalarTrace (g t) (R t) x
  have hunit : ∀ v : TangentSpace I x, (g t).inner x v v = 1 →
      0 ≤ LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
      LinearMap.trace ℝ E (((R t x).flip v).flip v) ≤ S / (3 * κ) := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    refine ⟨(hpos t htT x v hv0).le, ?_⟩
    apply (le_div_iff₀ (by positivity : 0 < 3 * κ)).mpr
    have h := (scalarTrace_compare_unit (g t) (R t) hdim x (hpinch t htT x) v hv).1
    dsimp [S]
    nlinarith
  obtain ⟨d, hd, hbound⟩ := F.scalar_maximum hT hdim hev ht x hx (S / (3 * κ)) (by
    intro v w hv hw
    have hv' := hunit v hv
    have hw' := hunit w hw
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  refine ⟨d, hd, hbound.trans ?_⟩
  have heq : (2 / 3 : ℝ) * S ^ 2 + 18 * (S / (3 * κ)) ^ 2 =
      ((2 / 3 : ℝ) + 2 / κ ^ 2) * S ^ 2 := by field_simp; ring
  exact heq.le

/-- The continuation obstruction forces scalar maxima to diverge on every sufficiently
late time slice, with no assumption on the spatial minimum. -/
theorem FlowGeometry.scalar_maxima_large
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) :
    ∀ B : ℝ, ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀,
      (∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x₀) →
      B ≤ scalarTrace (g t) (R t) x₀ := by
  have hSpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < scalarTrace (g t) (R t) x :=
    fun t ht x => scalarTrace_pos (g t) (R t) (by omega) (hpos t ht) x
  have hC : 0 < (2 / 3 : ℝ) + 2 / κ ^ 2 := by positivity
  apply scalar_maxima_eventually_large (fun t x => scalarTrace (g t) (R t) x) hT hC
  intro t ht x₀ hx₀
  exact scalar_maximum_lower_rate _ hC (F.scalar_smooth hT).continuousOn hSpos
    (fun s hs x hx => F.scalar_maximum_quadratic hT hdim hev hκ hpos hpinch hs x hx)
    (scalarTrace_unbounded g R hdim hκ hpos hpinch hblow) ht x₀ hx₀

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
