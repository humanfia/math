import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Frame
import Submission.Obl.constant_curvature_sphere.WeakMetric
import Submission.Obl.SphereFlow__connection_regularity.Koszul

/-! # A pair of global smooth fields orthonormal near a given point -/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
private theorem normalized_square (B : E →L[ℝ] E →L[ℝ] ℝ) {v : E}
    (hv : 0 < B v v) :
    B ((Real.sqrt (B v v))⁻¹ • v) ((Real.sqrt (B v v))⁻¹ • v) = 1 := by
  have hs : Real.sqrt (B v v) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hss := Real.sq_sqrt hv.le
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  nlinarith

/-- Gram-Schmidt, followed by extension of germs, gives global smooth fields
which are orthonormal throughout a neighbourhood of the chosen point. -/
theorem exists_smooth_orthonormal_pair_near
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : M) :
    ∃ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) ∧ ContMDiff I I.tangent ∞ (T% Y) ∧
      ∀ᶠ x in 𝓝 x₀,
        g.inner x (X x) (X x) = 1 ∧ g.inner x (Y x) (Y x) = 1 ∧
        g.inner x (X x) (Y x) = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  obtain ⟨X, Y, hX, hY, hXX, hYY, hXY⟩ :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.exists_orthonormal_pair
      g hdim x₀
  let p : M → ℝ := fun x => g.inner x (X x) (X x)
  let c : M → ℝ := fun x => g.inner x (X x) (Y x)
  have hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p := by
    intro x
    exact Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_inner_vectorField
      (hX x) (hX x)
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ c := by
    intro x
    exact Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_inner_vectorField
      (hX x) (hY x)
  have hp₀ : p x₀ = 1 := hXX
  have hc₀ : c x₀ = 0 := hXY
  let Z : (x : M) → TangentSpace I x := fun x => Y x - (c x / p x) • X x
  have hZ : ContMDiffOn I I.tangent ∞ (T% Z) {x : M | 0 < p x} := by
    intro x hx
    exact ((hY x).sub_section
      (((hc x).div₀ (hp x) (ne_of_gt hx)).smul_section (hX x))).contMDiffWithinAt
  have hUp : IsOpen {x : M | 0 < p x} := isOpen_lt continuous_const hp.continuous
  have hxUp : x₀ ∈ {x : M | 0 < p x} := by simpa only [mem_ofPred_eq, hp₀] using zero_lt_one
  let q : M → ℝ := fun x => g.inner x (Z x) (Z x)
  have hq : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q {x : M | 0 < p x} := by
    intro x hx
    have hZ' := hZ.contMDiffAt (hUp.mem_nhds hx)
    exact (Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_inner_vectorField
      hZ' hZ').contMDiffWithinAt
  have hZ₀ : Z x₀ = Y x₀ := by simp [Z, hc₀]
  have hq₀ : q x₀ = 1 := by change g.inner x₀ (Z x₀) (Z x₀) = 1; rw [hZ₀, hYY]
  have hqn : {x : M | 0 < q x} ∈ 𝓝 x₀ :=
    (hq.contMDiffAt (hUp.mem_nhds hxUp)).continuousAt.preimage_mem_nhds
      ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by simpa only [mem_Ioi, hq₀] using (zero_lt_one : (0 : ℝ) < 1)))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem (hUp.mem_nhds hxUp) hqn)
  have hpos (x : M) (hx : x ∈ U) : 0 < p x ∧ 0 < q x := hUsub hx
  let Xn : (x : M) → TangentSpace I x := fun x => (Real.sqrt (p x))⁻¹ • X x
  let Yn : (x : M) → TangentSpace I x := fun x => (Real.sqrt (q x))⁻¹ • Z x
  have hXn : ContMDiffOn I I.tangent ∞ (T% Xn) U := by
    intro x hx
    have hp' := (Real.contDiffAt_sqrt (ne_of_gt (hpos x hx).1)).comp_contMDiffAt (hp x)
    exact ((hp'.inv₀ (Real.sqrt_pos.mpr (hpos x hx).1).ne').smul_section
      (hX x)).contMDiffWithinAt
  have hYn : ContMDiffOn I I.tangent ∞ (T% Yn) U := by
    intro x hx
    have hZ' := hZ.contMDiffAt (hUp.mem_nhds (hpos x hx).1)
    have hq' := hq.contMDiffAt (hUp.mem_nhds (hpos x hx).1)
    have hsq := (Real.contDiffAt_sqrt (ne_of_gt (hpos x hx).2)).comp_contMDiffAt hq'
    exact ((hsq.inv₀ (Real.sqrt_pos.mpr (hpos x hx).2).ne').smul_section hZ').contMDiffWithinAt
  obtain ⟨X', hX', heX⟩ :=
    Submission.Obl.constant_curvature_sphere.exists_contMDiff_section_eventuallyEq hU hxU hXn
  obtain ⟨Y', hY', heY⟩ :=
    Submission.Obl.constant_curvature_sphere.exists_contMDiff_section_eventuallyEq hU hxU hYn
  refine ⟨X', Y', hX', hY', ?_⟩
  filter_upwards [heX, heY, hU.mem_nhds hxU] with x hxX hxY hx
  rw [hxX, hxY]
  refine ⟨normalized_square (g.inner x) (hpos x hx).1,
    normalized_square (g.inner x) (hpos x hx).2, ?_⟩
  change g.inner x ((Real.sqrt (p x))⁻¹ • X x) ((Real.sqrt (q x))⁻¹ • Z x) = 0
  have hz : g.inner x (X x) (Z x) = 0 := by
    simp only [Z, map_sub, map_smul, smul_eq_mul]
    change c x - (c x / p x) * p x = 0
    rw [div_mul_cancel₀ _ (ne_of_gt (hpos x hx).1), sub_self]
  simp only [map_smul, smul_apply, smul_eq_mul, hz, mul_zero]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
