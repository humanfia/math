import Submission.Obl.constant_curvature_sphere.Curvature

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The locality of a connection lets its global smoothness act on locally smooth sections. -/
theorem contMDiffOn_cov {Y : ∀ x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hY : ContMDiffOn I I.tangent ∞ (T% Y) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (cov Y x)) U := by
  intro x hx
  obtain ⟨Z, hZ, he⟩ := exists_contMDiff_section_eventuallyEq hU hx hY
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiff_cov cov hZ x).congr_of_eventuallyEq
  filter_upwards [(Filter.EventuallyEq.eventuallyEq_nhds he), hU.mem_nhds hx] with y hey hy
  congr 1
  exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hZ y).mdifferentiableAt (by simp)) univ_mem (Filter.EventuallyEq.symm hey)

/-- The covariant derivative of fields smooth on an open set is smooth there. -/
theorem contMDiffOn_cov_apply {X Y : ∀ x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U) :
    ContMDiffOn I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (cov Y x (X x))) U :=
  (contMDiffOn_cov cov hU hY).clm_bundle_apply hX

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Covariant differentiation preserves equality of germs for locally smooth fields. -/
theorem cov_apply_congr_germ_on {X X' Y Y' : ∀ x : M, TangentSpace I x}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hY' : ContMDiffOn I I.tangent ∞ (T% Y') U)
    (hXe : ∀ᶠ y in 𝓝 x, X y = X' y) (hYe : ∀ᶠ y in 𝓝 x, Y y = Y' y) :
    ∀ᶠ y in 𝓝 x, cov Y y (X y) = cov Y' y (X' y) := by
  filter_upwards [hXe, (Filter.EventuallyEq.eventuallyEq_nhds hYe), hU.mem_nhds hx] with y hyX hyY hy
  rw [hyX]
  congr 1
  exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hY'.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) univ_mem hyY

/-- Curvature respects equality of germs of fields smooth on an open set. -/
theorem curv_congr_germ_on {X X' Y Y' Z Z' : ∀ x : M, TangentSpace I x}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hX' : ContMDiffOn I I.tangent ∞ (T% X') U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hY' : ContMDiffOn I I.tangent ∞ (T% Y') U)
    (hZ : ContMDiffOn I I.tangent ∞ (T% Z) U)
    (hZ' : ContMDiffOn I I.tangent ∞ (T% Z') U)
    (hXe : ∀ᶠ y in 𝓝 x, X y = X' y)
    (hYe : ∀ᶠ y in 𝓝 x, Y y = Y' y)
    (hZe : ∀ᶠ y in 𝓝 x, Z y = Z' y) :
    curv cov X Y Z x = curv cov X' Y' Z' x := by
  have hc {P Q : ∀ y : M, TangentSpace I y}
      (hP : ContMDiffOn I I.tangent ∞ (T% P) U)
      (hQ : ContMDiffOn I I.tangent ∞ (T% Q) U)
      (he : ∀ᶠ y in 𝓝 x, P y = Q y) : cov P x = cov Q x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hP.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hQ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem he
  have hYZ := hc (contMDiffOn_cov_apply cov hU hY hZ)
    (contMDiffOn_cov_apply cov hU hY' hZ')
    (cov_apply_congr_germ_on cov hU hx hZ hZ' hYe hZe)
  have hXZ := hc (contMDiffOn_cov_apply cov hU hX hZ)
    (contMDiffOn_cov_apply cov hU hX' hZ')
    (cov_apply_congr_germ_on cov hU hx hZ hZ' hXe hZe)
  unfold curv
  rw [hYZ, hXZ, hc hZ hZ' hZe, hXe.self_of_nhds, hYe.self_of_nhds,
    Filter.EventuallyEq.mlieBracket_vectorField_eq hXe hYe]

end Submission.Obl.constant_curvature_sphere
