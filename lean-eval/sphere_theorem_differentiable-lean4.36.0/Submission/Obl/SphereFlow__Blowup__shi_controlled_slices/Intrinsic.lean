import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.ShiBound

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi Shi.Intr

section BasisIndependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b b' : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

/-- The covariant curvature tensors are independent of the coordinate basis. -/
theorem tensor_basis_independent {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) :
    ∀ (x₀ y : M), y ∈ (chartAt H x₀).source →
      ∀ v : Fin (m + 4) → TangentSpace I y,
        Tc b hF x₀ m t y v = Tc b' hF x₀ m t y v := by
  induction m with
  | zero =>
    intro x₀ y hy v
    rw [Tc_zero b hF x₀ ht hy, Tc_zero b' hF x₀ ht hy]
  | succ m ih =>
    intro x₀ y hy v
    choose W hW hWy using fun l : Fin (m + 4) =>
      Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (v l.succ)
    have hv : v = Fin.cons (v 0) (fun l => W l y) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ, hWy]
    rw [hv, step b hF x₀ ht hy m W hW (v 0), step b' hF x₀ ht hy m W hW (v 0)]
    congr 1
    · have heq : (fun y' => Tc b hF x₀ m t y' (fun l => W l y')) =ᶠ[𝓝 y]
          (fun y' => Tc b' hF x₀ m t y' (fun l => W l y')) := by
        filter_upwards [(chartAt H x₀).open_source.mem_nhds hy] with y' hy'
        exact ih x₀ y' hy' _
      simp only [mvfderiv]
      rw [heq.mfderiv_eq]
      rfl
    · exact Finset.sum_congr rfl fun l _ => ih x₀ y hy _

/-- The reconstructed multilinear tensor is independent of the coordinate basis. -/
theorem multilinear_basis_independent {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) (q : M) :
    Sml b hF m t q = Sml b' hF m t q := by
  ext v
  exact tensor_basis_independent b b' hF ht m q q (mem_chart_source H q) v

/-- Changing coordinates does not change the squared curvature derivative norm. -/
theorem norm_basis_independent {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) (q : M) :
    uI b hF m t q = uI b' hF m t q := by
  rw [uI_chart b hF q q (mem_chart_source H q) ht m,
    uI_chart b' hF q q (mem_chart_source H q) ht m,
    chart_inner_eq b hF q (mem_chart_source H q) ht m,
    chart_inner_eq b' hF q (mem_chart_source H q) ht m,
    multilinear_basis_independent b b' hF ht m q]
  exact inner_basis_indep _ (fun v w => (g t).symm q v w)
    (fun v hv => (g t).pos q v hv) (Sml b' hF m t q) _ _

end BasisIndependence

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
