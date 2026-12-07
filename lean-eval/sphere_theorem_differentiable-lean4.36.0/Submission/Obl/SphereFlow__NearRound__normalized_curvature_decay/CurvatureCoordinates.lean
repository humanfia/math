import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientCoordinates

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

namespace GradFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {n : ℕ}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Evaluation of the curvature tensor in the local smooth algebra. -/
theorem riemRing_apply (b : Module.Basis (Fin n) ℝ E)
    (hF : FlowHyp T g c R) (x₀ : M) (p : domO I T x₀) (i j k l : Fin n) :
    ((riemLow (fun a => ⇑(dS b x₀ a)) (gRing b hF x₀) (pRing b hF x₀) i j k l :
        smoothAlg (domO I T x₀)) : domO I T x₀ → ℝ) p =
      riemLow (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j k l p := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (gco b g x₀ i j) (domO I T x₀) :=
    fun i j => (gco_contDiffOn_T b hF x₀ i j).mono (domO_subset x₀)
  have hdet : ∀ p ∈ domO I T x₀, (Matrix.of fun a c => gco b g x₀ a c p).det ≠ 0 :=
    fun _ hp => det_ne_zero_of_mem b g x₀ hp.2
  have hv : (smoothAlg (domO I T x₀)).val
        (riemLow (fun a => ⇑(dDer (isOpen_domO x₀) ((0 : ℝ), b a))) (gLoc hG)
          (PLoc hG hdet) i j k l) =
      resU (domO I T x₀)
        (riemLow (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j k l) := by
    unfold DcoT
    rw [riemLow_map _ _ (fun a => dU (domO I T x₀) ((0 : ℝ), b a))
      (fun _ _ => val_dDer (isOpen_domO x₀) _ _),
      riemLow_map _ _ (fun a => dU (domO I T x₀) ((0 : ℝ), b a))
        (fun _ z => resU_pd (isOpen_domO x₀) (domO_subset x₀) _ z)]
    rfl
  exact congrFun hv p

/-- The local-algebra curvature equals the geometric curvature in the coordinate frame. -/
theorem riemRing_frame (b : Module.Basis (Fin n) ℝ E)
    (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x : M} (hx : x ∈ (chartAt H x₀).source) (i j k l : Fin n) :
    evAt (domO I T x₀)
      ⟨(t, extChartAt I x₀ x), ht, (extChartAt I x₀).map_source (by simpa using hx)⟩
        (riemLow (fun a => ⇑(dS b x₀ a)) (gRing b hF x₀) (pRing b hF x₀) i j k l) =
      (g t).inner x
        (R t x (frameMap I x₀ x (b i)) (frameMap I x₀ x (b j)) (frameMap I x₀ x (b k)))
        (frameMap I x₀ x (b l)) := by
  have ht' : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  obtain ⟨hcs, htor, hmet, hR, -⟩ := hF.flow t ht'
  have hslice := slice_contMDiff g (Ico 0 T) hF.smooth ht'
  have hy : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hx)
  rw [evAt_apply, riemRing_apply]
  rw [coord_riemLow (g t) hslice (c t) hcs htor hmet (R t) hR b x₀ x hx i j k l]
  exact (riemLow_slice_D (uniqueDiffOn_Ico 0 T) (isOpen_extChartAt_target x₀) b
    (gco_contDiffOn_T b hF x₀) ht' hy i j k l).symm

end GradFlow
end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
