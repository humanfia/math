import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCompatibilityJets
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalArrayCalculus

/-! Transfer bounds on local connection arrays to the actual Christoffel coefficient function. -/

open Bundle Set Filter Finset
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))


noncomputable def christoffelArrayUnflatten :
    (Fin n × (Fin n × Fin n) → ℝ) →L[ℝ] (Fin n → Fin n → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f k i j => f (i,(k,j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable def chartGammaSection (x : M) :
    Fin n × (Fin n × Fin n) → LocAlg.smoothAlg (flowChartOpen (I := I) T x) :=
  fun p => chartGammaLocal b T g hsm x p.2.1 p.1 p.2.2

lemma chartGammaArray_eq_local (x : M) {p : ℝ × E}
    (hp : p ∈ flowChartOpen (I := I) T x) :
    chartGammaArray b T g x p.1 p.2 =
      christoffelArrayUnflatten (localArray (chartGammaSection b T g hsm x) p) := by
  funext k i j
  change _ = localArray (chartGammaSection b T g hsm x) p (i,(k,j))
  rw [localArray_eval _ ⟨p,hp⟩]
  exact (congrFun (val_chartGammaLocal b T g hsm x k i j) ⟨p,hp⟩).symm

lemma bounded_chartGammaArray_of_local (hT : 0 < T) (x : M)
    {K : Set E} (hKU : K ⊆ (extChartAt I x).target)
    (hΓ : ∀ m, EndpointJet.Bounded T K (fun t z => iteratedFDeriv ℝ m
      (fun y => localArray (chartGammaSection b T g hsm x) (t,y)) z)) :
    ∀ m, EndpointJet.Bounded T K (fun t z => iteratedFDeriv ℝ m (chartGammaArray b T g x t) z) := by
  have hU := isOpen_extChartAt_target (I := I) x
  have hc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞
      (fun y => localArray (chartGammaSection b T g hsm x) (t,y)) (extChartAt I x).target := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact (localArray_contDiffOn (chartGammaSection b T g hsm x)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht,hz⟩)
  intro m
  have hb := (hΓ m).linear_jets (christoffelArrayUnflatten (n := n)) hU hKU hc m
  apply hb.of_le
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht z hz
  have he : chartGammaArray b T g x t =ᶠ[𝓝 z]
      (fun y => christoffelArrayUnflatten (localArray (chartGammaSection b T g hsm x) (t,y))) := by
    filter_upwards [hU.mem_nhds (hKU hz)] with y hy
    exact chartGammaArray_eq_local b T g hsm x (p := (t,y)) ⟨ht,hy⟩
  rw [(he.iteratedFDeriv ℝ m).self_of_nhds]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
