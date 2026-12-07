import Submission.Obl.SphereFlow__pic2_rounding.TensorProducts
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Intrinsic

/-! The accepted intrinsic curvature jets as smooth covariant tensors. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Shi Shi.Intr LocAlg

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Package a fiberwise multilinear form whose evaluations on smooth fields
are smooth. -/
noncomputable def SmoothTensor.ofPointwise {k : ℕ}
    (Φ : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I x) ℝ)
    (hΦ : ∀ X : Fin k → Fields I M,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Φ x (fun i => X i x))) :
    SmoothTensor (I := I) (M := M) k where
  eval :=
    { toFun := fun X => ⟨fun x => Φ x (fun i => X i x), hΦ X⟩
      map_update_add' := by
        classical
        intro _ X i U V
        ext x
        have he (W : Fields I M) :
            (fun j => Function.update X i W j x) =
              Function.update (fun j => X j x) i (W x) := by
          funext j
          by_cases h : j = i <;> simp [h]
        change Φ x (fun j => Function.update X i (U + V) j x) =
          Φ x (fun j => Function.update X i U j x) +
            Φ x (fun j => Function.update X i V j x)
        simp only [he, ContMDiffSection.coe_add, Pi.add_apply, MultilinearMap.map_update_add]
      map_update_smul' := by
        classical
        intro _ X i a U
        ext x
        have he (W : Fields I M) :
            (fun j => Function.update X i W j x) =
              Function.update (fun j => X j x) i (W x) := by
          funext j
          by_cases h : j = i <;> simp [h]
        change Φ x (fun j => Function.update X i (a • U) j x) =
          a • Φ x (fun j => Function.update X i U j x)
        simp only [he, ContMDiffSection.coe_smul, Pi.smul_apply, MultilinearMap.map_update_smul, RingHom.id_apply] }
  tensorial := by
    intro x X Y h
    change Φ x (fun i => X i x) = Φ x (fun i => Y i x)
    rw [funext h]

variable [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Shi.Flow T g c R)

theorem intrinsic_curvature_jet_smooth {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ)
    (X : Fin (m + 4) → Fields I M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Sml b hF m t x (fun i => X i x)) := by
  classical
  intro x
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hz : (t, extChartAt I x x) ∈ Vc I T x :=
    ⟨ht, (extChartAt I x).map_source (by simp)⟩
  have hcoeff (J : Fin (m + 4) → Fin n) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y => sval b hF x m J t (extChartAt I x y)) x := by
    have hc : ContDiffAt ℝ ∞
        (extU (Vc I T x) ((chartData b hF x).N m J).1) (t, extChartAt I x x) :=
      (mem_smoothAlg.mp ((chartData b hF x).N m J).2).contDiffAt
        ((isOpen_Vc x).mem_nhds hz)
    exact hc.contMDiffAt.comp x (contMDiffAt_const.prodMk_space
      (contMDiffAt_extChartAt' hx))
  have hcoord (i : Fin (m + 4)) (j : Fin n) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => b.repr (kap I x y (X i y)) j) x := by
    let f := LinearMap.toContinuousLinearMap (b.coord j)
    exact f.contMDiff.contMDiffAt.comp x (coordF_contMDiffAt hx ((X i).contMDiff x))
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => Tc b hF x m t y (fun i => X i y)) x := by
    simp only [Tc, mlin_apply]
    apply ContMDiffAt.sum
    intro J _
    exact (hcoeff J).mul (ContMDiffAt.prod (fun i _ => hcoord i (J i)))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds hx] with y hy
  exact (chart_indep b hF ht m x y hy (fun i => X i y)).symm

/-- The spatial curvature jet of a Ricci-flow time slice. -/
noncomputable def flowJetTensor {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) :
    SmoothTensor (I := I) (M := M) (m + 4) :=
  SmoothTensor.ofPointwise (Sml b hF m t) (intrinsic_curvature_jet_smooth b hF ht m)

theorem flowJetTensor_eval {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ)
    (X : Fin (m + 4) → Fields I M) (x : M) :
    (flowJetTensor b hF ht m).eval X x = Sml b hF m t x (fun i => X i x) := rfl

/-- Consecutive intrinsic jets satisfy the genuine covariant Leibniz rule. -/
theorem flowJetTensor_isDerivative {t : ℝ} (ht : t ∈ Ioo 0 T)
    [(c t).ContMDiffCovariantDerivative ∞] (m : ℕ) :
    (flowJetTensor b hF ht m).IsDerivative (c t) (flowJetTensor b hF ht (m + 1)) := by
  classical
  intro A X x
  have he : (fun y => Sml b hF m t y (fun i => X i y)) =ᶠ[𝓝 x]
      (fun y => Tc b hF x m t y (fun i => X i y)) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    exact (chart_indep b hF ht m x y hy (fun i => X i y)).symm
  have hd : mvfderiv I (fun y => Sml b hF m t y (fun i => X i y)) x =
      mvfderiv I (fun y => Tc b hF x m t y (fun i => X i y)) x := by
    simp only [mvfderiv]
    rw [he.mfderiv_eq]
    rfl
  change mvfderiv I (fun y => Sml b hF m t y (fun i => X i y)) x (A x) = _
  rw [hd]
  simp only [flowJetTensor_eval]
  have hc : (fun i => (Fin.cons A X : Fin (m + 5) → Fields I M) i x) =
      Fin.cons (A x) (fun i => X i x) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  have hu (i : Fin (m + 4)) :
      (fun j => Function.update X i (nabla (c t) A (X i)) j x) =
        Function.update (fun j => X j x) i ((c t) (X i) x (A x)) := by
    funext j
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne h]
  rw [hc]
  simp_rw [hu]
  exact (eq_sub_iff_add_eq.mp
    (step b hF x ht (mem_chart_source H x) m (fun i => X i)
      (fun i => (X i).contMDiff) (A x))).symm

/-- Convert the last two slots from the intrinsic jet convention to `Rᵢⱼₖₗ`. -/
def curvatureSlotSwap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

noncomputable def flowCurvatureTensor {t : ℝ} (ht : t ∈ Ioo 0 T) :
    SmoothTensor (I := I) (M := M) 4 :=
  (flowJetTensor b hF ht 0).reindex curvatureSlotSwap

noncomputable def flowCurvatureDTensor {t : ℝ} (ht : t ∈ Ioo 0 T) :
    SmoothTensor (I := I) (M := M) 5 :=
  (flowJetTensor b hF ht 1).reindex (tensorLiftPerm curvatureSlotSwap)

noncomputable def flowCurvatureDDTensor {t : ℝ} (ht : t ∈ Ioo 0 T) :
    SmoothTensor (I := I) (M := M) 6 :=
  (flowJetTensor b hF ht 2).reindex (tensorLiftPerm (tensorLiftPerm curvatureSlotSwap))

theorem flowCurvatureTensor_isDerivative {t : ℝ} (ht : t ∈ Ioo 0 T)
    [(c t).ContMDiffCovariantDerivative ∞] :
    (flowCurvatureTensor b hF ht).IsDerivative (c t) (flowCurvatureDTensor b hF ht) :=
  tensor_reindex_derivative (c t) _ _ (flowJetTensor_isDerivative b hF ht 0) _

theorem flowCurvatureDTensor_isDerivative {t : ℝ} (ht : t ∈ Ioo 0 T)
    [(c t).ContMDiffCovariantDerivative ∞] :
    (flowCurvatureDTensor b hF ht).IsDerivative (c t) (flowCurvatureDDTensor b hF ht) :=
  tensor_reindex_derivative (c t) _ _ (flowJetTensor_isDerivative b hF ht 1) _

theorem flowCurvatureTensor_eval {t : ℝ} (ht : t ∈ Ioo 0 T)
    (X : Fin 4 → Fields I M) (x : M) :
    (flowCurvatureTensor b hF ht).eval X x =
      (g t).inner x (R t x (X 0 x) (X 1 x) (X 3 x)) (X 2 x) := by
  change Tc b hF x 0 t x (fun i => X (curvatureSlotSwap i) x) = _
  rw [Tc_zero b hF x ht (mem_chart_source H x)]
  change (g t).inner x
    (R t x (X (curvatureSlotSwap 0) x) (X (curvatureSlotSwap 1) x)
      (X (curvatureSlotSwap 2) x)) (X (curvatureSlotSwap 3) x) = _
  norm_num [curvatureSlotSwap, Equiv.swap_apply_def]

end Submission.Obl.SphereFlow__pic2_rounding
