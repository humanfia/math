import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.InitialFramePinching
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PinchingFlow
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FlowRescale

open Set Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow
open Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge
open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__PIC2__curvature_compact
open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Alg)
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (dot form)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem classical_flow_tests {T : ℝ}
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hF : Flow I M (T : WithTop ℝ) g D R) :
    MetricTests g (Ico 0 T) ∧ ConnectionTests g D (Ico 0 T) ∧ RicciTests g D (Ico 0 T) := by
  have hg := hF.1
  have hD := hF.2
  simp only [WithTop.coe_lt_coe] at hg hD
  refine ⟨fun X Y hX hY => metric_pairing_smooth g (Ico 0 T) hg X Y hX hY,
    fun t ht => ⟨(hD t ht).2.1, (hD t ht).2.2.1⟩, ?_⟩
  intro t ht X Y hX hY e he x hframe
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, metric_slice_smooth g (Ico 0 T) hg ht, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ := (hD t ht).1
  have hsym := tensor_inner_mixed_symm (D t) (hD t ht).2.1 (hD t ht).2.2.1
    (R t) (hD t ht).2.2.2.1 x
  have hd := mixed_derivative (V := TangentSpace I x) (fun s => (g s).inner x)
    (fun s => (g s).symm x) (R t x) (fun i => e i x) hframe
    (fun i => hsym (e i x)) (Ico 0 T) t ((hD t ht).2.2.2.2 x) (X x) (Y x)
  convert hd using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x) =
    (g t).inner x (R t x (e i x) (X x) (Y x)) (e i x)
  rw [(hD t ht).2.2.2.1 (e i) X Y (he i) hX hY x]

theorem classical_initial_curvature_eq {T : ℝ} (hT : 0 < T)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hF : Flow I M (T : WithTop ℝ) g D R)
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hA : A.ContMDiffCovariantDerivative ∞) (htor : A.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g 0)) A)
    (X Y Z : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)))
    (hZ : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x))) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv (D 0) X Y Z x =
      LeanEval.Geometry.SphereTheorem.curv A X Y Z x := by
  have hg := hF.1
  have hD := hF.2
  simp only [WithTop.coe_lt_coe] at hg hD
  have ht₀ : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g 0).inner, metric_slice_smooth g (Ico 0 T) hg ht₀, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (D 0) ∞ := (hD 0 ht₀).1
  let : A.ContMDiffCovariantDerivative ∞ := hA
  exact Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive.curv_eq_of_leviCivita
    (D 0) A (Submission.Seed.SphereBridge.isLeviCivitaConnection (D 0)
      (hD 0 ht₀).2.1 (hD 0 ht₀).2.2.1)
    (Submission.Seed.SphereBridge.isLeviCivitaConnection A htor hmet)
    ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ x

/-- Every finite classical flow whose initial sectional curvatures meet the
algebraic tolerance obeys the quantitative power-pinching estimate. -/
theorem classical_flow_powerPinching (hn : 3 ≤ Module.finrank ℝ E) {η ε T : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hsmall : 10 * (Module.finrank ℝ E : ℝ) ^ 6 * ε < 1)
    (hcapture : ∀ R : CurvatureArray (Module.finrank ℝ E), Alg R →
      (∀ u v : Fin (Module.finrank ℝ E) → ℝ, dot u u = 1 → dot v v = 1 → dot u v = 0 →
        |form R u v u v - 1| ≤ η) → R ∈ powerPinchingSet (Module.finrank ℝ E) ε)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hF : Flow I M (T : WithTop ℝ) g D R)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, (g 0).inner x (X x) (X x) = 1 → (g 0).inner x (Y x) (Y x) = 1 →
      (g 0).inner x (X x) (Y x) = 0 →
      |(g 0).inner x (LeanEval.Geometry.SphereTheorem.curv (D 0) X Y Y x) (X x) - 1| ≤ η) :
    ∀ t ∈ Ico 0 T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      frameCurvatureArray (g t) (D t) X x ∈ powerPinchingSet (Module.finrank ℝ E) ε := by
  have htests := classical_flow_tests g D R hF
  apply powerPinching_preserved_by_flow hn hε hsmall g D T htests.1 htests.2.1 htests.2.2
  intro X hX x hframe
  have hg := hF.1
  have hD := hF.2
  simp only [WithTop.coe_lt_coe] at hg hD
  have ht₀ : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g 0).inner, metric_slice_smooth g (Ico 0 T) hg ht₀, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (D 0) ∞ := (hD 0 ht₀).1
  let Xb : Fin (Module.finrank ℝ E) → Fields I M := fun i => ⟨X i, hX i⟩
  have hb : frameTensor (D 0) Xb x ∈ powerPinchingSet (Module.finrank ℝ E) ε := by
    apply initial_frame_mem_powerPinching (D 0) hcapture (hD 0 ht₀).2.1 (hD 0 ht₀).2.2.1
    · intro U V y hu hv huv
      exact hsec U V U.contMDiff V.contMDiff y hu hv huv
    · exact hframe
  have heq : frameCurvatureArray (g 0) (D 0) X x = frameTensor (D 0) Xb x := by
    funext i j k l
    simp only [frameTensor, curvatureForm_apply, curvature_eq (D 0) (hD 0 ht₀).2.1]
    rfl
  exact heq.symm ▸ hb

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
