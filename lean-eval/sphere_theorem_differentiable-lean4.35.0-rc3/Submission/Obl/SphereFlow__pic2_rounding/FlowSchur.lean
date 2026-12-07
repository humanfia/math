import Submission.Obl.SphereFlow__pic2_rounding.AlternatingTensor
import Submission.Obl.SphereFlow__pic2_rounding.FlowTensors
import Submission.Obl.SphereFlow__pic2_rounding.TensorNorm

/-! Quantitative Schur on a Ricci-flow slice using the accepted intrinsic jets. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Shi.Flow T g c R)

/-- The Hessian bound is the accepted flow norm bound. No auxiliary tensor
representation or derivative hypotheses remain. -/
theorem flow_schur_gradient_bound (hn : 3 ≤ Module.finrank ℝ E)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {a B : ℝ} (hB : 0 ≤ B)
    (hnear : ∀ x : M, ∃ q : ℝ, ∀ X : Fin 4 → Fields I M,
      (∀ i, (g t).inner x (X i x) (X i x) = 1) →
      |(g t).inner x (R t x (X 0 x) (X 1 x) (X 3 x)) (X 2 x) -
        q * ((g t).inner x (X 0 x) (X 2 x) * (g t).inner x (X 1 x) (X 3 x) -
          (g t).inner x (X 0 x) (X 3 x) * (g t).inner x (X 1 x) (X 2 x))| ≤ a)
    (hHess : ∀ x : M, Shi.uI b hF 2 t x ≤ B ^ 2)
    (κ : Scalars I M)
    (htrace : ∀ (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M),
      (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, (g t).inner x (R t x (e i x) (e j x) (e j x)) (e i x))
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1) :
    |mvfderiv I κ x v| ≤ 56 * Real.sqrt (a * B) := by
  letI := Bundle.RiemannianBundle.mk (g t)
  letI : (c t).ContMDiffCovariantDerivative ∞ := hF.cs t ⟨ht.1.le, ht.2⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, slice_contMDiff g (Ico 0 T) hF.sm ⟨ht.1.le, ht.2⟩, fun _ _ _ => rfl⟩
  have hcurv (X Y Z W : Fields I M) (y : M) :
      (g t).inner y (R t y (X y) (Y y) (Z y)) (W y) = rm (c t) X Y Z W y := by
    rw [hF.curv t ⟨ht.1.le, ht.2⟩ X Y Z X.contMDiff Y.contMDiff Z.contMDiff y]
    rw [rm_apply, curvatureForm_apply, curvature_eq (c t) (hF.tor t ⟨ht.1.le, ht.2⟩)]
    rfl
  have hR (X : Fin 4 → Fields I M) :
      (flowCurvatureTensor b hF ht).eval X = rm (c t) (X 0) (X 1) (X 3) (X 2) := by
    ext y
    rw [flowCurvatureTensor_eval, hcurv]
  have hnear' : ∀ y : M, ∃ q : ℝ, ∀ X : Fin 4 → Fields I M, UnitFields X y →
      |(flowCurvatureTensor b hF ht).eval X y - q * roundEvaluation X y| ≤ a := by
    intro y
    obtain ⟨q, hq⟩ := hnear y
    refine ⟨q, fun X hX => ?_⟩
    rw [flowCurvatureTensor_eval]
    apply hq
    intro i
    change inner ℝ (X i y) (X i y) = 1
    rw [real_inner_self_eq_norm_sq, hX i, one_pow]
  have hDD : ∀ X : Fin 6 → Fields I M, ∀ y, UnitFields X y →
      |(flowCurvatureDDTensor b hF ht).eval X y| ≤ B := by
    intro X y hX
    let σ := tensorLiftPerm (tensorLiftPerm curvatureSlotSwap)
    change |Shi.Intr.Sml b hF 2 t y (fun i => X (σ i) y)| ≤ B
    exact (intrinsic_jet_unit_bound b hF ht 2 y (fun i => X (σ i) y)
      (fun i => hX (σ i))).trans ((Real.sqrt_le_sqrt (hHess y)).trans_eq (Real.sqrt_sq hB))
  have htrace' (e : Fin (Module.finrank ℝ E) → Fields I M) (y : M)
      (he : ∀ i j, inner ℝ (e i y) (e j y) = if i = j then 1 else 0) :
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ y =
        ∑ i, ∑ j, rm (c t) (e i) (e j) (e j) (e i) y := by
    simpa only [hcurv] using htrace e y he
  have hv' : ‖v‖ = 1 := by
    have hv'' : inner ℝ v v = 1 := hv
    rw [real_inner_self_eq_norm_sq] at hv''
    nlinarith [norm_nonneg v]
  exact schur_gradient_of_curvature_jet_bounds (c t) hn (hF.tor t ⟨ht.1.le, ht.2⟩)
    (hF.met t ⟨ht.1.le, ht.2⟩)
    (flowCurvatureTensor b hF ht) (flowCurvatureDTensor b hF ht) (flowCurvatureDDTensor b hF ht)
    (flowCurvatureTensor_isDerivative b hF ht) (flowCurvatureDTensor_isDerivative b hF ht)
    hR hB hnear' hDD κ htrace' x v hv'

end Submission.Obl.SphereFlow__pic2_rounding
