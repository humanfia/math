-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/ExteriorForm.lean.
import Submission.Lib.FramedMonopole
import Submission.Lib.GaugePatching.ExactGauge
import Submission.Lib.ReebFlow.Contact

/-! # Exterior derivatives of smooth one-forms in a global frame -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Tensor product of two smooth covectors as a smooth bilinear form. -/
def covectorTensor (P Q : OneForm I (M := M)) : TwoForm I (M := M) := by
  refine ⟨fun x => (P x).smulRight (Q x), fun x => (Bundle.contMDiffAt_section_iff x).mpr ?_⟩
  let coord (A : OneForm I (M := M)) (y : M) := ContinuousLinearMap.inCoordinates E (TangentSpace I)
    ℝ (Bundle.Trivial M ℝ) x y x y (A y)
  have hc (A : OneForm I (M := M)) : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (coord A) x :=
    (Bundle.contMDiffAt_section_iff x).mp (A.contMDiff x)
  let L (v : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) := v.1.smulRight v.2
  have hL : ContDiff ℝ ∞ L := contDiff_fst.smulRight contDiff_snd
  have ht := (hL.contMDiff (coord P x, coord Q x)).comp x ((hc P).prodMk_space (hc Q))
  refine ht.congr_of_eventuallyEq ?_
  let e := trivializationAt E (TangentSpace I) x
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext v w
  change ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
    (fun z : M => TangentSpace I z →L[ℝ] ℝ) x y x y ((P y).smulRight (Q y)) v w =
      L (coord P y, coord Q y) v w
  have htriv : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) x).baseSet := by simp
  rw [inCoordinates_apply_eq₂ hy hy htriv]
  change y ∈ (trivializationAt E (TangentSpace I) x).baseSet at hy
  simp [L, coord, ContinuousLinearMap.inCoordinates]
  rw [(trivializationAt E (TangentSpace I) x).symmL_apply hy v, (trivializationAt E (TangentSpace I) x).symmL_apply hy w]

private def koszul (P : OneForm I (M := M)) (X Y : SmoothVectorField I (M := M)) (x : M) : ℝ :=
  mvfderiv I (fun y => P y (Y y)) x (X x) - mvfderiv I (fun y => P y (X y)) x (Y x) -
    P x (VectorField.mlieBracket I (⇑X) (⇑Y) x)

private def scaleField {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (Y : SmoothVectorField I (M := M)) :
    SmoothVectorField I (M := M) := ⟨b • ⇑Y, hb.smul_section Y.contMDiff⟩

variable [FiniteDimensional ℝ E]

private theorem koszul_add_right (P : OneForm I (M := M)) (X Y Z : SmoothVectorField I (M := M)) (x : M) :
    koszul P X (Y + Z) x = koszul P X Y x + koszul P X Z x := by
  have hA (V : SmoothVectorField I (M := M)) :=
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P V).mdifferentiable (by simp) x
  have heq : (fun y => P y ((Y + Z) y)) = (fun y => P y (Y y)) + (fun y => P y (Z y)) := by
    funext y
    exact map_add ..
  unfold koszul
  rw [heq, mvfderiv_add (hA Y) (hA Z), ContMDiffSection.coe_add,
    VectorField.mlieBracket_add_right (Y.mdifferentiable x) (Z.mdifferentiable x)]
  simp only [add_apply, Pi.add_apply, map_add]
  ring

private theorem koszul_scale_right (P : OneForm I (M := M)) (X Y : SmoothVectorField I (M := M))
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) :
    koszul P X (scaleField hb Y) x = b x * koszul P X Y x := by
  have hY := (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P Y).mdifferentiable (by simp) x
  have heq : (fun y => P y (scaleField hb Y y)) = b * (fun y => P y (Y y)) := by
    funext y
    exact map_smul (P y) (b y) (Y y)
  unfold koszul
  rw [heq, mvfderiv_mul (hb.mdifferentiable (by simp) x) hY,
    show ⇑(scaleField hb Y) = b • ⇑Y from rfl,
    VectorField.mlieBracket_smul_right (hb.mdifferentiable (by simp) x) (Y.mdifferentiable x)]
  rw [show (b • ⇑Y) x = b x • Y x from rfl]
  simp only [add_apply, smul_apply,
    map_add, map_smul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem koszul_swap (P : OneForm I (M := M)) (X Y : SmoothVectorField I (M := M)) (x : M) :
    koszul P X Y x = - koszul P Y X x := by
  unfold koszul
  rw [VectorField.mlieBracket_swap (V := ⇑X) (W := ⇑Y), Pi.neg_apply, map_neg]
  ring

private theorem koszul_expand_right (f : Frame I M) (P : OneForm I (M := M))
    (X Y : SmoothVectorField I (M := M)) (x : M) :
    koszul P X Y x = ∑ j, f.covec j x (Y x) * koszul P X (f.vec j) x := by
  let b (j : Fin 3) (y : M) := f.covec j y (Y y)
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (b j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply (f.covec j) Y
  let V (j : Fin 3) := scaleField (hb j) (f.vec j)
  have hV : Y = V 0 + V 1 + V 2 := by
    apply DFunLike.ext
    intro y
    change Y y = b 0 y • f.vec 0 y + b 1 y • f.vec 1 y + b 2 y • f.vec 2 y
    simpa only [Fin.sum_univ_three] using (f.expand y (Y y)).symm
  calc
    koszul P X Y x = koszul P X (V 0 + V 1 + V 2) x := congrArg (fun Z => koszul P X Z x) hV
    _ = _ := by
      rw [koszul_add_right,koszul_add_right,Fin.sum_univ_three]
      exact congrArg₂ (·+·) (congrArg₂ (·+·)
        (koszul_scale_right P X (f.vec 0) (hb 0) x) (koszul_scale_right P X (f.vec 1) (hb 1) x))
        (koszul_scale_right P X (f.vec 2) (hb 2) x)

private theorem koszul_expand_left (f : Frame I M) (P : OneForm I (M := M))
    (X Y : SmoothVectorField I (M := M)) (x : M) :
    koszul P X Y x = ∑ i, f.covec i x (X x) * koszul P (f.vec i) Y x := by
  calc
    _ = -koszul P Y X x := koszul_swap ..
    _ = -(∑ i, f.covec i x (X x) * koszul P Y (f.vec i) x) := by rw [koszul_expand_right f P Y X]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [koszul_swap P Y (f.vec i)]
      ring

private theorem koszul_contMDiff (P : OneForm I (M := M)) (X Y : SmoothVectorField I (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (koszul P X Y) := by
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let S : SmoothVectorField I (M := M) := ⟨VectorField.mlieBracket I (⇑X) (⇑Y), fun x =>
    (X.contMDiff x).mlieBracket_vectorField (Y.contMDiff x) (by simp)⟩
  have hd (V U : SmoothVectorField I (M := M)) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply
    (Submission.Lib.GaugePatching.gaugeDifferential (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P V)) U
  exact ((hd Y X).sub (hd X Y)).sub (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P S)

set_option backward.isDefEq.respectTransparency false

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

local instance : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))

/-- Product of a smooth function and a smooth one-form. -/
def scaleCovector {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (P : OneForm I (M := M)) :
    OneForm I (M := M) := ⟨fun x => b x • P x, hb.smul_section P.contMDiff⟩

/-- Smooth exterior derivative of a one-form, expressed in the given frame. -/
def frameExterior (f : Frame I M) (P : OneForm I (M := M)) : TwoForm I (M := M) :=
  ∑ i, ∑ j, covectorTensor
    (scaleCovector (koszul_contMDiff P (f.vec i) (f.vec j)) (f.covec i)) (f.covec j)

/-- The framed exterior derivative satisfies the intrinsic identity for every pair of
smooth vector fields. -/
theorem frameExterior_derivative (f : Frame I M) (P : OneForm I (M := M)) :
    IsExteriorDerivative I P (frameExterior f P) := by
  intro X Y x
  change (frameExterior f P x) (X x) (Y x) = koszul P X Y x
  rw [koszul_expand_left f P X Y x]
  conv_rhs => enter [2, i, 2]; rw [koszul_expand_right f P (f.vec i) Y x]
  have hTensor (A B : OneForm I (M := M)) (v w : TangentSpace I x) :
      covectorTensor A B x v w = A x v * B x w := rfl
  have hScale {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (A : OneForm I (M := M)) (v : TangentSpace I x) :
      scaleCovector hb A x v = b x * A x v := rfl
  have hAdd (A B : TwoForm I (M := M)) (v w : TangentSpace I x) : (A+B) x v w = A x v w+B x v w := rfl
  simp only [frameExterior,Fin.sum_univ_three,hAdd,hTensor,hScale]
  ring

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
