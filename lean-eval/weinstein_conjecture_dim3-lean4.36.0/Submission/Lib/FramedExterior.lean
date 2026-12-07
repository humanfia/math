-- Adapted from: here:o019
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Submission.Lib.FramedWeitzenbock.FrameCalculus

/-! The exterior derivative of a smooth one-form in a global frame. The product
rule for Lie brackets makes the Cartan expression tensorial in both fields. -/

noncomputable section

namespace Submission.Lib.FramedExterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.ReebFlow Submission.Lib.FramedWeitzenbock
open Set Bundle FiberBundle ContinuousLinearMap
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
private def covectorProduct (P Q : OneForm I (M := M)) : TwoForm I (M := M) := by
  refine ⟨fun x => (P x).smulRight (Q x), fun x => ?_⟩
  apply (contMDiffAt_hom_bundle (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := E →L[ℝ] ℝ) (E₂ := fun z : M => TangentSpace I z →L[ℝ] ℝ) _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let coords (L : OneForm I (M := M)) (y : M) :=
    inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial M ℝ) x y x y (L y)
  have hc (L : OneForm I (M := M)) : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (coords L) x :=
    ((contMDiffAt_hom_bundle (F₁ := E) (E₁ := TangentSpace I)
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) _).mp (L.contMDiff x)).2
  have hbil : ContDiff ℝ ∞ (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) => q.1.smulRight q.2) :=
    contDiff_fst.smulRight contDiff_snd
  have hprod := hbil.contMDiff.contMDiffAt.comp x ((hc P).prodMk_space (hc Q))
  apply hprod.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _)] with y hy
  ext v w
  have hR : y ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) x).baseSet := by simp
  rw [inCoordinates_apply_eq₂ hy hy hR]
  simp [coords, inCoordinates_eq hy hR, Trivialization.continuousLinearEquivAt_symm_apply]

variable (f : Frame I M)

/-- Values of dP on the reference frame. -/
def cartanCoefficient (P : OneForm I (M := M)) (i j : Fin 3) (x : M) : ℝ :=
  f.deriv i (fun y => f.components P y j) x - f.deriv j (fun y => f.components P y i) x -
    ∑ k, f.bracket i j k x * f.components P x k

private theorem cartanCoefficient_smooth [CompleteSpace E] (P : OneForm I (M := M))
    (i j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (cartanCoefficient f P i j) :=
  ((frame_deriv_smooth f (contMDiff_oneForm_apply P (f.vec j)) i).sub
    (frame_deriv_smooth f (contMDiff_oneForm_apply P (f.vec i)) j)).sub
    (ContMDiff.sum fun k _ => (frame_bracket_smooth f i j k).mul
      (contMDiff_oneForm_apply P (f.vec k)))

private theorem coefficient_bracket (P : OneForm I (M := M)) (i j : Fin 3) (x : M) :
    (∑ k, f.bracket i j k x * f.components P x k) =
      P x (VectorField.mlieBracket I (f.vec i) (f.vec j) x) := by
  conv_rhs => rw [← f.expand x (VectorField.mlieBracket I (f.vec i) (f.vec j) x)]
  delta Frame.bracket Frame.components
  simp only [map_sum, map_smul, smul_eq_mul]

local instance (x : M) : ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

/-- The smooth two-form with the reference-frame coefficients of dP. -/
def frameExteriorDerivative [CompleteSpace E] (P : OneForm I (M := M)) : TwoForm I (M := M) :=
  ⟨fun x => ∑ i, ∑ j, cartanCoefficient f P i j x • covectorProduct (f.covec i) (f.covec j) x,
    ContMDiff.sum_section fun i _ => ContMDiff.sum_section fun j _ =>
      (cartanCoefficient_smooth f P i j).smul_section
        (covectorProduct (f.covec i) (f.covec j)).contMDiff⟩

private theorem frameExteriorDerivative_frame [CompleteSpace E] (P : OneForm I (M := M))
    (i j : Fin 3) (x : M) :
    frameExteriorDerivative f P x (f.vec i x) (f.vec j x) = cartanCoefficient f P i j x := by
  change (∑ k, ∑ l, cartanCoefficient f P k l x • covectorProduct (f.covec k) (f.covec l) x)
    (f.vec i x) (f.vec j x) = _
  simp only [sum_apply, smul_apply]
  change (∑ k, ∑ l, cartanCoefficient f P k l x *
    (f.covec k x (f.vec i x) * f.covec l x (f.vec j x))) = _
  simp [f.dual, mul_ite]

private def directional (u : M → ℝ) (x : M) (v : TangentSpace I x) : ℝ := mfderiv I 𝓘(ℝ) u x v

omit [IsManifold I ∞ M] in
private theorem directional_mul {q r : M → ℝ} {x : M} (hq : MDifferentiableAt I 𝓘(ℝ) q x)
    (hr : MDifferentiableAt I 𝓘(ℝ) r x) (v : TangentSpace I x) :
    directional (I := I) (fun y => q y*r y) x v =
      q x * directional (I := I) r x v + r x * directional (I := I) q x v :=
  DFunLike.congr_fun (hq.hasMFDerivAt.mul hr.hasMFDerivAt).mfderiv v

omit [IsManifold I ∞ M] in
private theorem directional_add {q r : M → ℝ} {x : M} (hq : MDifferentiableAt I 𝓘(ℝ) q x)
    (hr : MDifferentiableAt I 𝓘(ℝ) r x) (v : TangentSpace I x) :
    directional (I := I) (fun y => q y+r y) x v =
      directional (I := I) q x v + directional (I := I) r x v :=
  DFunLike.congr_fun (hq.hasMFDerivAt.add hr.hasMFDerivAt).mfderiv v

private def cartan (P : OneForm I (M := M)) (x : M) (X Y : ∀ y : M, TangentSpace I y) : ℝ :=
  directional (I := I) (fun y => P y (Y y)) x (X x) - directional (I := I) (fun y => P y (X y)) x (Y x) -
    P x (VectorField.mlieBracket I X Y x)

private theorem cartan_flip (P : OneForm I (M := M)) (x : M) (X Y : ∀ y : M, TangentSpace I y) :
    cartan P x X Y = -cartan P x Y X := by
  unfold cartan
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := X) (W := Y), map_neg]
  ring

private theorem cartan_tensor_right [CompleteSpace E] (P : OneForm I (M := M)) (x : M) (X : ∀ y : M, TangentSpace I y) :
    TensorialAt I E (cartan P x X) x := by
  have happ {Y : ∀ y : M, TangentSpace I y} (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x) :
      MDifferentiableAt I 𝓘(ℝ) (fun y => P y (Y y)) x :=
    (mdifferentiableAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) I _).mp
      ((P.contMDiff x).mdifferentiableAt (by simp) |>.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hY)
  constructor
  · intro q Y hq hY
    have he : (fun y => P y ((q • Y) y)) = (fun y => q y * P y (Y y)) := by
      funext y; exact (P y).map_smul (q y) (Y y)
    have hs : directional (I := I) (fun y => P y (X y)) x ((q • Y) x) =
        q x * directional (I := I) (fun y => P y (X y)) x (Y x) :=
      (mfderiv I 𝓘(ℝ) (fun y => P y (X y)) x).map_smul (q x) (Y x)
    unfold cartan
    rw [he, directional_mul hq (happ hY), hs, VectorField.mlieBracket_smul_right hq hY, map_add,
      map_smul, map_smul]
    change _ - _ - (directional (I := I) q x (X x) * P x (Y x) + q x * _) = q x * _
    ring
  · intro Y Z hY hZ
    have he : (fun y => P y ((Y + Z) y)) = (fun y => P y (Y y) + P y (Z y)) := by
      funext y; exact (P y).map_add (Y y) (Z y)
    have ha : directional (I := I) (fun y => P y (X y)) x ((Y+Z) x) =
        directional (I := I) (fun y => P y (X y)) x (Y x) +
          directional (I := I) (fun y => P y (X y)) x (Z x) :=
      (mfderiv I 𝓘(ℝ) (fun y => P y (X y)) x).map_add (Y x) (Z x)
    unfold cartan
    rw [he, directional_add (happ hY) (happ hZ), ha, VectorField.mlieBracket_add_right hY hZ, map_add]
    ring

private theorem cartan_tensor_left [CompleteSpace E] (P : OneForm I (M := M)) (x : M) (Y : ∀ y : M, TangentSpace I y) :
    TensorialAt I E (fun X => cartan P x X Y) x := by
  have h := cartan_tensor_right P x Y
  constructor
  · intro q X hq hX
    rw [cartan_flip P x (q • X), h.smul hq hX, cartan_flip P x X Y, smul_neg]
  · intro X Z hX hZ
    rw [cartan_flip P x (X+Z), h.add hX hZ, cartan_flip P x X Y, cartan_flip P x Z Y, neg_add]

variable [FiniteDimensional ℝ E]

private theorem cartan_tensor [CompleteSpace E] (P : OneForm I (M := M)) (x : M) :
    ∃ B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ∀ X Y : SmoothVectorField I (M := M), B (X x) (Y x) = cartan P x X Y := by
  let L := fun (Y : ∀ y : M, TangentSpace I y) (_ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x) =>
    cartan_tensor_left P x Y
  let R := fun (X : ∀ y : M, TangentSpace I y) (_ : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% X) x) =>
    cartan_tensor_right P x X
  exact ⟨TensorialAt.mkHom₂ (cartan P x) x L R, fun X Y =>
    TensorialAt.mkHom₂_apply L R X.mdifferentiableAt Y.mdifferentiableAt⟩

set_option backward.isDefEq.respectTransparency false in
theorem isExteriorDerivative_frame [CompleteSpace E] (P : OneForm I (M := M)) :
    IsExteriorDerivative I P (frameExteriorDerivative f P) := by
  intro X Y x
  obtain ⟨B, hB⟩ := cartan_tensor P x
  have hframe (i j : Fin 3) :
      frameExteriorDerivative f P x (f.vec i x) (f.vec j x) = B (f.vec i x) (f.vec j x) := by
    rw [frameExteriorDerivative_frame, hB, cartanCoefficient, coefficient_bracket]
    rfl
  have heq : frameExteriorDerivative f P x = B := by
    ext v w
    rw [← f.expand x v, ← f.expand x w]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, hframe]
  exact (DFunLike.congr_fun (DFunLike.congr_fun heq (X x)) (Y x)).trans (hB X Y)

omit [FiniteDimensional ℝ E] in
theorem magnetic_eq_curl {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) (x : M) (j : Fin 3) :
    f.magnetic F x j = f.curl (f.components P) x j := by
  delta Frame.magnetic Frame.curl
  rw [hd (f.vec (j + 1)) (f.vec (j + 2)) x, coefficient_bracket]
  rfl

end Submission.Lib.FramedExterior
