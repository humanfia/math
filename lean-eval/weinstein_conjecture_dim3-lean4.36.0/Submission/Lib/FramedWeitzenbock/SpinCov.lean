-- Adapted from: here:o008
import Submission.Lib.FramedWeitzenbock.FrameCalculus

namespace Submission.Lib.FramedWeitzenbock

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.MovingDirac
open scoped Manifold ContDiff
noncomputable section

abbrev SpinEnd := Spinor →L[ℂ] Spinor

def imagCoeff : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM

theorem imagCoeff_apply (t : ℝ) : imagCoeff t = Complex.I * t := rfl

/-- Evaluation of a moving complex-linear spin endomorphism as a real bilinear map. -/
def spinEval : SpinEnd →L[ℝ] Spinor →L[ℝ] Spinor :=
  ContinuousLinearMap.restrictScalarsL ℂ Spinor Spinor ℝ ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

def spinCov (b : M → Fin 3 → ℝ) (i : Fin 3) (s : M → Spinor) (x : M) : Spinor :=
  f.deriv i s x + imagCoeff (b x i) • s x

variable {b : M → Fin 3 → ℝ} {s t : M → Spinor}

omit [IsManifold I ∞ M] in
private theorem spin_smul_smooth {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y ↦ q y • s y) :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (hq.prodMk_space hs)

theorem spinCov_smooth (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ b y j))
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (spinCov f b i s) :=
  (frame_deriv_smooth f hs i).add (spin_smul_smooth (imagCoeff.contDiff.contMDiff.comp (hb i)) hs)

theorem spinCov_add (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (ht : ContMDiff I 𝓘(ℝ,Spinor) ∞ t)
    (i : Fin 3) (x : M) : spinCov f b i (fun y ↦ s y+t y) x = spinCov f b i s x+spinCov f b i t x := by
  simp only [spinCov,frame_deriv_add f hs ht,smul_add]
  abel

theorem spinCov_sum {ι : Type*} (l : Finset ι) (v : ι → M → Spinor)
    (hv : ∀ k ∈ l, ContMDiff I 𝓘(ℝ,Spinor) ∞ (v k)) (i : Fin 3) (x : M) :
    spinCov f b i (fun y ↦ ∑ k ∈ l, v k y) x = ∑ k ∈ l, spinCov f b i (v k) x := by
  simp only [spinCov,frame_deriv_sum f l v hv,Finset.smul_sum,Finset.sum_add_distrib]

theorem spinCov_end (A : M → SpinEnd) (hA : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ A)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (i : Fin 3) (x : M) :
    spinCov f b i (fun y ↦ A y (s y)) x = (f.deriv i A x) (s x) + A x (spinCov f b i s x) := by
  have hd : f.deriv i (fun y ↦ A y (s y)) x = (f.deriv i A x) (s x) + A x (f.deriv i s x) :=
    frame_deriv_bilinear f spinEval hA hs i x
  simp only [spinCov, hd,map_add,map_smul]
  abel

theorem spinCov_const_end (A : SpinEnd) (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s)
    (i : Fin 3) (x : M) : spinCov f b i (fun y ↦ A (s y)) x = A (spinCov f b i s x) := by
  have h := frame_deriv_linear f (A.restrictScalars ℝ) hs i x
  change f.deriv i (fun y ↦ A (s y)) x = A (f.deriv i s x) at h
  simp only [spinCov,h,map_add,map_smul]

omit [IsManifold I ∞ M] in
theorem spinEval_smooth {A : M → SpinEnd} (hA : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ A)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y ↦ A y (s y)) :=
  (spinEval.contDiff.contMDiff.comp hA).clm_apply hs

private theorem spinCov_iter (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ b y j))
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (i j : Fin 3) (x : M) :
    spinCov f b i (spinCov f b j s) x =
      f.deriv i (f.deriv j s) x + imagCoeff (f.deriv i (fun y ↦ b y j) x) • s x +
      imagCoeff (b x j) • f.deriv i s x + imagCoeff (b x i) • f.deriv j s x +
      (imagCoeff (b x i) * imagCoeff (b x j)) • s x := by
  have hc := imagCoeff.contDiff.contMDiff.comp (hb j)
  have hd : f.deriv i (fun y ↦ imagCoeff (b y j) • s y) x =
      f.deriv i (fun y ↦ imagCoeff (b y j)) x • s x + imagCoeff (b x j) • f.deriv i s x :=
    frame_deriv_bilinear f (ContinuousLinearMap.lsmul ℝ ℂ) hc hs i x
  have he := frame_deriv_add f (frame_deriv_smooth f hs j) (spin_smul_smooth hc hs) i x
  change f.deriv i (spinCov f b j s) x = _ at he
  rw [spinCov,he]
  simp only [spinCov,Function.comp_apply,hd,
    frame_deriv_linear f imagCoeff (hb j),smul_add,smul_smul]
  abel

/-- The commutator of the scalar unitary covariant derivatives is the Lie
bracket derivative plus multiplication by i times the curvature. -/
theorem spinCov_commutator [FiniteDimensional ℝ E] [I.Boundaryless]
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hP : IsExteriorDerivative I P F)
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (i j : Fin 3) (x : M) :
    spinCov f (f.components P) i (spinCov f (f.components P) j s) x -
      spinCov f (f.components P) j (spinCov f (f.components P) i s) x =
    (∑ k, f.bracket i j k x • spinCov f (f.components P) k s x) +
      imagCoeff (F x (f.vec i x) (f.vec j x)) • s x := by
  let b := f.components P
  have hb (k : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ b y k) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (f.vec k)
  have hbr := congrArg (P x) (f.expand x (VectorField.mlieBracket I (⇑(f.vec i)) (⇑(f.vec j)) x))
  have hcurv := hP (f.vec i) (f.vec j) x
  change F x (f.vec i x) (f.vec j x) = f.deriv i (fun y ↦ b y j) x -
    f.deriv j (fun y ↦ b y i) x - _ at hcurv
  rw [← hbr,map_sum] at hcurv
  simp only [map_smul,smul_eq_mul] at hcurv
  change F x (f.vec i x) (f.vec j x) = f.deriv i (fun y ↦ b y j) x -
    f.deriv j (fun y ↦ b y i) x - ∑ k, f.bracket i j k x * b x k at hcurv
  have hcomplex : imagCoeff (f.deriv i (fun y ↦ b y j) x) - imagCoeff (f.deriv j (fun y ↦ b y i) x) =
      imagCoeff (F x (f.vec i x) (f.vec j x)) + ∑ k, f.bracket i j k x • imagCoeff (b x k) := by
    rw [hcurv,map_sub,map_sub,map_sum]
    simp only [← smul_eq_mul (a := f.bracket i j _ x),map_smul]
    abel
  have hspin := congrArg (fun z : ℂ ↦ z • s x) hcomplex
  simp only [sub_smul,add_smul,Finset.sum_smul,smul_assoc] at hspin
  have hlie := frame_deriv_commutator f hs i j x
  change spinCov f b i (spinCov f b j s) x - spinCov f b j (spinCov f b i s) x = _
  rw [spinCov_iter f hb hs,spinCov_iter f hb hs,mul_comm (imagCoeff (b x i)) (imagCoeff (b x j))]
  simp only [spinCov,smul_add,Finset.sum_add_distrib]
  change _ = (∑ k, f.bracket i j k x • f.deriv k s x) +
    (∑ k, f.bracket i j k x • (imagCoeff (b x k) • s x)) + _ 
  rw [← hlie,eq_sub_of_add_eq hspin.symm]
  abel

end
end Submission.Lib.FramedWeitzenbock
