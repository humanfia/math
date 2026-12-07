-- Adapted from: here:o008
import Submission.Lib.FramedMonopole
import Submission.Lib.GaugePatching
import Submission.Lib.MovingDirac

namespace Submission.Lib.FramedWeitzenbock

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open scoped Manifold ContDiff
noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)
  {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem frame_deriv_smooth {v : M → V} (hv : ContMDiff I 𝓘(ℝ,V) ∞ v) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ,V) ∞ (f.deriv j v) :=
  hv.mvfderiv (f.vec j).contMDiff (by simp)

theorem frame_deriv_linear (A : V →L[ℝ] W) {v : M → V} (hv : ContMDiff I 𝓘(ℝ,V) ∞ v)
    (j : Fin 3) (x : M) : f.deriv j (fun y ↦ A (v y)) x = A (f.deriv j v x) :=
  DFunLike.congr_fun (A.hasFDerivAt.hasMFDerivAt.comp x
    (hv.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv (f.vec j x)

theorem frame_deriv_bilinear (B : V →L[ℝ] W →L[ℝ] Z)
    {v : M → V} {w : M → W} (hv : ContMDiff I 𝓘(ℝ,V) ∞ v) (hw : ContMDiff I 𝓘(ℝ,W) ∞ w)
    (j : Fin 3) (x : M) : f.deriv j (fun y ↦ B (v y) (w y)) x =
      B (f.deriv j v x) (w x) + B (v x) (f.deriv j w x) := by
  let p (y : M) := (v y,w y)
  have hp : ContMDiff I 𝓘(ℝ,V × W) ∞ p := hv.prodMk_space hw
  have h := ((B.isBoundedBilinearMap.hasFDerivAt (p x)).hasMFDerivAt.comp x
    (hp.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
  have h₁ : (f.deriv j p x).1 = f.deriv j v x := (frame_deriv_linear f
    (ContinuousLinearMap.fst ℝ V W) hp j x).symm
  have h₂ : (f.deriv j p x).2 = f.deriv j w x := (frame_deriv_linear f
    (ContinuousLinearMap.snd ℝ V W) hp j x).symm
  have he := DFunLike.congr_fun h (f.vec j x)
  change f.deriv j (fun y ↦ B (v y) (w y)) x =
    B (v x) (f.deriv j p x).2 + B (f.deriv j p x).1 (w x) at he
  rw [he,h₁,h₂,add_comm]

theorem frame_deriv_add {v w : M → V}
    (hv : ContMDiff I 𝓘(ℝ,V) ∞ v) (hw : ContMDiff I 𝓘(ℝ,V) ∞ w) (j : Fin 3) (x : M) :
    f.deriv j (fun y ↦ v y+w y) x = f.deriv j v x + f.deriv j w x :=
  DFunLike.congr_fun ((hv.mdifferentiable (by simp) x).hasMFDerivAt.add
    (hw.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv (f.vec j x)

theorem frame_deriv_sum {ι : Type*} (s : Finset ι) (v : ι → M → V)
    (hv : ∀ i ∈ s, ContMDiff I 𝓘(ℝ,V) ∞ (v i)) (j : Fin 3) (x : M) :
    f.deriv j (fun y ↦ ∑ i ∈ s, v i y) x = ∑ i ∈ s, f.deriv j (v i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Frame.deriv,mfderiv_const]; rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [frame_deriv_add f (hv i (Finset.mem_insert_self ..))
      (ContMDiff.sum (fun k hk ↦ hv k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk ↦ hv k (Finset.mem_insert_of_mem hk))]

/-- Commuting two frame derivatives of a vector-valued function gives its
derivative in the Lie bracket direction. -/
theorem frame_deriv_commutator [FiniteDimensional ℝ E] [I.Boundaryless]
    {s : M → V} (hs : ContMDiff I 𝓘(ℝ,V) ∞ s) (i j : Fin 3) (x : M) :
    f.deriv i (f.deriv j s) x - f.deriv j (f.deriv i s) x =
      ∑ k, f.bracket i j k x • f.deriv k s x := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ell
  have hl : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ell (s y)) := ell.contDiff.contMDiff.comp hs
  have hd := Submission.Lib.GaugePatching.gaugeDifferential_commutator hl (f.vec i) (f.vec j) x
  have hv (k : Fin 3) : f.deriv k (fun y ↦ ell (s y)) = fun y ↦ ell (f.deriv k s y) :=
    funext (frame_deriv_linear f ell hs k)
  change (mfderiv I 𝓘(ℝ) (fun y ↦ ell (s y)) x
    (VectorField.mlieBracket I (⇑(f.vec i)) (⇑(f.vec j)) x) : ℝ) =
      f.deriv i (f.deriv j (fun y ↦ ell (s y))) x -
      f.deriv j (f.deriv i (fun y ↦ ell (s y))) x at hd
  rw [hv i,hv j, frame_deriv_linear f ell (frame_deriv_smooth f hs i),
    frame_deriv_linear f ell (frame_deriv_smooth f hs j)] at hd
  rw [map_sub,← hd]
  conv_lhs =>
    arg 2
    rw [← f.expand x (VectorField.mlieBracket I (⇑(f.vec i)) (⇑(f.vec j)) x)]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun t ↦ f.bracket i j k x • t) (frame_deriv_linear f ell hs k x)

theorem frame_bracket_smooth [CompleteSpace E] (i j k : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (f.bracket i j k) := by
  let : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  let V : SmoothVectorField I (M := M) :=
    ⟨VectorField.mlieBracket I (f.vec i) (f.vec j),
      fun x ↦ ((f.vec i).contMDiff x).mlieBracket_vectorField ((f.vec j).contMDiff x) (by simp)⟩
  exact Submission.Lib.ReebFlow.contMDiff_oneForm_apply (f.covec k) V

end
end Submission.Lib.FramedWeitzenbock
