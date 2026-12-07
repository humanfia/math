-- Adapted from: here:o008
import Submission.Lib.FramedWeitzenbock.SpinCov

namespace Submission.Lib.FramedWeitzenbock

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.MovingDirac
open scoped Manifold ContDiff
noncomputable section

private theorem cliff_square_expansion (v : Fin 3 → Fin 3 → Spinor) :
    ∑ i, cliffL i (∑ j, cliffL j (v i j)) = -(∑ i, v i i) -
      ∑ k, cliffL k (v (k+1) (k+2) - v (k+2) (k+1)) := by
  simp only [Fin.sum_univ_three,cliffL_apply]
  apply Prod.ext <;>
    norm_num [cliff,Complex.mul_re,Complex.mul_im] <;> ring_nf <;> simp [Complex.I_sq] <;> abel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

/-- The geometric zeroth-order part of the global Dirac operator. -/
def diracCorrection (x : M) : SpinEnd :=
  ∑ i, ∑ k, ∑ l, (f.christoffel i k l x / 4) • ((cliffL i).comp ((cliffL k).comp (cliffL l)))

theorem smooth_diracCorrection [CompleteSpace E] : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (diracCorrection f) := by
  apply ContMDiff.sum
  intro i _
  apply ContMDiff.sum
  intro k _
  apply ContMDiff.sum
  intro l _
  have hc : ContMDiff I 𝓘(ℝ) ∞ (f.christoffel i k l) :=
    (((frame_bracket_smooth f i k l).sub (frame_bracket_smooth f k l i)).add
      (frame_bracket_smooth f l i k)).div_const (2:ℝ)
  exact (ContinuousLinearMap.toSpanSingleton ℝ ((cliffL i).comp ((cliffL k).comp (cliffL l)))).contDiff.contMDiff.comp
    (hc.div_const (4:ℝ))

def diracPrincipal (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) : Spinor :=
  ∑ j, cliffL j (spinCov f b j s x)

def spinRoughLap (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) :=
  ∑ j, spinCov f b j (spinCov f b j s) x

theorem dirac_decomposition (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) :
    f.dirac b s x = diracPrincipal f b s x + diracCorrection f x (s x) := by
  have h (i k l : Fin 3) (t : ℝ) :
      cliffL i (t • cliff k (cliff l (s x))) =
        t • ((cliffL i).comp ((cliffL k).comp (cliffL l))) (s x) := by
    rw [map_real_smul _ (cliffL i).continuous]
    simp only [ContinuousLinearMap.comp_apply,cliffL_apply]
  calc
    _ = ∑ i, cliffL i (spinCov f b i s x +
        ∑ k, ∑ l, (f.christoffel i k l x/4) • cliff k (cliff l (s x))) := by
      simp only [Frame.dirac,cliffL_apply,spinCov,imagCoeff_apply]
    _ = _ := by
      simp only [map_add,map_sum,h,Finset.sum_add_distrib,diracPrincipal,diracCorrection,sum_apply,smul_apply]

/-- Squaring the Dirac equation leaves the magnetic term, the Lie brackets of
the framing, and smooth coefficients applied to the spinor and its first derivative. -/
theorem spinRoughLap_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hP : IsExteriorDerivative I P F)
    {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s)
    (hdir : ∀ x, f.dirac (f.components P) s x = 0) (x : M) :
    spinRoughLap f (f.components P) s x =
      (∑ i, cliffL i ((f.deriv i (diracCorrection f) x) (s x) +
          diracCorrection f x (spinCov f (f.components P) i s x))) -
      (∑ i, cliffL i ((∑ k, f.bracket (i+1) (i+2) k x • spinCov f (f.components P) k s x) +
          imagCoeff (f.magnetic F x i) • s x)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := f.components P
  let Z := diracCorrection f
  have hZ : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ Z := smooth_diracCorrection f
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ b y j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (f.vec j)
  let V (i : Fin 3) := spinCov f b i s
  have hV (i : Fin 3) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (V i) := spinCov_smooth f hb hs i
  have hcV (i : Fin 3) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y ↦ cliffL i (V i y)) :=
    ((cliffL i).restrictScalars ℝ).contDiff.contMDiff.comp (hV i)
  have hd : ContMDiff I 𝓘(ℝ,Spinor) ∞ (diracPrincipal f b s) := ContMDiff.sum fun i _ ↦ hcV i
  have he : (fun y ↦ diracPrincipal f b s y + Z y (s y)) = fun _ ↦ 0 := by
    funext y
    exact (dirac_decomposition f b s y).symm.trans (hdir y)
  let v (i j : Fin 3) := spinCov f b i (V j) x
  have hsum (i : Fin 3) : spinCov f b i (diracPrincipal f b s) x = ∑ j, cliffL j (v i j) := by
    change spinCov f b i (fun y ↦ ∑ j, cliffL j (V j y)) x = _
    rw [spinCov_sum f Finset.univ _ (fun j _ ↦ hcV j)]
    exact Finset.sum_congr rfl fun j _ ↦ spinCov_const_end f _ (hV j) i x
  have hi (i : Fin 3) : (∑ j, cliffL j (v i j)) +
      ((f.deriv i Z x) (s x) + Z x (V i x)) = 0 := by
    have h0 := congrArg (fun t ↦ spinCov f b i t x) he
    change spinCov f b i (fun y ↦ diracPrincipal f b s y + Z y (s y)) x = _ at h0
    rw [spinCov_add f hd (spinEval_smooth hZ hs),hsum,spinCov_end f Z hZ hs] at h0
    apply h0.trans
    simp only [spinCov,Frame.deriv,mfderiv_const,smul_zero]
    exact add_zero (0 : Spinor)
  have hall : (∑ i, cliffL i (∑ j, cliffL j (v i j))) +
      (∑ i, cliffL i ((f.deriv i Z x) (s x) + Z x (V i x))) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← map_add,hi,map_zero,Finset.sum_const_zero]
  have hcomm (i : Fin 3) : v (i+1) (i+2) - v (i+2) (i+1) =
      (∑ k, f.bracket (i+1) (i+2) k x • V k x) + imagCoeff (f.magnetic F x i) • s x :=
    spinCov_commutator f hP hs _ _ x
  rw [cliff_square_expansion] at hall
  simp_rw [hcomm] at hall
  change (∑ j, v j j) = _ 
  have rearrange (a b c : Spinor) (h : -a-b+c = 0) : a = c-b := by
    apply sub_eq_zero.mp
    calc
      a-(c-b) = -(-a-b+c) := by abel
      _ = 0 := by rw [h,neg_zero]
  exact rearrange _ _ _ hall

end
end Submission.Lib.FramedWeitzenbock
