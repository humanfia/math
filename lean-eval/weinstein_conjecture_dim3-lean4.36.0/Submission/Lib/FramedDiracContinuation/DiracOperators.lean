-- Adapted from: here:o008
import Submission.Lib.FramedWeitzenbock.DiracSquare
import Submission.Lib.FramedDiracContinuation.Carleman
import Submission.Lib.FramedDiracContinuation.DiracGreen

/-! # Operators on smooth spinors in the physical L² pairing -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

abbrev Section (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  C^∞⟮I,M; 𝓘(ℝ,Spinor),Spinor⟯
abbrev Coefficient (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  C^∞⟮I,M; 𝓘(ℝ,SpinEnd),SpinEnd⟯
abbrev Operator (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  Module.End ℝ (Section I M)

/-- Multiplication by a smooth field of complex endomorphisms. -/
def mult (b : Coefficient I M) : Operator I M where
  toFun u := ⟨fun x => b x (u x), spinEval_smooth b.contMDiff u.contMDiff⟩
  map_add' u v := ContMDiffMap.ext (fun x => (b x).map_add (u x) (v x))
  map_smul' t u := ContMDiffMap.ext (fun x => ((b x).restrictScalars ℝ).map_smul t (u x))

def scalarCoeff (z : C^∞⟮I,M;ℝ⟯) : Coefficient I M :=
  ⟨fun x => z x • ContinuousLinearMap.id ℂ Spinor,
    (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℂ Spinor)).contDiff.contMDiff.comp z.contMDiff⟩

theorem scalar_apply (z : C^∞⟮I,M;ℝ⟯) (u : Section I M) (x : M) :
    mult (scalarCoeff z) u x = z x • u x := rfl

variable [IsManifold I ∞ M]

/-- Differentiate a smooth section in a frame direction. -/
def d (f : Frame I M) (i : Fin 3) : Operator I M where
  toFun u := ⟨f.deriv i u, frame_deriv_smooth f u.contMDiff i⟩
  map_add' u v := ContMDiffMap.ext (frame_deriv_add f u.contMDiff v.contMDiff i)
  map_smul' t u := ContMDiffMap.ext (frame_deriv_linear f (t • ContinuousLinearMap.id ℝ Spinor) u.contMDiff i)

def dCoeff (f : Frame I M) (i : Fin 3) (b : Coefficient I M) : Coefficient I M :=
  ⟨f.deriv i b, frame_deriv_smooth f b.contMDiff i⟩

theorem d_mult (f : Frame I M) (i : Fin 3) (b : Coefficient I M) :
    d f i * mult b = mult b * d f i + mult (dCoeff f i b) := by
  apply LinearMap.ext
  intro u
  apply ContMDiffMap.ext
  intro x
  exact (frame_deriv_bilinear f spinEval b.contMDiff u.contMDiff i x).trans (add_comm _ _)

/-- Constant Clifford multiplication by one coframe element. -/
def cOp (i : Fin 3) : Operator I M := mult (ContMDiffMap.const (cliffL i))

variable [CompleteSpace E]

/-- The connection and spin connection terms of the Dirac operator. -/
def diracCoeff (f : Frame I M) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) : Coefficient I M :=
  ⟨fun x => (∑ i, imagCoeff (B i x) • cliffL i) + diracCorrection f x, by
    refine (ContMDiff.sum fun i _ => ?_).add (smooth_diracCorrection f)
    exact ((ContinuousLinearMap.toSpanSingleton ℂ (cliffL i)).restrictScalars ℝ).contDiff.contMDiff.comp
      (imagCoeff.contDiff.contMDiff.comp (B i).contMDiff)⟩

/-- The actual spin Dirac operator on its smooth domain. -/
def dirac (f : Frame I M) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) : Operator I M :=
  (∑ i, cOp i * d f i) + mult (diracCoeff f B)

theorem dirac_apply (f : Frame I M) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (u : Section I M) (x : M) :
    dirac f B u x = f.dirac (fun y i => B i y) u x := by
  rw [dirac_decomposition]
  simp only [dirac, Fin.sum_univ_three]
  change ((cliffL 0 (f.deriv 0 u x) + cliffL 1 (f.deriv 1 u x)) + cliffL 2 (f.deriv 2 u x)) +
    ((∑ i, imagCoeff (B i x) • cliffL i) + diracCorrection f x) (u x) = _
  simp only [diracPrincipal, spinCov, Fin.sum_univ_three, add_apply, smul_apply, map_add, map_smul]
  abel

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

private def toContinuousFiber : Section I M →ₗ[ℝ] C(M,WithLp 2 Spinor) where
  toFun u := ⟨fun x => WithLp.toLp 2 (u x), (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp u.contMDiff.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion of smooth test spinors in the physical Hilbert space. -/
def toL2 (μ : Measure M) [IsFiniteMeasure μ] : Section I M →ₗ[ℝ] Lp (WithLp 2 Spinor) 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp toContinuousFiber

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem toL2_injective (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    Function.Injective (toL2 (I := I) μ) := by
  intro u v h
  have hx : toContinuousFiber u = toContinuousFiber v := ContinuousMap.toLp_injective μ h
  exact ContMDiffMap.ext fun x => congrArg (fun c : C(M,WithLp 2 Spinor) => WithLp.ofLp (c x)) hx

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem inner_toL2 (μ : Measure M) [IsFiniteMeasure μ] (u v : Section I M) :
    ⟪toL2 μ u,toL2 μ v⟫_ℝ = ∫ x, spinPair (u x) (v x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hu := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (toContinuousFiber u)
  have hv := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (toContinuousFiber v)
  filter_upwards [hu,hv] with x hx hy
  change ⟪(ContinuousMap.toLp 2 μ ℝ (toContinuousFiber u)) x,
    (ContinuousMap.toLp 2 μ ℝ (toContinuousFiber v)) x⟫_ℝ = _
  rw [hx,hy]
  rfl

variable [FiniteDimensional ℝ E] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- Stokes' identity for the metric volume and divergence of the frame. -/
def DivergenceIdentity : Prop := ∀ (b : M → Fin 3 → ℝ),
  (∀ i, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x i)) → (∫ x, g.frame.divergence b x ∂g.vol) = 0

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The physical closed-manifold Dirac operator is symmetric for every smooth potential. -/
theorem dirac_symm (hdiv : DivergenceIdentity g) (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (u v : Section I M) :
    ⟪toL2 g.vol (dirac g.frame B u),toL2 g.vol v⟫_ℝ =
      ⟪toL2 g.vol u,toL2 g.vol (dirac g.frame B v)⟫_ℝ := by
  have hi (s t : Section I M) : Integrable (fun y => spinPair (s y) (t y)) g.vol :=
    ((spinPair.continuous.comp s.contMDiff.continuous).clm_apply t.contMDiff.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [inner_toL2, inner_toL2, ← sub_eq_zero, ← integral_sub (hi _ _) (hi _ _)]
  have hd := hdiv (diracCurrent u v) (contMDiff_diracCurrent u.contMDiff v.contMDiff)
  convert hd using 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [dirac_apply, spinPair_value]
    exact frame_dirac_green g.frame _ (u.contMDiff.mdifferentiable (by simp) x) (v.contMDiff.mdifferentiable (by simp) x)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Integration by parts for two smooth unbundled spinor fields and a smooth potential. -/
theorem integral_dirac_symm (hdiv : DivergenceIdentity g) {B : M → Fin 3 → ℝ}
    (hB : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (fun x => B x i)) {u v : M → Spinor}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u) (hv : ContMDiff I 𝓘(ℝ,Spinor) ∞ v) :
    (∫ x, realPair (g.frame.dirac B u x) (v x) ∂g.vol) =
      ∫ x, realPair (u x) (g.frame.dirac B v x) ∂g.vol := by
  let b (i : Fin 3) : C^∞⟮I,M;ℝ⟯ := ⟨fun x => B x i, hB i⟩
  let s : Section I M := ⟨u,hu⟩
  let t : Section I M := ⟨v,hv⟩
  have he := (inner_toL2 g.vol (dirac g.frame b s) t).symm.trans
    ((dirac_symm g hdiv b s t).trans (inner_toL2 g.vol s (dirac g.frame b t)))
  simp only [dirac_apply,spinPair_value] at he
  exact he

end Submission.Lib.FramedDiracContinuation
