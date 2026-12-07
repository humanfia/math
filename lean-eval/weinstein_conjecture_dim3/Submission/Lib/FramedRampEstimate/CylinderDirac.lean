-- Adapted from: here:o019
import Submission.Lib.FramedRampEstimate.ContinuationEnergy
import Submission.Lib.FramedWeitzenbock.SpinorJet

/-! Squaring the spinor equation on a continuation cylinder. The temporal
variation of the connection combines with its curvature in the Clifford term. -/

noncomputable section

namespace Submission.Lib.FramedRampEstimate

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.ReebFlow Submission.Lib.FramedExterior
open scoped Manifold ContDiff

private theorem cliff_trace (v : Fin 3 → Fin 3 → Spinor) :
    (∑ i, cliffL i (∑ j, cliffL j (v i j))) + (∑ i, v i i) =
      -(∑ j, cliffL j (v (j+1) (j+2) - v (j+2) (j+1))) := by
  apply Prod.ext <;> norm_num [Fin.sum_univ_three, cliffL_apply, cliff] <;>
    ring_nf <;> simp [Complex.I_sq] <;> abel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

/-- An inhomogeneous Dirac square, retaining the first derivative of the Dirac
source. This applies to each spatial slice of a nonstationary trajectory. -/
theorem spin_laplace_dirac_principal (f : Frame I M) (h : OneForm I (M := M))
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F)
    {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s) (x : M) :
    let b := f.components P
    let v (j : Fin 3) := spinCov f b j s x
    spinRoughLap f b s x + diracPrincipal f b (f.dirac b s) x =
      diracRemainder f h x (s x, v) + spinCliffImag (f.curl (f.components h) x) (s x) -
        spinCliffImag (f.magnetic F x) (s x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := f.components P
  let v (i : Fin 3) := spinCov f b i s
  let W (i j : Fin 3) := spinCov f b i (v j) x
  let Z := diracCorrection f
  have hZ : ContMDiff I 𝓘(ℝ, SpinEnd) ∞ Z := smooth_diracCorrection f
  have hv (j) : ContMDiff I 𝓘(ℝ, Spinor) ∞ (v j) :=
    spinCov_smooth f (fun i => contMDiff_oneForm_apply P (f.vec i)) hs j
  have hcv (j) : ContMDiff I 𝓘(ℝ, Spinor) ∞ (fun y => cliffL j (v j y)) := ((cliffL j).restrictScalars ℝ).contDiff.contMDiff.comp (hv j)
  have hsum : ContMDiff I 𝓘(ℝ, Spinor) ∞ (diracPrincipal f b s) := ContMDiff.sum fun j _ => hcv j
  have hD : f.dirac b s = fun y => diracPrincipal f b s y + Z y (s y) :=
    funext (dirac_decomposition f b s)
  have hcov (i : Fin 3) : spinCov f b i (f.dirac b s) x =
      (∑ j, cliffL j (W i j)) + ((f.deriv i Z x) (s x) + Z x (v i x)) := by
    rw [hD, spinCov_add f hsum (spinEval_smooth hZ hs), spinCov_end f Z hZ hs]
    congr 1
    change spinCov f b i (fun y => ∑ j, cliffL j (v j y)) x = _
    rw [spinCov_sum f Finset.univ _ (fun j _ => hcv j)]
    exact Finset.sum_congr rfl fun j _ => spinCov_const_end f _ (hv j) i x
  have hcomm (j : Fin 3) : W (j+1) (j+2) - W (j+2) (j+1) =
      (∑ k, f.bracket (j+1) (j+2) k x • v k x) + imagCoeff (f.magnetic F x j) • s x :=
    spinCov_commutator f hF hs _ _ x
  have htrace := cliff_trace W
  simp_rw [hcomm, map_add, map_smul] at htrace
  rw [Finset.sum_add_distrib] at htrace
  change (∑ i, W i i) + (∑ i, cliffL i (spinCov f b i (f.dirac b s) x)) = _
  simp_rw [hcov, map_add, Finset.sum_add_distrib]
  simp only [diracRemainder, spinCliffImag, sum_apply, smul_apply, map_add, Finset.sum_add_distrib]
  dsimp only [v, b, Z] at htrace ⊢
  linear_combination (norm := abel) (exp := 1) htrace

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The derivative of the coupled Dirac operator with both entries varying.
The mixed derivative hypothesis records the spatial one-jet of the spinor. -/
theorem hasDerivAt_dirac (f : Frame I M) (b : ℝ → M → Fin 3 → ℝ) (s : ℝ → M → Spinor)
    (t : ℝ) (x : M) (p : Fin 3 → ℝ) (η : M → Spinor)
    (hb : ∀ j, HasDerivAt (fun z => b z x j) (p j) t)
    (hs : HasDerivAt (fun z => s z x) (η x) t)
    (hjet : ∀ j, HasDerivAt (fun z => f.deriv j (s z) x) (f.deriv j η x) t) :
    HasDerivAt (fun z => f.dirac (b z) (s z) x)
      (f.dirac (b t) η x + spinCliffImag p (s t x)) t := by
  have hc (j : Fin 3) : HasDerivAt (fun z => cliffL j (spinCov f (b z) j (s z) x))
      (cliffL j (spinCov f (b t) j η x + imagCoeff (p j) • s t x)) t := by
    apply ((cliffL j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    unfold spinCov
    have h := (imagCoeff.hasFDerivAt.comp_hasDerivAt t (hb j)).fun_smul hs
    exact ((hjet j).add h).congr_deriv (by simp only [Function.comp_apply, add_assoc])
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hc j)).add
    (((diracCorrection f x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hs)
  have he (z : ℝ) := dirac_decomposition f (b z) (s z) x
  apply hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he) |>.congr_deriv
  rw [dirac_decomposition]
  simp only [diracPrincipal, spinCliffImag, map_add, map_smul, sum_apply, smul_apply,
    Finset.sum_add_distrib, ContinuousLinearMap.coe_restrictScalars']
  abel

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}

private theorem spinCliff_magnetic_combine (m R C n : Fin 3 → ℝ) (r : ℝ) (s : Spinor)
    (hb : ∀ j, R j = m j - moment j s / 2 + r * n j - C j) :
    spinCliffImag C s - spinCliffImag m s + spinCliffImag R s =
      (spinPair s s / 2) • s + r • spinCliffImag n s := by
  have hcoeff (j : Fin 3) : imagCoeff (C j) - imagCoeff (m j) + imagCoeff (R j) =
      (-(1/2) : ℝ) • imagCoeff (moment j s) + r • imagCoeff (n j) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_sub, ← map_add]
    congr 1
    rw [hb]
    simp only [smul_eq_mul]
    ring
  have hlin : spinCliffImag C s - spinCliffImag m s + spinCliffImag R s =
      (-(1/2) : ℝ) • spinCliffImag (fun j => moment j s) s + r • spinCliffImag n s := by
    simp only [spinCliffImag, sum_apply, smul_apply, ← Finset.sum_sub_distrib,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul, ← add_smul, hcoeff, add_smul, smul_assoc, smul_assoc]
  rw [hlin, spinCliffImag_moment, smul_neg, smul_smul, ← neg_smul]
  congr 2
  ring

/-- If `w` is the temporal second derivative given by differentiating the
spinor flow equation, the spatial curvature cancels against the velocity of the
connection. The remaining cubic term is positive in the radial direction. -/
theorem cylinder_spinor_equation (g : Background a c) {h : OneForm I (M := M)}
    {dh : TwoForm I (M := M)} (hh : IsExteriorDerivative I h dh) (r : ℝ) (u : Configuration I M)
    (hF : IsExteriorDerivative I u.potential u.curvature) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s) (x : M) (w : Spinor)
    (hw : w = g.frame.dirac (g.frame.components u.potential)
        (g.frame.dirac (g.frame.components u.potential) s) x +
      spinCliffImag (magneticResidual g dh r u s x) (s x)) :
    let f := g.frame
    let b := f.components u.potential
    let v (j : Fin 3) := spinCov f b j s x
    spinRoughLap f b s x + w =
      (spinPair (s x) (s x) / 2) • s x + r • spinCliffImag (f.components a x) (s x) +
      diracRemainder f h x (s x, v) + diracCorrection f x (f.dirac b s x) := by
  dsimp only
  let f := g.frame
  let b := f.components u.potential
  let C := f.curl (f.components h) x
  have hm := spinCliff_magnetic_combine (f.magnetic u.curvature x) (magneticResidual g dh r u s x)
    C (f.components a x) r (s x) (fun j => by rw [magneticResidual, magnetic_eq_curl g.frame hh])
  have hsq := spin_laplace_dirac_principal g.frame h hF hs x
  rw [hw, dirac_decomposition g.frame _ (g.frame.dirac _ s)]
  calc
    _ = (spinRoughLap f b s x + diracPrincipal f b (f.dirac b s) x) +
        spinCliffImag (magneticResidual g dh r u s x) (s x) + diracCorrection f x (f.dirac b s x) := by
      dsimp [b, f]; abel
    _ = _ := by rw [hsq, ← hm]; dsimp [C, f, b]; abel

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- On a temporal-gauge downward trajectory the actual second time derivative
has the source used by `cylinder_spinor_equation`. -/
theorem spinor_acceleration (g : Background a c) (dh : TwoForm I (M := M)) (ρ : ℝ → ℝ)
    (u : ℝ → Configuration I M) (s η : ℝ → M → Spinor)
    (hs : ∀ t x, HasDerivAt (fun z => s z x) (η t x) t)
    (hflow : ∀ t x, η t x = -(g.frame.dirac (g.frame.components (u t).potential) (s t) x))
    (t : ℝ) (x : M)
    (hjet : ∀ j, HasDerivAt (fun z => g.frame.deriv j (s z) x) (g.frame.deriv j (η t) x) t)
    (hb : ∀ j, HasDerivAt (fun z => g.frame.components (u z).potential x j)
      (-magneticResidual g dh (ρ t) (u t) (s t) x j) t)
    (hη : ContMDiff I 𝓘(ℝ, Spinor) ∞ (η t)) :
    let f := g.frame
    let b := f.components (u t).potential
    HasDerivAt (fun z => η z x)
      (f.dirac b (f.dirac b (s t)) x + spinCliffImag (magneticResidual g dh (ρ t) (u t) (s t) x) (s t x)) t := by
  let f := g.frame
  let b (z : ℝ) := f.components (u z).potential
  let R := magneticResidual g dh (ρ t) (u t) (s t) x
  have hD := hasDerivAt_dirac f b s t x (-R) (η t) hb (hs t x) hjet
  have hneg : f.dirac (b t) (s t) = fun y => -(η t y) := by
    funext y
    rw [hflow, neg_neg]
  have hnegD : f.dirac (b t) (f.dirac (b t) (s t)) x = -f.dirac (b t) (η t) x := by
    rw [hneg, dirac_decomposition, dirac_decomposition]
    have hd (j : Fin 3) : f.deriv j (fun y => -(η t y)) x = -f.deriv j (η t) x :=
      DFunLike.congr_fun ((hη.mdifferentiable (by simp) x).hasMFDerivAt.neg).mfderiv (f.vec j x)
    simp only [diracPrincipal, spinCov, hd, smul_neg, ← neg_add, map_neg, Finset.sum_neg_distrib]
  have hR : spinCliffImag (-R) (s t x) = -(spinCliffImag R (s t x)) := by
    simp only [spinCliffImag, sum_apply, smul_apply, Pi.neg_apply, map_neg, neg_smul, Finset.sum_neg_distrib]
  apply hD.fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => hflow z x) |>.congr_deriv
  change -(f.dirac (b t) (η t) x + spinCliffImag (-R) (s t x)) = _
  rw [hR, hnegD]
  abel

end Submission.Lib.FramedRampEstimate
