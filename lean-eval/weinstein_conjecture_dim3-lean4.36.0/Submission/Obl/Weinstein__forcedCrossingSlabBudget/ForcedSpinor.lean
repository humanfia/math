-- Adapted from this LOT tree, o060/x0157 at 85118ab, ForcedSpinor.lean.
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.CylinderBarrier

/-! # Spinor confinement with a bounded additional magnetic source

The source may be harmonic and need not be a curvature. -/

noncomputable section
namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorMaximum Submission.Lib.ReebFlow
open Submission.Lib.FramedRampEstimate
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M}
structure ForcedTrajectory (g : Background a c) (dh : TwoForm I (M := M)) (F : ℝ → M → Fin 3 → ℝ) where
  field : ℝ → Configuration I M
  velocity : ℝ → M → Spinor
  continuous : Continuous (fun p : ℝ × M => (field p.1).spinor p.2)
  smooth : ∀ t, ContMDiff I 𝓘(ℝ, Spinor) ∞ (field t).spinor
  curvature : ∀ t, IsExteriorDerivative I (field t).potential (field t).curvature
  time_derivative : ∀ t x, HasDerivAt (fun z => (field z).spinor x) (velocity t x) t
  mixed_derivative : ∀ t x j, HasDerivAt (fun z => g.frame.deriv j (field z).spinor x)
    (g.frame.deriv j (velocity t) x) t
  spinor_eq : ∀ t x, velocity t x = -(g.frame.dirac (g.frame.components (field t).potential) (field t).spinor x)
  connection_eq : ∀ t x j, HasDerivAt (fun z => g.frame.components (field z).potential x j)
    (-(magneticResidual g dh 0 (field t) (field t).spinor x j + F t x j)) t


variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]

/-- The time and space Laplacians of the spinor square retain a positive quadratic
reaction after adding a bounded, possibly nonexact magnetic source. -/
theorem length_inequality (g : Background a c) (h : OneForm I (M := M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dh : TwoForm I (M := M)}, IsExteriorDerivative I h dh →
      ∀ {F : ℝ → M → Fin 3 → ℝ} (V : ForcedTrajectory g dh F) (t : ℝ) (x : M),
      let z (t : ℝ) (x : M) := spinPair ((V.field t).spinor x) ((V.field t).spinor x)
      z t x * (z t x - (2 * (∑ j, |F t x j|) + C)) ≤
        deriv (deriv (fun y => z y x)) t + frameScalarLap g.frame (z t) x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, hK, herror⟩ := cylinderError_bound g.frame h
  refine ⟨4 * K + 4 * K ^ 2, by positivity, ?_⟩
  intro dh hh F V t x
  let f := g.frame
  let s (y : ℝ) := (V.field y).spinor
  let q := V.velocity t x
  let b := f.components (V.field t).potential
  let v (j : Fin 3) := spinCov f b j (s t) x
  let z := spinPair (s t x) (s t x)
  let J : CylinderJet := ((s t x, v), q)
  let G := Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair q q)
  let e := cylinderError f h x J
  let m := spinPair (spinCliffImag (F t x) (s t x)) (s t x)
  have hhs := V.smooth t
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j) :=
    contMDiff_oneForm_apply (V.field t).potential (f.vec j)
  have hd : ContMDiff I 𝓘(ℝ, Spinor) ∞ (f.dirac b (s t)) := by
    simp_rw [funext (dirac_decomposition f b (s t))]
    exact (ContMDiff.sum fun j _ => ((cliffL j).restrictScalars ℝ).contDiff.contMDiff.comp
      (spinCov_smooth f hb hhs j)).add (spinEval_smooth (smooth_diracCorrection f) hhs)
  have hη : ContMDiff I 𝓘(ℝ, Spinor) ∞ (V.velocity t) := by
    rw [funext (V.spinor_eq t)]
    exact hd.neg
  let w := deriv (fun y => V.velocity y x) t
  let R := magneticResidual g dh 0 (V.field t) (s t) x
  have hacc := acceleration f (fun u => f.components (V.field u).potential) s V.velocity V.spinor_eq t x
    (R + F t x) (V.connection_eq t x) (V.time_derivative t x) (V.mixed_derivative t x) hη
  have htime := spinPair_time (s := fun y => s y x) (v := fun y => V.velocity y x)
    (fun y => V.time_derivative y x) hacc.differentiableAt.hasDerivAt
  change deriv (deriv (fun y => spinPair (s y x) (s y x))) t =
    2 * spinPair q q + 2 * spinPair w (s t x) at htime
  have hspace := spinPair_laplacian f b hb hhs x
  let w₀ := f.dirac b (f.dirac b (s t)) x + spinCliffImag R (s t x)
  have hsq := cylinder_spinor_equation g hh 0 (V.field t) (V.curvature t) hhs x w₀ rfl
  have hw : w = w₀ + spinCliffImag (F t x) (s t x) := by
    rw [show w = _ from hacc.deriv,cliff_add]
    dsimp only [w₀,b]
    abel
  have hdir : f.dirac b (s t) x = -q := by dsimp [q]; rw [V.spinor_eq, neg_neg]
  have he : spinRoughLap f b (s t) x + w =
      (z / 2) • (s t x) + spinCliffImag (F t x) (s t x) + e := by
    rw [hw,← add_assoc,hsq,zero_smul,add_zero]
    change _ + diracCorrection f x (f.dirac b (s t) x) + _ = _
    rw [hdir,map_neg]
    dsimp only [v,z,f,s,b,e,cylinderError,J]
    abel
  have hp := congrArg (fun U : Spinor => spinPair U (s t x)) he
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hp
  change spinPair (spinRoughLap f b (s t) x) (s t x) + spinPair w (s t x) =
    z / 2 * z + m + spinPair e (s t x) at hp
  have hz : 0 ≤ z := spinPair_nonneg _
  have hG : G ^ 2 = (∑ j, spinPair (v j) (v j)) + spinPair q q :=
    Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => spinPair_nonneg _) (spinPair_nonneg _))
  have hm : -m ≤ (∑ j, |F t x j|) * z := (neg_le_abs _).trans (cliff_pair _ _)
  have hJ : ‖e‖ ≤ K * (Real.sqrt z + G) := (herror x J).trans
    (mul_le_mul_of_nonneg_left (jet_norm_bound (s t x) v q) hK)
  have herr : -spinPair e (s t x) ≤ 2 * (K * (Real.sqrt z + G)) * Real.sqrt z :=
    (neg_le_abs _).trans ((spinPair_bound _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) (spin_norm_le _) (norm_nonneg _)
        (by positivity)))
  change z * (z - (2 * (∑ j, |F t x j|) + _)) ≤ deriv (deriv (fun y => spinPair (s y x) (s y x))) t + _
  rw [htime, hspace]
  change _ ≤ 2 * spinPair q q + 2 * spinPair w (s t x) +
    (2 * (∑ j, spinPair (v j) (v j)) + 2 * spinPair (spinRoughLap f b (s t) x) (s t x))
  have h1 : K * (Real.sqrt z)^2 = K * z := by rw [Real.sq_sqrt hz]
  have h2 : K^2 * (Real.sqrt z)^2 = K^2 * z := by rw [Real.sq_sqrt hz]
  nlinarith only [hG, hp, hm, herr, h1, h2, sq_nonneg (G - 2 * K * Real.sqrt z), sq_nonneg G]


/-- Every entire forced trajectory has a common spinor cap depending only on the
background, the fixed perturbation and the size of the magnetic forcing. -/
theorem entire_bound [T2Space M] (g : Background a c) (h : OneForm I (M := M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dh : TwoForm I (M := M)}, IsExteriorDerivative I h dh →
      ∀ {F : ℝ → M → Fin 3 → ℝ} (V : ForcedTrajectory g dh F) {D : ℝ},
      (∀ t x, ∑ j, |F t x j| ≤ D) → ∀ t x,
      realPair ((V.field t).spinor x) ((V.field t).spinor x) ≤ 2*D+C := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C,hC,length⟩ := length_inequality g h
  refine ⟨C,hC,?_⟩
  intro dh hh F V D bound t x
  let z (u : ℝ) (y : M) := spinPair ((V.field u).spinor y) ((V.field u).spinor y)
  let K := 2*D+C
  have cz : Continuous (Function.uncurry z) := (spinPair.continuous.comp V.continuous).clm_apply V.continuous
  have dz (y : M) (u : ℝ) : DifferentiableAt ℝ (fun v => z v y) u :=
    ((spinPair.hasFDerivAt.comp_hasDerivAt u (V.time_derivative u y)).clm_apply (V.time_derivative u y)).differentiableAt
  have hD : 0 ≤ D := (Finset.sum_nonneg (fun j _ => abs_nonneg (F t x j))).trans (bound t x)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have cap := CylinderBarrier.nonpos_of_square (fun u y => z u y-K) (cz.sub continuous_const)
    (fun y u => (dz y u).sub_const K) (fun u y pos hm => ?_) t x
  · have h : z t x ≤ K := sub_nonpos.mp cap
    simpa only [z,K,spinPair_value] using h
  · have spatial : IsLocalMax (z u) y := hm.mono fun y' h' => (sub_le_sub_iff_right K).mp h'
    have lap := frameScalarLap_nonpos g.frame (spinPair_smooth (V.smooth u) (V.smooth u)) spatial
    have e := (length hh V u y).trans (add_le_add le_rfl lap)
    change z u y*(z u y-(2*(∑ j, |F u y j|)+C)) ≤ deriv (deriv (fun s => z s y)) u+0 at e
    rw [add_zero] at e
    rw [deriv_sub_const_fun,sq]
    apply le_trans _ e
    exact mul_le_mul (sub_le_self _ hK) (by dsimp [K]; linarith [bound u y]) pos.le (spinPair_nonneg _)

end Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet
