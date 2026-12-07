import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ReactionBound
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PowerBarrier
import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.ODE

open Set
open scoped BigOperators

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

noncomputable def roundCoefficient {n : ℕ} (R : CurvatureArray n) : ℝ :=
  scal R / ((n : ℝ) * ((n : ℝ) - 1))

noncomputable def scalarFree {n : ℕ} (R : CurvatureArray n) : CurvatureArray n :=
  R - roundCoefficient R • round n

noncomputable def defectEnergy {n : ℕ} (R : CurvatureArray n) : ℝ :=
  tensorPair (scalarFree R) (scalarFree R)

theorem round_denominator_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) * ((n : ℝ) - 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

theorem scalarFree_alg {n : ℕ} {R : CurvatureArray n} (hR : Alg R) :
    Alg (scalarFree R) := hR.sub (alg_round.smul _)

theorem scalarFree_trace {n : ℕ} (hn : 2 ≤ n) (R : CurvatureArray n) :
    scal (scalarFree R) = 0 := by
  change (scalCLM n) (R - roundCoefficient R • round n) = 0
  rw [map_sub, map_smul]
  change scal R - roundCoefficient R * scal (round n) = 0
  rw [scal_round, roundCoefficient]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (ne_of_gt (round_denominator_pos hn))).symm

theorem scalarFree_add_round {n : ℕ} (R : CurvatureArray n) :
    scalarFree R + roundCoefficient R • round n = R := sub_add_cancel _ _

theorem roundCoefficient_reaction_lower {n : ℕ} (hn : 2 ≤ n)
    (R : CurvatureArray n) (hR : Alg R) :
    2 * ((n : ℝ) - 1) * (roundCoefficient R) ^ 2 ≤ roundCoefficient (Q R) := by
  have htrace := scalarFree_trace hn R
  have hfree := scalarFree_alg hR
  have hnorm : 0 ≤ normSq (ric (scalarFree R)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  have hQ := congrArg scal (Q_add_round hfree (roundCoefficient R))
  rw [scalarFree_add_round, scal_add, scal_add, scal_smul, scal_smul,
    scal_kn, htrace, mul_zero, mul_zero, add_zero, scal_round, scal_Q hfree] at hQ
  change _ ≤ scal (Q R) / ((n : ℝ) * ((n : ℝ) - 1))
  apply (le_div_iff₀ (round_denominator_pos hn)).mpr
  rw [hQ]
  linarith only [hnorm]

theorem hasDerivWithinAt_roundCoefficient {n : ℕ} {R : ℝ → CurvatureArray n}
    {R' : CurvatureArray n} {s : Set ℝ} {t : ℝ}
    (hR : HasDerivWithinAt R R' s t) :
    HasDerivWithinAt (fun u => roundCoefficient (R u)) (roundCoefficient R') s t := by
  exact ((scalCLM n).hasFDerivAt.comp_hasDerivWithinAt t hR).div_const _

theorem hasDerivWithinAt_scalarFree {n : ℕ} {R : ℝ → CurvatureArray n}
    {R' : CurvatureArray n} {s : Set ℝ} {t : ℝ}
    (hR : HasDerivWithinAt R R' s t) :
    HasDerivWithinAt (fun u => scalarFree (R u)) (scalarFree R') s t := by
  exact hR.sub ((hasDerivWithinAt_roundCoefficient hR).smul_const (round n))

theorem hasDerivWithinAt_tensorEnergy {n : ℕ} {R : ℝ → CurvatureArray n}
    {R' : CurvatureArray n} {s : Set ℝ} {t : ℝ}
    (hR : HasDerivWithinAt R R' s t) :
    HasDerivWithinAt (fun u => tensorPair (R u) (R u)) (2 * tensorPair (R t) R') s t := by
  have hd (i j k l : Fin n) :
      HasDerivWithinAt (fun u => R u i j k l) (R' i j k l) s t :=
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hR i) j) k) l)
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
        HasDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ => (hd i j k l).mul (hd i j k l)))))
  convert h using 1
  · rfl
  simp only [tensorPair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem hasDerivWithinAt_defectEnergy {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ → CurvatureArray n} {s : Set ℝ} {t : ℝ}
    (hAlg : Alg (R t)) (hR : HasDerivWithinAt R (Q (R t)) s t) :
    HasDerivWithinAt (fun u => defectEnergy (R u))
      (2 * tensorPair (scalarFree (R t)) (Q (R t))) s t := by
  have h := hasDerivWithinAt_tensorEnergy (hasDerivWithinAt_scalarFree hR)
  have hfree := scalarFree_alg hAlg
  have horth := tensorPair_round_of_tracefree (scalarFree (R t)) hfree.1
    (last_skew hfree) (scalarFree_trace hn (R t))
  convert h using 1
  · rfl
  change _ = 2 * tensorPair (scalarFree (R t)) (Q (R t) - roundCoefficient (Q (R t)) • round n)
  rw [tensorPair_sub_right, tensorPair_smul_right, horth, mul_zero, sub_zero]

theorem defectEnergy_reaction_upper {n : ℕ} (hn : 3 ≤ n)
    (R : CurvatureArray n) (hR : Alg R) (hc : 0 ≤ roundCoefficient R) :
    2 * tensorPair (scalarFree R) (Q R) ≤
      4 * ((n : ℝ) - 2) * roundCoefficient R * defectEnergy R +
        10 * (n : ℝ) ^ 6 * defectEnergy R * Real.sqrt (defectEnergy R) := by
  have h := tracefree_round_reaction_bound hn (scalarFree R) (scalarFree_alg hR)
    (roundCoefficient R) hc (scalarFree_trace (by omega) R)
  rwa [scalarFree_add_round] at h

theorem curvature_ode_algebraic {n : ℕ} {R : ℝ → CurvatureArray n} {a b : ℝ}
    (hinit : Alg (R a))
    (hR : ∀ t ∈ Icc a b, HasDerivWithinAt R (Q (R t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, Alg (R t) :=
  subspace_mem_of_deriv (algSpace n) Q contDiff_Q.locallyLipschitz
    (fun _ h => h.Q) hinit hR

noncomputable def pinchingExponent (n : ℕ) : ℝ := 2 - 1 / ((n : ℝ) - 1)

theorem pinchingExponent_mul {n : ℕ} (hn : 2 ≤ n) :
    pinchingExponent n * ((n : ℝ) - 1) = 2 * (n : ℝ) - 3 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold pinchingExponent
  rw [sub_mul, div_mul_cancel₀ _ (by linarith : (n : ℝ) - 1 ≠ 0)]
  ring

theorem pinchingExponent_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < pinchingExponent n ∧ pinchingExponent n < 2 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have he := pinchingExponent_mul (by omega : 2 ≤ n)
  constructor
  · exact (mul_pos_iff_of_pos_right hd).mp (by rw [he]; linarith)
  · unfold pinchingExponent
    have := one_div_pos.mpr hd
    linarith

/-- A convex power-pinching region for curvature, with scalar curvature at
least half that of the unit round tensor. -/
def powerPinchingSet (n : ℕ) (ε : ℝ) : Set (CurvatureArray n) :=
  {R | Alg R ∧ 1 ≤ 2 * roundCoefficient R ∧
    defectEnergy R ≤ ε ^ 2 * (2 * roundCoefficient R) ^ pinchingExponent n}

theorem powerPinchingSet_ode_invariant {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 10 * (n : ℝ) ^ 6 * ε < 1) :
    Invariant Q (powerPinchingSet n ε) := by
  intro R T hinit hR t ht
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hAlg := curvature_ode_algebraic hinit.1 hR
  let c : ℝ → ℝ := fun u => 2 * roundCoefficient (R u)
  let c' : ℝ → ℝ := fun u => 2 * roundCoefficient (Q (R u))
  let N : ℝ → ℝ := fun u => defectEnergy (R u)
  let N' : ℝ → ℝ := fun u => 2 * tensorPair (scalarFree (R u)) (Q (R u))
  have hcderiv (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt c (c' u) (Icc 0 T) u :=
    (hasDerivWithinAt_roundCoefficient (hR u hu)).const_mul 2
  have hNderiv (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt N (N' u) (Icc 0 T) u :=
    hasDerivWithinAt_defectEnergy (by omega) (hAlg u hu) (hR u hu)
  have hcreact (u : ℝ) (hu : u ∈ Ico 0 T) :
      ((n : ℝ) - 1) * (c u) ^ 2 ≤ c' u := by
    have h := roundCoefficient_reaction_lower (by omega) (R u) (hAlg u ⟨hu.1, hu.2.le⟩)
    dsimp [c, c']
    nlinarith only [h]
  have hclow : ∀ u ∈ Icc 0 T, 1 ≤ c u :=
    positive_scalar_barrier hd zero_lt_one
      (fun u hu => (hcderiv u hu).continuousWithinAt)
      (fun u hu => derivWithin_Icc_right (hcderiv u ⟨hu.1, hu.2.le⟩) hu)
      hcreact hinit.2.1
  have hp := pinchingExponent_bounds hn
  have hgap : 2 * ((n : ℝ) - 2) + 10 * (n : ℝ) ^ 6 * ε <
      pinchingExponent n * ((n : ℝ) - 1) := by
    rw [pinchingExponent_mul (by omega)]
    linarith
  have henergy := power_barrier_invariant hε (by positivity : 0 ≤ 10 * (n : ℝ) ^ 6)
    hp.1 hp.2.le hgap
    (fun u hu => (hcderiv u hu).continuousWithinAt)
    (fun u hu => (hNderiv u hu).continuousWithinAt)
    (fun u hu => derivWithin_Icc_right (hcderiv u ⟨hu.1, hu.2.le⟩) hu)
    (fun u hu => derivWithin_Icc_right (hNderiv u ⟨hu.1, hu.2.le⟩) hu)
    hclow hcreact (by
      intro u hu
      have hc₀ : 0 ≤ roundCoefficient (R u) := by
        have hl := hclow u ⟨hu.1, hu.2.le⟩
        dsimp [c] at hl
        linarith
      have h := defectEnergy_reaction_upper hn (R u) (hAlg u ⟨hu.1, hu.2.le⟩) hc₀
      dsimp [c, N, N']
      nlinarith only [h]) hinit.2.2
  exact ⟨hAlg t ht, hclow t ht, henergy t ht⟩

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
