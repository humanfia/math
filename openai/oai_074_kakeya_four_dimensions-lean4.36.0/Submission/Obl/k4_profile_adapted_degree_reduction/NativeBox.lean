import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Obl.k4_profile_adapted_degree_reduction.GlobalIdentity
import Submission.Obl.k4_stable_native_signal_oscillation.BasePolynomials
import Submission.Lib.K4PotentialPlaneMenus.TrajectoryPlaneTemplates
import Submission.Lib.K4ChartLifting.Sizes

/-!
# The native box: coordinates between the atlas native frame and the engine

The broad engine works on the unit box `Icc 0 1` of `Fin 3 → ℝ`. An atlas chart's native
frame has native time `τ ∈ [0,1]` and transverse coordinates `|w| ≤ K`. This file supplies:

* (a) `boxMap K` sends `[0,1] × [-K,K]²` into `[1/3, 2/3]³`. Its polynomial pull-back is
  `toBox K`, an algebra hom with `eval (boxMap K x) (toBox K P) = eval x P`.
* (b) Directional derivatives along `boxLin K v` transport, hence so do `clearedRow`,
  `cubicJet` and `disc`, with the scalings of the rescaled direction `3 • boxLin K v`.
* (c) Lines go to lines: `boxMap (z₀ + t d) = boxMap z₀ + t boxLin d`.
* (d) `liftOrig`: a box test lifted back to ORIGINAL coordinates. Values scale by `δ`, hidden
  derivatives by `B`, and second hidden derivatives by `B²/δ`. Degree and coefficient bounds
  are included.
* (e) The engine's line data of an atlas line. The hidden-quadratic coefficients
  `nb_quadA/B/C` are definitionally HiddenNative's `quadA/B/C`.

No o288 module is imported.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Obl.k4_stable_native_signal_oscillation
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-! ## (a) The box map -/

/-- The affine map sending the native region `[0,1] × [-K,K]²` into `[1/3, 2/3]³`. -/
def boxMap (K : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + x 0 / 3, 1 / 2 + x 1 / (6 * K), 1 / 2 + x 2 / (6 * K)]

/-- The linear part of `boxMap K`. -/
def boxLin (K : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 / 3, v 1 / (6 * K), v 2 / (6 * K)]

/-- The coordinate scale factors of the inverse map. -/
def nb_scale (K : ℝ) : Fin 3 → ℝ := ![3, 6 * K, 6 * K]

/-- The affine polynomials of the inverse of `boxMap K`. -/
def nb_invMap (K : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C 3 * X 0 - C 1, C (6 * K) * X 1 - C (3 * K), C (6 * K) * X 2 - C (3 * K)]

/-- The pull-back of a native polynomial to box coordinates. -/
def toBox (K : ℝ) : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  bind₁ (nb_invMap K)

theorem boxMap_apply_zero (K : ℝ) (x : Fin 3 → ℝ) : boxMap K x 0 = 1 / 3 + x 0 / 3 := rfl
theorem boxMap_apply_one (K : ℝ) (x : Fin 3 → ℝ) : boxMap K x 1 = 1 / 2 + x 1 / (6 * K) := rfl
theorem boxMap_apply_two (K : ℝ) (x : Fin 3 → ℝ) : boxMap K x 2 = 1 / 2 + x 2 / (6 * K) := rfl

theorem boxLin_apply_zero (K : ℝ) (v : Fin 3 → ℝ) : boxLin K v 0 = v 0 / 3 := rfl

theorem nb_eval_invMap (K : ℝ) (hK : K ≠ 0) (x : Fin 3 → ℝ) (i : Fin 3) :
    eval (boxMap K x) (nb_invMap K i) = x i := by
  fin_cases i <;> simp [nb_invMap, boxMap] <;> field_simp <;> ring

/-- Pull-back inverts the box map. -/
theorem eval_toBox (K : ℝ) (hK : K ≠ 0) (x : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    eval (boxMap K x) (toBox K P) = eval x P := by
  change eval (boxMap K x) (bind₁ (nb_invMap K) P) = eval x P
  rw [eval_bind₁']
  have hfun : (fun i => eval (boxMap K x) (nb_invMap K i)) = x :=
    funext (nb_eval_invMap K hK x)
  rw [hfun]

theorem nb_invMap_degree (K : ℝ) (i : Fin 3) : (nb_invMap K i).totalDegree ≤ 1 := by
  fin_cases i
  · exact deg1_sub (deg1_C_mul _ (deg1_X _)) (deg1_C _)
  · exact deg1_sub (deg1_C_mul _ (deg1_X _)) (deg1_C _)
  · exact deg1_sub (deg1_C_mul _ (deg1_X _)) (deg1_C _)

theorem totalDegree_toBox (K : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (toBox K P).totalDegree ≤ P.totalDegree :=
  totalDegree_bind₁_le_of_le_one _ (nb_invMap_degree K) P

theorem toBox_C (K : ℝ) (c : ℝ) : toBox K (C c) = C c := by
  change bind₁ (nb_invMap K) (C c) = C c
  exact bind₁_C_right _ _

/-- The native region goes inside `[1/3, 2/3]³`. -/
theorem boxMap_mem (K : ℝ) (hK : 0 < K) (x : Fin 3 → ℝ) (h0 : x 0 ∈ Icc (0 : ℝ) 1)
    (h1 : |x 1| ≤ K) (h2 : |x 2| ≤ K) (i : Fin 3) :
    1 / 3 ≤ boxMap K x i ∧ boxMap K x i ≤ 2 / 3 := by
  have hK6 : 0 < 6 * K := by positivity
  have hw (y : ℝ) (hy : |y| ≤ K) : 1 / 3 ≤ 1 / 2 + y / (6 * K) ∧ 1 / 2 + y / (6 * K) ≤ 2 / 3 := by
    have hlo := neg_abs_le y
    have hhi := le_abs_self y
    constructor
    · rw [← sub_nonneg]
      have : 1 / 2 + y / (6 * K) - 1 / 3 = (K + y) / (6 * K) := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hK6.le
    · rw [← sub_nonneg]
      have : 2 / 3 - (1 / 2 + y / (6 * K)) = (K - y) / (6 * K) := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hK6.le
  fin_cases i
  · simp only [boxMap]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    constructor <;> linarith [h0.1, h0.2]
  · exact hw _ h1
  · exact hw _ h2

/-- In particular the native region sits in the unit box with margin `1/3`. -/
theorem boxMap_mem_Icc (K : ℝ) (hK : 0 < K) (x : Fin 3 → ℝ) (h0 : x 0 ∈ Icc (0 : ℝ) 1)
    (h1 : |x 1| ≤ K) (h2 : |x 2| ≤ K) :
    boxMap K x ∈ Icc (0 : Fin 3 → ℝ) 1 ∧
      ∀ i, 1 / 3 ≤ boxMap K x i ∧ boxMap K x i + 1 / 3 ≤ 1 := by
  have hb := boxMap_mem K hK x h0 h1 h2
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ⟨(hb i).1, by linarith [(hb i).2]⟩⟩
  · have := (hb i).1
    change (0 : ℝ) ≤ boxMap K x i
    linarith
  · have := (hb i).2
    change boxMap K x i ≤ (1 : ℝ)
    linarith

/-! ## (b) Derivative transport -/

theorem nb_pderiv_invMap (K : ℝ) (i j : Fin 3) :
    pderiv j (nb_invMap K i) = if i = j then C (nb_scale K j) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nb_invMap, nb_scale, pderiv_X]

theorem nb_pderiv_toBox (K : ℝ) (j : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    pderiv j (toBox K P) = toBox K (pderiv j P) * C (nb_scale K j) := by
  change pderiv j (bind₁ (nb_invMap K) P) = bind₁ (nb_invMap K) (pderiv j P) * C (nb_scale K j)
  rw [pderiv_bind₁, Finset.sum_eq_single j]
  · rw [nb_pderiv_invMap, if_pos rfl]
  · intro i _ hij
    rw [nb_pderiv_invMap, if_neg hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- General transport of a directional derivative through the pull-back. -/
theorem nb_Dd_toBox_general (K : ℝ) (w : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    Dd w (toBox K P) = toBox K (Dd (fun j => nb_scale K j * w j) P) := by
  unfold polynomialDirectionalDerivative
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [nb_pderiv_toBox, map_mul, toBox_C, map_mul]
  ring

theorem nb_scale_boxLin (K : ℝ) (hK : K ≠ 0) (v : Fin 3 → ℝ) (j : Fin 3) :
    nb_scale K j * boxLin K v j = v j := by
  fin_cases j <;> simp [nb_scale, boxLin] <;> field_simp

/-- **Derivative transport.** -/
theorem Dd_toBox (K : ℝ) (hK : K ≠ 0) (v : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    Dd (boxLin K v) (toBox K P) = toBox K (Dd v P) := by
  rw [nb_Dd_toBox_general]
  congr 2
  funext j
  exact nb_scale_boxLin K hK v j

/-- The cleared rows transport. -/
theorem clearedRow_toBox (K : ℝ) (hK : K ≠ 0) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (v : Fin 3 → ℝ) :
    clearedRow a (toBox K b) (toBox K g) (boxLin K v) = toBox K (clearedRow a b g v) := by
  unfold clearedRow
  rw [Dd_toBox K hK, Dd_toBox K hK, Dd_toBox K hK]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, toBox_C]

/-- The cubic jets transport. -/
theorem cubicJet_toBox (K : ℝ) (hK : K ≠ 0) (v : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    cubicJet (boxLin K v) (toBox K P) = toBox K (cubicJet v P) := by
  unfold cubicJet
  rw [Dd_toBox K hK, Dd_toBox K hK, Dd_toBox K hK]

/-- The discriminant transports. -/
theorem disc_toBox (K : ℝ) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) :
    disc a (toBox K b) (toBox K g) = toBox K (disc a b g) := by
  unfold disc
  simp only [map_sub, map_mul, map_pow, toBox_C]

/-- The cubic jet is homogeneous of degree three in the direction. -/
theorem cubicJet_smul_dir (c : ℝ) (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    cubicJet (fun k => c * d k) P = C (c ^ 3) * cubicJet d P := by
  unfold cubicJet
  simp only [dirDeriv_smul_dir, dirDeriv_C_mul]
  rw [show (C (c ^ 3) : MvPolynomial (Fin 3) ℝ) = C c * C c * C c by
    rw [← C_mul, ← C_mul]; ring_nf]
  ring

/-- The rescaled box direction `3 • boxLin K v` has first coordinate `v 0`. -/
theorem nb_rescaled_zero (K : ℝ) (v : Fin 3 → ℝ) :
    (fun k => 3 * boxLin K v k) 0 = v 0 := by
  simp only [boxLin, Matrix.cons_val_zero]
  ring

/-- Rows along the rescaled direction scale by `9`. -/
theorem clearedRow_rescaled (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (K : ℝ) (v : Fin 3 → ℝ) :
    clearedRow a b g (fun k => 3 * boxLin K v k) = C 9 * clearedRow a b g (boxLin K v) := by
  rw [clearedRow_smul_dir]
  norm_num

/-- Cubic jets along the rescaled direction scale by `27`. -/
theorem cubicJet_rescaled (P : MvPolynomial (Fin 3) ℝ) (K : ℝ) (v : Fin 3 → ℝ) :
    cubicJet (fun k => 3 * boxLin K v k) P = C 27 * cubicJet (boxLin K v) P := by
  rw [cubicJet_smul_dir]
  norm_num

/-- Native rows and jets, read in the box along the rescaled direction. -/
theorem eval_clearedRow_box (K : ℝ) (hK : K ≠ 0) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (v x : Fin 3 → ℝ) :
    eval (boxMap K x) (clearedRow a (toBox K b) (toBox K g) (fun k => 3 * boxLin K v k)) =
      9 * eval x (clearedRow a b g v) := by
  rw [clearedRow_rescaled, map_mul, eval_C, clearedRow_toBox K hK, eval_toBox K hK]

theorem eval_cubicJet_box (K : ℝ) (hK : K ≠ 0) (P : MvPolynomial (Fin 3) ℝ)
    (v x : Fin 3 → ℝ) :
    eval (boxMap K x) (cubicJet (fun k => 3 * boxLin K v k) (toBox K P)) =
      27 * eval x (cubicJet v P) := by
  rw [cubicJet_rescaled, map_mul, eval_C, cubicJet_toBox K hK, eval_toBox K hK]

theorem eval_disc_box (K : ℝ) (hK : K ≠ 0) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    eval (boxMap K x) (disc a (toBox K b) (toBox K g)) = eval x (disc a b g) := by
  rw [disc_toBox, eval_toBox K hK]

/-! ## (c) Lines go to lines -/

theorem boxMap_line (K : ℝ) (z₀ d : Fin 3 → ℝ) (t : ℝ) :
    boxMap K (fun i => z₀ i + t * d i) = fun i => boxMap K z₀ i + t * boxLin K d i := by
  funext i
  fin_cases i <;> simp [boxMap, boxLin] <;> ring

/-! ## (d) Lifting a box test back to original coordinates -/

/-- The substitution from ORIGINAL graph coordinates `(t, y₁, y₂, x3)` to box coordinates;
the hidden coordinate is measured in units `δ/B`. -/
def nb_liftSubst (Fr : Frame) (δ B K : ℝ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  ![C (1 / 3) + C (1 / 3) * Fr.subst 0, C (1 / 2) + C (1 / (6 * K)) * Fr.subst 1,
    C (1 / 2) + C (1 / (6 * K)) * Fr.subst 2, C (B / δ) * Fr.subst 3]

/-- A box test lifted back to original coordinates, with values in original units. -/
def liftOrig (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  C δ * bind₁ (nb_liftSubst Fr δ B K) T

/-- The native hidden coordinate of a trajectory at native time `τ`. -/
def nb_hidden (Fr : Frame) (l : Trajectory) (τ : ℝ) : ℝ :=
  (Fr.normTraj l).2 2 + τ * (Fr.normTraj l).2 5

theorem nb_eval_liftSubst (Fr : Frame) (hq : Fr.q ≠ 0) (δ B K : ℝ) (l : Trajectory) (t : ℝ) :
    (fun i => eval (graphPoint l t) (nb_liftSubst Fr δ B K i)) =
      (Fin.snoc (boxMap K (TrajectoryPlaneTemplates.nativeBase Fr l ((t - Fr.t₀) / Fr.q)))
        ((B / δ) * nb_hidden Fr l ((t - Fr.t₀) / Fr.q)) : Fin 4 → ℝ) := by
  have hs := Fr.eval_subst hq l t
  have h (i : Fin 4) : eval (graphPoint l t) (Fr.subst i) =
      graphPoint (Fr.normTraj l) ((t - Fr.t₀) / Fr.q) i := congrFun hs i
  funext i
  induction i using Fin.lastCases with
  | last =>
      rw [Fin.snoc_last]
      have h3 := h 3
      simp only [nb_liftSubst, nb_hidden]
      change eval (graphPoint l t) (C (B / δ) * Fr.subst 3) = _
      rw [map_mul, eval_C, h3]
      simp [graphPoint]
  | cast i =>
      rw [Fin.snoc_castSucc]
      fin_cases i
      · have h0 := h 0
        change eval (graphPoint l t) (C (1 / 3) + C (1 / 3) * Fr.subst 0) = _
        simp only [map_add, map_mul, eval_C]
        rw [h0]
        simp [boxMap, graphPoint, TrajectoryPlaneTemplates.nativeBase, point]
        ring
      · have h1 := h 1
        change eval (graphPoint l t) (C (1 / 2) + C (1 / (6 * K)) * Fr.subst 1) = _
        simp only [map_add, map_mul, eval_C]
        rw [h1]
        simp [boxMap, graphPoint, TrajectoryPlaneTemplates.nativeBase, point]
        ring
      · have h2 := h 2
        change eval (graphPoint l t) (C (1 / 2) + C (1 / (6 * K)) * Fr.subst 2) = _
        simp only [map_add, map_mul, eval_C]
        rw [h2]
        simp [boxMap, graphPoint, TrajectoryPlaneTemplates.nativeBase, point]
        ring

/-- **Values of the lifted test.** -/
theorem eval_liftOrig (Fr : Frame) (hq : Fr.q ≠ 0) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ)
    (l : Trajectory) (t : ℝ) :
    eval (graphPoint l t) (liftOrig Fr δ B K T) =
      δ * eval (Fin.snoc (boxMap K (TrajectoryPlaneTemplates.nativeBase Fr l ((t - Fr.t₀) / Fr.q)))
        ((B / δ) * nb_hidden Fr l ((t - Fr.t₀) / Fr.q)) : Fin 4 → ℝ) T := by
  rw [liftOrig, map_mul, eval_C, eval_bind₁', nb_eval_liftSubst Fr hq]

theorem nb_pderiv_liftSubst (Fr : Frame) (δ B K : ℝ) (j : Fin 4) :
    pderiv (3 : Fin 4) (nb_liftSubst Fr δ B K j) = if j = 3 then C (B / δ) else 0 := by
  fin_cases j
  · change pderiv (3 : Fin 4) (C (1 / 3) + C (1 / 3) * Fr.subst 0) = _
    rw [map_add, pderiv_C, pderiv_C_mul, Fr.pderiv_three_subst_of_ne 0 (by decide)]
    simp
  · change pderiv (3 : Fin 4) (C (1 / 2) + C (1 / (6 * K)) * Fr.subst 1) = _
    rw [map_add, pderiv_C, pderiv_C_mul, Fr.pderiv_three_subst_of_ne 1 (by decide)]
    simp
  · change pderiv (3 : Fin 4) (C (1 / 2) + C (1 / (6 * K)) * Fr.subst 2) = _
    rw [map_add, pderiv_C, pderiv_C_mul, Fr.pderiv_three_subst_of_ne 2 (by decide)]
    simp
  · change pderiv (3 : Fin 4) (C (B / δ) * Fr.subst 3) = _
    rw [pderiv_C_mul, Fr.pderiv_three_subst_three]
    simp

theorem nb_pderiv_bind_liftSubst (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ) :
    pderiv (3 : Fin 4) (bind₁ (nb_liftSubst Fr δ B K) T) =
      bind₁ (nb_liftSubst Fr δ B K) (pderiv (3 : Fin 4) T) * C (B / δ) := by
  rw [pderiv_bind₁, Finset.sum_eq_single (3 : Fin 4)]
  · rw [nb_pderiv_liftSubst, if_pos rfl]
  · intro j _ hj
    rw [nb_pderiv_liftSubst, if_neg hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pderiv_liftOrig (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ) :
    pderiv (3 : Fin 4) (liftOrig Fr δ B K T) =
      C (δ * (B / δ)) * bind₁ (nb_liftSubst Fr δ B K) (pderiv (3 : Fin 4) T) := by
  rw [liftOrig, pderiv_C_mul, nb_pderiv_bind_liftSubst, C_mul]
  ring

theorem pderiv_pderiv_liftOrig (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ) :
    pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (liftOrig Fr δ B K T)) =
      C (δ * (B / δ) ^ 2) *
        bind₁ (nb_liftSubst Fr δ B K) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) T)) := by
  rw [pderiv_liftOrig, pderiv_C_mul, nb_pderiv_bind_liftSubst]
  simp only [map_mul, map_pow]
  ring

/-- **Hidden derivatives of the lifted test** scale by `B`. -/
theorem eval_pderiv_liftOrig (Fr : Frame) (hq : Fr.q ≠ 0) {δ : ℝ} (hδ : δ ≠ 0) (B K : ℝ)
    (T : MvPolynomial (Fin 4) ℝ) (l : Trajectory) (t : ℝ) :
    eval (graphPoint l t) (pderiv (3 : Fin 4) (liftOrig Fr δ B K T)) =
      B * eval (Fin.snoc (boxMap K (TrajectoryPlaneTemplates.nativeBase Fr l ((t - Fr.t₀) / Fr.q)))
        ((B / δ) * nb_hidden Fr l ((t - Fr.t₀) / Fr.q)) : Fin 4 → ℝ) (pderiv (Fin.last 3) T) := by
  rw [pderiv_liftOrig, map_mul, eval_C, eval_bind₁', nb_eval_liftSubst Fr hq]
  have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [hlast]
  field_simp

/-- **Second hidden derivatives of the lifted test** scale by `B²/δ`. -/
theorem eval_pderiv_pderiv_liftOrig (Fr : Frame) (hq : Fr.q ≠ 0) {δ : ℝ} (hδ : δ ≠ 0) (B K : ℝ)
    (T : MvPolynomial (Fin 4) ℝ) (l : Trajectory) (t : ℝ) :
    eval (graphPoint l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (liftOrig Fr δ B K T))) =
      B ^ 2 / δ * eval (Fin.snoc (boxMap K
        (TrajectoryPlaneTemplates.nativeBase Fr l ((t - Fr.t₀) / Fr.q)))
        ((B / δ) * nb_hidden Fr l ((t - Fr.t₀) / Fr.q)) : Fin 4 → ℝ)
        (pderiv (Fin.last 3) (pderiv (Fin.last 3) T)) := by
  rw [pderiv_pderiv_liftOrig, map_mul, eval_C, eval_bind₁', nb_eval_liftSubst Fr hq]
  have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [hlast]
  field_simp

theorem nb_liftSubst_degree (Fr : Frame) (δ B K : ℝ) (i : Fin 4) :
    (nb_liftSubst Fr δ B K i).totalDegree ≤ 1 := by
  fin_cases i
  · exact deg1_add (deg1_C _) (deg1_C_mul _ (Fr.totalDegree_subst_le 0))
  · exact deg1_add (deg1_C _) (deg1_C_mul _ (Fr.totalDegree_subst_le 1))
  · exact deg1_add (deg1_C _) (deg1_C_mul _ (Fr.totalDegree_subst_le 2))
  · exact deg1_C_mul _ (Fr.totalDegree_subst_le 3)

/-- The lifted test keeps the degree. -/
theorem totalDegree_liftOrig (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ) :
    (liftOrig Fr δ B K T).totalDegree ≤ T.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_bind₁_le_of_le_one _ (nb_liftSubst_degree Fr δ B K) T

/-- The common `ℓ¹` size of the lifting substitution. -/
def liftBound (Fr : Frame) (δ B K : ℝ) : ℝ :=
  (1 + |(6 * K)⁻¹| + |B / δ|) * Fr.substBound

theorem one_le_liftBound (Fr : Frame) (δ B K : ℝ) : 1 ≤ liftBound Fr δ B K := by
  have hS := Fr.one_le_substBound
  have h1 : 1 ≤ 1 + |(6 * K)⁻¹| + |B / δ| := by
    have := abs_nonneg (6 * K)⁻¹; have := abs_nonneg (B / δ); linarith
  unfold liftBound
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul h1 hS (by norm_num) (by linarith)

theorem coeffL1_liftSubst_le (Fr : Frame) (δ B K : ℝ) (i : Fin 4) :
    coeffL1 (nb_liftSubst Fr δ B K i) ≤ liftBound Fr δ B K := by
  have hS := Fr.one_le_substBound
  have hsub (j : Fin 4) := Fr.coeffL1_subst_le j
  have hK0 := abs_nonneg (6 * K)⁻¹
  have hB0 := abs_nonneg (B / δ)
  unfold liftBound
  fin_cases i
  · change coeffL1 (C (1 / 3) + C (1 / 3) * Fr.subst 0) ≤ _
    refine (coeffL1_add_le _ _).trans ?_
    rw [coeffL1_C]
    have h := (coeffL1_C_mul_le (1 / 3) (Fr.subst 0)).trans
      (mul_le_mul_of_nonneg_left (hsub 0) (abs_nonneg _))
    have h3 : |(1 : ℝ) / 3| = 1 / 3 := by norm_num
    rw [h3] at h ⊢
    nlinarith
  · change coeffL1 (C (1 / 2) + C (1 / (6 * K)) * Fr.subst 1) ≤ _
    refine (coeffL1_add_le _ _).trans ?_
    rw [coeffL1_C]
    have h := (coeffL1_C_mul_le (1 / (6 * K)) (Fr.subst 1)).trans
      (mul_le_mul_of_nonneg_left (hsub 1) (abs_nonneg _))
    have h2 : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
    have hinv : |1 / (6 * K)| = |(6 * K)⁻¹| := by rw [one_div]
    rw [h2]
    rw [hinv] at h
    nlinarith
  · change coeffL1 (C (1 / 2) + C (1 / (6 * K)) * Fr.subst 2) ≤ _
    refine (coeffL1_add_le _ _).trans ?_
    rw [coeffL1_C]
    have h := (coeffL1_C_mul_le (1 / (6 * K)) (Fr.subst 2)).trans
      (mul_le_mul_of_nonneg_left (hsub 2) (abs_nonneg _))
    have h2 : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
    have hinv : |1 / (6 * K)| = |(6 * K)⁻¹| := by rw [one_div]
    rw [h2]
    rw [hinv] at h
    nlinarith
  · change coeffL1 (C (B / δ) * Fr.subst 3) ≤ _
    have h := (coeffL1_C_mul_le (B / δ) (Fr.subst 3)).trans
      (mul_le_mul_of_nonneg_left (hsub 3) (abs_nonneg _))
    nlinarith

/-- **Coefficients of the lifted test.** -/
theorem abs_coeff_liftOrig_le (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ)
    (e : Fin 4 →₀ ℕ) :
    |(liftOrig Fr δ B K T).coeff e| ≤
      |δ| * (coeffL1 T * liftBound Fr δ B K ^ T.totalDegree) := by
  refine (abs_coeff_le_coeffL1 _ e).trans ?_
  refine (coeffL1_C_mul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (coeffL1_bind₁_le _ _ (one_le_liftBound Fr δ B K)
    (coeffL1_liftSubst_le Fr δ B K) T) (abs_nonneg _)

/-- The same with a coefficient bound on the box test. -/
theorem abs_coeff_liftOrig_le_of_coeff (Fr : Frame) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ)
    {D : ℕ} (hT : T.totalDegree ≤ D) {AT : ℝ} (hAT : ∀ m, |T.coeff m| ≤ AT) (e : Fin 4 →₀ ℕ) :
    |(liftOrig Fr δ B K T).coeff e| ≤
      |δ| * ((((D + 1) ^ 4 : ℕ) : ℝ) * AT * liftBound Fr δ B K ^ D) := by
  have hL1 := coeffL1_le_of_coeff_le T hT AT hAT
  have hS := one_le_liftBound Fr δ B K
  have hAT0 : 0 ≤ AT := (abs_nonneg _).trans (hAT 0)
  refine (abs_coeff_liftOrig_le Fr δ B K T e).trans ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc coeffL1 T * liftBound Fr δ B K ^ T.totalDegree
      ≤ ((((D + 1) ^ 4 : ℕ) : ℝ) * AT) * liftBound Fr δ B K ^ D :=
        mul_le_mul hL1 (pow_le_pow_right₀ hS hT) (by positivity) (by positivity)
    _ = _ := by ring

/-! ## (e) The engine's line data of an atlas line -/

/-- Box base of an atlas line. -/
def nb_lineBase (Fr : Frame) (K : ℝ) (l : Trajectory) : Fin 3 → ℝ :=
  boxMap K (TrajectoryPlaneTemplates.nativeBase Fr l 0)

/-- Box direction of an atlas line (first coordinate `1/3`). -/
def nb_lineDir (Fr : Frame) (K : ℝ) (l : Trajectory) : Fin 3 → ℝ :=
  boxLin K (TrajectoryPlaneTemplates.nativeDirection Fr l)

/-- Hidden intercept of an atlas line, in units `δ/B`. -/
def nb_lineX₀ (Fr : Frame) (δ B : ℝ) (l : Trajectory) : ℝ := (B / δ) * (Fr.normTraj l).2 2

/-- Hidden slope of an atlas line per unit native time, in units `δ/B`. -/
def nb_lineX₁ (Fr : Frame) (δ B : ℝ) (l : Trajectory) : ℝ := (B / δ) * (Fr.normTraj l).2 5

theorem nb_line_point (Fr : Frame) (K : ℝ) (l : Trajectory) (τ : ℝ) :
    (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i) =
      boxMap K (TrajectoryPlaneTemplates.nativeBase Fr l τ) := by
  rw [TrajectoryPlaneTemplates.nativeBase_row Fr l τ 0, boxMap_line]
  simp only [sub_zero, nb_lineBase, nb_lineDir]

theorem nb_line_hidden (Fr : Frame) (δ B : ℝ) (l : Trajectory) (τ : ℝ) :
    nb_lineX₀ Fr δ B l + τ * nb_lineX₁ Fr δ B l = (B / δ) * nb_hidden Fr l τ := by
  simp only [nb_lineX₀, nb_lineX₁, nb_hidden]
  ring

/-- The engine's line point is the lifted evaluation point. -/
theorem nb_line_snoc (Fr : Frame) (δ B K : ℝ) (l : Trajectory) (τ : ℝ) :
    (Fin.snoc (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i)
      (nb_lineX₀ Fr δ B l + τ * nb_lineX₁ Fr δ B l) : Fin 4 → ℝ) =
      Fin.snoc (boxMap K (TrajectoryPlaneTemplates.nativeBase Fr l τ))
        ((B / δ) * nb_hidden Fr l τ) := by
  rw [nb_line_point, nb_line_hidden]

/-- **Lifted values along the line, at original time `t₀ + q τ`.** -/
theorem eval_liftOrig_line (Fr : Frame) (hq : Fr.q ≠ 0) (δ B K : ℝ) (T : MvPolynomial (Fin 4) ℝ)
    (l : Trajectory) (τ : ℝ) :
    eval (graphPoint l (Fr.t₀ + Fr.q * τ)) (liftOrig Fr δ B K T) =
      δ * eval (Fin.snoc (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i)
        (nb_lineX₀ Fr δ B l + τ * nb_lineX₁ Fr δ B l) : Fin 4 → ℝ) T := by
  have hτ : (Fr.t₀ + Fr.q * τ - Fr.t₀) / Fr.q = τ := by field_simp; ring
  rw [eval_liftOrig Fr hq, hτ, nb_line_snoc]

theorem eval_pderiv_liftOrig_line (Fr : Frame) (hq : Fr.q ≠ 0) {δ : ℝ} (hδ : δ ≠ 0) (B K : ℝ)
    (T : MvPolynomial (Fin 4) ℝ) (l : Trajectory) (τ : ℝ) :
    eval (graphPoint l (Fr.t₀ + Fr.q * τ)) (pderiv (3 : Fin 4) (liftOrig Fr δ B K T)) =
      B * eval (Fin.snoc (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i)
        (nb_lineX₀ Fr δ B l + τ * nb_lineX₁ Fr δ B l) : Fin 4 → ℝ) (pderiv (Fin.last 3) T) := by
  have hτ : (Fr.t₀ + Fr.q * τ - Fr.t₀) / Fr.q = τ := by field_simp; ring
  rw [eval_pderiv_liftOrig Fr hq hδ, hτ, nb_line_snoc]

theorem eval_pderiv_pderiv_liftOrig_line (Fr : Frame) (hq : Fr.q ≠ 0) {δ : ℝ} (hδ : δ ≠ 0)
    (B K : ℝ) (T : MvPolynomial (Fin 4) ℝ) (l : Trajectory) (τ : ℝ) :
    eval (graphPoint l (Fr.t₀ + Fr.q * τ))
        (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (liftOrig Fr δ B K T))) =
      B ^ 2 / δ * eval (Fin.snoc (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i)
        (nb_lineX₀ Fr δ B l + τ * nb_lineX₁ Fr δ B l) : Fin 4 → ℝ)
        (pderiv (Fin.last 3) (pderiv (Fin.last 3) T)) := by
  have hτ : (Fr.t₀ + Fr.q * τ - Fr.t₀) / Fr.q = τ := by field_simp; ring
  rw [eval_pderiv_pderiv_liftOrig Fr hq hδ, hτ, nb_line_snoc]

/-- The box line stays inside the unit box with margin `1/3`, given the native chart bounds. -/
theorem nb_line_mem (Fr : Frame) (K : ℝ) (hK : 0 < K) (l : Trajectory) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hw : |TrajectoryPlaneTemplates.nativeBase Fr l τ 1| ≤ K ∧
      |TrajectoryPlaneTemplates.nativeBase Fr l τ 2| ≤ K) :
    (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i) ∈ Icc (0 : Fin 3 → ℝ) 1 ∧
      ∀ i, 1 / 3 ≤ (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i) i ∧
        (fun i => nb_lineBase Fr K l i + τ * nb_lineDir Fr K l i) i + 1 / 3 ≤ 1 := by
  rw [nb_line_point]
  have h0 : TrajectoryPlaneTemplates.nativeBase Fr l τ 0 = τ := by
    simp [TrajectoryPlaneTemplates.nativeBase, point]
  exact boxMap_mem_Icc K hK _ (by rw [h0]; exact hτ) hw.1 hw.2

/-- Box directions are bounded by native directions. -/
theorem abs_boxLin_le (K : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    |boxLin K v i| ≤ |v i| * (1 / 3 + |(6 * K)⁻¹|) := by
  have h3 := abs_nonneg (6 * K)⁻¹
  have key : ∀ (x c : ℝ), c ≤ 1 / 3 + |(6 * K)⁻¹| →
      |x| * c ≤ |x| * (1 / 3 + |(6 * K)⁻¹|) :=
    fun x c hc => mul_le_mul_of_nonneg_left hc (abs_nonneg x)
  fin_cases i
  · show |v 0 / 3| ≤ |v 0| * (1 / 3 + |(6 * K)⁻¹|)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_mul_one_div]
    exact key _ _ (by linarith)
  · show |v 1 / (6 * K)| ≤ |v 1| * (1 / 3 + |(6 * K)⁻¹|)
    rw [div_eq_mul_inv, abs_mul]
    exact key _ _ (by linarith)
  · show |v 2 / (6 * K)| ≤ |v 2| * (1 / 3 + |(6 * K)⁻¹|)
    rw [div_eq_mul_inv, abs_mul]
    exact key _ _ (by linarith)

/-- The hidden-quadratic coefficients; definitionally HiddenNative's `quadA/quadB/quadC`. -/
def nb_quadA (Q : MvPolynomial (Fin 4) ℝ) : ℝ := curvature Q (3 : Fin 4) / 2
def nb_quadB (Q : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  restrictBase (pderiv (3 : Fin 4) Q)
def nb_quadC (Q : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ := restrictBase Q

theorem nb_quadB_degree (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ 2) :
    (nb_quadB Q).totalDegree ≤ 1 :=
  (totalDegree_restrictBase _).trans
    ((Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le Q _).trans (by omega))

theorem nb_quadC_degree (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ 2) :
    (nb_quadC Q).totalDegree ≤ 2 :=
  (totalDegree_restrictBase _).trans hQ

theorem eval_nb_quad (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ 2) (z : Fin 3 → ℝ)
    (x : ℝ) :
    eval (Fin.snoc z x : Fin 4 → ℝ) Q =
      nb_quadA Q * x ^ 2 + eval z (nb_quadB Q) * x + eval z (nb_quadC Q) := by
  rw [eval_snoc_quadratic Q hQ z x]
  have hlast : (Fin.last 3 : Fin 4) = 3 := by decide
  rw [hlast]
  dsimp only [nb_quadA, nb_quadB, nb_quadC]
  ring

theorem eval_nb_quad_hidden (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ 2)
    (z : Fin 3 → ℝ) (x : ℝ) :
    eval (Fin.snoc z x : Fin 4 → ℝ) (pderiv (3 : Fin 4) Q) =
      eval z (nb_quadB Q) + 2 * nb_quadA Q * x := by
  have hh := quadratic_coordinate_derivative Q hQ (Fin.snoc z 0) (Fin.last 3) x
  simp only [Fin.snoc_last, zero_add, update_snoc_hidden] at hh
  have hlast : (Fin.last 3 : Fin 4) = 3 := by decide
  rw [hlast] at hh
  rw [hh]
  dsimp only [nb_quadB, nb_quadA]
  rw [eval_restrictBase]
  ring

/-- Generic: the engine's residual along the box line of an atlas line. -/
theorem lineResidual_box (Fr : Frame) (K : ℝ) (hK : K ≠ 0) (a : ℝ)
    (b g : MvPolynomial (Fin 3) ℝ) (l : Trajectory) (x₀ x₁ τ : ℝ) :
    lineResidual a (toBox K b) (toBox K g) (nb_lineBase Fr K l) (nb_lineDir Fr K l) x₀ x₁ τ =
      a * (x₀ + τ * x₁) ^ 2 +
        eval (TrajectoryPlaneTemplates.nativeBase Fr l τ) b * (x₀ + τ * x₁) +
        eval (TrajectoryPlaneTemplates.nativeBase Fr l τ) g := by
  unfold lineResidual
  rw [nb_line_point, eval_toBox K hK, eval_toBox K hK]

/-- Generic: the engine's hidden slope along the box line of an atlas line. -/
theorem lineSlope_box (Fr : Frame) (K : ℝ) (hK : K ≠ 0) (a : ℝ) (b : MvPolynomial (Fin 3) ℝ)
    (l : Trajectory) (x₀ x₁ τ : ℝ) :
    lineSlope a (toBox K b) (nb_lineBase Fr K l) (nb_lineDir Fr K l) x₀ x₁ τ =
      2 * a * (x₀ + τ * x₁) + eval (TrajectoryPlaneTemplates.nativeBase Fr l τ) b := by
  unfold lineSlope
  rw [nb_line_point, eval_toBox K hK]

/-- **The atlas line in the engine (residual).** For a native quadratic test `Q` and native
potential `P`, the engine's residual of the box data equals the native evaluation
`Q(native point) - P(native base)`. The native point
`Fin.snoc (nativeBase Fr l τ) ((B/δ) * nb_hidden Fr l τ)` is `HiddenNative.point Fr δ B l τ`
(by `HiddenNative.point_snoc`), so `HiddenNative.eval_test` turns it into original units. -/
theorem lineResidual_atlas (Fr : Frame) (K : ℝ) (hK : K ≠ 0) (δ B : ℝ)
    (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ 2) (P : MvPolynomial (Fin 3) ℝ)
    (l : Trajectory) (τ : ℝ) :
    lineResidual (nb_quadA Q) (toBox K (nb_quadB Q)) (toBox K (nb_quadC Q) - toBox K P)
        (nb_lineBase Fr K l) (nb_lineDir Fr K l) (nb_lineX₀ Fr δ B l) (nb_lineX₁ Fr δ B l) τ =
      eval (Fin.snoc (TrajectoryPlaneTemplates.nativeBase Fr l τ)
          ((B / δ) * nb_hidden Fr l τ) : Fin 4 → ℝ) Q -
        eval (TrajectoryPlaneTemplates.nativeBase Fr l τ) P := by
  rw [← map_sub, lineResidual_box Fr K hK, nb_line_hidden, eval_nb_quad Q hQ, map_sub]
  ring

/-- **The atlas line in the engine (hidden slope).** -/
theorem lineSlope_atlas (Fr : Frame) (K : ℝ) (hK : K ≠ 0) (δ B : ℝ)
    (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ 2) (l : Trajectory) (τ : ℝ) :
    lineSlope (nb_quadA Q) (toBox K (nb_quadB Q)) (nb_lineBase Fr K l) (nb_lineDir Fr K l)
        (nb_lineX₀ Fr δ B l) (nb_lineX₁ Fr δ B l) τ =
      eval (Fin.snoc (TrajectoryPlaneTemplates.nativeBase Fr l τ)
          ((B / δ) * nb_hidden Fr l τ) : Fin 4 → ℝ) (pderiv (3 : Fin 4) Q) := by
  rw [lineSlope_box Fr K hK, nb_line_hidden, eval_nb_quad_hidden Q hQ]
  ring

/-- The engine's quadratic test of the box data evaluates as the native test. -/
theorem eval_quadPoly_box (K : ℝ) (hK : K ≠ 0) (Q : MvPolynomial (Fin 4) ℝ)
    (hQ : Q.totalDegree ≤ 2) (z : Fin 3 → ℝ) (x : ℝ) :
    eval (Fin.snoc (boxMap K z) x : Fin 4 → ℝ)
        (quadPoly (nb_quadA Q) (toBox K (nb_quadB Q)) (toBox K (nb_quadC Q))) =
      eval (Fin.snoc z x : Fin 4 → ℝ) Q := by
  rw [eval_nb_quad Q hQ]
  simp only [quadPoly, map_add, map_mul, map_pow, eval_C, eval_X, Fin.snoc_last,
    eval_hiddenLift, eval_toBox K hK]

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
