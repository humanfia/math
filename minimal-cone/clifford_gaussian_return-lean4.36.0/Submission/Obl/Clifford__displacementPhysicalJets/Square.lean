import Submission.Lib.CliffordElliptic.Jets

/-! # Descent of a jet through coordinate squares

Differentiating twice in coordinate j of the source gives the shifted
Euler operator on the pullback of the j-th derivative. This operator
can be inverted on jets at zero, by commuting it with the coordinate
derivatives. No control away from zero is needed.
-/
open Filter Set CliffordGaussianReturn
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic (UJ J)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementPhysicalJets

abbrev Inc := Fin 4 → ℝ

variable {I : Type} {n : ℕ} {f : Inc → ℝ} {u : I → Inc → ℝ}

/-- Put together the estimates on all rows of the last derivative. -/
theorem from_axes (hs : ∀ a, ContDiffAt ℝ ∞ (u a) 0)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖u a 0‖ ≤ C)
    (hd : ∀ i, UJ {0} n (fun a => dir (axis i) (u a))) :
    UJ {0} (n+1) u := by
  refine ⟨by simpa using hs, ?_⟩
  rintro (_ | j) hj
  · simpa using hb
  choose C hC h using fun i => UJ.bound (hd i) j (Nat.le_of_succ_le_succ hj)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  rintro a x (rfl : x = 0)
  simp only [Pi.one_apply, mul_one, ← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun i _ => hC i)
  intro m
  refine (iteratedFDeriv ℝ j (fderiv ℝ (u a)) 0 m).opNorm_le_bound
    (mul_nonneg (Finset.sum_nonneg fun i _ => hC i) (by positivity)) ?_
  intro v
  have hv : ∑ i, v i • axis i = v := by ext i; simp [axis, Pi.single_apply]
  conv => lhs; rw [← hv, map_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, norm_smul, mul_comm _ ‖v‖]
  refine mul_le_mul (norm_le_pi_norm v i) ?_ (norm_nonneg _) (norm_nonneg _)
  let L := ContinuousLinearMap.apply ℝ ℝ (axis i : Inc)
  have he : iteratedFDeriv ℝ j (dir (axis i) (u a)) 0 m =
      iteratedFDeriv ℝ j (fderiv ℝ (u a)) 0 m (axis i) := by
    change iteratedFDeriv ℝ j (L ∘ fderiv ℝ (u a)) 0 m = _
    rw [L.iteratedFDeriv_comp_left (deriv_smooth (hs a)) (by simp)]
    rfl
  rw [← he]
  exact ((iteratedFDeriv ℝ j (dir (axis i) (u a)) 0).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (h i a 0 rfl) (by positivity))

def eulerRow (i : Fin 4) (c : ℝ) (f : Inc → ℝ) (x : Inc) :=
  c * f x + 2 * x i * dir (axis i) f x

theorem eulerRow_dir (hf : ContDiffAt ℝ ∞ f 0) (i j : Fin 4) (c : ℝ) :
    dir (axis j) (eulerRow i c f) =ᶠ[𝓝 0]
      eulerRow i (c + 2 * axis j i) (dir (axis j) f) := by
  filter_upwards [(hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with x hx
  have h := (hx.differentiableAt (by simp)).hasFDerivAt
  have h' := ((hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hdir (a : Fin 4) := h'.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (axis a : Inc) x)
  have hd := (h.const_mul c).add (((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul 2).mul (hdir i))
  have hcomm := (hx.isSymmSndFDerivAt (by simp)).eq (axis j) (axis i)
  unfold eulerRow dir
  erw [hd.fderiv, (hdir j).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, hcomm]
  by_cases hji : i = j
  · subst j; ring
  · rw [show axis j i = 0 by simp [axis, hji]]; ring

theorem invert_eulerRow (hu : ∀ a, ContDiffAt ℝ ∞ (u a) 0)
    (i : Fin 4) {c : ℝ} (hc : 1 ≤ c)
    (h : UJ {0} n (fun a => eulerRow i c (u a))) : UJ {0} n u := by
  induction n generalizing u c
  all_goals
    have h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖u a 0‖ ≤ C := by
      obtain ⟨C,hC,H⟩ := UJ.bound h 0 (Nat.zero_le _)
      refine ⟨C,hC,fun a => ?_⟩
      have he := H a 0 rfl
      simp only [norm_iteratedFDeriv_zero, eulerRow, Pi.zero_apply, mul_zero, zero_mul, add_zero,
        norm_mul, Real.norm_of_nonneg (zero_le_one.trans hc)] at he
      exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans he
  case zero =>
    refine ⟨by simpa using hu, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa using h0
  case succ n ih =>
    apply from_axes hu h0
    intro j
    have hj : 0 ≤ axis j i := by simp [axis, Pi.single_apply]; split <;> norm_num
    have h1 : UJ {0} n (fun a => eulerRow i (c + 2 * axis j i) (dir (axis j) (u a))) := by
      apply (h.dir le_rfl (axis j)).congr
      rintro a x (rfl : x = 0)
      exact (eulerRow_dir (hu a) i j c).symm
    apply ih (fun a => dir_smooth (hu a) _) (by linarith : 1 ≤ c + 2 * axis j i) h1

def squares (x : Inc) : Inc := fun i => x i ^ 2

theorem squares_zero : squares 0 = 0 := by ext; simp [squares]

theorem squares_smooth : ContDiff ℝ ∞ squares := by
  exact contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).pow 2

theorem squares_axis (x : Inc) (i : Fin 4) :
    fderiv ℝ squares x (axis i) = (2 * x i) • axis i := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).pow 2).fderiv
  change fderiv ℝ (fun y : Inc => id y ^ 2) x (axis i) = _
  rw [hd]
  ext j
  by_cases h : j = i
  · subst j; simp [axis, two_mul]
  · simp [axis, h]

theorem square_row (hf : ContDiffAt ℝ ∞ f 0) (i : Fin 4) :
    dir (axis i) (dir (axis i) (f ∘ squares)) =ᶠ[𝓝 0]
      eulerRow i 2 (dir (axis i) f ∘ squares) := by
  have h0 : Tendsto squares (𝓝 0) (𝓝 0) :=
    by simpa only [squares_zero] using squares_smooth.continuous.tendsto (0 : Inc)
  let g := dir (axis i) f ∘ squares
  have hg : ContDiffAt ℝ ∞ g 0 := by
    apply ContDiffAt.comp _ _ squares_smooth.contDiffAt
    rw [squares_zero]
    exact dir_smooth hf _
  have h1 : dir (axis i) (f ∘ squares) =ᶠ[𝓝 0] (fun x => 2 * x i) * g := by
    filter_upwards [h0.eventually (near_diff hf)] with x hx
    rw [dir, fderiv_comp x hx (squares_smooth.differentiable (by simp) x),
      ContinuousLinearMap.comp_apply, squares_axis, map_smul]
    rfl
  filter_upwards [h1.fderiv (𝕜 := ℝ), near_diff hg] with x hx hd
  have hd' := ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul 2).mul hd.hasFDerivAt
  rw [dir, hx, hd'.fderiv]
  change _ = 2 * g x + 2 * x i * dir (axis i) g x
  simp [dir, axis, add_comm, mul_comm]

/-- Uniform bounds at zero for a smooth family in signed coordinates,
from bounds in the original coordinates through twice the order. -/
theorem of_squares (hu : ∀ a, ContDiffAt ℝ ∞ (u a) 0)
    (h : UJ {0} (2*n) (fun a => u a ∘ squares)) : UJ {0} n u := by
  induction n generalizing u
  all_goals
    have h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖u a 0‖ ≤ C := by
      simpa [squares_zero] using UJ.bound h 0 (Nat.zero_le _)
  case zero =>
    refine ⟨by simpa using hu, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa using h0
  case succ n ih =>
    apply from_axes hu h0
    intro i
    apply ih (fun a => dir_smooth (hu a) _)
    apply invert_eulerRow _ i (by norm_num : (1:ℝ) ≤ 2)
    · apply ((h.dir (m := 2*n+1) (by omega) (axis i)).dir le_rfl (axis i)).congr
      rintro a x (rfl : x = 0)
      exact (square_row (hu a) i).symm
    · intro a
      apply ContDiffAt.comp _ _ squares_smooth.contDiffAt
      rw [squares_zero]
      exact dir_smooth (hu a) _

end Submission.Obl.Clifford__displacementPhysicalJets
