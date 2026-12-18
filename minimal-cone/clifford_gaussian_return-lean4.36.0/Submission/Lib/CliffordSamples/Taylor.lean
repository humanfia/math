import Submission.Lib.CliffordJacobi
import Mathlib.Analysis.Calculus.MeanValue

/-! # Finite samples of signed profiles

A word indexes a partial derivative. Each test of the symmetry or
Taylor remainder uses finitely many real entries, at at most two points.
No continuity of the array or of its bounds is assumed. -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter Metric
open scoped Topology ContDiff NNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSamples

abbrev Word := List (Option Idx)
abbrev Data := Point → Word → ℝ
abbrev Budget := Point → Word → ℝ≥0

def read (A : Data) (w : Word) (p : Point) := A p w

def basis : Option Idx → Point
  | none => timeDir
  | some i => space i

def partials (F : Profile) : Word → Profile
  | [] => F
  | i :: w => dir (basis i) (partials F w)

def record (F : Profile) : Data := fun p w => partials F w p

def coord (i : Idx) : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ X ℝ)

def slopeMap (J : Word → ℝ) (w : Word) : Point →L[ℝ] ℝ :=
  (∑ i : Idx, J (some i :: w) • coord i) +
    J (none :: w) • ContinuousLinearMap.snd ℝ X ℝ

theorem slope_apply (J : Word → ℝ) (w : Word) (v : Point) :
    slopeMap J w v = (∑ i, J (some i :: w) * v.1 i) + J (none :: w) * v.2 := by
  simp [slopeMap,coord,sum_apply]

theorem slope_basis (J : Word → ℝ) (w : Word) (i : Option Idx) :
    slopeMap J w (basis i) = J (i :: w) := by
  rw [slope_apply]
  cases i with
  | none => simp [basis,timeDir]
  | some i =>
    rw [basis]
    delta space axis
    simp [Pi.single_apply]

theorem slope_record (F : Profile) (w : Word) (p : Point) :
    slopeMap (record F p) w = fderiv ℝ (partials F w) p := by
  apply ContinuousLinearMap.ext; intro v
  rw [slope_apply]
  have hv : v = (v.1, (0 : ℝ)) + v.2 • timeDir := by simp [timeDir, Prod.mk_add_mk]
  conv => rhs; rw [hv]
  rw [map_add, map_smul, smul_eq_mul, fderiv_dot, dot_def]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact mul_comm _ _

inductive Sample
  | scale (p : Point) (a : ℝ) (hs : 0 ≤ p.2) (ha : 0 < a)
  | block (x y : X) (s : ℝ) (hs : 0 ≤ s) (he : sameBlocks x y)
  | odd (p : Point) (hs : 0 ≤ p.2)
  | taylor (p q : Point) (w : Word) (hp : p ≠ 0) (h : ‖q - p‖ ≤ ‖p‖ / 2)

/-- A sample passes when its discrepancy is nonpositive. -/
def error (B : Budget) (A : Data) : Sample → ℝ
  | .scale p a _ _ => |A (rescale a p) [] - a * A p []|
  | .block x y s _ _ => |A (x,s) [] - A (y,s) []|
  | .odd p _ => |A (swap p.1,p.2) [] + A p []|
  | .taylor p q w _ _ =>
      |A q w - A p w - slopeMap (A p) w (q-p)| - (B p w : ℝ) * ‖q-p‖ ^ 2

theorem entry (p : Point) (w : Word) : Continuous (fun A : Data => A p w) :=
  (continuous_apply w).comp (continuous_apply p)

theorem error_cont (B : Budget) (i : Sample) : Continuous (fun A => error B A i) := by
  cases i with
  | scale p a _ _ => exact ((entry _ _).sub (continuous_const.mul (entry _ _))).abs
  | block x y s _ _ => exact ((entry _ _).sub (entry _ _)).abs
  | odd p _ => exact ((entry _ _).add (entry _ _)).abs
  | taylor p q w _ _ =>
    simp only [error,slope_apply]
    fun_prop

variable {A : Data} {B : Budget} {p : Point} {H : Profile}

theorem has_slope (h : ∀ i, error B A i ≤ 0) (hp : p ≠ 0) (w : Word) :
    HasFDerivAt (read A w) (slopeMap (A p) w) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h₀ : 0 < ‖p‖ / 2 := half_pos (norm_pos_iff.mpr hp)
  have hc' : (B p w : ℝ) * ‖(0 : Point)‖ < c := by simpa
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (show ‖(0 : Point)‖ < ‖p‖/2
    by simpa)), (continuousAt_const.mul continuousAt_id.norm).eventually
      (gt_mem_nhds hc')] with v hv hv'
  have hv₀ : ‖p + v - p‖ ≤ ‖p‖ / 2 := by simpa using le_of_lt hv
  have hi := h (.taylor p (p + v) w hp hv₀)
  simp only [error, add_sub_cancel_left, sub_nonpos] at hi
  rw [Real.norm_eq_abs]
  apply hi.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hv') (norm_nonneg _)

theorem smooth_of_tests (h : ∀ i, error B A i ≤ 0) (w : Word) :
    ContDiffOn ℝ ∞ (read A w) {0}ᶜ := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hp => (has_slope h hp w).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton]
    refine ⟨fun _ hp => (has_slope h hp w).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have he : EqOn (fderiv ℝ (read A w)) (fun q => slopeMap (A q) w) {0}ᶜ :=
      fun _ hp => (has_slope h hp w).fderiv
    apply ContDiffOn.congr _ he
    delta slopeMap
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro i _
      exact (ih (some i :: w)).smul contDiffOn_const
    · exact (ih (none :: w)).smul contDiffOn_const

theorem signed_of_tests (h : ∀ i, error B A i ≤ 0) : Variation (read A []) := by
  refine ⟨smooth_of_tests h _, fun x s hs a ha => ?_, fun x y s hs he => ?_,
    fun x s hs => ?_⟩
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (h (.scale (x,s) a hs ha)))
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (h (.block x y s hs he)))
  · exact eq_neg_of_add_eq_zero_left (abs_nonpos_iff.mp (h (.odd (x,s) hs)))

theorem record_of_tests (h : ∀ i, error B A i ≤ 0) (hp : p ≠ 0) :
    record (read A []) p = A p := by
  funext w
  revert p hp
  induction w with
  | nil => exact fun _ => rfl
  | cons i w ih =>
    intro p hp
    have he : partials (read A []) w =ᶠ[𝓝 p] read A w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq using ih hq
    change dir (basis i) (partials (read A []) w) p = _
    rw [dir, he.fderiv_eq, (has_slope h hp w).fderiv, slope_basis]

def box (B : Budget) : Set Data := {A | ∀ p w, |A p w| ≤ (B p w : ℝ)}

theorem compact_box (B : Budget) : IsCompact (box B) := by
  have he : box B = univ.pi (fun p => univ.pi
      (fun w => Icc (-(B p w : ℝ)) (B p w : ℝ))) := by
    ext A
    simp only [box, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem partials_smooth (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (w : Word) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (partials H w) p := by
  induction w with
  | nil => exact (regular_near hh hp).self_of_nhds
  | cons i w ih => exact dir_smooth ih (basis i)

theorem quadratic_remainder (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (w : Word) (p : Point) :
    ∃ C : ℝ≥0, p ≠ 0 → ∀ q : Point, ‖q-p‖ ≤ ‖p‖/2 →
      |record H q w - record H p w - slopeMap (record H p) w (q-p)| ≤ (C : ℝ) * ‖q-p‖^2 := by
  by_cases hp : p = 0
  · exact ⟨0, fun h => (h hp).elim⟩
  let S := closedBall p (‖p‖/2)
  have hn := norm_pos_iff.mpr hp
  have hs (x : Point) (hx : x ∈ S) : ContDiffAt ℝ ∞ (partials H w) x := by
    apply partials_smooth hh
    intro hx'
    have : dist x p ≤ ‖p‖/2 := hx
    rw [hx',dist_zero_left] at this
    linarith
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (partials H w)) S :=
    fun x hx => (deriv_smooth (hs x hx)).contDiffWithinAt
  obtain ⟨C,hC⟩ := hd.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨C,fun _ q hq => ?_⟩
  let U := closedBall p ‖q-p‖
  have hu : U ⊆ S := closedBall_subset_closedBall hq
  have hpu : p ∈ U := mem_closedBall_self (norm_nonneg _)
  have hqu : q ∈ U := by simp [U,dist_eq_norm]
  have hf (x : Point) (hx : x ∈ U) := (hs x (hu hx)).differentiableAt (by simp)
  have hb (x : Point) (hx : x ∈ U) :
      ‖fderiv ℝ (partials H w) x - fderiv ℝ (partials H w) p‖ ≤ (C : ℝ) * ‖q-p‖ :=
    (hC.norm_sub_le (hu hx) (hu hpu)).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hx) C.coe_nonneg)
  rw [slope_record, ← Real.norm_eq_abs, sq, ← mul_assoc]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le' hf hb hpu hqu

theorem budget_exists (h : Variation H) (L : Point → ℝ) :
    ∃ B : Budget, record H ∈ box B ∧ (∀ i, error B (record H) i ≤ 0) ∧
      ∀ p : Point, L p ≤ (B p [] : ℝ) := by
  choose C hC using fun p w => quadratic_remainder h.1 w p
  let B : Budget := fun p w => C p w + ‖record H p w‖₊ + ‖L p‖₊
  have h₀ (p : Point) (w : Word) :
      (B p w : ℝ) = C p w + |record H p w| + |L p| := by simp [B]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro p w
    rw [h₀]
    linarith [NNReal.coe_nonneg (C p w), abs_nonneg (L p)]
  · intro i
    cases i with
    | scale p a hs ha =>
      have e : record H (rescale a p) [] = a * record H p [] := h.2.1 p.1 p.2 hs a ha
      simp [error,e]
    | block x y s hs he =>
      have e : record H (x,s) [] = record H (y,s) [] := h.2.2.1 x y s hs he
      simp [error,e]
    | odd p hs =>
      have e : record H (swap p.1,p.2) [] = -record H p [] := h.2.2.2 p.1 p.2 hs
      simp [error,e]
    | taylor p q w hp hq =>
      rw [error,sub_nonpos,h₀]
      exact (hC p w hp q hq).trans (mul_le_mul_of_nonneg_right
        (by linarith [abs_nonneg (record H p w), abs_nonneg (L p)]) (sq_nonneg _))
  · intro p
    rw [h₀]
    linarith [NNReal.coe_nonneg (C p []), abs_nonneg (record H p []), le_abs_self (L p)]

end Submission.Lib.CliffordSamples
