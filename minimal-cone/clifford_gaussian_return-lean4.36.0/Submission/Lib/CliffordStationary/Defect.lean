import Submission.Lib.CliffordStationary.Multiplier
import Submission.Lib.CliffordStationary.Covariance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A forbidden variation at any zero with nonzero residual -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStationary
open CliffordPolynomial (jacobi)
open CliffordSamples (commute_dot)
variable {H V : Profile} {p : Point} {a : ℝ}


def mass (p : Point) := dot p.1 p.1 + p.2
def defect (H : Profile) (p : Point) := Q H p * equation 0 H p
def sizeSq (H : Profile) (p : Point) := mass p * defect H p ^ 2

/-- A signed variation supported off a neighborhood of the zero defect set. -/
def probe (H : Profile) (c : ℝ) (p : Point) :=
  mass p * defect H p * Real.smoothTransition (sizeSq H p / c - 1)

/-- A smooth correction, using total division. The numerator is identically
zero in a neighborhood of any nonvertex point at which the denominator vanishes. -/
def adjust (H : Profile) (c : ℝ) (p : Point) :=
  -(jacobi H (probe H c) p / (3 * defect H p))

def test (H : Profile) (c : ℝ) : Profile := probe H c + adjust H c * H

theorem mass_pos (hs : 0 ≤ p.2) (hp : p ≠ 0) : 0 < mass p := by
  have hd := dot_nonneg p.1
  rcases hd.eq_or_lt with h|h
  · have hx := (dot_eq_zero p.1).mp h.symm
    exact add_pos_of_nonneg_of_pos hd (hs.lt_of_ne fun e => hp (Prod.ext hx e.symm))
  · exact add_pos_of_pos_of_nonneg h hs

theorem mass_move (S : Symm) (a : ℝ) (p : Point) : mass (move S a p) = a^2 * mass p := by
  delta mass
  rw [move_apply]
  dsimp only
  rw [dot_left,dot_right,S.iso]
  ring

theorem defect_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    defect H (move S a p) = S.sign / a * defect H p := by
  delta defect
  rw [Q_move hh S ha hs,equation_move hh S ha hs,mul_left_comm]

theorem size_move (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    sizeSq H (move S a p) = sizeSq H p := by
  delta sizeSq
  rw [mass_move,defect_move hh S ha hs,mul_pow,div_pow,show S.sign^2 = 1 by rw [pow_two,S.sq]]
  field_simp

theorem mass_smooth (p : Point) : ContDiffAt ℝ ∞ mass p := by
  delta mass dot
  fun_prop

theorem defect_smooth (hh : Variation H) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (defect H) p := by
  have hd := regular_near hh.1 hp
  exact (Q_smooth hd.self_of_nhds).mul (smooth_eqn hd)

theorem size_smooth (hh : Variation H) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (sizeSq H) p :=
  (mass_smooth p).mul ((defect_smooth hh hp).pow 2)

theorem probe_variation (hh : Variation H) (c : ℝ) : Variation (probe H c) := by
  apply signed_variation
  · intro q hq
    apply ContDiffAt.contDiffWithinAt
    exact ((mass_smooth q).mul (defect_smooth hh hq)).mul
      (Real.smoothTransition.contDiffAt.comp q
        (((size_smooth hh hq).div_const c).sub contDiffAt_const))
  · intro S a ha q hs
    delta probe
    rw [size_move hh S ha hs,mass_move,defect_move hh S ha hs]
    field_simp
  · have hm : mass 0 = 0 := by delta mass dot; simp
    delta probe
    rw [hm,zero_mul,zero_mul]

theorem probe_off (hh : Variation H) (c : ℝ) (hp : p ≠ 0) (hz : defect H p = 0) :
    probe H c =ᶠ[𝓝 p] 0 := by
  have hm : sizeSq H p / c < 1 := by simp [sizeSq,hz]
  filter_upwards [((size_smooth hh hp).div_const c).continuousAt.eventually
    (gt_mem_nhds hm)] with q hq
  delta probe
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq.le),mul_zero]
  rfl

theorem adjust_smooth (hh : Variation H) (c : ℝ) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (adjust H c) p := by
  by_cases hz : defect H p = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(probe_off hh c hp hz).eventually_nhds] with q hq
    delta adjust
    rw [jacobi_vanish H hq,zero_div,neg_zero]
  · have hj := jacobi_smooth (regular_near hh.1 hp)
      (regular_near (probe_variation hh c).1 hp).self_of_nhds
    exact (hj.div (contDiffAt_const.mul (defect_smooth hh hp)) (mul_ne_zero (by norm_num) hz)).neg

theorem adjust_move (hh : Variation H) (c : ℝ) (S : Symm) (ha : 0 < a) (hs : 0 < p.2) :
    adjust H c (move S a p) = adjust H c p := by
  have hn : S.sign ≠ 0 := by
    intro e
    have h := S.sq
    rw [e,zero_mul] at h
    exact zero_ne_one h
  delta adjust
  rw [jacobi_move hh (probe_variation hh c) S ha hs,defect_move hh S ha hs,
    mul_left_comm 3,mul_div_mul_left _ _ (div_ne_zero hn ha.ne')]

theorem test_variation (hh : Variation H) (c : ℝ) : Variation (test H c) := by
  have hv := probe_variation hh c
  apply signed_variation
  · intro q hq
    exact (hv.1 q hq).add ((adjust_smooth hh c hq).contDiffWithinAt.mul (hh.1 q hq))
  · intro S a ha q hs
    delta test
    simp only [Pi.add_apply,Pi.mul_apply,signed hh S a ha q hs,signed hv S a ha q hs,
      adjust_move hh c S ha hs]
    ring
  · have h0 (U : Profile) (hu : Variation U) : U 0 = 0 := by
      have he := hu.2.1 0 0 le_rfl 2 (by norm_num)
      rw [smul_zero,mul_zero] at he
      change U 0 = 2 * U 0 at he
      linarith
    delta test
    rw [Pi.add_apply,Pi.mul_apply,h0 _ hh,h0 _ hv,mul_zero,add_zero]

theorem test_kernel (hh : Variation H) (c : ℝ) (hp : p ≠ 0) (hz : H p = 0) :
    jacobi H (test H c) p = 0 := by
  delta test
  rw [jacobi_adjust (adjust_smooth hh c hp) (regular_near hh.1 hp).self_of_nhds
    (regular_near (probe_variation hh c).1 hp).self_of_nhds hz]
  change jacobi H (probe H c) p + 3 * adjust H c p * defect H p = 0
  by_cases h : defect H p = 0
  · rw [jacobi_vanish H (probe_off hh c hp h),h,mul_zero,zero_add]
  · delta adjust
    field_simp
    ring

theorem test_nonzero (hs : 0 ≤ p.2) (hp : p ≠ 0) (hz : H p = 0)
    (he : equation 0 H p ≠ 0) : test H (sizeSq H p / 2) p ≠ 0 := by
  have hq : Q H p ≠ 0 := by
    intro h
    have hg := (dot_eq_zero _).mp h
    apply he
    rw [equation_spatial,h,hg,map_zero,zero_mul,(dot_eq_zero _).mpr rfl,sub_zero]
  have hd : defect H p ≠ 0 := mul_ne_zero hq he
  have hm := (mass_pos hs hp).ne'
  have hn : sizeSq H p ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hd)
  have he' : sizeSq H p / (sizeSq H p / 2) - 1 = 1 := by field_simp; ring
  delta test
  rw [Pi.add_apply,Pi.mul_apply,hz,mul_zero,add_zero]
  delta probe
  rw [he',Real.smoothTransition.one,mul_one]
  exact mul_ne_zero hm hd

/-- The moving-zero signed kernel condition forces the Gaussian equation
at every zero, including the face. No spatial regularity or transversality
hypothesis is needed. -/
theorem solves_of_nondegenerate (hh : Variation H) (hn : Nondegenerate H) : Solves 0 H := by
  intro q hs hq hz
  by_contra he
  let c := sizeSq H q / 2
  have hv := test_variation hh c
  apply test_nonzero hs hq hz he
  refine hn (test H c) hv ?_ q hs hq hz
  intro r _ hr h
  rw [deriv_equation (regular_near hh.1 hr).self_of_nhds (regular_near hv.1 hr).self_of_nhds]
  exact sub_eq_zero.mp (test_kernel hh c hr h)
