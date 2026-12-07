-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/NormSq.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/Composition.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/RetractionResidual.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/VectorNorm.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/Uniqueness.lean, DifferentialGeometry/Analysis/Parabolic/Euclidean/InvariantImage.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Submission.DG.Analysis.Calculus.Compactness.Lipschitz
import Submission.DG.Analysis.Calculus.TimeJet.PartialDerivatives
import Mathlib.Analysis.Normed.Module.Dual
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.PeriodicReaction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/NormSq.lean ======
section


open Filter
open scoped Topology InnerProductSpace

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasDerivAt_deriv_norm_sq {f : ℝ → E} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (deriv (fun y => ‖f y‖ ^ 2))
      (2 * ‖deriv f x‖ ^ 2 + 2 * ⟪f x, deriv (deriv f) x⟫_ℝ) x := by
  have heq : deriv (fun y => ‖f y‖ ^ 2) =ᶠ[𝓝 x]
      fun y => 2 * ⟪f y, deriv f y⟫_ℝ := by
    filter_upwards [hf] with y hy
    exact hy.hasDerivAt.norm_sq.deriv
  have hd₀ := (hf.self_of_nhds.hasDerivAt.inner ℝ hf'.hasDerivAt).const_mul 2
  have hd := hd₀.congr_of_eventuallyEq heq
  have hvalue : 2 * ‖deriv f x‖ ^ 2 + 2 * ⟪f x, deriv (deriv f) x⟫_ℝ =
      2 * (⟪f x, deriv (deriv f) x⟫_ℝ + ⟪deriv f x, deriv f x⟫_ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [hvalue]
  exact hd

theorem deriv_deriv_norm_sq {f : ℝ → E} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    deriv (deriv (fun y => ‖f y‖ ^ 2)) x =
      2 * ‖deriv f x‖ ^ 2 + 2 * ⟪f x, deriv (deriv f) x⟫_ℝ :=
  (hasDerivAt_deriv_norm_sq hf hf').deriv

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/NormSq.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/Composition.lean ======
section


open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem parabolic_comp_eq
    {u : ℝ → ℝ → E} {Φ : E → F} {x t a : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t) :
    deriv (fun s => Φ (u x s)) t - a • deriv (deriv (fun y => Φ (u y t))) x =
      fderiv ℝ Φ (u x t)
        (deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x) -
      a • fderiv ℝ (fderiv ℝ Φ) (u x t)
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) := by
  have hc := iteratedDeriv_vcomp_two (f := fun y => u y t) (x := x) hΦ hx
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply,
    Function.iterate_zero_apply, iteratedFDeriv_two_apply] at hc
  have hd := ((hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ht.hasDerivAt).deriv
  change deriv (Φ ∘ fun s => u x s) t = _ at hd
  change deriv (Φ ∘ fun s => u x s) t - a • deriv (deriv (Φ ∘ fun y => u y t)) x = _
  rw [hd, hc, map_sub, map_smul, smul_add]
  abel

end DifferentialGeometry.Analysis.Parabolic

open scoped ContDiff
namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normal_defect_parabolic_residual
    {u : ℝ → ℝ → E} {P : E → E} {a : ℝ} {x t : ℝ}
    (hP : ContDiffAt ℝ 2 P (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t)
    :
    deriv (fun s => (u x s - P (u x s))) t -
        a • deriv (deriv (fun y => u y t - P (u y t))) x =
      (deriv (fun s => u x s) t -
        a • deriv (deriv (fun y => u y t)) x) -
      (fderiv ℝ P (u x t))
        (deriv (fun s => u x s) t -
          a • deriv (deriv (fun y => u y t)) x) +
      a • (fderiv ℝ (fderiv ℝ P) (u x t))
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) := by
  have hcomp := parabolic_comp_eq (u := u) (Φ := P) (a := a) hP hx ht
  have hPt : DifferentiableAt ℝ (fun s => P (u x s)) t :=
    (hP.differentiableAt (by norm_num)).comp t ht
  have hPx : ContDiffAt ℝ 2 (fun y => P (u y t)) x := hP.comp x hx
  have hsub := iteratedDeriv_fun_sub (n := 2) hx hPx
  simp only [iteratedDeriv_eq_iterate,
    Function.iterate_succ_apply, Function.iterate_zero_apply] at hsub
  rw [deriv_fun_sub ht hPt, hsub, smul_sub]
  rw [show deriv (fun s => P (u x s)) t =
      (deriv (fun s => P (u x s)) t - a • deriv (deriv (fun y => P (u y t))) x) +
        a • deriv (deriv (fun y => P (u y t))) x by abel, hcomp]
  abel

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/Composition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/RetractionResidual.lean ======
section


open Set
open scoped ContDiff NNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def retractionParabolicResidual
    (P : E → E) (A : ℝ × E × E → E) (a : ℝ × E × E → ℝ)
    (q : ℝ × E × E) : E :=
  A q - fderiv ℝ P q.2.1 (A q) +
    a q • fderiv ℝ (fderiv ℝ P) q.2.1 q.2.2 q.2.2

theorem contDiffOn_retractionParabolicResidual
    {P : E → E} {A : ℝ × E × E → E} {a : ℝ × E × E → ℝ}
    {U : Set (ℝ × E × E)} {V : Set E}
    (hV : IsOpen V) (hP : ContDiffOn ℝ 3 P V)
    (hA : ContDiffOn ℝ 1 A U) (ha : ContDiffOn ℝ 1 a U)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V) :
    ContDiffOn ℝ 1 (retractionParabolicResidual P A a) U := by
  have hz : ContDiffOn ℝ 1 (fun q : ℝ × E × E => q.2.1) U :=
    contDiff_fst.comp contDiff_snd |>.contDiffOn
  have hw : ContDiffOn ℝ 1 (fun q : ℝ × E × E => q.2.2) U :=
    contDiff_snd.comp contDiff_snd |>.contDiffOn
  have hDP := hP.fderiv_of_isOpen hV (m := 2) (by norm_num)
  have hDDP := hDP.fderiv_of_isOpen hV (m := 1) (by norm_num)
  exact hA.sub (((hDP.of_le (by norm_num)).comp hz hUV).clm_apply hA) |>.add
    (ha.smul (((hDDP.comp hz hUV).clm_apply hw).clm_apply hw))

theorem exists_retractionParabolicResidual_bound
    {P : E → E} {A : ℝ × E × E → E} {a : ℝ × E × E → ℝ}
    {U K : Set (ℝ × E × E)} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ 3 P V) (hA : ContDiffOn ℝ 1 A U) (ha : ContDiffOn ℝ 1 a U)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V)
    (hPU : ∀ q ∈ K, (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) ∈ U)
    (hzero : ∀ q ∈ K,
      retractionParabolicResidual P A a (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) = 0) :
    ∃ L : ℝ≥0, ∀ q ∈ K, ‖retractionParabolicResidual P A a q‖ ≤
      L * (‖q.2.1 - P q.2.1‖ + ‖q.2.2 - fderiv ℝ P q.2.1 q.2.2‖) := by
  obtain ⟨L, hL⟩ := ContDiffOn.exists_norm_le_mul_sum_of_fderiv_comp_eq_zero
    (contDiffOn_retractionParabolicResidual hV hP hA ha hUV) hU hV hK hKU
      (fun q hq => hUV q (hKU hq)) (hP.of_le (by norm_num)) hPU
  exact ⟨L, fun q hq => hL q hq (hzero q hq)⟩

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/RetractionResidual.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/VectorNorm.lean ======
section


open Filter
open scoped Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sq_parabolic_eq {u : ℝ → ℝ → E} {x t a : ℝ}
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => u y t) y)
    (hxx : DifferentiableAt ℝ (deriv (fun y => u y t)) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t) :
    deriv (fun s => ‖u x s‖ ^ 2) t - a * deriv (deriv (fun y => ‖u y t‖ ^ 2)) x =
      2 * ⟪u x t, deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x⟫_ℝ -
        2 * a * ‖deriv (fun y => u y t) x‖ ^ 2 := by
  rw [ht.hasDerivAt.norm_sq.deriv, deriv_deriv_norm_sq hx hxx,
    inner_sub_right, real_inner_smul_right]
  ring

theorem second_derivative_norm_sq_parabolic_eq {f b : ℝ → ℝ → E} {a : ℝ → ℝ → ℝ}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ V))
    (heq : ∀ x ∈ U, ∀ t ∈ V, deriv (fun s => f x s) t =
      a x t • deriv (deriv (fun y => f y t)) x + b x t)
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V)
    (ha : ContDiffAt ℝ 2 (fun y => a y t) x)
    (hb : ContDiffAt ℝ 2 (fun y => b y t) x) :
    let q := fun y s => deriv (deriv (fun z => f z s)) y;
    let r := deriv (fun y => q y t) x;
    deriv (fun s => ‖q x s‖ ^ 2) t - a x t * deriv (deriv (fun y => ‖q y t‖ ^ 2)) x =
      -2 * a x t * ‖r‖ ^ 2 + 4 * deriv (fun y => a y t) x * ⟪q x t, r⟫_ℝ +
        2 * deriv (deriv (fun y => a y t)) x * ‖q x t‖ ^ 2 +
          2 * ⟪q x t, deriv (deriv (fun y => b y t)) x⟫_ℝ := by
  let q := fun y s => deriv (deriv (fun z => f z s)) y
  have hfat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry f) (y, t) :=
    (hf (y, t) ⟨hy, ht⟩).contDiffAt ((hU.prod hV).mem_nhds ⟨hy, ht⟩)
  have hqat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry q) (y, t) :=
    contDiffAt_deriv_fst
      (contDiffAt_deriv_fst (m := ∞) (hfat y hy) (by simp)) (by simp)
  have hqs (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (fun z => q z t) y :=
    (hqat y hy).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hqe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => q z t) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hqs y hy).differentiableAt (by simp)
  have hqxx : DifferentiableAt ℝ (deriv (fun y => q y t)) x :=
    ((hqs x hx).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hqt : DifferentiableAt ℝ (fun s => q x s) t :=
    ((hqat x hx).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hq2 : ContDiffAt ℝ 2 (fun y => q y t) x :=
    (hqs x hx).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hprod := iteratedDerivWithin_smul (n := 2) (Set.mem_univ x) uniqueDiffOn_univ
    ha.contDiffWithinAt hq2.contDiffWithinAt
  have hadd := iteratedDerivWithin_fun_add (n := 2) (Set.mem_univ x) uniqueDiffOn_univ
    (ha.smul hq2).contDiffWithinAt hb.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hprod hadd
  norm_num [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero] at hprod hadd
  have hpeq : (fun y => deriv (fun s => f y s) t) =ᶠ[𝓝 x]
      (fun y => a y t • q y t + b y t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq y hy t ht
  have hcomm : deriv (fun s => q x s) t =
      deriv (deriv (fun y => a y t • q y t + b y t)) x :=
    (deriv_deriv_deriv_time_comm hU hV hf hx ht).trans hpeq.deriv.deriv_eq
  change deriv (fun s => ‖q x s‖ ^ 2) t - a x t *
    deriv (deriv (fun y => ‖q y t‖ ^ 2)) x = _
  rw [norm_sq_parabolic_eq hqe hqxx hqt, hcomm]
  change deriv (deriv (fun y => a y t • q y t + b y t)) x =
    deriv (deriv (fun y => a y t • q y t)) x + deriv (deriv (fun y => b y t)) x at hadd
  change deriv (deriv (fun y => a y t • q y t)) x = _ at hprod
  rw [hadd, hprod]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, two_smul]
  ring


end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/VectorNorm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/Uniqueness.lean ======
section


open Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sq_parabolic_le_of_residual_bound
    {u : ℝ → ℝ → E} {x t a δ L : ℝ}
    (hδ : 0 < δ) (ha : δ ≤ a)
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => u y t) y)
    (hxx : DifferentiableAt ℝ (deriv (fun y => u y t)) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t)
    (hres : ‖deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x‖ ≤
      L * (‖u x t‖ + ‖deriv (fun y => u y t) x‖)) :
    deriv (fun s => ‖u x s‖ ^ 2) t - a * deriv (deriv (fun y => ‖u y t‖ ^ 2)) x ≤
      (2 * L + L ^ 2 / δ) * ‖u x t‖ ^ 2 := by
  rw [norm_sq_parabolic_eq hx hxx ht]
  have hi := real_inner_le_norm (u x t)
    (deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x)
  have hri := mul_le_mul_of_nonneg_left hres (norm_nonneg (u x t))
  have hyoung : 2 * L * ‖u x t‖ * ‖deriv (fun y => u y t) x‖ ≤
      L ^ 2 / δ * ‖u x t‖ ^ 2 + δ * ‖deriv (fun y => u y t) x‖ ^ 2 := by
    have hs := sq_nonneg (L * ‖u x t‖ - δ * ‖deriv (fun y => u y t) x‖)
    apply (mul_le_mul_iff_right₀ hδ).mp
    field_simp
    nlinarith
  have ha' := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖deriv (fun y => u y t) x‖)
  nlinarith [sq_nonneg ‖deriv (fun y => u y t) x‖]


theorem periodic_eq_zero_of_parabolic_residual_bound
    {u : ℝ → ℝ → E} {a : ℝ → ℝ → ℝ} {δ L s v : ℝ}
    (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s = 0)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (ha : ∀ x t, t ∈ Ioo s v → δ ≤ a x t)
    (hres : ∀ x t, t ∈ Ioo s v →
      ‖deriv (fun τ => u x τ) t - a x t • deriv (deriv (fun y => u y t)) x‖ ≤
        L * (‖u x t‖ + ‖deriv (fun y => u y t) x‖)) :
    ∀ x t, t ∈ Icc s v → u x t = 0 := by
  have hz := periodic_eq_zero_of_nonnegative_of_maximum_deriv_le_mul
    (w := fun x t => ‖u x t‖ ^ 2) (C := 2 * L + L ^ 2 / δ) hsv
    (fun x t => by rw [hper]) (hcont.norm.pow 2)
    (fun x => by rw [hinit]; simp) (fun _ _ _ => sq_nonneg _)
    (fun x t ht' => (ht x t ht').hasDerivAt.norm_sq.differentiableAt) ?_
  · intro x t ht'
    have hn : ‖u x t‖ = 0 := (sq_eq_zero_iff.mp (hz x t ht'))
    exact norm_eq_zero.mp hn
  · intro x t ht' hmax
    have hxe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => u y t) y := by
      filter_upwards with y
      exact (hx y t ht').differentiableAt (by norm_num)
    have hxx : DifferentiableAt ℝ (deriv (fun y => u y t)) x :=
      ((hx x t ht').derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsq : HasDerivAt (fun y => ‖u y t‖ ^ 2)
        (2 * ⟪u x t, deriv (fun y => u y t) x⟫_ℝ) x :=
      hxe.self_of_nhds.hasDerivAt.norm_sq
    have hsq2 := hasDerivAt_deriv_norm_sq hxe hxx
    have hneg : HasDerivAt (deriv (fun y => -(‖u y t‖ ^ 2)))
        (-(2 * ‖deriv (fun y => u y t) x‖ ^ 2 +
          2 * ⟪u x t, deriv (deriv (fun y => u y t)) x⟫_ℝ)) x := by
      have heq : deriv (fun y => -(‖u y t‖ ^ 2)) =
          (fun y => -(deriv (fun y => ‖u y t‖ ^ 2) y)) := by
        funext y
        exact deriv.neg (f := fun y => ‖u y t‖ ^ 2)
      rw [heq]
      exact hsq2.neg
    have hnonpos := IsLocalMin.second_deriv_nonneg hmax.neg hsq.neg hneg
    have hsecond : deriv (deriv (fun y => ‖u y t‖ ^ 2)) x ≤ 0 := by
      rw [deriv_deriv_norm_sq hxe hxx]
      linarith
    have hineq := norm_sq_parabolic_le_of_residual_bound hδ (ha x t ht') hxe hxx
      (ht x t ht') (hres x t ht')
    have hmul := mul_nonpos_of_nonneg_of_nonpos (hδ.le.trans (ha x t ht')) hsecond
    linarith

private theorem periodic_eq_zero_of_homogeneous_parabolic_equation_inner
    {u : ℝ → ℝ → E} {a : ℝ → ℝ → ℝ} {s v : ℝ}
    (hper : ∀ x t, t ∈ Icc s v → u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s = 0)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → HasDerivAt (u x)
      (a x t • deriv (deriv (fun y => u y t)) x) t)
    (ha : ∀ x t, t ∈ Ioo s v → 0 ≤ a x t) :
    ∀ x t, t ∈ Icc s v → u x t = 0 := by
  classical
  by_cases hsv : s < v
  · let w : ℝ → ℝ → E := fun x t => if t ∈ Icc s v then u x t else 0
    have hw (t : ℝ) (ht' : t ∈ Icc s v) : (fun x => w x t) = fun x => u x t := by
      funext x
      exact ite_eq_left ht'
    have hwt (x t : ℝ) (ht' : t ∈ Ioo s v) :
        (fun r => w x r) =ᶠ[𝓝 t] u x := by
      filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with r hr
      exact ite_eq_left hr
    have hwper (x t : ℝ) : w (x + 1) t = w x t := by
      by_cases ht' : t ∈ Icc s v
      · simp only [w, ite_eq_left ht', hper x t ht']
      · simp only [w, ite_eq_right ht']
    have hwcont : ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Icc s v) := by
      apply hcont.congr
      intro p hp
      exact ite_eq_left hp.2
    have hwtime (x t : ℝ) (ht' : t ∈ Ioo s v) :
        HasDerivAt (w x) (a x t • deriv (deriv (fun y => u y t)) x) t :=
      (ht x t ht').congr_of_eventuallyEq (hwt x t ht')
    have hz := periodic_le_of_nonpositive_maximum_derivative
      (w := fun x t => ‖w x t‖ ^ 2) (M := 0) hsv
      (fun x t => by rw [hwper]) (hwcont.norm.pow 2)
      (fun x => by rw [congrFun (hw s ⟨le_rfl, hsv.le⟩) x, hinit]; simp)
      (fun x t ht' => (hwtime x t ht').norm_sq.differentiableAt) ?_
    · intro x t ht'
      have hn : ‖w x t‖ ^ 2 = 0 := le_antisymm (hz x t ht') (sq_nonneg _)
      have hzero : w x t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      exact (congrFun (hw t ht') x).symm.trans hzero
    · intro x t ht' hmax
      have hxe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => w y t) y := by
        filter_upwards with y
        rw [hw t ⟨ht'.1.le, ht'.2.le⟩]
        exact (hx y t ht').differentiableAt (by norm_num)
      have hxx : DifferentiableAt ℝ (deriv (fun y => w y t)) x := by
        rw [hw t ⟨ht'.1.le, ht'.2.le⟩]
        exact ((hx x t ht').derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hsq : HasDerivAt (fun y => ‖w y t‖ ^ 2)
          (2 * ⟪w x t, deriv (fun y => w y t) x⟫_ℝ) x :=
        hxe.self_of_nhds.hasDerivAt.norm_sq
      have hsq2 := hasDerivAt_deriv_norm_sq hxe hxx
      have hneg : HasDerivAt (deriv (fun y => -(‖w y t‖ ^ 2)))
          (-(2 * ‖deriv (fun y => w y t) x‖ ^ 2 +
            2 * ⟪w x t, deriv (deriv (fun y => w y t)) x⟫_ℝ)) x := by
        have heq : deriv (fun y => -(‖w y t‖ ^ 2)) =
            (fun y => -(deriv (fun y => ‖w y t‖ ^ 2) y)) := by
          funext y
          exact deriv.neg (f := fun y => ‖w y t‖ ^ 2)
        rw [heq]
        exact hsq2.neg
      have hnonpos := IsLocalMin.second_deriv_nonneg hmax.neg hsq.neg hneg
      have hsecond : deriv (deriv (fun y => ‖w y t‖ ^ 2)) x ≤ 0 := by
        rw [deriv_deriv_norm_sq hxe hxx]
        linarith
      have hres : deriv (w x) t - a x t • deriv (deriv (fun y => w y t)) x = 0 := by
        rw [(hwtime x t ht').deriv, hw t ⟨ht'.1.le, ht'.2.le⟩, sub_self]
      have heq := norm_sq_parabolic_eq hxe hxx (hwtime x t ht').differentiableAt (a := a x t)
      simp only [hres, inner_zero_right, mul_zero, zero_sub] at heq
      have hmul := mul_nonpos_of_nonneg_of_nonpos (ha x t ht') hsecond
      have hgrad : 0 ≤ 2 * a x t * ‖deriv (fun y => w y t) x‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (ha x t ht')) (sq_nonneg _)
      linarith
  · intro x t ht'
    have hts : t = s := le_antisymm (ht'.2.trans (not_lt.mp hsv)) ht'.1
    simpa only [hts] using hinit x

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem periodic_eq_zero_of_homogeneous_parabolic_equation
    {u : ℝ → ℝ → V} {a : ℝ → ℝ → ℝ} {s v : ℝ}
    (hper : ∀ x t, t ∈ Icc s v → u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s = 0)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → HasDerivAt (u x)
      (a x t • deriv (deriv (fun y => u y t)) x) t)
    (ha : ∀ x t, t ∈ Ioo s v → 0 ≤ a x t) :
    ∀ x t, t ∈ Icc s v → u x t = 0 := by
  intro x t ht'
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  have hderiv (y r : ℝ) (hr : r ∈ Ioo s v) :
      deriv (fun z => L (u z r)) y = L (deriv (fun z => u z r) y) :=
    (L.hasFDerivAt.comp_hasDerivAt y ((hx y r hr).differentiableAt (by norm_num)).hasDerivAt).deriv
  have hsecond (y r : ℝ) (hr : r ∈ Ioo s v) :
      deriv (deriv (fun z => L (u z r))) y = L (deriv (deriv (fun z => u z r)) y) := by
    rw [show deriv (fun z => L (u z r)) = fun z => L (deriv (fun z => u z r) z) from
      funext fun z => hderiv z r hr]
    exact (L.hasFDerivAt.comp_hasDerivAt y
      (((hx y r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt).deriv
  exact periodic_eq_zero_of_homogeneous_parabolic_equation_inner
    (u := fun y r => L (u y r)) (a := a)
    (fun y r hr => congrArg L (hper y r hr))
    (L.continuous.comp_continuousOn hcont)
    (fun y => by rw [hinit, map_zero])
    (fun y r hr => L.contDiff.contDiffAt.comp y (hx y r hr))
    (fun y r hr => by
      rw [hsecond y r hr]
      convert L.hasFDerivAt.comp_hasDerivAt r (ht y r hr) using 1
      · rfl
      · exact (L.map_smul _ _).symm) ha x t ht'

theorem affine_periodic_eq_affine_of_homogeneous_parabolic_equation
    {u : ℝ → ℝ → V} {a : ℝ → ℝ → ℝ} {s v : ℝ} (p q : V)
    (hper : ∀ x t, t ∈ Icc s v → u (x + 1) t = u x t + p)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s = x • p + q)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → HasDerivAt (u x)
      (a x t • deriv (deriv (fun y => u y t)) x) t)
    (ha : ∀ x t, t ∈ Ioo s v → 0 ≤ a x t) :
    ∀ x t, t ∈ Icc s v → u x t = x • p + q := by
  let w : ℝ → ℝ → V := fun x t => u x t - (x • p + q)
  have hderiv (x t : ℝ) (ht' : t ∈ Ioo s v) :
      deriv (fun y => w y t) x = deriv (fun y => u y t) x - p := by
    convert (((hx x t ht').differentiableAt (by norm_num)).hasDerivAt.sub
      (((hasDerivAt_id x).smul_const p).add_const q)).deriv using 1
    · rfl
    · rw [one_smul]
  have hsecond (x t : ℝ) (ht' : t ∈ Ioo s v) :
      deriv (deriv (fun y => w y t)) x = deriv (deriv (fun y => u y t)) x := by
    rw [show deriv (fun y => w y t) = fun y => deriv (fun z => u z t) y - p from
      funext fun y => hderiv y t ht', deriv_sub_const]
  have hzero := periodic_eq_zero_of_homogeneous_parabolic_equation
    (u := w) (a := a) (s := s) (v := v)
    (fun x t ht' => by
      dsimp [w]
      rw [hper x t ht', add_smul, one_smul]
      abel)
    (hcont.sub ((continuous_fst.smul continuous_const).add continuous_const).continuousOn)
    (fun x => by dsimp [w]; rw [hinit, sub_self])
    (fun x t ht' => (hx x t ht').sub
      ((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const))
    (fun x t ht' => by
      rw [hsecond x t ht']
      exact (ht x t ht').sub_const (x • p + q)) ha
  intro x t ht'
  exact sub_eq_zero.mp (hzero x t ht')

theorem affine_periodic_eq_id_of_homogeneous_parabolic_equation
    {u a : ℝ → ℝ → ℝ} {s v : ℝ}
    (hper : ∀ x t, t ∈ Icc s v → u (x + 1) t = u x t + 1)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s = x)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → HasDerivAt (u x)
      (a x t * deriv (deriv (fun y => u y t)) x) t)
    (ha : ∀ x t, t ∈ Ioo s v → 0 ≤ a x t) :
    ∀ x t, t ∈ Icc s v → u x t = x := by
  simpa only [smul_eq_mul, mul_one, add_zero] using
    affine_periodic_eq_affine_of_homogeneous_parabolic_equation
      (u := u) (a := a) 1 0 hper hcont
      (fun x => by simpa only [smul_eq_mul, mul_one, add_zero] using hinit x) hx ht ha

end Normed


end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Euclidean/InvariantImage.lean ======
section


open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem periodic_comp_eq_of_parabolic_residual_bound
    {u : ℝ → ℝ → E} {P : E → E} {a : ℝ → ℝ → ℝ} {δ L s v : ℝ}
    (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hPcont : ContinuousOn P ((Function.uncurry u) '' (Icc 0 1 ×ˢ Icc s v)))
    (hinit : ∀ x, P (u x s) = u x s)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hP : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 P (u x t))
    (ha : ∀ x t, t ∈ Ioo s v → δ ≤ a x t)
    (hres : ∀ x t, t ∈ Ioo s v →
      ‖(deriv (fun τ => u x τ) t - a x t • deriv (deriv (fun y => u y t)) x) -
        fderiv ℝ P (u x t)
          (deriv (fun τ => u x τ) t - a x t • deriv (deriv (fun y => u y t)) x) +
        a x t • fderiv ℝ (fderiv ℝ P) (u x t)
          (deriv (fun y => u y t) x) (deriv (fun y => u y t) x)‖ ≤
        L * (‖u x t - P (u x t)‖ +
          ‖deriv (fun y => u y t) x - fderiv ℝ P (u x t) (deriv (fun y => u y t) x)‖)) :
    ∀ x t, t ∈ Icc s v → P (u x t) = u x t := by
  have hz := periodic_eq_zero_of_parabolic_residual_bound
    (u := fun x t => u x t - P (u x t)) (a := a) (L := L) hsv hδ
    (fun x t => by rw [hper]) (hcont.sub (hPcont.comp hcont (mapsTo_image _ _)))
    (fun x => sub_eq_zero.mpr (hinit x).symm)
    (fun x t ht' => (hx x t ht').sub ((hP x t ht').comp x (hx x t ht')))
    (fun x t ht' => (ht x t ht').sub
      ((hP x t ht').differentiableAt (by norm_num) |>.comp t (ht x t ht')))
    ha ?_
  · intro x t ht'
    exact (sub_eq_zero.mp (hz x t ht')).symm
  · intro x t ht'
    rw [normal_defect_parabolic_residual (hP x t ht') (hx x t ht') (ht x t ht')]
    have hdx := (hx x t ht').differentiableAt (by norm_num)
    have hcomp := ((hP x t ht').differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      hdx.hasDerivAt
    have hdiff : DifferentiableAt ℝ (fun y => P (u y t)) x := hcomp.differentiableAt
    rw [deriv_fun_sub hdx hdiff]
    change HasDerivAt (fun y => P (u y t)) _ x at hcomp
    rw [hcomp.deriv]
    exact hres x t ht'


theorem periodic_comp_eq_of_retractionParabolicResidual_eq_zero
    {u : ℝ → ℝ → E} {P : E → E}
    {A : ℝ × E × E → E} {a : ℝ × E × E → ℝ}
    {U K : Set (ℝ × E × E)} {V : Set E} {δ s v : ℝ}
    (hsv : s < v) (hδ : 0 < δ)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ 3 P V) (hA : ContDiffOn ℝ 1 A U) (ha : ContDiffOn ℝ 1 a U)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V)
    (hPU : ∀ q ∈ K, (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) ∈ U)
    (hzero : ∀ q ∈ K,
      retractionParabolicResidual P A a (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) = 0)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (himage : ∀ x t, t ∈ Icc s v → u x t ∈ V)
    (hinit : ∀ x, P (u x s) = u x s)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hjet : ∀ x t, t ∈ Ioo s v → (t, u x t, deriv (fun y => u y t) x) ∈ K)
    (hell : ∀ q ∈ K, δ ≤ a q)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        A (t, u x t, deriv (fun y => u y t) x)) :
    ∀ x t, t ∈ Icc s v → P (u x t) = u x t := by
  obtain ⟨L, hL⟩ := exists_retractionParabolicResidual_bound
    hU hV hK hKU hP hA ha hUV hPU hzero
  apply periodic_comp_eq_of_parabolic_residual_bound (L := L) hsv hδ hper hcont
  · apply hP.continuousOn.mono
    rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
    exact himage x t hxt.2
  · exact hinit
  · exact hx
  · exact ht
  · intro x t ht'
    exact (hP.contDiffAt (hV.mem_nhds (himage x t ⟨ht'.1.le, ht'.2.le⟩))).of_le
      (by norm_num)
  · intro x t ht'
    exact hell _ (hjet x t ht')
  · intro x t ht'
    rw [heq x t ht']
    exact hL _ (hjet x t ht')

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Euclidean/InvariantImage.lean ======
