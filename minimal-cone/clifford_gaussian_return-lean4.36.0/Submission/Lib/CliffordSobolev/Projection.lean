import Submission.Lib.CliffordSobolev.GridFTC
import Submission.Lib.CliffordProfile

/-! # Radially extending functions from the round sphere to a shell

Differentiating the extension gives a linear combination of extensions
of the function and its infinitesimal rotations. Each weight in this
combination is again smooth and supported in the fixed shell.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSobolev.Angular
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Submission.Lib.CliffordProfile

theorem dot_basisDir (x : E ι) (i : ι) : dot x (basisDir i) = x i := dot_of_axis x i

def proj (x : E ι) := (Real.sqrt (dot x x))⁻¹ • x

def band (ι : Type) [Fintype ι] : Set (E ι) :=
  {x | 1 ≤ dot x x ∧ dot x x ≤ 2}

def turn (i : ι × ι) (x : E ι) := x i.1 • basisDir i.2 - x i.2 • basisDir i.1

def rot (i : ι × ι) (f : E ι → ℝ) (x : E ι) := fderiv ℝ f x (turn i x)

def smooth (f : E ι → ℝ) := ∀ x, dot x x = 1 → ContDiffAt ℝ ∞ f x

omit [DecidableEq ι] in
theorem dotCont : ContDiff ℝ ∞ (fun x : E ι => dot x x) := by
  delta dot
  fun_prop

omit [DecidableEq ι] in
theorem band_compact : IsCompact (band ι) := by
  apply (isCompact_pi_infinite (s := fun _ : ι => Icc (-2:ℝ) 2) (fun _ => isCompact_Icc)).of_isClosed_subset
  · exact (isClosed_le continuous_const dotCont.continuous).inter
      (isClosed_le dotCont.continuous continuous_const)
  · intro x hx i
    have hi : x i * x i ≤ dot x x :=
      Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have he := hi.trans hx.2
    constructor <;> nlinarith

variable {x : E ι} {u : E ι → ℝ}

omit [DecidableEq ι] in
theorem proj_mem (hx : 0 < dot x x) : dot (proj x) (proj x) = 1 := by
  rw [proj,dot_left,dot_right,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

omit [DecidableEq ι] in
theorem proj_smooth (hx : 0 < dot x x) : ContDiffAt ℝ ∞ proj x :=
  ((dotCont.contDiffAt.sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne').smul contDiffAt_id

theorem smooth.rot (hu : smooth u) (i : ι × ι) : smooth (rot i u) := by
  intro x hx
  exact ((hu x hx).fderiv_right (by simp)).clm_apply
    (show ContDiffAt ℝ ∞ (turn i) x by unfold turn; fun_prop)

theorem dproj (hx : 0 < dot x x) (j : ι) :
    fderiv ℝ proj x (basisDir j) =
      (Real.sqrt (dot x x))⁻¹ • basisDir j -
        (x j / (dot x x) * (Real.sqrt (dot x x))⁻¹) • x := by
  have hd (i : ι) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have hq := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hd i).fun_mul (hd i))
  have hp := hq.sqrt hx.ne'
  have h := ((hasDerivAt_inv (Real.sqrt_pos.mpr hx).ne').comp_hasFDerivAt x hp).fun_smul
    (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [show fderiv ℝ proj x = _ from h.fderiv]
  simp only [Function.comp_apply,id_eq,add_apply,smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    sum_apply, ContinuousLinearMap.proj_apply]
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  simp only [← dot_def,Finset.sum_add_distrib,dot_basisDir,Real.sq_sqrt hx.le]
  field_simp
  ring

theorem dproj_turn (hx : 0 < dot x x) (j : ι) :
    fderiv ℝ proj x (basisDir j) = ∑ i, (x i / dot x x) • turn (i,j) (proj x) := by
  rw [dproj hx]
  ext k
  simp only [Finset.sum_apply,turn,proj,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib]
  have h₁ : (∑ i, x i / dot x x * ((Real.sqrt (dot x x))⁻¹ * x i * basisDir j k)) =
      (Real.sqrt (dot x x))⁻¹ * basisDir j k := by
    calc
      _ = (∑ i, x i * x i) * ((dot x x)⁻¹ * (Real.sqrt (dot x x))⁻¹ * basisDir j k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [← dot_def]; field_simp
  rw [h₁]
  delta basisDir axis
  simp [Pi.single_apply]
  ring

structure Weight (c : E ι → ℝ) : Prop where
  diff : ContDiff ℝ ∞ c
  off : ∀ x ∉ band ι, c =ᶠ[𝓝 x] 0

def extend (c u : E ι → ℝ) (x : E ι) := c x * u (proj x)

def coeff (c : E ι → ℝ) (i : ι) (x : E ι) := c x * (x i / dot x x)

variable {c : E ι → ℝ}

theorem Weight.part (hc : Weight c) (i : ι) : Weight (part i c) := by
  refine ⟨part_smooth hc.diff i, fun x hx => ?_⟩
  filter_upwards [(hc.off x hx).fderiv (𝕜 := ℝ)] with y hy
  simp [Angular.part, hy]

omit [DecidableEq ι] in
theorem Weight.coeff (hc : Weight c) (i : ι) : Weight (coeff c i) := by
  have h (x : E ι) (hx : x ∉ band ι) : Angular.coeff c i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hc.off x hx] with y hy
    simp [Angular.coeff,hy]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), h⟩
  by_cases hx : x ∈ band ι
  · have hpos := lt_of_lt_of_le zero_lt_one hx.1
    exact hc.diff.contDiffAt.mul ((contDiff_apply ℝ (fun _ : ι => ℝ) i).contDiffAt.div
      dotCont.contDiffAt hpos.ne')
  exact contDiffAt_const.congr_of_eventuallyEq (h x hx)

omit [DecidableEq ι] in
theorem Weight.extend (hc : Weight c) (hu : smooth u) : Weight (extend c u) := by
  have h (x : E ι) (hx : x ∉ band ι) : Angular.extend c u =ᶠ[𝓝 x] 0 := by
    filter_upwards [hc.off x hx] with y hy
    simp [Angular.extend,hy]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), h⟩
  by_cases hx : x ∈ band ι
  · have hpos := lt_of_lt_of_le zero_lt_one hx.1
    exact hc.diff.contDiffAt.mul ((hu _ (proj_mem hpos)).comp x (proj_smooth hpos))
  exact contDiffAt_const.congr_of_eventuallyEq (h x hx)

theorem part_extend (hc : Weight c) (hu : smooth u) (j : ι) :
    part j (extend c u) =
      extend (part j c) u + ∑ i, extend (coeff c i) (rot (i,j) u) := by
  funext x
  by_cases hx : x ∈ band ι
  · have hpos := lt_of_lt_of_le zero_lt_one hx.1
    have hp := (proj_smooth hpos).differentiableAt (by simp)
    have hd := (hu _ (proj_mem hpos)).differentiableAt (by simp)
    change fderiv ℝ (fun p => c p * (u ∘ proj) p) x (basisDir j) = _
    rw [fderiv_fun_mul (hc.diff.differentiable (by simp) x) (hd.comp x hp),
      fderiv_comp x hd hp]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, dproj_turn hpos, map_sum, map_smul, Pi.add_apply,
      Finset.sum_apply, extend, part, coeff, rot, Function.comp_apply, Finset.mul_sum]
    rw [add_comm, mul_comm (u _)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [((hc.extend hu).part j |>.off x hx).eq_of_nhds, Pi.add_apply, Finset.sum_apply,
      ((hc.part j).extend hu |>.off x hx).eq_of_nhds]
    rw [Finset.sum_eq_zero (fun i _ =>
      ((hc.coeff i).extend (hu.rot (i,j)) |>.off x hx).eq_of_nhds)]
    simp

end Submission.Lib.CliffordSobolev.Angular
