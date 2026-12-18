import Submission.Obl.Clifford__stripUniformJets.Maximum

/-! # Coordinate division and descent through squaring

A differentiated product of a coordinate with F gives a multiple of a
partial derivative of F plus its derivative along the coordinate times the
coordinate itself. At zero the latter term vanishes. Each square substitution
can thus be undone at the cost of doubling the derivative order.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

namespace Words
open CollarMax
open CliffordJacobi (dir_smooth commute)
variable {F G : Profile} {p : Point} {a B : ℝ} {n : ℕ} {i : Fin 5}

def Bound (n : ℕ) (F : Profile) (p : Point) (B : ℝ) :=
  ∀ w : Word, w.length ≤ n → |partials F w p| ≤ B

theorem of_jets (h : ContDiffAt ℝ ∞ F p)
    (hb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j F p‖ ≤ B) : Bound n F p B := by
  intro w hw
  have he := norm_word h w 0
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,zero_add] at he
  exact he.trans (hb _ hw)

theorem to_jets (h : ContDiffAt ℝ ∞ F p) (hb : Bound n F p B) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j F p‖ ≤ 6^j * B := by
  have hB := (abs_nonneg _).trans (hb [] (by simp))
  have hh (w) (hw : w ∈ words n) : ‖partials F w p‖ ≤ B := by
    rw [Real.norm_eq_abs]; exact hb w (mem_words.mp hw)
  exact norm_from_word h hB hh j [] (by simpa using hj)

theorem append_one (F : Profile) (w : Word) (j : I) :
    partials F (w ++ [j]) = partials (dir (basis j) F) w := by
  induction w <;> simp_all [partials]

theorem congr (he : F =ᶠ[𝓝 p] G) (w : Word) :
    partials F w =ᶠ[𝓝 p] partials G w := by
  induction w with
  | nil => exact he
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with x hx using DFunLike.congr_fun hx (basis j)

theorem Bound.derivative (h : Bound (n+1) F p B) (j : I) (he : dir (basis j) F =ᶠ[𝓝 p] G) :
    Bound n G p B := by
  intro w hw
  rw [← (congr he w).eq_of_nhds,← append_one]
  exact h _ (by simpa)

def times (i : Fin 5) (a : ℝ) (F : Profile) : Profile :=
  ((a • coord i : Point →L[ℝ] ℝ) : Profile) * F

theorem direction (hf : ContDiffAt ℝ ∞ F p) (i : Fin 5) (a : ℝ) (j : I) :
    dir (basis j) (times i a F) p =
      times i a (dir (basis j) F) p + F p * (if j = some i then a else 0) := by
  let L := a • coord i
  rw [times,CliffordStationary.dir_mul L.differentiableAt (hf.differentiableAt (by simp))]
  have he : dir (basis j) L p = if j = some i then a else 0 := by
    rw [dir,L.fderiv]
    cases j <;> simp [L,coord,basis,timeDir,space,axis,Pi.single_apply,eq_comm]
  rw [he]
  rfl

theorem product_word (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y)
    (i : Fin 5) (ha : 1 ≤ a) (w : Word) :
    ∃ b : ℝ, 1 ≤ b ∧ partials (dir (space i) (times i a F)) w =ᶠ[𝓝 p]
      (times i a (dir (space i) (partials F w)) + b • partials F w) := by
  induction w with
  | nil =>
    refine ⟨a,ha,?_⟩
    filter_upwards [hf] with y hy
    simpa [partials,basis,mul_comm] using direction hy i a (some i)
  | cons j w ih =>
    obtain ⟨b,hb,he⟩ := ih
    let d := if j = some i then a else 0
    have hd : 0 ≤ d := by unfold d; split <;> linarith
    refine ⟨b+d,by linarith,?_⟩
    filter_upwards [hf,he.fderiv (𝕜 := ℝ)] with y hy h
    let W := partials F w
    let V := dir (space i) W
    have hw : ContDiffAt ℝ ∞ W y := smooth_word hy w
    have hv := dir_smooth hw (space i)
    have ht : ContDiffAt ℝ ∞ (times i a V) y :=
      (a • coord i).contDiff.contDiffAt.mul hv
    have hm := (((ht.differentiableAt (by simp)).hasFDerivAt).add
      ((hw.differentiableAt (by simp)).hasFDerivAt.const_smul b)).fderiv
    change fderiv ℝ _ y (basis j) = times i a (dir (space i) (dir (basis j) W)) y +
      (b+d) * dir (basis j) W y
    rw [h,hm,add_apply,smul_apply,smul_eq_mul]
    change dir (basis j) (times i a V) y + b * dir (basis j) W y = _
    rw [direction hv,show times i a (dir (basis j) V) y =
      times i a (dir (space i) (dir (basis j) W)) y from
        congrArg (fun x : ℝ => a * coord i y * x) (commute hw _ _)]
    unfold d
    split
    · subst j; rw [basis]; ring
    · ring

theorem divide_zero (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y) (hz : p.1 i = 0)
    (ha : 1 ≤ a) (hb : Bound (n+1) (times i a F) p B) : Bound n F p B := by
  have h := hb.derivative (some i) EventuallyEq.rfl
  intro w hw
  obtain ⟨b,hb,he⟩ := product_word hf i ha w
  have hh : |partials (dir (space i) (times i a F)) w p| ≤ B := h w hw
  rw [he.eq_of_nhds] at hh
  change |a * p.1 i * _ + b * partials F w p| ≤ B at hh
  rw [hz,mul_zero,zero_mul,zero_add,abs_mul,abs_of_nonneg (zero_le_one.trans hb)] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hb).trans hh

def sqAt (i : Fin 5) (p : Point) := p + ((coord i p)^2 - coord i p) • space i

theorem sq_sm (i : Fin 5) : ContDiff ℝ ∞ (sqAt i) := by unfold sqAt; fun_prop

theorem sq_fixed (hz : p.1 i = 0) : sqAt i p = p := by
  change p + ((p.1 i)^2 - p.1 i) • space i = p
  simp [hz]

theorem sq_diff (i : Fin 5) (p : Point) (j : I) :
    fderiv ℝ (sqAt i) p (basis j) =
      if j = some i then (2 * p.1 i) • space i else basis j := by
  have hd := (coord i).hasFDerivAt (x := p)
  have ht := (hasFDerivAt_id (𝕜 := ℝ) p).add (((hd.pow 2).sub hd).smul_const (space i))
  rw [show fderiv ℝ (sqAt i) p = _ from ht.fderiv]
  have he : coord i (basis j) = if j = some i then 1 else 0 := by
    cases j <;> simp [coord,basis,space,timeDir,axis,Pi.single_apply,eq_comm]
  change basis j + (((2:ℕ) • (coord i p ^ (2-1))) * coord i (basis j) - coord i (basis j)) •
    space i = _
  rw [he,nsmul_eq_mul]
  split
  · subst j
    simp only [basis, Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one,sub_smul,one_smul,
      add_sub_cancel,coord,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
    rfl
  · simp

theorem descent (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y) (hz : p.1 i = 0)
    (hb : Bound (2*n) (F ∘ sqAt i) p B) : Bound n F p B := by
  induction n generalizing F with
  | zero =>
    intro w hw
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [partials,sq_fixed hz] using hb [] (by simp)
  | succ n ih =>
    have ht : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F (sqAt i y) :=
      ((sq_sm i).continuous.tendsto p).eventually (by rwa [sq_fixed hz])
    have step (j : I) : Bound n (dir (basis j) F) p B := by
      apply ih (hf.mono fun y hy => dir_smooth hy (basis j))
      rw [show 2*(n+1) = 2*n+1+1 by omega] at hb
      by_cases h : j = some i
      · subst j
        refine divide_zero (ht.mono fun y hy =>
          (dir_smooth hy (basis (some i))).comp y (sq_sm i).contDiffAt) hz
          (show (1:ℝ) ≤ 2 by norm_num) (hb.derivative (some i) ?_)
        filter_upwards [ht] with y hy
        rw [dir,fderiv_comp y (hy.differentiableAt (by simp))
          ((sq_sm i).differentiable (by simp) y),ContinuousLinearMap.comp_apply,
          sq_diff,ite_eq_left rfl,map_smul,smul_eq_mul]
        rfl
      · have hh : Bound (2*n+1) (F ∘ sqAt i) p B := fun w hw => hb w (by omega)
        apply hh.derivative j
        filter_upwards [ht] with y hy
        rw [dir,fderiv_comp y (hy.differentiableAt (by simp))
          ((sq_sm i).differentiable (by simp) y),ContinuousLinearMap.comp_apply,sq_diff,ite_eq_right h]
        rfl
    intro w hw
    cases w using List.reverseRecOn with
    | nil => simpa [partials,sq_fixed hz] using hb [] (by simp)
    | append_singleton w j =>
      rw [append_one]
      exact step j _ (by simpa using hw)

def squares := sqAt 1 ∘ sqAt 3

theorem squares_sm : ContDiff ℝ ∞ squares := (sq_sm _).comp (sq_sm _)

theorem squares_fixed (h : p.1 1 = 0 ∧ p.1 3 = 0) : squares p = p := by
  rw [squares,Function.comp_apply,sq_fixed h.2,sq_fixed h.1]

theorem recover {ι : Type} {p : ι → Point} {f : ι → Profile}
    (hf : ∀ i, ∀ᶠ y in 𝓝 (p i), ContDiffAt ℝ ∞ (f i) y)
    (hz : ∀ i, (p i).1 1 = 0 ∧ (p i).1 3 = 0)
    (hb : JB (2*(2*n)) p (fun i => f i ∘ squares)) : JB n p f := by
  obtain ⟨B,_,hB⟩ := hb.together
  refine ⟨fun i => (hf i).self_of_nhds,fun j hj => ⟨6^j * B,fun i => ?_⟩⟩
  have hh := (sq_sm 1).continuous.tendsto (p i)
  rw [sq_fixed (hz i).1] at hh
  exact to_jets (hf i).self_of_nhds (descent (hf i) (hz i).1
    (descent ((hh.eventually (hf i)).mono fun y hy => hy.comp y (sq_sm _).contDiffAt) (hz i).2
      (of_jets (hb.sm i) (fun k hk => hB k hk i)))) hj

end Words
end Submission.Obl.Clifford__stripUniformJets
