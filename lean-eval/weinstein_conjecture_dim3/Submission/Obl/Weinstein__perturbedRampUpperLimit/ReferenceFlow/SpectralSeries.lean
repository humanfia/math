-- Adapted from this LOT tree, o058/x0146 at fb4a70a, SpectralSeries.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralShell
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Fractional spatial regularity of weak cylinder solutions with bounded forcing -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralSeries

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open SpectralShell FlowCoordinates UniformSpace Filter Set
open scoped Topology RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

def window (n : ℕ) := Galerkin.indices b (256^n)

private theorem mono_window : Monotone (window b) := by
  intro n m h i hi
  apply (Galerkin.mem_indices ..).mpr
  exact ((Galerkin.mem_indices ..).mp hi).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) h))

def shell : ℕ → Finset b.Index
  | 0 => window b 0
  | n+1 => by classical exact (window b (n+1)) \ (window b n)

def sectionOn (S : Finset b.Index) (y : Y) : GraphHilbert.Space A :=
  lift b S (coordinates b F S y)

theorem sectionOn_sum (S : Finset b.Index) (y : Y) : sectionOn b F S y =
    ∑ i ∈ S, inner ℝ (F (b.basis i)) y • GraphHilbert.testGraph A (b.vector i) := by
  simp only [sectionOn,lift_apply,coordinates_apply,← S.sum_coe_sort]

theorem sum_shells (n : ℕ) (y : Y) :
    (∑ m ∈ Finset.range (n+1), sectionOn b F (shell b m) y) = sectionOn b F (window b n) y := by
  classical
  induction n with
  | zero => simp [shell]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,add_comm]
    simp only [shell,sectionOn_sum]
    exact Finset.sum_sdiff (f := fun i => inner ℝ (F (b.basis i)) y • GraphHilbert.testGraph A (b.vector i)) (mono_window b (Nat.le_succ n))

/-- The finite windows reconstructed on the graph recover the underlying physical section. -/
theorem physical_limit (y : Y) :
    Tendsto (fun n => F (GraphHilbert.inclusion A (sectionOn b F (window b n) y))) atTop (𝓝 y) := by
  let z := F.symm y
  have h := (b.basis.hasSum_repr z).mapL F.toContinuousLinearEquiv.toContinuousLinearMap
  have hw : Tendsto (window b) atTop atTop := (Galerkin.indices_cofinal b).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (256:ℕ)))
  have lim := h.comp hw
  have coeff (i : b.Index) : (b.basis.repr z i) = inner ℝ (F (b.basis i)) y := by
    rw [b.basis.repr_apply_apply,← F.inner_map_map]
    simp only [z,F.apply_symm_apply]
  have eq (n : ℕ) : F (GraphHilbert.inclusion A (sectionOn b F (window b n) y)) =
      ∑ i ∈ window b n, F (b.basis.repr z i • b.basis i) := by
    rw [sectionOn,included_lift]
    simp only [map_sum,coordinates_apply,coeff,← (window b n).sum_coe_sort]
  simpa only [eq,z,F.apply_symm_apply,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! lim

private theorem amp (u f : ℝ → Y) (eqn : Equation b F u f) {D B : ℝ}
    (fbd : ∀ t, ‖f t‖ ≤ B) (ubd : ∀ t, ‖u t‖ ≤ D) (n : ℕ) (t : ℝ) :
    ‖coordinates b F (shell b n) (u t)‖ * (256:ℝ)^n ≤ max D (512*B) := by
  classical
  cases n with
  | zero =>
    simpa only [pow_zero,mul_one] using! ((coordinates_bound b F (shell b 0) _).trans (ubd t)).trans (le_max_left ..)
  | succ n =>
    have freq (i) (hi : i ∈ shell b (n+1)) : (256:ℝ)^n ≤ |b.value i| := by
      have ex : i ∉ window b n := (Finset.mem_sdiff.mp hi).2
      have lt := lt_of_not_ge (fun h : |b.value i| ≤ (↑(256^n : ℕ):ℝ) => ex ((Galerkin.mem_indices ..).mpr h))
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using lt.le
    have bound := tail b F u f eqn fbd ubd (by positivity : 0 < (256:ℝ)^n) (shell b (n+1)) freq t
    have h := (le_div_iff₀ (by positivity)).mp bound
    apply le_trans _ (le_max_right D (512*B))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 256)]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The spatial observations of finite windows converge in the interpolation space
to a bounded, globally eighth-Hölder path. The weak equation and bounded forcing
suffice; no prior membership in the spatial graph domain is assumed. -/
theorem observation (L : GraphHilbert.Space A →L[ℝ] W) {C : ℝ}
    (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖GraphHilbert.inclusion A x‖*‖x‖^3)
    (u f : ℝ → Y) (eqn : Equation b F u f) {B D : ℝ}
    (fbd : ∀ t, ‖f t‖ ≤ B) (ubd : ∀ t, ‖u t‖ ≤ D) :
    ∃ (v : ℝ → W) (H : ℝ), 0 ≤ H ∧ (∀ s, ‖v s‖ ≤ H) ∧
      (∀ s t, ‖v t-v s‖ ≤ H*|t-s|^(1/8:ℝ)) ∧
      ∀ t, Tendsto (fun n => L (sectionOn b F (window b n) (u t))) atTop (𝓝 (v t)) := by
  classical
  have hB := (norm_nonneg _).trans (fbd 0)
  have hD := (norm_nonneg _).trans (ubd 0)
  let R := max D (512*B)
  have hR : 0 ≤ R := hD.trans (le_max_left ..)
  obtain ⟨U,hU,est⟩ := shell_modulus b F L hC hB hR interp u f eqn fbd
  let w (n : ℕ) (t : ℝ) := L (sectionOn b F (shell b n) (u t))
  have E (n : ℕ) :
      (∀ t, ‖w n t‖^8*(256:ℝ)^n ≤ U) ∧
       ∀ s t, ‖w n t-w n s‖^8*(256:ℝ)^n ≤ U*|t-s| := by
    apply est
    · exact one_le_pow₀ (by norm_num)
    · intro i hi
      have hw : i ∈ window b n := by
        cases n with
        | zero => exact hi
        | succ n => exact (Finset.mem_sdiff.mp hi).1
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Galerkin.mem_indices _ _ _).mp hw
    · exact amp b F u f eqn fbd ubd n
  let P := U^(1/8:ℝ)
  have hP : 0 ≤ P := Real.rpow_nonneg hU _
  have eighth (x : ℝ) (hx : 0 ≤ x) : (x^(1/8:ℝ))^8 = x := by
    simpa only [Nat.cast_ofNat,one_div] using Real.rpow_inv_natCast_pow hx (by decide : 8 ≠ 0)
  have factor (n : ℕ) : ((2:ℝ)^n)^8 = 256^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have undo {z a : ℝ} {n : ℕ} (hz : 0 ≤ z) (ha : 0 ≤ a)
      (h : z^8*256^n ≤ U*a) : z ≤ (P*(1/2:ℝ)^n)*a^(1/8:ℝ) := by
    have hp : z*(2:ℝ)^n ≤ P*a^(1/8:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (mul_nonneg hP (Real.rpow_nonneg ha _))
      simpa only [mul_pow,eighth _ ha,P,eighth _ hU,factor] using! h
    rw [one_div,inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr hp
  let major (n : ℕ) := P*(1/2:ℝ)^n
  have summ : Summable major := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left P
  have val (t n) : ‖w n t‖ ≤ major n := by
    have h := undo (norm_nonneg (w n t)) zero_le_one (by simpa only [mul_one] using (E n).1 t)
    simpa only [Real.one_rpow,mul_one,major] using h
  have diff (s t n) : ‖w n t-w n s‖ ≤ major n * |t-s|^(1/8:ℝ) :=
    undo (norm_nonneg _) (abs_nonneg _) ((E n).2 s t)
  let v (t : ℝ) := ∑' n, w n t
  let H := ∑' n, major n
  have sw (t : ℝ) : Summable (fun n => ‖w n t‖) := .of_nonneg_of_le (fun _ => norm_nonneg _) (val t) summ
  have pos : 0 ≤ H := tsum_nonneg (fun n => by dsimp [major]; positivity)
  refine ⟨v,H,pos,fun t => (norm_tsum_le_tsum_norm (sw t)).trans ((sw t).tsum_le_tsum (val t) summ),?_,?_⟩
  · intro s t
    have maj := summ.mul_right (|t-s|^(1/8:ℝ))
    have d : Summable (fun n => ‖w n t-w n s‖) := .of_nonneg_of_le (fun _ => norm_nonneg _) (diff s t) maj
    change ‖(∑' n, w n t) - ∑' n, w n s‖ ≤ _
    rw [← (sw t).of_norm.tsum_sub (sw s).of_norm]
    apply (norm_tsum_le_tsum_norm d).trans
    simpa only [tsum_mul_right,H] using d.tsum_le_tsum (diff s t) maj
  · intro t
    have lim := ((sw t).of_norm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have e (n : ℕ) : (∑ m ∈ Finset.range (n+1), w m t) = L (sectionOn b F (window b n) (u t)) := by
      simpa only [w,map_sum] using congrArg L (sum_shells b F n (u t))
    simpa only [Function.comp_def,e,v] using! lim

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralSeries
