-- Adapted from: here:o008
import Submission.Lib.FramedMonopole
import Submission.Lib.GaugePatching
import Submission.Lib.ReebFlow.Flow
import Submission.Lib.ReebFlow.Contact

/-! # A frame maximum principle and the two-component spinor estimate -/

namespace Submission.Lib.SpinorMaximum

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole
open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

private theorem second_deriv_nonpos {f : ℝ → ℝ} {t : ℝ} (h : IsLocalMax f t)
    (hc : ContinuousAt f t) : deriv (deriv f) t ≤ 0 := by
  by_contra! hp
  have hm := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 t] fun _ ↦ f t := h.and hm |>.mono fun _ hx ↦ hx.1.antisymm hx.2
  have hz := he.deriv.deriv_eq
  simp only [deriv_const'] at hz
  simp [hz] at hp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The sum of the second directional derivatives in a frame. -/
def frameScalarLap (f : Frame I M) (v : M → ℝ) (x : M) : ℝ :=
  ∑ j, f.deriv j (f.deriv j v) x

theorem smooth_frame_deriv (f : Frame I M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (f.deriv j v) :=
  Submission.Lib.ReebFlow.contMDiff_oneForm_apply (Submission.Lib.GaugePatching.gaugeDifferential hv) (f.vec j)

set_option backward.isDefEq.respectTransparency false in
private theorem deriv_frame_trajectory (f : Frame I M) (j : Fin 3) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (f.vec j)) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (t : ℝ) :
    HasDerivAt (v ∘ γ) (f.deriv j v (γ t)) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply ((hv.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t (hγ t)).congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  simp [Frame.deriv]
  exact (one_smul ℝ _).symm

/-- A smooth function has a nonpositive sum of squares at any local maximum.
Each square is the ordinary second derivative on a trajectory of its frame vector. -/
theorem frameScalarLap_nonpos [CompleteSpace E] [CompactSpace M] [T2Space M] [I.Boundaryless]
    (f : Frame I M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {x : M} (hx : IsLocalMax v x) : frameScalarLap f v x ≤ 0 := by
  apply Finset.sum_nonpos
  intro j _
  obtain ⟨γ,h0,hγ⟩ := Submission.Lib.ReebFlow.exists_globalIntegralCurve
    ((f.vec j).contMDiff.of_le (by simp)) x
  have hd := deriv_frame_trajectory f j hγ hv
  have he : deriv (v ∘ γ) = (f.deriv j v) ∘ γ := funext fun t ↦ (hd t).deriv
  have hmax : IsLocalMax (v ∘ γ) 0 := by
    rw [← h0] at hx
    exact hx.comp_of_tendsto (hγ 0).continuousAt
  have h := second_deriv_nonpos hmax (hd 0).continuousAt
  rw [he,(deriv_frame_trajectory f j hγ (smooth_frame_deriv f hv j) 0).deriv,h0] at h
  exact h

private theorem deriv_affine (f : Frame I M) {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (k : ℝ) (j : Fin 3) :
    f.deriv j (fun x ↦ v x + k*w x) = fun x ↦ f.deriv j v x + k*f.deriv j w x := by
  funext x
  have h := (hv.mdifferentiable (by simp) x).hasMFDerivAt.add
    ((hw.mdifferentiable (by simp) x).hasMFDerivAt.const_smul k)
  exact DFunLike.congr_fun h.mfderiv (f.vec j x)

theorem frameScalarLap_affine (f : Frame I M) {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (k : ℝ) (x : M) :
    frameScalarLap f (fun y ↦ v y + k*w y) x =
      frameScalarLap f v x + k*frameScalarLap f w x := by
  simp only [frameScalarLap,deriv_affine f hv hw,
    deriv_affine f (smooth_frame_deriv f hv _) (smooth_frame_deriv f hw _),
    Finset.sum_add_distrib,Finset.mul_sum]
/-- Scalar comparison for the two spinor lengths. Here z is the total square,
y the negative-eigenline square, and G bounds the covariant gradient.
Only smoothness of the two squared lengths is required at their zeroes. -/
theorem spinor_scalar_comparison [CompleteSpace E] [CompactSpace M] [T2Space M]
    [I.Boundaryless] [Nonempty M] (f : Frame I M) (C : ℝ) (hC : 0 ≤ C) :
    ∃ T L : ℝ, 1 ≤ L ∧ ∀ (r : ℝ) (z y G : M → ℝ),
      T ≤ r → ContMDiff I 𝓘(ℝ) ∞ z → ContMDiff I 𝓘(ℝ) ∞ y →
      (∀ x, 0 ≤ z x ∧ 0 ≤ y x) →
      (∀ x, G x^2 + 2*r*z x*(z x-1) - C*z x ≤ frameScalarLap f z x) →
      (∀ x, 2*r*(z x+1)*y x - C*Real.sqrt (y x)*(Real.sqrt (z x)+G x)
        ≤ frameScalarLap f y x) →
      ∀ x, z x ≤ 1+L/r ∧ y x ≤ L/r*max 0 (1-z x)+L/r^2 := by
  let k := (1+C)^2
  let B := 3*k*C+2*C ^ 2
  let L := max 1 (max C (max k B))
  have hk : 0 ≤ k := sq_nonneg _
  have hkC : C ^ 2 ≤ k := by dsimp [k]; nlinarith only [hC]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLC : C ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLk : k ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLB : B ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max 1 C,L,le_max_left _ _,?_⟩
  intro r z y G hr hz hy hpos htotal hminus
  have hr1 := (le_max_left _ _).trans hr
  have hrp : 0 < r := zero_lt_one.trans_le hr1
  have hCr := (le_max_right _ _).trans hr
  obtain ⟨x₀,_,hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hz.continuous.continuousOn
  have hmax := frameScalarLap_nonpos f hz (hx₀.isLocalMax (univ_mem : univ ∈ 𝓝 x₀))
  have hdef (x : M) : r*(z x-1) ≤ C := by
    have hzx : z x ≤ z x₀ := hx₀ (mem_univ x)
    have h0 : r*(z x₀-1) ≤ C := by
      by_cases h : 0 < z x₀
      · have h' : 2*r*(z x₀-1) ≤ C := (le_of_mul_le_mul_right (by nlinarith only [(htotal x₀).trans hmax,sq_nonneg (G x₀)]) h)
        linarith only [h',hC]
      · have he := (not_lt.mp h).antisymm (hpos _).1
        rw [he]; nlinarith only [hrp,hC]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hzx 1) hrp.le).trans h0
  have hz2 (x : M) : z x ≤ 2 := by
    have h : z x-1 ≤ 1 := (le_of_mul_le_mul_left (by simpa using (hdef x).trans hCr) hrp)
    linarith only [h]
  let v (x : M) := y x + (k/r)*z x
  have hv : ContMDiff I 𝓘(ℝ) ∞ v := hy.add (contMDiff_const.mul hz)
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuous.continuousOn
  have hLap := frameScalarLap_nonpos f hv (hq.isLocalMax (univ_mem : univ ∈ 𝓝 q))
  dsimp only [v] at hLap
  rw [frameScalarLap_affine f hy hz] at hLap
  have hLap' : r*frameScalarLap f y q + k*frameScalarLap f z q ≤ 0 := by
    have hcancel : r*(k/r) = k := by field_simp
    simpa only [mul_add,← mul_assoc,hcancel,mul_zero] using
      (mul_le_mul_of_nonneg_left hLap hrp.le)
  have hcomb : r*(2*r*(z q+1)*y q-C*Real.sqrt (y q)*(Real.sqrt (z q)+G q)) +
      k*(G q^2+2*r*z q*(z q-1)-C*z q) ≤ 0 :=
    (add_le_add (mul_le_mul_of_nonneg_left (hminus q) hrp.le)
      (mul_le_mul_of_nonneg_left (htotal q) hk)).trans hLap'
  have young (t : ℝ) :
      2*r*C*Real.sqrt (y q)*t ≤ r^2*y q+C ^ 2*t^2 := by
    have h := sq_nonneg (r*Real.sqrt (y q)-C*t)
    nlinarith only [h, show r^2*(Real.sqrt (y q))^2 = r^2*y q by rw [Real.sq_sqrt (hpos _).2]]
  have hg := young (G q)
  have hys := young (Real.sqrt (z q))
  rw [Real.sq_sqrt (hpos _).1] at hys
  have hreaction : (2*z q+1)*r^2*y q + 2*k*r*z q*(z q-1) ≤ (k*C+C ^ 2)*(z q) := by
    nlinarith only [hcomb,hg,hys,mul_le_mul_of_nonneg_right hkC (sq_nonneg (G q)),
      mul_nonneg hk (sq_nonneg (G q)),mul_nonneg (sq_nonneg C) (hpos q).1]
  have hB' : (2*z q+1)*(r^2*y q + k*r*(z q-1)) ≤ 3*k*C+2*C ^ 2 := by
    nlinarith only [hreaction,mul_le_mul_of_nonneg_left (hz2 q)
      (add_nonneg (mul_nonneg hk hC) (sq_nonneg C)),mul_le_mul_of_nonneg_left (hdef q) hk]
  have hbound : r^2*y q+k*r*(z q-1) ≤ 3*k*C+2*C ^ 2 := by
    by_cases hp : 0 ≤ r^2*y q+k*r*(z q-1)
    · exact (le_mul_of_one_le_left hp (by linarith only [(hpos q).1] : 1 ≤ 2*z q+1)).trans hB'
    · exact (le_of_not_ge hp).trans (by positivity)
  intro x
  constructor
  · have h : z x-1 ≤ L/r := (le_div_iff₀ hrp).mpr (by rw [mul_comm]; exact (hdef x).trans hLC)
    linarith only [h]
  · have hcompare : r^2*y x+k*r*(z x-1) ≤ r^2*y q+k*r*(z q-1) := by
      have hvx : v x ≤ v q := hq (mem_univ x)
      have heq (p : M) : r^2*v p = r^2*y p + k*r*z p := by dsimp [v]; field_simp
      have h := mul_le_mul_of_nonneg_left hvx (sq_nonneg r)
      rw [heq,heq] at h
      linarith only [h]
    have hclip := mul_le_mul_of_nonneg_left (le_max_right 0 (1-z x)) (mul_nonneg hk hrp.le)
    have hclip' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLk hrp.le)
      (le_max_left 0 (1-z x))
    have hgoal : r^2*y x ≤ L*r*max 0 (1-z x) + L := by
      dsimp only [B] at hLB
      nlinarith only [hcompare,hbound,hclip,hclip',hLB]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hrp)
    calc
      _ ≤ _ := hgoal
      _ = _ := by field_simp

end
end Submission.Lib.SpinorMaximum
