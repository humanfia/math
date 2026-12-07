import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1b
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE2
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1b

/-!
# Group C4 — the mollifier `J` for a fixed scale

Group C4 of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAC4.lean` (the bound of `conv_iteratedFDeriv_le` now carries `(|R| + 1) ^ d`). Helper
lemmas carry the prefix `c4_`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### The projection onto continuous functions -/

theorem projC_continuous {M : Type*} [TopologicalSpace M] (f : M → ℝ) :
    Continuous (projC M f) := by
  unfold projC
  exact (Submodule.projectionOnto (contSub M) _ _ f).2

theorem projC_of_continuous {M : Type*} [TopologicalSpace M] {f : M → ℝ} (hf : Continuous f) :
    projC M f = f := by
  unfold projC
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left _ (⟨f, hf⟩ : contSub M))

section Atlas

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-! ### The chart pieces -/

theorem rho_pos (l : A.ι) {y : Rn d} (hy : y ∈ (A.ch l).target) : 0 < rho A l y :=
  Real.sqrt_pos.mpr (dens_pos A l y hy)

lemma c4_rho_contDiffOn (l : A.ι) : ContDiffOn ℝ ∞ (rho A l) (A.ch l).target :=
  (dens_smooth A l).sqrt (fun y hy => (dens_pos A l y hy).ne')

lemma c4_rho_sq (l : A.ι) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    rho A l y ^ 2 = A.dens l y :=
  Real.sq_sqrt (dens_pos A l y hy).le

lemma c4_K_compact (l : A.ι) : IsCompact ((A.ch l) '' tsupport (A.σ l)) :=
  isCompact_image_chart A l (isCompact_tsupport_σ A l) (A.σ_supp l)

lemma c4_K_sub (l : A.ι) : (A.ch l) '' tsupport (A.σ l) ⊆ (A.ch l).target :=
  image_chart_subset_target A l (A.σ_supp l)

lemma c4_σ_symm_zero (l : A.ι) {z : Rn d} (hz : z ∈ (A.ch l).target)
    (hzK : z ∉ (A.ch l) '' tsupport (A.σ l)) : A.σ l ((A.ch l).symm z) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hzK ⟨_, h, (A.ch l).right_inv hz⟩

theorem SC_aL (l : A.ι) : SC (aL A l) := by
  unfold aL
  refine ext0_SC A l ?_ (c4_K_compact A l) (c4_K_sub A l) ?_
  · exact (A.σ_smooth l l).mul ((c4_rho_contDiffOn A l).inv fun y hy => (rho_pos A l hy).ne')
  · intro z hz hzK
    simp [c4_σ_symm_zero A l hz hzK]

theorem SC_bL (l : A.ι) : SC (bL A l) := by
  unfold bL
  refine ext0_SC A l ?_ (c4_K_compact A l) (c4_K_sub A l) ?_
  · exact (c4_rho_contDiffOn A l).mul (A.σ_smooth l l)
  · intro z hz hzK
    simp [c4_σ_symm_zero A l hz hzK]

theorem tsupport_aL (l : A.ι) : tsupport (aL A l) ⊆ (A.ch l) '' tsupport (A.σ l) := by
  apply closure_minimal _ (c4_K_compact A l).isClosed
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  apply hy
  unfold aL Atlas.ext0
  by_cases hyt : y ∈ (A.ch l).target
  · rw [Set.indicator_of_mem hyt]; simp [c4_σ_symm_zero A l hyt hyK]
  · rw [Set.indicator_of_notMem hyt]

theorem tsupport_bL (l : A.ι) : tsupport (bL A l) ⊆ (A.ch l) '' tsupport (A.σ l) := by
  apply closure_minimal _ (c4_K_compact A l).isClosed
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  apply hy
  unfold bL Atlas.ext0
  by_cases hyt : y ∈ (A.ch l).target
  · rw [Set.indicator_of_mem hyt]; simp [c4_σ_symm_zero A l hyt hyK]
  · rw [Set.indicator_of_notMem hyt]

theorem aL_mul_bL (l : A.ι) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    aL A l y * bL A l y = A.σ l ((A.ch l).symm y) ^ 2 := by
  have hr := (rho_pos A l hy).ne'
  simp only [aL, bL, Atlas.ext0, Set.indicator_of_mem hy]
  field_simp

theorem aL_sq_mul_dens (l : A.ι) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    aL A l y ^ 2 * A.dens l y = A.σ l ((A.ch l).symm y) ^ 2 := by
  have hr := (rho_pos A l hy).ne'
  have h2 := c4_rho_sq A l hy
  simp only [aL, Atlas.ext0, Set.indicator_of_mem hy]
  rw [← h2]
  field_simp

theorem aL_mul_dens (l : A.ι) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    aL A l y * A.dens l y = bL A l y := by
  have hr := (rho_pos A l hy).ne'
  have h2 := c4_rho_sq A l hy
  simp only [aL, bL, Atlas.ext0, Set.indicator_of_mem hy]
  rw [← h2]
  field_simp

/-! ### The chart mollifiers `Jl` -/

theorem ext0_hat_Jl (ε : ℝ) (l : A.ι) (f : M → ℝ) :
    A.ext0 l (A.hat l (Jl A ε l f)) = Mop ε (aL A l) (bL A l) (A.hat l f) := by
  funext y
  by_cases hy : y ∈ (A.ch l).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hy, Atlas.hat, Function.comp_apply, Jl,
      ite_eq_left ((A.ch l).map_target hy), (A.ch l).right_inv hy]
  · rw [Atlas.ext0, Set.indicator_of_notMem hy]
    simp only [Mop, aL, Atlas.ext0, Set.indicator_of_notMem hy, zero_mul]

theorem hat_Jl_eventually (ε : ℝ) (l : A.ι) (f : M → ℝ) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    A.hat l (Jl A ε l f) =ᶠ[𝓝 y] Mop ε (aL A l) (bL A l) (A.hat l f) := by
  filter_upwards [(A.ch l).open_target.mem_nhds hy] with z hz
  rw [← ext0_hat_Jl A ε l f]
  exact (Set.indicator_of_mem hz _).symm

theorem Jl_eq_zero (ε : ℝ) (l : A.ι) (f : M → ℝ) {x : M} (hx : x ∉ tsupport (A.σ l)) :
    Jl A ε l f x = 0 := by
  unfold Jl
  split_ifs with hxs
  · have h0 : A.σ l x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [Mop, aL, Atlas.ext0, Set.indicator_of_mem ((A.ch l).map_source hxs),
      (A.ch l).left_inv hxs, h0, zero_mul]
  · rfl

lemma c4_bLhat_continuous (l : A.ι) {f : M → ℝ} (hf : Continuous f) :
    Continuous (fun y => bL A l y * A.hat l f y) := by
  apply ContinuousOn.continuous_of_tsupport_subset _ (A.ch l).open_target
  · exact (tsupport_mul_subset_left).trans ((tsupport_bL A l).trans (c4_K_sub A l))
  · exact (SC_bL A l).continuous.continuousOn.mul (hf.comp_continuousOn (A.ch l).continuousOn_symm)

lemma c4_bLhat_hcs (l : A.ι) (f : M → ℝ) :
    HasCompactSupport (fun y => bL A l y * A.hat l f y) :=
  (SC_bL A l).hasCompactSupport.mul_right

theorem Jl_smooth {ε : ℝ} (hε : 0 < ε) (l : A.ι) {f : M → ℝ} (hf : Continuous f) :
    A.Smooth (Jl A ε l f) := by
  refine smooth_of_ext0 A l (isCompact_tsupport_σ A l) (A.σ_supp l)
    (fun x hx => Jl_eq_zero A ε l f hx) ?_
  rw [ext0_hat_Jl]
  exact (SC_aL A l).contDiff.mul
    (conv_SC hε (c4_bLhat_continuous A l hf) (c4_bLhat_hcs A l f)).contDiff

theorem Jl_continuous {ε : ℝ} (hε : 0 < ε) (l : A.ι) {f : M → ℝ} (hf : Continuous f) :
    Continuous (Jl A ε l f) :=
  smooth_continuous A (Jl_smooth A hε l hf)

theorem J_eq_J0 {ε : ℝ} (hε : 0 < ε) {f : M → ℝ} (hf : Continuous f) : A.J ε f = J0 A ε f := by
  unfold Atlas.J; rw [ite_eq_left hε, projC_of_continuous hf]

/-! ### The statements of §4 for a fixed scale -/

theorem J_continuous' {ε : ℝ} (hε : 0 < ε) (f : M → ℝ) (hf : Continuous f) :
    Continuous (A.J ε f) := by
  rw [J_eq_J0 A hε hf]
  exact continuous_finsetSum _ (fun l _ => Jl_continuous A hε l hf)

theorem J_smooth' {ε : ℝ} (hε : 0 < ε) (f : M → ℝ) (hf : Continuous f) :
    A.Smooth (A.J ε f) := by
  rw [J_eq_J0 A hε hf]
  exact smooth_sum A Finset.univ (fun l _ => Jl_smooth A hε l hf)

lemma c4_Jl_add_smul {ε : ℝ} (hε : 0 < ε) (l : A.ι) {u v : M → ℝ} (hu : Continuous u)
    (hv : Continuous v) (c : ℝ) (x : M) :
    Jl A ε l (u + c • v) x = Jl A ε l u x + c * Jl A ε l v x := by
  unfold Jl
  split_ifs with hx
  · simp only [Mop]
    have h1 : (fun y => bL A l y * A.hat l (u + c • v) y) =
        fun y => (bL A l y * A.hat l u y) + c * (bL A l y * A.hat l v y) := by
      funext y
      simp only [Atlas.hat, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcv : Continuous (fun y => c * (bL A l y * A.hat l v y)) :=
      continuous_const.mul (c4_bLhat_continuous A l hv)
    have hcvs : HasCompactSupport (fun y => c * (bL A l y * A.hat l v y)) :=
      (c4_bLhat_hcs A l v).mul_left
    rw [h1, conv_add hε (c4_bLhat_continuous A l hu) (c4_bLhat_hcs A l u) hcv hcvs,
      conv_const_mul]
    ring
  · simp

theorem J_linear' (ε : ℝ) (f g : M → ℝ) (c : ℝ) :
    A.J ε (f + c • g) = A.J ε f + c • A.J ε g := by
  unfold Atlas.J
  have hlin : projC M (f + c • g) = projC M f + c • projC M g := by
    rw [map_add, map_smul]
  split_ifs with hε
  · rw [hlin]
    funext x
    simp only [J0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    exact c4_Jl_add_smul A hε l (projC_continuous _) (projC_continuous _) c x
  · exact hlin

lemma c4_tsupport_Jl (ε : ℝ) (l : A.ι) (f : M → ℝ) :
    tsupport (Jl A ε l f) ⊆ tsupport (A.σ l) :=
  closure_minimal (fun _ hx => by_contra fun h => hx (Jl_eq_zero A ε l f h)) (isClosed_tsupport _)

lemma c4_Jl_symm {ε : ℝ} (l : A.ι) (f : M → ℝ) {z : Rn d} (hz : z ∈ (A.ch l).target) :
    Jl A ε l f ((A.ch l).symm z) = Mop ε (aL A l) (bL A l) (A.hat l f) z := by
  have := congrFun (ext0_hat_Jl A ε l f) z
  rwa [Atlas.ext0, Set.indicator_of_mem hz] at this

lemma c4_integral_Jl_mul {ε : ℝ} (hε : 0 < ε) (l : A.ι) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    A.integral (fun x => Jl A ε l f x * g x) =
      ∫ z, conv ε (fun y => bL A l y * A.hat l f y) z * (bL A l z * A.hat l g z) := by
  rw [integral_eq_chart A l (fun x => Jl A ε l f x * g x) ((Jl_continuous A hε l hf).mul hg)
    (tsupport_mul_subset_left.trans ((c4_tsupport_Jl A ε l f).trans (A.σ_supp l)))]
  congr 1
  funext z
  by_cases hz : z ∈ (A.ch l).target
  · rw [Atlas.ext0, Set.indicator_of_mem hz]
    rw [c4_Jl_symm A l f hz]
    simp only [Mop]
    rw [← aL_mul_dens A l hz]
    simp only [Atlas.hat, Function.comp_apply]
    ring
  · rw [Atlas.ext0, Set.indicator_of_notMem hz]
    simp only [bL, Atlas.ext0, Set.indicator_of_notMem hz, zero_mul, mul_zero]

lemma c4_integral_mul_Jl {ε : ℝ} (hε : 0 < ε) (l : A.ι) {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    A.integral (fun x => f x * Jl A ε l g x) =
      ∫ z, (bL A l z * A.hat l f z) * conv ε (fun y => bL A l y * A.hat l g y) z := by
  rw [integral_eq_chart A l (fun x => f x * Jl A ε l g x) (hf.mul (Jl_continuous A hε l hg))
    (tsupport_mul_subset_right.trans ((c4_tsupport_Jl A ε l g).trans (A.σ_supp l)))]
  congr 1
  funext z
  by_cases hz : z ∈ (A.ch l).target
  · rw [Atlas.ext0, Set.indicator_of_mem hz]
    rw [c4_Jl_symm A l g hz]
    simp only [Mop]
    rw [← aL_mul_dens A l hz]
    simp only [Atlas.hat, Function.comp_apply]
    ring
  · rw [Atlas.ext0, Set.indicator_of_notMem hz]
    simp only [bL, Atlas.ext0, Set.indicator_of_notMem hz, zero_mul]

theorem J_symm' {ε : ℝ} (hε : 0 < ε) (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g) :
    A.integral (A.J ε f * g) = A.integral (f * A.J ε g) := by
  rw [J_eq_J0 A hε hf, J_eq_J0 A hε hg]
  have e1 : J0 A ε f * g = fun x => ∑ l ∈ Finset.univ, Jl A ε l f x * g x := by
    funext x; simp only [J0, Pi.mul_apply, Finset.sum_mul]
  have e2 : f * J0 A ε g = fun x => ∑ l ∈ Finset.univ, f x * Jl A ε l g x := by
    funext x; simp only [J0, Pi.mul_apply, Finset.mul_sum]
  rw [e1, e2, CA.integral_finset_sum A (f := fun l x => Jl A ε l f x * g x) _
      (fun l _ => (Jl_continuous A hε l hf).mul hg),
    CA.integral_finset_sum A (f := fun l x => f x * Jl A ε l g x) _
      (fun l _ => hf.mul (Jl_continuous A hε l hg))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [c4_integral_Jl_mul A hε l hf hg, c4_integral_mul_Jl A hε l hf hg]
  exact integral_conv_mul hε (c4_bLhat_continuous A l hf) (c4_bLhat_hcs A l f)
    (c4_bLhat_continuous A l hg) (c4_bLhat_hcs A l g)

lemma c4_aL_bound (l : A.ι) : ∃ a : ℝ, 0 ≤ a ∧ ∀ z, |aL A l z| ≤ a := by
  obtain ⟨a, ha⟩ := (SC_aL A l).bounded
  exact ⟨a, (abs_nonneg _).trans (ha 0), ha⟩

lemma c4_bL_bound (l : A.ι) : ∃ b : ℝ, 0 ≤ b ∧ ∀ z, |bL A l z| ≤ b := by
  obtain ⟨b, hb⟩ := (SC_bL A l).bounded
  exact ⟨b, (abs_nonneg _).trans (hb 0), hb⟩

lemma c4_bLhat_le (l : A.ι) {b : ℝ} (hb : 0 ≤ b) (hbL : ∀ z, |bL A l z| ≤ b) {f : M → ℝ}
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (y : Rn d) : |bL A l y * A.hat l f y| ≤ b * B := by
  rw [abs_mul]
  exact mul_le_mul (hbL y) (hB _) (abs_nonneg _) hb

lemma c4_nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma c4_conv_deriv_bound {ε : ℝ} (hε : 0 < ε) (l : A.ι) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℝ, Continuous f → ∀ B : ℝ, 0 ≤ B → (∀ x, |f x| ≤ B) →
      ∀ z, ‖iteratedFDeriv ℝ n (conv ε (fun y => bL A l y * A.hat l f y)) z‖ ≤ K * B := by
  obtain ⟨C, hC⟩ := conv_iteratedFDeriv_le hε n
  obtain ⟨b, hb0, hbL⟩ := c4_bL_bound A l
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Rn d)).1
    (SC_bL A l).hasCompactSupport.isCompact.isBounded
  refine ⟨|C| * (|R| + 1) ^ d * b, by positivity, fun f hf B hB0 hB z => ?_⟩
  have h := hC _ (c4_bLhat_continuous A l hf) (c4_bLhat_hcs A l f) (b * B)
    (c4_bLhat_le A l hb0 hbL hB) R (tsupport_mul_subset_left.trans hR) z
  calc _ ≤ C * (|R| + 1) ^ d * (b * B) := h
    _ ≤ |C| * (|R| + 1) ^ d * (b * B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (by positivity)
    _ = |C| * (|R| + 1) ^ d * b * B := by ring

lemma c4_Mop_deriv_bound {ε : ℝ} (hε : 0 < ε) (l : A.ι) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℝ, Continuous f → ∀ B : ℝ, 0 ≤ B → (∀ x, |f x| ≤ B) →
      ∀ z, ‖iteratedFDeriv ℝ r (Mop ε (aL A l) (bL A l) (A.hat l f)) z‖ ≤ K * B := by
  choose K hK0 hK using fun n => c4_conv_deriv_bound A hε l n
  choose α hα using fun k => (SC_aL A l).deriv_bounded k
  have hα0 : ∀ k, 0 ≤ α k := fun k => (norm_nonneg _).trans (hα k 0)
  refine ⟨∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * α k * K (r - k), ?_,
    fun f hf B hB0 hB z => ?_⟩
  · exact Finset.sum_nonneg fun k _ => by have := hα0 k; have := hK0 (r - k); positivity
  · have hconv : ContDiff ℝ ∞ (conv ε (fun y => bL A l y * A.hat l f y)) :=
      (conv_SC hε (c4_bLhat_continuous A l hf) (c4_bLhat_hcs A l f)).contDiff
    have hM : Mop ε (aL A l) (bL A l) (A.hat l f) =
        fun y => aL A l y * conv ε (fun y => bL A l y * A.hat l f y) y := rfl
    have := norm_iteratedFDeriv_mul_le (SC_aL A l).contDiff hconv z (n := r) (c4_nat_le_infty r)
    rw [hM]
    refine this.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hα k z
    have h2 := hK (r - k) f hf B hB0 hB z
    calc (r.choose k : ℝ) * ‖iteratedFDeriv ℝ k (aL A l) z‖ *
          ‖iteratedFDeriv ℝ (r - k) (conv ε (fun y => bL A l y * A.hat l f y)) z‖
        ≤ (r.choose k : ℝ) * α k * (K (r - k) * B) := by have := hα0 k; gcongr
      _ = (r.choose k : ℝ) * α k * K (r - k) * B := by ring

lemma c4_Mop_sum_bound {ε : ℝ} (hε : 0 < ε) (l : A.ι) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℝ, Continuous f → ∀ B : ℝ, 0 ≤ B → (∀ x, |f x| ≤ B) →
      ∀ z, ∑ r ∈ Finset.range (m + 1),
        ‖iteratedFDeriv ℝ r (Mop ε (aL A l) (bL A l) (A.hat l f)) z‖ ≤ K * B := by
  choose K hK0 hK using fun r => c4_Mop_deriv_bound A hε l r
  refine ⟨∑ r ∈ Finset.range (m + 1), K r, Finset.sum_nonneg fun r _ => hK0 r,
    fun f hf B hB0 hB z => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ => hK r f hf B hB0 hB z

lemma c4_term_bound {ε : ℝ} (hε : 0 < ε) (i l : A.ι) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℝ, Continuous f → ∀ B : ℝ, 0 ≤ B → (∀ x, |f x| ≤ B) →
      ∀ x ∈ tsupport (A.σ i), ‖iteratedFDeriv ℝ m (A.hat i (Jl A ε l f)) (A.ch i x)‖ ≤ K * B := by
  have hL : IsCompact (tsupport (A.σ i) ∩ tsupport (A.σ l)) :=
    (isCompact_tsupport_σ A i).inter_right (isClosed_tsupport _)
  have hLs : tsupport (A.σ i) ∩ tsupport (A.σ l) ⊆ (A.ch i).source ∩ (A.ch l).source :=
    fun x hx => ⟨A.σ_supp i hx.1, A.σ_supp l hx.2⟩
  obtain ⟨C, hC0, hC⟩ := chain_bound A i l hL hLs m
  obtain ⟨K, hK0, hK⟩ := c4_Mop_sum_bound A hε l m
  refine ⟨C * K, mul_nonneg hC0 hK0, fun f hf B hB0 hB x hx => ?_⟩
  by_cases hxl : x ∈ tsupport (A.σ l)
  · have h1 := hC (Jl A ε l f) (Jl_smooth A hε l hf l) x ⟨hx, hxl⟩
    have hy : A.ch l x ∈ (A.ch l).target := (A.ch l).map_source (A.σ_supp l hxl)
    have h2 : ∑ r ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ r (A.hat l (Jl A ε l f)) (A.ch l x)‖ =
        ∑ r ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ r (Mop ε (aL A l) (bL A l) (A.hat l f)) (A.ch l x)‖ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [((hat_Jl_eventually A ε l f hy).iteratedFDeriv ℝ r).eq_of_nhds]
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ C * (K * B) := mul_le_mul_of_nonneg_left (hK f hf B hB0 hB _) hC0
      _ = C * K * B := by ring
  · have hJ : Jl A ε l f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (A.σ l)).isOpen_compl.mem_nhds hxl] with x' hx'
      exact Jl_eq_zero A ε l f hx'
    have h0 := hat_eventually_zero A (A.σ_supp i hx) hJ
    rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

theorem J_deriv_le' {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ∃ C : ℝ, ∀ (f : M → ℝ), Continuous f →
    ∀ B : ℝ, (∀ x, |f x| ≤ B) → ∀ i, ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ m (A.hat i (A.J ε f)) (A.ch i x)‖ ≤ C * B := by
  choose K hK0 hK using fun i l => c4_term_bound A hε i l m
  refine ⟨∑ i, ∑ l, K i l, fun f hf B hB i x hx => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  rw [J_eq_J0 A hε hf]
  have hxs : x ∈ (A.ch i).source := A.σ_supp i hx
  have hyi : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hxs
  have hsum : A.hat i (J0 A ε f) = fun y => ∑ l ∈ Finset.univ, A.hat i (Jl A ε l f) y := rfl
  rw [hsum, iteratedFDeriv_fun_sum_apply]
  · calc ‖∑ l ∈ Finset.univ, iteratedFDeriv ℝ m (A.hat i (Jl A ε l f)) (A.ch i x)‖
          ≤ ∑ l ∈ Finset.univ, ‖iteratedFDeriv ℝ m (A.hat i (Jl A ε l f)) (A.ch i x)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ, K i l * B :=
            Finset.sum_le_sum fun l _ => hK i l f hf B hB0 hB x hx
      _ = (∑ l, K i l) * B := by rw [Finset.sum_mul]
      _ ≤ (∑ i, ∑ l, K i l) * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact Finset.single_le_sum (f := fun i => ∑ l, K i l)
            (fun i _ => Finset.sum_nonneg fun l _ => hK0 i l) (Finset.mem_univ i)
  · intro l _
    exact ((Jl_smooth A hε l hf i).contDiffAt ((A.ch i).open_target.mem_nhds hyi)).of_le
      (c4_nat_le_infty m)

lemma c4_abs_Jl_le {ε : ℝ} (hε : 0 < ε) (l : A.ι) {a b : ℝ} (ha : 0 ≤ a)
    (haL : ∀ z, |aL A l z| ≤ a) (hb : 0 ≤ b) (hbL : ∀ z, |bL A l z| ≤ b) {f : M → ℝ}
    (hf : Continuous f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) (x : M) :
    |Jl A ε l f x| ≤ a * (b * B) := by
  unfold Jl
  split_ifs with hx
  · simp only [Mop, abs_mul]
    apply mul_le_mul (haL _) _ (abs_nonneg _) ha
    exact abs_conv_le hε (c4_bLhat_continuous A l hf) (c4_bLhat_hcs A l f)
      (c4_bLhat_le A l hb hbL hB) _
  · simp only [abs_zero]; positivity

theorem J_sup_le' : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), Continuous f →
    ∀ B : ℝ, (∀ x, |f x| ≤ B) → ∀ x, |A.J ε f x| ≤ C * B := by
  choose a ha0 haL using c4_aL_bound A
  choose b hb0 hbL using c4_bL_bound A
  refine ⟨∑ l, a l * b l, fun {ε} hε _ f hf B hB x => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  rw [J_eq_J0 A hε hf, J0, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [mul_assoc]
  exact c4_abs_Jl_le A hε l (ha0 l) (haL l) (hb0 l) (hbL l) hf hB0 hB x

open Classical in
lemma c4_Jl_sub (ε : ℝ) (l : A.ι) (f : M → ℝ) (x : M) :
    Jl A ε l f x - A.σ l x ^ 2 * f x =
      if x ∈ (A.ch l).source then aL A l (A.ch l x) *
        (conv ε (fun y => bL A l y * A.hat l f y) (A.ch l x) -
          bL A l (A.ch l x) * A.hat l f (A.ch l x)) else 0 := by
  unfold Jl
  split_ifs with hx
  · simp only [Mop]
    have h1 := aL_mul_bL A l ((A.ch l).map_source hx)
    rw [(A.ch l).left_inv hx] at h1
    have h2 : A.hat l f (A.ch l x) = f x := by
      simp only [Atlas.hat, Function.comp_apply, (A.ch l).left_inv hx]
    rw [h2, ← h1]
    ring
  · have : A.σ l x = 0 := by
      by_contra h
      exact hx (mem_source_of_σ_ne_zero A h)
    simp [this]

theorem J_tendsto' (f : M → ℝ) (hf : Continuous f) :
    TendstoUniformly (fun ε => A.J ε f) f (𝓝[>] 0) := by
  choose a ha0 haL using c4_aL_bound A
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  set S := ∑ l, a l with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun l _ => ha0 l)
  set η' := η / (2 * (S + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hev : ∀ l, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z, |conv ε (fun y => bL A l y * A.hat l f y) z -
      bL A l z * A.hat l f z| ≤ η' := by
    intro l
    obtain ⟨δ, hδ, h⟩ :=
      conv_tendsto_uniform (c4_bLhat_continuous A l hf) (c4_bLhat_hcs A l f) η' hη'0
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact h ε hε.1 hε.2
  filter_upwards [Filter.eventually_all.2 hev, self_mem_nhdsWithin] with ε hε hε0
  intro x
  rw [dist_comm, Real.dist_eq, J_eq_J0 A hε0 hf]
  have hfx : f x = ∑ l, A.σ l x ^ 2 * f x := by rw [← Finset.sum_mul, A.σ_sum x, one_mul]
  calc |J0 A ε f x - f x| = |∑ l, (Jl A ε l f x - A.σ l x ^ 2 * f x)| := by
        rw [Finset.sum_sub_distrib, ← hfx]; rfl
    _ ≤ ∑ l, |Jl A ε l f x - A.σ l x ^ 2 * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, a l * η' := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [c4_Jl_sub]
        split_ifs
        · rw [abs_mul]; exact mul_le_mul (haL l _) (hε l _) (abs_nonneg _) (ha0 l)
        · simp only [abs_zero]; exact mul_nonneg (ha0 l) hη'0.le
    _ = S * η' := by rw [Finset.sum_mul]
    _ < η := by
        rw [hη', mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end Atlas

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
