import Mathlib
/-! # Lattice invariants of a quotient from its kernel abscissas
Adapted from: here:o022
-/
open Filter Topology
namespace Submission.Lib.LatticeTrace
theorem deriv_ne_zero_punctured (L : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, L.derivWeierstrassP w ≠ 0 := by
  have h₀ : meromorphicOrderAt L.weierstrassP 0 = ((-2 : ℤ) : WithTop ℤ) := by
    simpa using L.order_weierstrassP 0 (zero_mem _)
  have hd := meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num) h₀
  rw [L.deriv_weierstrassP] at hd
  have h := L.meromorphic_derivWeierstrassP.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    ⟨0, hd ▸ WithTop.coe_ne_top⟩ z
  exact ((L.meromorphic_derivWeierstrassP z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    fun hz => h (meromorphicOrderAt_eq_top_iff.mpr hz)
theorem weierstrassP_second (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hzopen := L.isClosed_lattice.isOpen_compl
  have analytic := L.analyticOnNhd_weierstrassP z hz
  have da := L.analyticOnNhd_derivWeierstrassP z hz
  have hr : ContinuousAt (fun w => 6 * L.weierstrassP w ^ 2 - L.g₂ / 2) z :=
    (continuousAt_const.mul (analytic.continuousAt.pow 2)).sub continuousAt_const
  apply tendsto_nhds_unique_of_eventuallyEq
    da.deriv.continuousAt.continuousWithinAt
    hr.continuousWithinAt
    (l := 𝓝[≠] z)
  filter_upwards [deriv_ne_zero_punctured L z, mem_nhdsWithin_of_mem_nhds
      (hzopen.mem_nhds hz)] with w hn hw
  have hwp := (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at hwp
  have hdwp := (L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt.hasDerivAt
  have heq : (fun x => L.derivWeierstrassP x ^ 2) =ᶠ[𝓝 w]
      (fun x => 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃) := by
    filter_upwards [hzopen.mem_nhds hw] with x hx using L.derivWeierstrassP_sq x hx
  have h₁ := heq.deriv_eq
  rw [(hdwp.fun_pow 2).deriv,
    ((((hwp.fun_pow 3).const_mul 4).fun_sub (hwp.const_mul L.g₂)).sub_const L.g₃).deriv] at h₁
  have h₂ : L.derivWeierstrassP w * (deriv L.derivWeierstrassP w -
      (6 * L.weierstrassP w ^ 2 - L.g₂ / 2)) = 0 := by linear_combination h₁ / 2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hn)
private theorem weierstrassP_third (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv L.derivWeierstrassP) z = 12 * L.weierstrassP z * L.derivWeierstrassP z := by
  have heq : deriv L.derivWeierstrassP =ᶠ[𝓝 z] fun w => 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact weierstrassP_second L hw
  have hw := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at hw
  rw [heq.deriv_eq, (((hw.fun_pow 2).const_mul 6).sub_const (L.g₂ / 2)).deriv]
  ring
private theorem weierstrassP_fourth (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv (deriv L.derivWeierstrassP)) z =
      120 * L.weierstrassP z ^ 3 - 18 * L.g₂ * L.weierstrassP z - 12 * L.g₃ := by
  have heq : deriv (deriv L.derivWeierstrassP) =ᶠ[𝓝 z]
      fun w => 12 * L.weierstrassP w * L.derivWeierstrassP w := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact weierstrassP_third L hw
  have hw := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at hw
  have hw' := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  rw [heq.deriv_eq, ((hw.const_mul 12).fun_mul hw').deriv, weierstrassP_second L hz]
  linear_combination 12 * (L.derivWeierstrassP_sq z hz)
/-- Contribution of a nonidentity lattice coset to the weight-four invariant. -/
theorem coset_g₂ (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    60 * L.sumInvPow z 4 = 60 * L.weierstrassP z ^ 2 - 5 * L.g₂ := by
  have h := L.iteratedDeriv_weierstrassPExcept_self z (n := 2)
  rw [L.weierstrassPExcept_of_notMem z hz, iteratedDeriv_succ, iteratedDeriv_one,
    L.deriv_weierstrassP, weierstrassP_second L hz] at h
  norm_num [Nat.factorial] at h
  linear_combination -10 * h
/-- Contribution of a nonidentity lattice coset to the weight-six invariant. -/
theorem coset_g₃ (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    140 * L.sumInvPow z 6 =
      140 * L.weierstrassP z ^ 3 - 21 * L.g₂ * L.weierstrassP z - 14 * L.g₃ := by
  have h := L.iteratedDeriv_weierstrassPExcept_self z (n := 4)
  rw [L.weierstrassPExcept_of_notMem z hz, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one, L.deriv_weierstrassP, weierstrassP_fourth L hz] at h
  norm_num [Nat.factorial] at h
  linear_combination -7 * h / 6
/-- Split a lattice sum into the translates of a finite-index sublattice. -/
theorem G_eq_sum_cosets {ι : Type*} [Fintype ι] (L M : PeriodPair) (a : ι → ℂ)
    (e : ι × L.lattice ≃ M.lattice) (he : ∀ i l, (e (i, l) : ℂ) = (l : ℂ) - a i)
    {k : ℕ} (hk : 2 < k) : M.G k = ∑ i, L.sumInvPow (a i) k := by
  let f (l : M.lattice) := ((l : ℂ) ^ k)⁻¹
  have hf : Summable f := by simpa [f] using (M.hasSum_sumInvPow 0 hk).summable
  have hsum := (hf.comp_injective e.injective).tsum_prod
  calc
    M.G k = ∑' x, (f ∘ e) x := (e.tsum_eq f).symm
    _ = ∑' i, ∑' l, (f ∘ e) (i, l) := hsum
    _ = ∑ i, L.sumInvPow (a i) k := by
      rw [tsum_fintype]
      simp only [Function.comp_apply, f, he, PeriodPair.sumInvPow]
section Superlattice
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L M : PeriodPair}
  {a : ι → ℂ} (e : ι × L.lattice ≃ M.lattice) (he : ∀ i l, (e (i, l) : ℂ) = (l : ℂ) - a i)
  (i₀ : ι) (ha₀ : a i₀ = 0) (ha : ∀ i, i ≠ i₀ → a i ∉ L.lattice)
include e he ha₀ ha
/-- The weight-four invariant of the superlattice, from the abscissas of its kernel. -/
theorem superlattice_g₂ : M.g₂ = L.g₂ + ∑ i : {i // i ≠ i₀},
    (60 * L.weierstrassP (a i) ^ 2 - 5 * L.g₂) := by
  rw [PeriodPair.g₂, G_eq_sum_cosets L M a e he (by decide : 2 < 4),
    Finset.mul_sum, Fintype.sum_eq_add_sum_subtype_ne _ i₀, ha₀, L.sumInvPow_zero]
  exact congrArg (L.g₂ + ·) (Finset.sum_congr rfl (fun i _ => coset_g₂ L (ha i i.2)))
/-- The weight-six invariant of the superlattice, from the abscissas of its kernel. -/
theorem superlattice_g₃ : M.g₃ = L.g₃ + ∑ i : {i // i ≠ i₀},
    (140 * L.weierstrassP (a i) ^ 3 - 21 * L.g₂ * L.weierstrassP (a i) - 14 * L.g₃) := by
  rw [PeriodPair.g₃, G_eq_sum_cosets L M a e he (by decide : 2 < 6),
    Finset.mul_sum, Fintype.sum_eq_add_sum_subtype_ne _ i₀, ha₀, L.sumInvPow_zero]
  exact congrArg (L.g₃ + ·) (Finset.sum_congr rfl (fun i _ => coset_g₃ L (ha i i.2)))
end Superlattice
end Submission.Lib.LatticeTrace
