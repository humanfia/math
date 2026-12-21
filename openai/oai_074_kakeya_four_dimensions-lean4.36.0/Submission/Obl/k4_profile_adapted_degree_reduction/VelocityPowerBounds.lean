import Submission.Obl.k4_profile_adapted_degree_reduction.NativeVelocityPolynomial
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateNonflat

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter Set

noncomputable section

def pureJetBound (q : ℕ) (hq : 2 ≤ q) : ℝ :=
  1+∑ k ∈ Finset.range (q+1), pureJetConstant q hq k

theorem pureJetBound_pos (q : ℕ) (hq : 2 ≤ q) : 0 < pureJetBound q hq := by
  have hh : 0 ≤ ∑ k ∈ Finset.range (q+1), pureJetConstant q hq k :=
    Finset.sum_nonneg fun k _ => (pureJetConstant_pos q hq k).le
  dsimp only [pureJetBound]
  linarith

theorem pureJetConstant_le_bound (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (hk : k ≤ q) :
    pureJetConstant q hq k ≤ pureJetBound q hq := by
  have hh := Finset.single_le_sum (fun i _ => (pureJetConstant_pos q hq i).le)
    (Finset.mem_range.mpr (show k < q+1 by omega))
  exact hh.trans (by dsimp only [pureJetBound]; linarith)

/-- The dominant-layer velocity error decays at a fixed part of the
original fit precision. Constants depend only on the potential degree. -/
theorem eventually_velocity_discovery_error (q : ℕ) (hq : 2 ≤ q)
    {g t : ℝ} (hg : 0 < g) (ht : 0 < t)
    (hgt : (2*(q : ℝ)+1)*g ≤ t/(8*(q : ℝ))) :
    ∀ᶠ N : ℝ in atTop, ∀ (α rr e z M : ℝ), 0 ≤ α → α ≤ g →
      t ≤ (e/2)*z →
      δ N (rr+(e/2)*z) < 4*2^q*N^((2*q : ℝ)*α)*M →
      ∀ k : ℕ, k ≤ q →
      velocityNormConstant q*((q : ℝ)+1)^3*
        ((N^(t/(4*(q : ℝ))))^q*(pureJetConstant q hq k*(N^α*δ N (rr+e*z)))/M+
          (1+2*N^α)^q*(1+4*N^α)^q/N^(t/(4*(q : ℝ)))) ≤ N^(-t/(16*(q : ℝ))) := by
  let J := pureJetBound q hq
  let Cnorm := velocityNormConstant q
  let Cp := Cnorm*((q : ℝ)+1)^3*(8*2^q*J+15^q)
  let single := (2*(q : ℝ)+1)*g-t/(4*(q : ℝ))
  let target := -t/(16*(q : ℝ))
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hJ : 0 < J := pureJetBound_pos q hq
  have hCn : 0 < Cnorm := zero_lt_one.trans_le (velocityNormConstant_one_le q)
  have hCp : 0 < Cp := by dsimp only [Cp]; positivity
  have hdiff : single-target < 0 := by
    dsimp only [single,target]
    have hfrac : 0 < t/(16*(q : ℝ)) := by positivity
    have he : t/(8*(q : ℝ))-t/(4*(q : ℝ))+t/(16*(q : ℝ)) = -t/(16*(q : ℝ)) := by ring
    linarith
  have hSmall := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le Cp hdiff
  filter_upwards [eventually_ge_atTop (2 : ℝ),hSmall] with N hN2 hSmall
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNg : 1 ≤ N^g := Real.one_le_rpow hN hg.le
  intro α rr e z M hα hαg hclock hlarge k hk
  let Efit := N^α*δ N (rr+e*z)
  have hE0 : 0 ≤ Efit := by dsimp only [Efit,δ]; positivity
  have hM : 0 < M := by
    have hh : 0 < δ N (rr+(e/2)*z) := by dsimp only [δ]; positivity
    exact pos_of_mul_pos_right (hh.trans hlarge) (by positivity)
  have hE : Efit/M ≤ 8*2^q*N^((2*(q : ℝ)+1)*g-t) := by
    apply (div_le_iff₀ hM).mpr
    have hh := (large_tail_fit_bound hN hlarge (aFit := α)).le
    apply hh.trans
    calc
      _ ≤ 8*2^q*M*N^((2*(q : ℝ)+1)*g-t) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hαg (show (0 : ℝ) ≤ 2*q+1 by positivity)]
      _ = _ := by ring
  have hCjet : pureJetConstant q hq k ≤ J := pureJetConstant_le_bound q hq k hk
  have hTpow : (N^(t/(4*(q : ℝ))))^q = N^(t/4) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    field_simp
    <;> ring
  have hfrac : t/(4*(q : ℝ)) ≤ t/4 :=
    div_le_div_of_nonneg_left ht.le (by norm_num) (by nlinarith)
  have hfirst : (N^(t/(4*(q : ℝ))))^q*(pureJetConstant q hq k*Efit)/M ≤
      (8*2^q*J)*N^single := by
    rw [hTpow]
    calc
      _ = N^(t/4)*(pureJetConstant q hq k*(Efit/M)) := by ring
      _ ≤ N^(t/4)*(J*(8*2^q*N^((2*(q : ℝ)+1)*g-t))) := by gcongr
      _ = (8*2^q*J)*N^(t/4+((2*(q : ℝ)+1)*g-t)) := by rw [Real.rpow_add hN0]; ring
      _ ≤ _ := by
        gcongr
        dsimp only [single]
        linarith
  have hNa : N^α ≤ N^g := Real.rpow_le_rpow_of_exponent_le hN hαg
  have hs1 : 1+2*N^α ≤ 3*N^g := by linarith
  have hs2 : 1+4*N^α ≤ 5*N^g := by linarith
  have hsecond : (1+2*N^α)^q*(1+4*N^α)^q/N^(t/(4*(q : ℝ))) ≤ 15^q*N^single := by
    calc
      _ ≤ (3*N^g)^q*(5*N^g)^q/N^(t/(4*(q : ℝ))) := by gcongr
      _ = 15^q*N^((2*(q : ℝ))*g-t/(4*(q : ℝ))) := by
        rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hN0.le]
        rw [Real.rpow_sub hN0]
        rw [show (2*(q : ℝ))*g = g*q+g*q by ring,Real.rpow_add hN0]
        rw [show (15 : ℝ) = 3*5 by norm_num,mul_pow]
        ring
      _ ≤ _ := by gcongr; dsimp only [single]; linarith
  calc
    _ ≤ Cnorm*((q : ℝ)+1)^3*((8*2^q*J)*N^single+15^q*N^single) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = Cp*N^single := by dsimp only [Cp]; ring
    _ = (Cp*N^(single-target))*N^target := by
      conv_rhs => rw [mul_assoc,← Real.rpow_add hN0,sub_add_cancel]
    _ ≤ N^target := by
      have hs : Cp*N^(single-target) ≤ 1 := by simpa only [Real.rpow_zero] using hSmall
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hN0.le target)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
