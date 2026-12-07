/-
Adapted from: here:o022
-/
import Submission.Lib.PrimeModularDiscriminant
namespace Submission.Lib.PrimeModularResultant
open Submission.Lib.PrimeModularPolynomial Submission.Lib.PrimeModularDiscriminant
open UpperHalfPlane ModularForm Filter Topology
open scoped Manifold MatrixGroups
noncomputable section
variable {p : ℕ} [NeZero p]
theorem branchRoot_injective : Function.Injective (branchRoot (p := p)) := by
  let h : IsPrimitiveRoot (zetaM p)⁻¹ p := (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).inv
  intro b c he
  exact ZMod.val_injective p (h.pow_inj (ZMod.val_lt b) (ZMod.val_lt c) he)
/-- Dividing a difference of rotated Laurent coefficients by its leading coefficient
cancels the difference of roots of unity even at primes above the level. -/
private theorem dividedCoeff_mem {u v : ℂ} (hu : u ∈ RI) (hv : v ∈ RI)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (huv : u⁻¹ - v⁻¹ ≠ 0) (n : ℕ) :
    ((u ^ n / u - v ^ n / v) / (u⁻¹ - v⁻¹)) ∈ RI := by
  cases n with
  | zero => simp [one_div, div_self huv]
  | succ n =>
    rw [pow_succ, pow_succ, mul_div_cancel_right₀ _ hu₀, mul_div_cancel_right₀ _ hv₀]
    obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (⟨u, hu⟩ : RI) (⟨v, hv⟩ : RI) n
    have hk' : u ^ n - v ^ n = (u - v) * (k : ℂ) := congrArg Subtype.val hk
    have he : (u ^ n - v ^ n) / (u⁻¹ - v⁻¹) = -u * v * (k : ℂ) := by
      apply (div_eq_iff huv).mpr
      rw [hk']
      field_simp
      ring
    rw [he]
    exact RI.mul_mem (RI.mul_mem (RI.neg_mem hu) hv) k.property
/-- The difference between two width-p branches, with its pole and leading
coefficient removed, has algebraic-integer Fourier coefficients. -/
theorem normalized_diff_good {b c : ZMod p} (hbc : b ≠ c) :
    GoodQ (p : ℝ) RI (fun τ => (f p (some b) τ - f p (some c) τ) * wParam p τ /
      (branchRoot b - branchRoot c)) := by
  let u (b : ZMod p) := zetaM p ^ b.val
  have hu (b : ZMod p) : u b ≠ 0 := pow_ne_zero _ zetaM_ne_zero
  have huI (b : ZMod p) : u b ∈ RI := RI.pow_mem zetaM_mem_RI _
  have hinv (b : ZMod p) : (u b)⁻¹ = branchRoot b := (inv_pow _ _).symm
  let k := branchRoot b - branchRoot c
  have hk : k ≠ 0 := sub_ne_zero.mpr (branchRoot_injective.ne hbc)
  let F (τ : ℍ) := (f p (some b) τ - f p (some c) τ) * wParam p τ / k
  let B (b : ZMod p) (n : ℕ) := ((jqInt.coeff n : ℤ) : ℂ) * ((u b)^n / u b)
  have hs (b : ZMod p) (τ : ℍ) : HasSum (fun n => B b n * wParam p τ ^ n)
      (f p (some b) τ * wParam p τ) := by
    have H := (hasSum_f_some b τ).div_const (u b)
    simp only [zpow_natCast, ← show zetaM p ^ b.val = u b from rfl, mul_pow] at H
    convert H using 1
    · funext n
      dsimp only [B, u]
      ring
    · field_simp [zetaM_ne_zero (m := p)]
  let v (n : ℕ) := (B b n - B c n) / k
  have hsum (τ : ℍ) : HasSum (fun n => v n • wParam p τ ^ n) (F τ) := by
    convert ((hs b τ).sub (hs c τ)).div_const k using 1
    · funext n
      dsimp only [v, smul_eq_mul]
      ring
    · simp only [F, sub_mul]
  have hd : Tendsto F atImInfty (𝓝 1) := by
    have h := ((some_lead b).sub (some_lead c)).div_const k
    simpa only [F, k, sub_mul, div_self hk] using h
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  apply goodQ_of_wHasSum (F := F) (a := v) (e := id) _ _ (hd.isBigO_one ℝ)
    Function.injective_id _ hsum
  · apply periodic_comp_ofComplex_of_vadd_gen hp
    intro τ
    simp only [F, f_vadd_m, wParam_vadd_m]
  · exact (((mdifferentiable_f _).sub (mdifferentiable_f _)).mul mdifferentiable_wParam).div
      mdifferentiable_const (fun _ => hk)
  · intro n
    have hne : (u b)⁻¹ - (u c)⁻¹ ≠ 0 := by simpa only [hinv] using hk
    have hv : v n = ((jqInt.coeff n : ℤ) : ℂ) *
        (((u b)^n / u b - (u c)^n / u c) / ((u b)⁻¹ - (u c)⁻¹)) := by
      dsimp only [v, k, B]
      rw [hinv, hinv]
      ring
    rw [hv]
    exact RI.mul_mem (intCast_mem_RI _) (dividedCoeff_mem (huI b) (huI c) (hu b) (hu c) hne n)
end
end Submission.Lib.PrimeModularResultant
