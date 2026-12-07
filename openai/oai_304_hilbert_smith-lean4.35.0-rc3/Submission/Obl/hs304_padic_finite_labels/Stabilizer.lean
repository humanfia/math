import Mathlib

/-!
# Stabilizers of a faithful `ℤ_[p]`-action

For a faithful continuous action of `ℤ_[p]` on a Hausdorff space and any `k`, some point has
its whole stabilizer inside the kernel of `PadicInt.toZModPow k`.
-/

namespace Submission.Obl.hs304_padic_finite_labels

variable {p : ℕ} [Fact p.Prime]

/-- If `toZModPow k a ≠ 0`, then `a` divides `p ^ (k - 1)`. -/
theorem dvd_pow_pred_of_toZModPow_ne_zero {k : ℕ} {a : ℤ_[p]}
    (ha : PadicInt.toZModPow k a ≠ 0) : a ∣ (p : ℤ_[p]) ^ (k - 1) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (map_zero _)
  have hker : a ∉ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact ha
  rw [PadicInt.mem_span_pow_iff_le_valuation a ha0] at hker
  have hv : a.valuation ≤ k - 1 := by omega
  have h1 : a ∣ (p : ℤ_[p]) ^ a.valuation := by
    have hspec := PadicInt.unitCoeff_spec ha0
    generalize PadicInt.unitCoeff ha0 = u at hspec
    generalize a.valuation = v at hspec ⊢
    rw [hspec]
    exact Units.mul_left_dvd.mpr dvd_rfl
  exact h1.trans (pow_dvd_pow _ hv)

/-- The stabilizer of a point is closed under multiplication by `ℤ_[p]`. -/
theorem mul_vadd_eq_self {W : Type*} [TopologicalSpace W] [T2Space W] [AddAction ℤ_[p] W]
    [ContinuousVAdd ℤ_[p] W] {a : ℤ_[p]} {x : W} (h : a +ᵥ x = x) (u : ℤ_[p]) :
    (u * a) +ᵥ x = x := by
  refine PadicInt.denseRange_natCast.induction_on u ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro n
    have hmem : a ∈ AddAction.stabilizer ℤ_[p] x := h
    have := (AddAction.stabilizer ℤ_[p] x).nsmul_mem hmem n
    rwa [AddAction.mem_stabilizer_iff, nsmul_eq_mul] at this

/-- A faithful continuous `ℤ_[p]`-action on a Hausdorff space has, for every `k`, a point whose
stabilizer lies in the kernel of `PadicInt.toZModPow k`. -/
theorem exists_vadd_stabilizer_toZModPow (p : ℕ) [Fact p.Prime] (W : Type*)
    [TopologicalSpace W] [T2Space W] [AddAction ℤ_[p] W] [ContinuousVAdd ℤ_[p] W]
    [FaithfulVAdd ℤ_[p] W] (k : ℕ) :
    ∃ x : W, ∀ a : ℤ_[p], a +ᵥ x = x → PadicInt.toZModPow k a = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : W, (p : ℤ_[p]) ^ (k - 1) +ᵥ x ≠ x := by
    by_contra! h
    have h0 : (p : ℤ_[p]) ^ (k - 1) = 0 :=
      eq_of_vadd_eq_vadd fun y => by rw [h y, zero_vadd]
    exact pow_ne_zero _ (NeZero.ne _) h0
  refine ⟨x, fun a ha => ?_⟩
  by_contra hne
  obtain ⟨u, hu⟩ := dvd_pow_pred_of_toZModPow_ne_zero hne
  apply hx
  rw [hu, mul_comm]
  exact mul_vadd_eq_self ha u

end Submission.Obl.hs304_padic_finite_labels
