import Submission.Obl.hs304_local_toolkit.Sheets

open Set Topology

namespace Submission.Obl.hs304_local_toolkit

/-- Fixing an element fixes all of its p-adic multiples, by density of natural numbers. -/
lemma fixed_mul_padic {p : ℕ} [Fact p.Prime] {W : Type*}
    [TopologicalSpace W] [T2Space W] [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W]
    (a : PadicInt p) (x : W) (hx : a +ᵥ x = x) :
    ∀ b : PadicInt p, (a * b) +ᵥ x = x := by
  have hn : ∀ n : ℕ, (a * (n : PadicInt p)) +ᵥ x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa [Nat.cast_add, Nat.cast_one, mul_add, add_vadd, hx] using ih
  have heq : (fun b : PadicInt p => (a * b) +ᵥ x) = fun _ => x :=
    PadicInt.denseRange_natCast.equalizer (by fun_prop) continuous_const (funext hn)
  exact congrFun heq

/-- A residue kernel is an ultrametric ball of positive radius. -/
lemma open_padic_kernel (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsOpen {a : PadicInt p | PadicInt.toZModPow k a = 0} := by
  have hr : (p : ℝ) ^ (-(k : ℤ)) ≠ 0 := by
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
    positivity
  convert IsUltrametricDist.isOpen_closedBall (0 : PadicInt p) hr using 1
  ext a
  rw [Metric.mem_closedBall, dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  rfl

/-- A point moved by p^k has stabilizer in the kernel of reduction modulo p^(k+1). -/
lemma stabilizer_mod_padic {p : ℕ} [Fact p.Prime] {W : Type*}
    [TopologicalSpace W] [T2Space W] [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W]
    (k : ℕ) (x : W) (hx : (p : PadicInt p) ^ k +ᵥ x ≠ x) :
    ∀ a : PadicInt p, a +ᵥ x = x → PadicInt.toZModPow (k+1) a = 0 := by
  intro a ha
  by_contra hmod
  have ha0 : a ≠ 0 := by
    intro hz
    exact hmod (by simp [hz])
  have hval : a.valuation ≤ k := by
    have hnot : a ∉ (Ideal.span {(p : PadicInt p) ^ (k+1)} : Ideal (PadicInt p)) := by
      rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    have := (PadicInt.mem_span_pow_iff_le_valuation a ha0 (k+1)).not.mp hnot
    omega
  let u := PadicInt.unitCoeff ha0
  have heq : a * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (p : PadicInt p) ^ (k-a.valuation) =
      (p : PadicInt p) ^ k := by
    nth_rw 1 [PadicInt.unitCoeff_spec ha0]
    change (u : PadicInt p) * (p : PadicInt p) ^ a.valuation * ↑u⁻¹ *
      (p : PadicInt p) ^ (k-a.valuation) = _
    calc
      _ = (p : PadicInt p) ^ a.valuation * (p : PadicInt p) ^ (k-a.valuation) := by
        rw [mul_right_comm (u : PadicInt p)]
        simp
      _ = (p : PadicInt p) ^ k := by rw [← pow_add, Nat.add_sub_of_le hval]
  apply hx
  rw [← heq, mul_assoc]
  exact fixed_mul_padic a x ha _


/-- A faithful continuous p-adic action admits locally constant finite labels
on some nonempty invariant open set, equivariant for reduction modulo p^k. -/
theorem padic_finite_labels (p : ℕ) [Fact p.Prime] (W : Type) [TopologicalSpace W] [T2Space W]
    [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W]
    [FaithfulVAdd (PadicInt p) W] (k : ℕ) :
    ∃ (U : Set W) (β : W → ZMod (p ^ k)), IsOpen U ∧ U.Nonempty ∧
      (∀ (a : PadicInt p), ∀ x ∈ U, a +ᵥ x ∈ U) ∧
      IsLocallyConstant (U.domRestrict β) ∧
      ∀ (a : PadicInt p), ∀ x ∈ U, β (a +ᵥ x) = β x + PadicInt.toZModPow k a := by
  have hmove (j : ℕ) : ∃ x : W, (p : PadicInt p) ^ j +ᵥ x ≠ x := by
    by_contra hh
    push Not at hh
    have hz : (p : PadicInt p) ^ j = 0 :=
      FaithfulVAdd.eq_of_vadd_eq_vadd (P := W) (fun x => by rw [hh x, zero_vadd])
    exact pow_ne_zero j (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero) hz
  cases k with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by
      simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
    obtain ⟨x, hx⟩ := hmove 0
    refine ⟨univ, fun _ => 0, isOpen_univ, ⟨x, mem_univ x⟩, by simp,
      IsLocallyConstant.const _, ?_⟩
    intro a y hy
    apply Subsingleton.elim
  | succ k =>
    obtain ⟨x,hx⟩ := hmove k
    exact labeled_open_of_stabilizer (PadicInt.toZModPow (k+1)).toAddMonoidHom
      (open_padic_kernel p (k+1)) x (stabilizer_mod_padic k x hx)

end Submission.Obl.hs304_local_toolkit
