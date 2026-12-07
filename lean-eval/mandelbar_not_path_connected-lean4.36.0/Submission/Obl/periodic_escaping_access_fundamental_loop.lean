import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.periodic_escaping_access_fundamental_loop.Petal
import Submission.Obl.periodic_escaping_access_fundamental_loop.Lift
set_option linter.unusedVariables false

/-!
# `Submission.periodic_escaping_access_fundamental_loop`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.periodic_escaping_access_fundamental_loop`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/periodic_escaping_access_fundamental_loop/`
belong to this obligation.

## Proof

The standard repelling petal of `f_c^10` at `z` (`Petal.lean`, from the construction of
`normalized_fatou_coordinates_five`) absorbs every backward orbit converging to `z`. Comparing
`Ψ` with its Fatou coordinate gives an injective entire function commuting with `+1`, hence a
translation (`Affine.lean`). So a deep tail of the access lifts continuously through `Ψ`
(`Lift.lean`, `exists_lift`): `Ψ (η s) = γ s` with `η (s + 1) = η s + 1`. The loop is the lift
of the unit segment `[q - 1, q]` ending at the given point `ξ = η q`.
-/

namespace Submission.Obl.periodic_escaping_access_fundamental_loop

open Complex Metric Filter Topology Set
open scoped ComplexConjugate

/-- An integer translation law for a lift commuting with `+1`. -/
theorem lift_add_int {η : ℝ → ℂ} (hη1 : ∀ s, η (s + 1) = η s + 1) (s : ℝ) (k : ℤ) :
    η (s + k) = η s + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hη1, ih]
    ring
  | pred k ih =>
    have h := hη1 (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    push_cast at h ih ⊢
    rw [show s + (-(k : ℝ) - 1) + 1 = s + -(k : ℝ) by ring, ih] at h
    linear_combination -h

/-- The fundamental loop from a lift of the access. -/
theorem loop_of_lift {g : ℂ → ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {γ : ℝ → ℂ} {η : ℝ → ℂ} {a : ℝ}
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨf : ∀ ξ : ℂ, ξ.re < -R - 1 → g (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hdisj : ∀ s t : ℝ, γ s ≠ g (γ t))
    (hηc : Continuous η) (hη1 : ∀ s, η (s + 1) = η s + 1) (hηi : Function.Injective η)
    (hηa : ∀ s ≤ a, (η s).re < -R - 2 ∧ Ψ (η s) = γ s)
    {q : ℝ} (hq : q < a) {ξ : ℂ} (hξ : ξ.re < -R - 2) (hΨξ : Ψ ξ = γ q) :
    ∃ σ : C(unitInterval, ℂ), σ 1 = σ 0 + 1 ∧
      (∀ s : unitInterval, (σ s).re < -R - 2 ∧ Ψ (σ s) = γ (q - 1 + s)) ∧
      (∀ (s t : unitInterval) (k : ℤ), σ s = σ t + (k : ℂ) →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      (∀ (s t : unitInterval) (k : ℤ), σ s ≠ starRingEnd ℂ (σ t) + 1 / 2 + (k : ℂ)) ∧
      σ 0 = ξ - 1 := by
  have hηq : η q = ξ :=
    hΨi (show (η q).re < -R by linarith [(hηa q hq.le).1]) (show ξ.re < -R by linarith)
      ((hηa q hq.le).2.trans hΨξ.symm)
  have hηq1 : η (q - 1) = ξ - 1 := by
    have := hη1 (q - 1)
    rw [sub_add_cancel, hηq] at this
    linear_combination -this
  let σ : C(unitInterval, ℂ) :=
    ⟨fun t => η (q - 1 + t), hηc.comp (continuous_const.add continuous_subtype_val)⟩
  have hσ : ∀ t : unitInterval, σ t = η (q - 1 + t) := fun t => rfl
  have hle : ∀ t : unitInterval, q - 1 + (t : ℝ) ≤ q := fun t => by
    have := t.2.2; linarith
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ, hσ]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, add_zero, sub_add_cancel]
    rw [hηq, hηq1]
    ring
  · intro t
    rw [hσ]
    exact hηa _ ((hle t).trans hq.le)
  · intro s t k hst
    rw [hσ, hσ, ← lift_add_int hη1] at hst
    have h1 : (s : ℝ) = t + k := by linarith [hηi hst]
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    have hk1 : (k : ℝ) ≤ 1 := by linarith
    have hk2 : (-1 : ℝ) ≤ k := by linarith
    have hk1' : k ≤ 1 := by exact_mod_cast hk1
    have hk2' : -1 ≤ k := by exact_mod_cast hk2
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
    · right; left
      push_cast at h1
      constructor
      · apply Subtype.ext
        show (s : ℝ) = 0
        linarith
      · apply Subtype.ext
        show (t : ℝ) = 1
        linarith
    · left
      apply Subtype.ext
      push_cast at h1
      linarith
    · right; right
      push_cast at h1
      constructor
      · apply Subtype.ext
        show (s : ℝ) = 1
        linarith
      · apply Subtype.ext
        show (t : ℝ) = 0
        linarith
  · intro s t k hst
    rw [hσ, hσ] at hst
    set x := q - 1 + (s : ℝ) with hx
    set y := q - 1 + (t : ℝ) with hy
    have hxa : x ≤ q := hle s
    have hya : y ≤ q := hle t
    rcases le_or_gt k 0 with hk | hk
    · -- shift the second point back by `-k`
      have hyk : y + k ≤ q := by
        have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        linarith
      have h1 := hηa (y + k) (hyk.trans hq.le)
      have h2 : η x = conj (η (y + k)) + 1 / 2 := by
        rw [lift_add_int hη1, hst, map_add, map_intCast]
        ring
      apply hdisj x (y + k)
      rw [← h1.2, hΨf _ (by linarith [h1.1]), ← h2, (hηa x (hxa.trans hq.le)).2]
    · -- shift the first point back by `k`
      have hxk : x + ((-k : ℤ) : ℝ) ≤ q := by
        have : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        linarith
      have h1 := hηa y (hya.trans hq.le)
      have h2 : η (x + ((-k : ℤ) : ℝ)) = conj (η y) + 1 / 2 := by
        rw [lift_add_int hη1, hst]
        push_cast
        ring
      apply hdisj (x + ((-k : ℤ) : ℝ)) y
      rw [← h1.2, hΨf _ (by linarith [h1.1]), ← h2, (hηa _ (hxk.trans hq.le)).2]
  · rw [hσ]
    simp only [Set.Icc.coe_zero, add_zero]
    exact hηq1

/-- The theorem, proved inside the namespace. -/
theorem main : ∀ (c z : ℂ) (γ : ℝ → ℂ) (Ψ : ℂ → ℂ) (R : ℝ), (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z)) → (Continuous γ ∧ Function.Injective γ ∧ Filter.Tendsto γ Filter.atBot (nhds z) ∧ (∀ s : ℝ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 (γ s) = γ (s + 1)) ∧ (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (γ s)‖ ≤ M)) ∧ (∀ s t : ℝ, γ s ≠ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 (γ t))) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → ∃ a : ℝ, ∀ q : ℝ, q < a → ∀ ξ : ℂ, ξ.re < -R - 2 → Ψ ξ = γ q → ∃ σ : C(unitInterval, ℂ), (σ 1 = σ 0 + 1 ∧ (∀ s : unitInterval, (σ s).re < -R - 2 ∧ ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (Ψ (σ s))‖ ≤ M)) ∧ (∀ (s t : unitInterval) (k : ℤ), σ s = σ t + (k : ℂ) → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧ (∀ (s t : unitInterval) (k : ℤ), σ s ≠ starRingEnd ℂ (σ t) + 1 / 2 + (k : ℂ))) ∧ |ξ.im| ≤ |(σ 0).im| := by
  intro c z γ Ψ R hdata hγ hΨ
  obtain ⟨hc3, hinj, hfix, hper, hd1, hd2, htend⟩ := hdata
  obtain ⟨hγc, hγi, hγt, hγf, hγe, hγd⟩ := hγ
  obtain ⟨hΨd, hΨi, hΨf, hΨt⟩ := hΨ
  set f := LeanEval.ComplexAnalysis.Tantibar c with hf
  set g : ℂ → ℂ := f^[5] with hgdef
  have h10 : ∀ w, f^[10] w = g (g w) := fun w => by
    rw [hgdef, show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
  have hfc : Continuous f := by
    rw [hf]
    unfold LeanEval.ComplexAnalysis.Tantibar
    fun_prop
  have hg : Continuous g := hfc.iterate 5
  have hgz : g z = z := hfix
  -- the periodic point has a bounded orbit, so the access avoids it
  have hzb : ∃ M : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ M := by
    refine ⟨∑ k ∈ Finset.range 5, ‖f^[k] z‖, fun n => ?_⟩
    have hp : Function.IsPeriodicPt f 5 z := hfix
    rw [← hp.iterate_mod_apply n]
    exact Finset.single_le_sum (f := fun k => ‖f^[k] z‖) (fun k _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.mod_lt n (by norm_num)))
  have hγne : ∀ s, γ s ≠ z := by
    intro s h
    apply hγe s
    rw [h]
    exact hzb
  obtain ⟨W, φ, L, ε, hε, hWo, hWne, hφd, hφi, hstep, hleft, habs⟩ :=
    exists_repelling_petal hfix hd1 hd2
  let P : Petal g z :=
    { W := W, φ := φ, L := L, ε := ε, ε_pos := hε, isOpen := hWo, ne := hWne, diff := hφd,
      inj := hφi,
      step := fun w hw => by
        obtain ⟨h1, h2, h3⟩ := hstep w hw
        exact ⟨h1, by rw [← h10]; exact h2, h3⟩,
      left := fun w h1 h2 => by rw [← h10]; exact hleft w h1 h2,
      absorb := fun s hs hsz hrec => habs s hs hsz (hrec.mono fun n hn => by rw [h10]; exact hn) }
  have hOut : Outgoing g z Ψ R := ⟨hΨd, hΨi, hΨf, hΨt⟩
  have hAcc : Access g z γ := ⟨hγc, hγi, hγt, fun s => by rw [← h10]; exact hγf s, hγne⟩
  obtain ⟨a, η, hηc, hη1, hηi, hηa⟩ := exists_lift hg hgz P hOut hAcc
  refine ⟨a, fun q hq ξ hξ hΨξ => ?_⟩
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ :=
    loop_of_lift hΨi hΨf hγd hηc hη1 hηi hηa hq hξ hΨξ
  refine ⟨σ, ⟨h1, fun s => ⟨(h2 s).1, ?_⟩, h3, h4⟩, ?_⟩
  · rw [(h2 s).2]
    exact hγe _
  · rw [h5, Complex.sub_im, Complex.one_im, sub_zero]

end Submission.Obl.periodic_escaping_access_fundamental_loop

theorem Submission.periodic_escaping_access_fundamental_loop : ∀ (c z : ℂ) (γ : ℝ → ℂ) (Ψ : ℂ → ℂ) (R : ℝ), (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z)) → (Continuous γ ∧ Function.Injective γ ∧ Filter.Tendsto γ Filter.atBot (nhds z) ∧ (∀ s : ℝ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 (γ s) = γ (s + 1)) ∧ (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (γ s)‖ ≤ M)) ∧ (∀ s t : ℝ, γ s ≠ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 (γ t))) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → ∃ a : ℝ, ∀ q : ℝ, q < a → ∀ ξ : ℂ, ξ.re < -R - 2 → Ψ ξ = γ q → ∃ σ : C(unitInterval, ℂ), (σ 1 = σ 0 + 1 ∧ (∀ s : unitInterval, (σ s).re < -R - 2 ∧ ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n (Ψ (σ s))‖ ≤ M)) ∧ (∀ (s t : unitInterval) (k : ℤ), σ s = σ t + (k : ℂ) → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧ (∀ (s t : unitInterval) (k : ℤ), σ s ≠ starRingEnd ℂ (σ t) + 1 / 2 + (k : ℂ))) ∧ |ξ.im| ≤ |(σ 0).im| :=
  Submission.Obl.periodic_escaping_access_fundamental_loop.main
