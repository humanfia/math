import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.transit_phase_assembly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.transit_phase_assembly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/transit_phase_assembly/`
belong to this obligation.

## Proof

Pure bookkeeping (Step 5 of the parent's PROOF.md). Put `τ a = κ a + Co - Ci`,
`M = |M₀| + |Im (Co - Ci)|`, `e = min (ε / 5) (1 / 8)`. Run `passage` at
`xin' = xin - Re Ci - 1/2`, `xout' = xout - Re Co + 1/4` with heights
`H' = H + |Im Ci| + 1` and `H₂ = H + |Im Ci| + |M₀| + M + |Im Co| + 4`, and `rep` at height
`H + |Im Ci| + |M₀| + M + 2`. Each estimate (the landing and every visit in the window) is a
sum of five terms of norm `< e`.

The dynamics enters only through the orbit `Nat.iterate (Tantibar a) (10 * n) w` and the gate
condition, so `assembly` states the implication for an arbitrary orbit `T` and condition `G`.
-/

namespace Submission.Obl.transit_phase_assembly

/-- Real and imaginary parts are within `e` of each other when the points are. -/
theorem re_im_close {x y : ℂ} {e : ℝ} (h : ‖x - y‖ < e) :
    |x.re - y.re| < e ∧ |x.im - y.im| < e := by
  have h1 := Complex.abs_re_le_norm (x - y)
  have h2 := Complex.abs_im_le_norm (x - y)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  exact ⟨h1.trans_lt h, h2.trans_lt h⟩

/-- Five-term triangle inequality, in the shape of the assembly estimates. -/
theorem norm_five_lt {e : ℝ} {S A B C D E : ℂ} (hS : S = A - B + C + D + E)
    (hA : ‖A‖ < e) (hB : ‖B‖ < e) (hC : ‖C‖ < e) (hD : ‖D‖ < e) (hE : ‖E‖ < e) :
    ‖S‖ < 5 * e := by
  rw [hS]
  have h1 := norm_add_le (A - B + C + D) E
  have h2 := norm_add_le (A - B + C) D
  have h3 := norm_add_le (A - B) C
  have h4 := norm_sub_le A B
  linarith

/-- The assembly for an arbitrary orbit `T a n w` (in the application
`Nat.iterate (Tantibar a) (10 * n) w`) and an arbitrary gate condition `G ρ a`. -/
theorem assembly (c : ℂ) (G : ℝ → ℂ → Prop) (T : ℂ → ℕ → ℂ → ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ)
    (R : ℝ) (u ψi ψo : ℂ → ℂ) (Ci Co : ℂ) (χ : ℂ → ℂ → ℂ) (κ : ℂ → ℂ) (M₀ : ℝ)
    (hAtt : ∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ, ∀ w ∈ U, X ≤ (Φ w).re → |(Φ w).im| ≤ H →
      1 + |(u w).im| < (u w).re ∧ ‖ψi w - (Φ w - Ci)‖ < ε)
    (hRep : ∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ, (∀ ξ : ℂ, ξ.re ≤ -X → |ξ.im| ≤ H →
      1 + |(u (Ψ ξ)).im| < -(u (Ψ ξ)).re ∧ ‖ψo (Ψ ξ) - (ξ - Co)‖ < ε) ∧
      ∀ v : ℂ, 1 + |(u v).im| < -(u v).re → (ψo v).re ≤ -X → |(ψo v).im| ≤ H →
        ∃ ξ : ℂ, ξ.re < -R ∧ Ψ ξ = v ∧ ‖ξ - (ψo v + Co)‖ < ε)
    (hPass : ∀ ρ H H₂ ε : ℝ, 0 < ρ → 0 < H → 0 < H₂ → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ,
      X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → G ρ a →
        |(κ a).im| ≤ M₀ ∧
        (∀ w : ℂ, 1 + |(u w).im| < (u w).re → xin ≤ (ψi w).re → (ψi w).re ≤ xin + 2 →
          |(ψi w).im| ≤ H → ‖χ a w - ψi w‖ < ε) ∧
        (∀ v : ℂ, 1 + |(u v).im| < -(u v).re → xout - 2 ≤ (ψo v).re → (ψo v).re ≤ xout + 4 →
          |(ψo v).im| ≤ H₂ → ‖χ a v - (ψo v - κ a)‖ < ε) ∧
        (∀ w : ℂ, 1 + |(u w).im| < (u w).re → xin ≤ (ψi w).re → (ψi w).re ≤ xin + 2 →
          |(ψi w).im| ≤ H → ∃ n₀ : ℕ,
            (1 + |(u (T a n₀ w)).im| < -(u (T a n₀ w)).re ∧ xout ≤ (ψo (T a n₀ w)).re ∧
              (ψo (T a n₀ w)).re ≤ xout + 3 / 2 ∧ |(ψo (T a n₀ w)).im| ≤ H + M₀ + 1) ∧
            ∀ n : ℕ, n ≤ n₀ + 2 → ‖χ a (T a n w) - (χ a w + (n : ℂ))‖ < ε)) :
    ∃ (τ : ℂ → ℂ) (M : ℝ), ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ,
      X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → G ρ a →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H →
          ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ T a n₀ w = Ψ ξ₀ ∧
            ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧
            ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 →
              |ξ.im| ≤ H + M + 2 → T a n w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε := by
  refine ⟨fun a => κ a + Co - Ci, |M₀| + |(Co - Ci).im|, ?_⟩
  intro ρ H ε hρ hH hε
  have hM : 0 ≤ |M₀| + |(Co - Ci).im| := by positivity
  set M : ℝ := |M₀| + |(Co - Ci).im| with hMdef
  -- the error allowed to each of the five terms
  set e : ℝ := min (ε / 5) (1 / 8) with he
  have hepos : 0 < e := lt_min (by linarith) (by norm_num)
  have he5 : e ≤ ε / 5 := min_le_left _ _
  have he8 : e ≤ 1 / 8 := min_le_right _ _
  -- the heights
  set H' : ℝ := H + |Ci.im| + 1 with hH'
  set HR : ℝ := H + |Ci.im| + |M₀| + M + 2 with hHR
  set H₂ : ℝ := H + |Ci.im| + |M₀| + M + |Co.im| + 4 with hH₂
  have nCi' := abs_nonneg Ci.im
  have nCo' := abs_nonneg Co.im
  have nM₀ := abs_nonneg M₀
  have aM₀ := le_abs_self M₀
  have hH'pos : 0 < H' := by positivity
  have hHRpos : 0 < HR := by positivity
  have hH₂pos : 0 < H₂ := by positivity
  obtain ⟨XA, hXA⟩ := hAtt e H hepos hH
  obtain ⟨XR, hXRfwd, hXRinv⟩ := hRep e HR hepos hHRpos
  obtain ⟨XC, hXC⟩ := hPass ρ H' H₂ e hρ hH'pos hH₂pos hepos
  refine ⟨|XA| + |XC| + |XR| + |Ci.re| + |Co.re| + 4, ?_⟩
  intro xin xout hxin hxout
  have aXA := le_abs_self XA
  have aXC := le_abs_self XC
  have aXR := le_abs_self XR
  have aCi := le_abs_self Ci.re
  have aCo := neg_abs_le Co.re
  have nXA := abs_nonneg XA
  have nXC := abs_nonneg XC
  have nXR := abs_nonneg XR
  have nCi := abs_nonneg Ci.re
  have nCo := abs_nonneg Co.re
  obtain ⟨δ, hδ, hδa⟩ := hXC (xin - Ci.re - 1 / 2) (xout - Co.re + 1 / 4)
    (by linarith) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro a ha hG
  obtain ⟨hκ, hIn, hOut, hOrb⟩ := hδa a ha hG
  refine ⟨?_, ?_⟩
  · -- the phase has bounded imaginary part
    show |(κ a + Co - Ci).im| ≤ M
    have him : (κ a + Co - Ci).im = (κ a).im + (Co - Ci).im := by
      simp only [Complex.add_im, Complex.sub_im]; ring
    rw [him]
    calc |(κ a).im + (Co - Ci).im| ≤ |(κ a).im| + |(Co - Ci).im| := abs_add_le _ _
      _ ≤ |M₀| + |(Co - Ci).im| := by linarith
  · intro w hwU hw1 hw2 hw3
    -- the box: `w` lies in the in-box of `passage`
    obtain ⟨hwin, hwψ⟩ := hXA w hwU (by linarith) hw3
    obtain ⟨hwre, hwim⟩ := re_im_close hwψ
    simp only [Complex.sub_re, Complex.sub_im] at hwre hwim
    have hwre' := abs_lt.mp hwre
    have hwim' := abs_lt.mp hwim
    have hw3' := abs_le.mp hw3
    have aCi'' := le_abs_self Ci.im
    have aCi''' := neg_abs_le Ci.im
    have hb1 : xin - Ci.re - 1 / 2 ≤ (ψi w).re := by linarith [hwre'.1]
    have hb2 : (ψi w).re ≤ xin - Ci.re - 1 / 2 + 2 := by linarith [hwre'.2]
    have hb3 : |(ψi w).im| ≤ H' := by
      rw [abs_le]
      constructor <;> linarith [hwim'.1, hwim'.2, hw3'.1, hw3'.2]
    have hχw := hIn w hwin hb1 hb2 hb3
    -- the landing
    obtain ⟨n₀, ⟨hv₀out, hv₀1, hv₀2, hv₀3⟩, hn⟩ := hOrb w hwin hb1 hb2 hb3
    have hv₀3' : |(ψo (T a n₀ w)).im| ≤ HR := by linarith
    obtain ⟨ξ₀, -, hξ₀Ψ, hξ₀⟩ := hXRinv (T a n₀ w) hv₀out (by linarith) hv₀3'
    have hχv₀ := hOut (T a n₀ w) hv₀out (by linarith) (by linarith) (by linarith)
    have hn₀ := hn n₀ (by omega)
    obtain ⟨hξ₀re, -⟩ := re_im_close hξ₀
    simp only [Complex.add_re] at hξ₀re
    have hξ₀re' := abs_lt.mp hξ₀re
    refine ⟨n₀, ξ₀, by linarith [hξ₀re'.1], by linarith [hξ₀re'.2], hξ₀Ψ.symm, ?_, ?_⟩
    · show ‖ξ₀ - (Φ w + (n₀ : ℂ) + (κ a + Co - Ci))‖ < ε
      have := norm_five_lt (S := ξ₀ - (Φ w + (n₀ : ℂ) + (κ a + Co - Ci))) (by ring)
        hξ₀ hχv₀ hn₀ hχw hwψ
      linarith
    · -- every visit in the window
      intro n hn' ξ hξ1 hξ2 hξ3 hξΨ
      obtain ⟨hvout, hvψ⟩ := hXRfwd ξ (by linarith) (by linarith)
      obtain ⟨hvre, hvim⟩ := re_im_close hvψ
      simp only [Complex.sub_re, Complex.sub_im] at hvre hvim
      have hvre' := abs_lt.mp hvre
      have hvim' := abs_lt.mp hvim
      have hξ3' := abs_le.mp hξ3
      have aCo'' := le_abs_self Co.im
      have aCo''' := neg_abs_le Co.im
      have hχv := hOut (Ψ ξ) hvout (by linarith [hvre'.1]) (by linarith [hvre'.2]) (by
        rw [abs_le]
        constructor <;> linarith [hvim'.1, hvim'.2, hξ3'.1, hξ3'.2])
      have hnn := hn n hn'
      rw [hξΨ] at hnn
      show ‖ξ - (Φ w + (n : ℂ) + (κ a + Co - Ci))‖ < ε
      have := norm_five_lt (S := ξ - (Φ w + (n : ℂ) + (κ a + Co - Ci)))
        (A := -(ψo (Ψ ξ) - (ξ - Co))) (by ring) (by rwa [norm_neg]) hχv hnn hχw hwψ
      linarith

end Submission.Obl.transit_phase_assembly

theorem Submission.transit_phase_assembly : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ) (u ψi ψo : ℂ → ℂ) (Ci Co : ℂ) (χ : ℂ → ℂ → ℂ) (κ : ℂ → ℂ) (M₀ : ℝ), (∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ, ∀ w ∈ U, X ≤ (Φ w).re → |(Φ w).im| ≤ H → 1 + |(u w).im| < (u w).re ∧ ‖ψi w - (Φ w - Ci)‖ < ε) → (∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ, (∀ ξ : ℂ, ξ.re ≤ -X → |ξ.im| ≤ H → 1 + |(u (Ψ ξ)).im| < -(u (Ψ ξ)).re ∧ ‖ψo (Ψ ξ) - (ξ - Co)‖ < ε) ∧ ∀ v : ℂ, 1 + |(u v).im| < -(u v).re → (ψo v).re ≤ -X → |(ψo v).im| ≤ H → ∃ ξ : ℂ, ξ.re < -R ∧ Ψ ξ = v ∧ ‖ξ - (ψo v + Co)‖ < ε) → (∀ ρ H H₂ ε : ℝ, 0 < ρ → 0 < H → 0 < H₂ → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(κ a).im| ≤ M₀ ∧ (∀ w : ℂ, 1 + |(u w).im| < (u w).re → xin ≤ (ψi w).re → (ψi w).re ≤ xin + 2 → |(ψi w).im| ≤ H → ‖χ a w - ψi w‖ < ε) ∧ (∀ v : ℂ, 1 + |(u v).im| < -(u v).re → xout - 2 ≤ (ψo v).re → (ψo v).re ≤ xout + 4 → |(ψo v).im| ≤ H₂ → ‖χ a v - (ψo v - κ a)‖ < ε) ∧ (∀ w : ℂ, 1 + |(u w).im| < (u w).re → xin ≤ (ψi w).re → (ψi w).re ≤ xin + 2 → |(ψi w).im| ≤ H → ∃ n₀ : ℕ, (1 + |(u (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).im| < -(u (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).re ∧ xout ≤ (ψo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).re ∧ (ψo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).re ≤ xout + 3 / 2 ∧ |(ψo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w)).im| ≤ H + M₀ + 1) ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ‖χ a (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w) - (χ a w + (n : ℂ))‖ < ε)) → ∃ (τ : ℂ → ℂ) (M : ℝ), ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 → |(Φ w).im| ≤ H → ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n₀) w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε ∧ ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 → |ξ.im| ≤ H + M + 2 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε := by
  intro c z Φ Ψ U R u ψi ψo Ci Co χ κ M₀ hAtt hRep hPass
  exact Submission.Obl.transit_phase_assembly.assembly c
    (fun ρ a => ∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v)
    (fun a n w => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) (10 * n) w)
    Φ Ψ U R u ψi ψo Ci Co χ κ M₀ hAtt hRep hPass
