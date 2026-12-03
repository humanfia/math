import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailReduction
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasMono

/-!
# Assembly of degree reduction from the large-tail exit

`statement_of_large_tail_exit : LargeTailExit → Statement`, where `Statement` is
definitionally the frozen type of `Submission.k4_profile_adapted_degree_reduction`.

* `q ≤ 2`: monotonicity (x1055, `reduction_of_degree_le_two`).
* `q ≥ 3`: choose `e1 = e/2`, `M2 = quadraticFormat Mf ⌈2L⌉₊ q`, `D2 = Df`,
  `α = min αL (α2/4)`, middle slack `2α`. Then x1055's
  `quadratic_atlas_or_heavy_large_tail` gives either the literal quadratic atlas
  (the third exit) or large-tail charts carrying `N^-α κ⁻¹/32` of the
  residual mass, which `LargeTailExit` turns into `wi ∨ cd`.

`LargeTailExit` is the remaining geometric content: narrow plane-template
charts give `wi` (`TemplateWidth`); broad (conic) charts must give `cd`.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4ChartLifting

noncomputable section

/-- The higher-part coefficient mass of an atlas chart's normalized potential. -/
abbrev chartHigherMass {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (b : Fin d.C₂) : ℝ :=
  coeffL1 (PlaneTailTransport.higherPart
    (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)))

/-- **The large-tail exit**: the remaining geometric content of degree
reduction (narrow plane templates give `wi`, conic/broad charts give `cd`).
It is stated for atlases at the exit's own slack `α` whose kept charts have
higher mass well above the coarser fit scale `δ(r + (e/2) λ)`. -/
def LargeTailExit : Prop :=
  mk → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ, 0 ≤ d₁ → d₁ < 1 → 0 < κ₁ → κ₁ ≤ 1 →
    0 < S → 0 < η → 0 < ρ → d₁ + ρ < 1 → ∀ q : ℕ, 3 ≤ q → ∀ e : ℝ, 0 < e → e ≤ 1/8 →
    ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D → ∀ J : ℕ, 1 ≤ J → Α D J →
    ∃ e0 θ : ℝ, 0 < e0 ∧ 0 < θ ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → δ₀ ≤ θ * gain → gain ≤ e0 → gain ≤ e * κ₁ ^ 2 / 64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
      (∀ r : ℝ, 0 ≤ r → r ≤ L → |f r - f 0 - d₁ * r| ≤ δ₀ * L) →
    ∀ Mp Dp Mf Df : ℕ, ∃ M₀ D₀ : ℕ, ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di →
    ∀ τ : ℝ, 0 < τ → ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c u Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j
        c u Q R A F lst →
    ∀ H : Fin (W k) → Set Ev,
      (∀ w, MeasurableSet (H w) ∧ H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
      ENNReal.ofReal (κ⁻¹/2) ≤ ∑ w, ENNReal.ofReal (ω k w) * ((ν k w).prod volume) (H w) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e C lev γ j
        R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i + (e / 2) *
          (Real.log ((2 : ℝ) ^ T dd.i) / Real.log (N k))) <
        4 * 2 ^ q * (N k) ^ ((2 * q : ℝ) * α) * chartHigherMass dd T j b) →
      ENNReal.ofReal ((N k) ^ (-α) * κ⁻¹ / 32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
      cd cc J D (N k) L (W k) (ν k) (B k) Mi d₁ ρ gain τ r T C lev γ j A H

/-- On a large-tail chart (not `SmallTail` at the middle slack `αmid ≤ 2 αL`,
output `α2 ≥ 0`, fit exponent `e/2`) the higher mass exceeds the coarse fit scale. -/
theorem large_of_not_smallTail {W C : ℕ} {d : AtlasData W C} {T : ℕ → ℕ}
    {j : Fin C → ℕ} {Nk αL αmid α2 e : ℝ} {q : ℕ} {r : ℕ → ℝ} {b : Fin d.C₂}
    (hN : 1 ≤ Nk) (hmid : αmid ≤ 2 * αL) (hα2 : 0 ≤ α2)
    (hb : ¬ d.SmallTail T j Nk αmid α2 (e / 2) q r b) :
    δ Nk (r d.i + (e / 2) * (Real.log ((2 : ℝ) ^ T d.i) / Real.log Nk)) <
      4 * 2 ^ q * Nk ^ ((2 * q : ℝ) * αL) * chartHigherMass d T j b := by
  have hNpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hN
  unfold AtlasData.SmallTail AtlasData.tailError at hb
  push_neg at hb
  have hδ0 : 0 ≤ δ Nk (r d.i + (e / 2) * (Real.log ((2 : ℝ) ^ T d.i) / Real.log Nk)) := by
    dsimp only [δ]; positivity
  have h1 : δ Nk (r d.i + (e / 2) * (Real.log ((2 : ℝ) ^ T d.i) / Real.log Nk)) ≤
      Nk ^ α2 * δ Nk (r d.i + (e / 2) * (Real.log ((2 : ℝ) ^ T d.i) / Real.log Nk)) :=
    le_mul_of_one_le_left hδ0 (Real.one_le_rpow hN hα2)
  have hpow : (2 * Nk ^ αmid) ^ q ≤ 2 ^ q * Nk ^ ((2 * q : ℝ) * αL) := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hc0 : 0 ≤ chartHigherMass d T j b := coeffL1_nonneg _
  calc _ ≤ _ := h1
    _ < 2 * (2 * chartHigherMass d T j b * (2 * Nk ^ αmid) ^ q) := hb
    _ = 4 * chartHigherMass d T j b * (2 * Nk ^ αmid) ^ q := by ring
    _ ≤ 4 * chartHigherMass d T j b * (2 ^ q * Nk ^ ((2 * q : ℝ) * αL)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- Eventually along the original sequence, any fixed positive power of `N k`
is at least two. -/
theorem eventually_two_le_rpow {N : ℕ → ℝ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {a : ℝ} (ha : 0 < a) : ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → 2 ≤ N k ^ a := by
  have hev := hN.eventually_ge_atTop ((2 : ℝ) ^ a⁻¹)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨k₁, fun k hk => ?_⟩
  have h := hk₁ k hk
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ a⁻¹ := by positivity
  calc (2 : ℝ) = ((2 : ℝ) ^ a⁻¹) ^ a := by
        rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ ha.ne', Real.rpow_one]
    _ ≤ N k ^ a := Real.rpow_le_rpow h2 h ha.le

/-- **Assembly.** The frozen degree-reduction statement follows from the
large-tail exit: degree at most two is monotone, the small-tail half gives the
literal quadratic atlas, and the large-tail half is the exit. -/
theorem statement_of_large_tail_exit (hLT : LargeTailExit) : Statement := by
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q e he he8
  by_cases hq : q ≤ 2
  · refine ⟨0, fun D _ J _ _ => ⟨e, e, 1, he, le_rfl, he8, he, one_pos, ?_⟩⟩
    intro m s gain δ₀ u0 _ _ _ _
    exact reduction_of_degree_le_two cc J D q d₁ κ₁ S η ρ e m s gain δ₀ u0 hq
  have hq3 : 3 ≤ q := by omega
  obtain ⟨Dc, hDc⟩ := hLT hmk cc hcc d₁ κ₁ S η ρ hd₁0 hd₁1 hκ₁ hκ₁1 hS hη hρ hd₁ρ q hq3 e he he8
  refine ⟨Dc, fun D hD J hJ hΑ => ?_⟩
  obtain ⟨e0, θ, he0, hθ, hLT2⟩ := hDc D hD J hJ hΑ
  refine ⟨e / 2, e0, θ, by positivity, by linarith, by linarith, he0, hθ, ?_⟩
  intro m s gain δ₀ u0 hgrid hδθ hge0 hge
  intro N K L d W ω ν E P B f g G hpb hprof Mp Dp Mf Df
  obtain ⟨M₀, D₀, hLT3⟩ := hLT2 m s gain δ₀ u0 hgrid hδθ hge0 hge N K L d W ω ν E P B f g G
    hpb hprof Mp Dp Mf Df
  have hN2 : ∀ k, 2 ≤ N k := hpb.1
  have hNtend : Filter.Tendsto N Filter.atTop Filter.atTop := hpb.2.1
  have hL : 0 < L := hpb.2.2.2.1
  have hBpos : ∀ k w, 0 < B k w := by
    obtain ⟨M, D', hMD⟩ := hpb.2.2.2.2.2.2.2.2.1
    intro k w
    exact ((hMD k).2.2.2.1 w).2.1
  let Mt : ℕ := ⌈2 * L⌉₊
  refine ⟨quadraticFormat Mf Mt q, Df, M₀, D₀, ?_⟩
  intro Mi Di hMi hDi τ hτ α2 hα2 hα21
  obtain ⟨αL, hαL, hαL1, σL, hσL, kL, hLT4⟩ := hLT3 Mi Di hMi hDi τ hτ
  set α := min αL (α2 / 4) with hαdef
  have hα0 : 0 < α := lt_min hαL (by positivity)
  have hααL : α ≤ αL := min_le_left _ _
  have hαα2 : α ≤ α2 / 4 := min_le_right _ _
  obtain ⟨k₁, hk₁⟩ := eventually_two_le_rpow hNtend hα0
  refine ⟨α, hα0, hααL.trans hαL1, σL, hσL, max kL k₁, ?_⟩
  intro k hk r T nw κ C lev par γ j c u Q R A F lst hΨ H hH hHm hΔ
  have hkL : kL ≤ k := le_of_max_le_left hk
  have hk1 : k₁ ≤ k := le_of_max_le_right hk
  have hNk : 2 ≤ N k := hN2 k
  have hNk1 : 1 ≤ N k := by linarith
  have hκ1 : 1 ≤ κ := hΨ.1
  obtain ⟨dd, hdd⟩ := (atlas_iff_exists_data (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw
    gain κ Mf Df q α e C lev γ j R A F H).mp hΔ
  have hdi : dd.i < m := hdd.1
  -- the original clock of the atlas level
  have hT : (2 : ℝ) ^ T dd.i ≤ N k ^ Mt := by
    obtain ⟨-, -, -, hTup, -⟩ := hΨ.2.2.2.2.1 dd.i hdi
    apply hTup.trans
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hNk1
    have hs : s dd.i ≤ 1 := by
      rw [hgrid.2.2.2.2.2.2.2.1 dd.i]
      have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [div_le_one hm]
      exact_mod_cast hdi
    have hδ : δ₀ ≤ 1 := by
      have h1 := hgrid.2.2.2.2.2.2.2.2.2.1
      have h2 := hgrid.2.2.1
      linarith
    have hκs : κ₁ * s dd.i + δ₀ ≤ 2 := by
      have hs0 : 0 ≤ s dd.i := by
        rw [hgrid.2.2.2.2.2.2.2.1 dd.i]; positivity
      nlinarith
    calc (κ₁ * s dd.i + δ₀) * L ≤ 2 * L := mul_le_mul_of_nonneg_right hκs hL.le
      _ ≤ (Mt : ℝ) := Nat.le_ceil _
  have hj : ∀ b, j (dd.Χ b) < 2 ^ T dd.i := by
    intro b
    have hlev : lev (dd.Χ b) = dd.i := (hdd.2.2.2.2.2.2.2.2.1 b).1
    have h := (hΨ.2.2.2.2.2.2.2 (dd.Χ b)).2.1
    rwa [hlev] at h
  have hgap1 : 2 ≤ N k ^ (2 * α - α) := by
    rw [show 2 * α - α = α by ring]; exact hk₁ k hk1
  have hgap2 : 2 ≤ N k ^ (α2 - 2 * α) := by
    apply (hk₁ k hk1).trans
    apply Real.rpow_le_rpow_of_exponent_le hNk1
    linarith
  rcases quadratic_atlas_or_heavy_large_tail (αmid := 2 * α) (αout := α2) (e' := e / 2)
      (Mt := Mt) hdd hNk (by linarith) (fun w => (hBpos k w).le) (by linarith) (by linarith)
      (by linarith) (by linarith) (by omega) hgap1 hgap2 hT hj with hquad | hlarge
  · exact Or.inr hquad
  · left
    have hddL := hdd.mono_slack hNk1 (by linarith) (fun w => (hBpos k w).le) hααL
    apply hLT4 k hkL r T nw κ C lev par γ j c u Q R A F lst hΨ H hH hHm dd hddL
      (fun b => ¬ dd.SmallTail T j (N k) (2 * α) α2 (e / 2) q r b)
    · intro b hb
      exact large_of_not_smallTail hNk1 (by linarith) hα2.le hb
    · apply le_trans _ hlarge
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (by linarith))
      exact Real.rpow_le_rpow_of_exponent_le hNk1 (by linarith)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
