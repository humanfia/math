import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NearConjugacy
import Submission.Obl.attachment_periodic_access_height.RepellingStability

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Inverse transit through the gate

The accepted transit theorem (`gate_transit_translation`) pushes points of an incoming Fatou window
through the open gate: `F_a^{n₀} w = Ψ ξ₀` with `ξ₀ ≈ Φ w + n₀ + τ(a)`. Here we prove the converse:
every point `Ψ ξ` of an outgoing window is reached, `F_a^n w = Ψ ξ` with `Φ w` in a slightly larger
incoming window and `ξ ≈ Φ w + n + τ(a)` (`inverse_transit`).

Proof: fix a reference point and its transit time `n*`; on a small disc around
`u* = ξ - n* - τ(a)` in the incoming coordinate, the map `u ↦ Ψ⁻¹ (F_a^{n*} (Φ⁻¹ u)) - n* - τ(a)` is
holomorphic and `2ε`-close to the identity: forward transit gives the time `n*` or `n* - 1`, and the
near-conjugacy `F_a ∘ Ψ ≈ Ψ ∘ (· + 1)` (`repelling_near_conjugacy`) supplies the last step. A
holomorphic map close to the identity covers the centre (`exists_preimage_of_near_translation`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The forward transit property in `∀ᶠ` form. -/
def ForwardTransit (c : ℂ) (gate : ℝ → ℂ → Prop) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (τ : ℂ → ℂ) (M : ℝ) :
    Prop :=
  ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
    ∀ᶠ a in 𝓝 c, gate ρ a → |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 →
      |(Φ w).im| ≤ H → ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧
        (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε

theorem inverse_transit {c : ℂ} {gate : ℝ → ℂ → Prop} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    {τ : ℂ → ℂ} {M : ℝ} (hUo : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hcover : ∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨf : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hTT : ForwardTransit c gate Φ Ψ U τ M) :
    ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
      ∀ᶠ a in 𝓝 c, gate ρ a → ∀ ξ : ℂ, xout ≤ ξ.re → ξ.re ≤ xout + 1 → |ξ.im| ≤ H →
        ∃ w ∈ U, ∃ n : ℕ, xin - 2 ≤ (Φ w).re ∧ (Φ w).re ≤ xin + 2 ∧
          (Tantibar a)^[10 * n] w = Ψ ξ ∧ ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < ε := by
  intro ρ H ε hρ hH hε
  obtain ⟨R₀, hR₀⟩ := hcover
  -- inverses of the coordinates
  obtain ⟨χ, hΦUo, hχU, hχΦ, hΦχ, hχd⟩ := exists_holomorphic_inverse hUo hΦd hΦi
  set D : Set ℂ := {ξ : ℂ | ξ.re < -R} with hD
  have hDo : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨Ψi, hΨDo, hΨiD, hΨiΨ, hΨΨi, hΨid⟩ := exists_holomorphic_inverse hDo hΨd hΨi
  have hhalf : ∀ u : ℂ, R₀ < u.re → u ∈ Φ '' U := fun u hu => by
    obtain ⟨w, hw, hwu⟩ := hR₀ u hu
    exact ⟨w, hw, hwu⟩
  -- constants
  set ε₁ : ℝ := min (ε / 4) (1 / 64) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁le : ε₁ ≤ 1 / 64 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε / 4 := min_le_left _ _
  set H₁ : ℝ := H + |M| + 1 with hH₁
  have hH₁pos : 0 < H₁ := by positivity
  obtain ⟨X₁, hX₁⟩ := hTT ρ H₁ ε₁ hρ hH₁pos hε₁pos
  refine ⟨max (max X₁ R₀) (R + 20) + 10, fun xin xout hxin hxout => ?_⟩
  have hm1 := le_max_left X₁ R₀
  have hm2 := le_max_right X₁ R₀
  have hm3 := le_max_left (max X₁ R₀) (R + 20)
  have hm4 := le_max_right (max X₁ R₀) (R + 20)
  have hX1 : X₁ + 10 ≤ xin := by linarith
  have hR0 : R₀ + 10 ≤ xin := by linarith
  have hRout : xout ≤ -(R + 30) := by linarith
  have hXout : xout ≤ -(X₁ + 10) := by linarith
  -- the finitely many transit instances
  have hgrid : ∀ᶠ a in 𝓝 c, gate ρ a → ∀ i : Fin 7, ∀ j : Fin 9,
      |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin - 2 + (i : ℝ) / 2 ≤ (Φ w).re →
        (Φ w).re ≤ xin - 2 + (i : ℝ) / 2 + 1 → |(Φ w).im| ≤ H₁ →
        ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout - 2 + (j : ℝ) / 4 ≤ ξ₀.re ∧ ξ₀.re < xout - 2 + (j : ℝ) / 4 + 2 ∧
          (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε₁ := by
    have h : ∀ i : Fin 7, ∀ j : Fin 9, ∀ᶠ a in 𝓝 c, gate ρ a →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin - 2 + (i : ℝ) / 2 ≤ (Φ w).re →
          (Φ w).re ≤ xin - 2 + (i : ℝ) / 2 + 1 → |(Φ w).im| ≤ H₁ →
          ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout - 2 + (j : ℝ) / 4 ≤ ξ₀.re ∧
            ξ₀.re < xout - 2 + (j : ℝ) / 4 + 2 ∧
            (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε₁ := by
      intro i j
      have hi : (0 : ℝ) ≤ (i : ℝ) / 2 := by positivity
      have hj1 : ((j : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      exact hX₁ _ _ (by linarith) (by linarith)
    have h' : ∀ᶠ a in 𝓝 c, ∀ i : Fin 7, ∀ j : Fin 9, gate ρ a →
        |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin - 2 + (i : ℝ) / 2 ≤ (Φ w).re →
          (Φ w).re ≤ xin - 2 + (i : ℝ) / 2 + 1 → |(Φ w).im| ≤ H₁ →
          ∃ (n₀ : ℕ) (ξ₀ : ℂ), xout - 2 + (j : ℝ) / 4 ≤ ξ₀.re ∧
            ξ₀.re < xout - 2 + (j : ℝ) / 4 + 2 ∧
            (Tantibar a)^[10 * n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < ε₁ := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      exact h i
    filter_upwards [h'] with a ha hg i j
    exact ha i j hg
  have href := hX₁ xin xout (by linarith) (by linarith)
  -- the near-conjugacy on the outgoing window
  set K : Set ℂ := {ξ : ℂ | xout - 4 ≤ ξ.re ∧ ξ.re ≤ xout + 4 ∧ |ξ.im| ≤ H₁ + |M| + 3} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.and (isClosed_le continuous_const Complex.continuous_re)
      apply IsClosed.and (isClosed_le Complex.continuous_re continuous_const)
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨|xout| + 4 + (H₁ + |M| + 3), fun ξ hξ => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      obtain ⟨h1, h2, h3⟩ := hξ
      have hre : |ξ.re| ≤ |xout| + 4 := by
        rw [abs_le]
        constructor <;> [linarith [neg_abs_le xout]; linarith [le_abs_self xout]]
      calc ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
        _ ≤ _ := by linarith
  have hKR : ∀ ξ ∈ K, ξ.re < -R - 3 := fun ξ hξ => by linarith [hξ.2.1]
  have hnc := repelling_near_conjugacy hΨd hΨi hΨf hKc hKR hε₁pos
  filter_upwards [hgrid, href, hnc] with a hga hra hna
  intro hg ξs hξs1 hξs2 hξs3
  obtain ⟨hτM, href'⟩ := hra hg
  -- the reference point and its transit time
  set w₀ := χ ((xin + 1 / 2 : ℝ) : ℂ) with hw₀
  have hw₀in : ((xin + 1 / 2 : ℝ) : ℂ) ∈ Φ '' U := hhalf _ (by simp; linarith)
  have hΦw₀ : Φ w₀ = ((xin + 1 / 2 : ℝ) : ℂ) := hΦχ _ hw₀in
  obtain ⟨n₀, ξ₀, hξ₀1, hξ₀2, hξ₀3, hξ₀4⟩ := href' w₀ (hχU hw₀in)
    (by rw [hΦw₀]; norm_num) (by rw [hΦw₀]; norm_num) (by rw [hΦw₀]; simp; positivity)
  set nstar := n₀ with hnstar
  set ustar : ℂ := ξs - (nstar : ℂ) - τ a with hustar
  rw [hΦw₀] at hξ₀4
  -- real and imaginary parts of `u*`
  have hτre : ‖ξ₀ - (((xin + 1 / 2 : ℝ) : ℂ) + (nstar : ℂ) + τ a)‖ < ε₁ := hξ₀4
  have hre_u : xin - 3 / 2 - ε₁ < ustar.re ∧ ustar.re ≤ xin + 3 / 2 + ε₁ := by
    have h1 := (Complex.abs_re_le_norm _).trans hτre.le
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at h1
    rw [abs_le] at h1
    simp only [hustar, Complex.sub_re, Complex.natCast_re]
    constructor <;> linarith [h1.1, h1.2, hξs1, hξs2, hξ₀1, hξ₀2]
  have him_u : |ustar.im| ≤ H + |M| := by
    simp only [hustar, Complex.sub_im, Complex.natCast_im, sub_zero]
    calc |ξs.im - (τ a).im| ≤ |ξs.im| + |(τ a).im| := abs_sub _ _
      _ ≤ H + |M| := by linarith [hτM.trans (le_abs_self M)]
  -- the transit of each point of the disc
  have hdisc : ∀ u ∈ closedBall ustar (1 / 4), u ∈ Φ '' U ∧ ∃ ξ' : ℂ, ξ' ∈ D ∧
      (Tantibar a)^[10 * nstar] (χ u) = Ψ ξ' ∧ ‖ξ' - (u + (nstar : ℂ) + τ a)‖ < 2 * ε₁ := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have hure : |u.re - ustar.re| ≤ 1 / 4 :=
      ((Complex.abs_re_le_norm _).trans hu).trans_eq' (by simp [Complex.sub_re])
    have huim : |u.im - ustar.im| ≤ 1 / 4 :=
      ((Complex.abs_im_le_norm _).trans hu).trans_eq' (by simp [Complex.sub_im])
    rw [abs_le] at hure huim
    have huU : u ∈ Φ '' U := hhalf u (by linarith [hre_u.1])
    refine ⟨huU, ?_⟩
    have hΦu : Φ (χ u) = u := hΦχ u huU
    have hχuU : χ u ∈ U := hχU huU
    -- the incoming window
    set i : ℕ := min (⌊2 * (u.re - (xin - 2))⌋₊) 6 with hi
    have hi6 : i < 7 := by omega
    have hfl := Nat.floor_le (show 0 ≤ 2 * (u.re - (xin - 2)) by linarith [hre_u.1])
    have hfl2 := Nat.lt_floor_add_one (2 * (u.re - (xin - 2)))
    have hiwin1 : xin - 2 + (i : ℝ) / 2 ≤ u.re := by
      have : (i : ℝ) ≤ ⌊2 * (u.re - (xin - 2))⌋₊ := by exact_mod_cast min_le_left _ _
      linarith
    have hiwin2 : u.re ≤ xin - 2 + (i : ℝ) / 2 + 1 := by
      rcases le_total (⌊2 * (u.re - (xin - 2))⌋₊) 6 with h | h
      · have : (i : ℝ) = ⌊2 * (u.re - (xin - 2))⌋₊ := by rw [hi, min_eq_left h]
        rw [this]
        linarith
      · have : (i : ℝ) = 6 := by rw [hi, min_eq_right h]; norm_num
        rw [this]
        linarith [hre_u.2]
    -- the outgoing window
    set xs : ℝ := (u + (nstar : ℂ) + τ a).re with hxs
    have hxs_eq : xs = ξs.re + (u.re - ustar.re) := by
      simp only [hxs, hustar, Complex.add_re, Complex.sub_re, Complex.natCast_re]
      ring
    set j : ℕ := ⌊4 * (xs - 3 / 2 - (xout - 2))⌋₊ with hj
    have hjfl := Nat.floor_le (show 0 ≤ 4 * (xs - 3 / 2 - (xout - 2)) by
      rw [hxs_eq]; linarith [hure.1])
    have hjfl2 := Nat.lt_floor_add_one (4 * (xs - 3 / 2 - (xout - 2)))
    have hj9 : j < 9 := by
      have h1 : (j : ℝ) ≤ 4 * (xs - 3 / 2 - (xout - 2)) := hjfl
      have : (j : ℝ) < 9 := by linarith [hure.2, hxs_eq, hξs2]
      exact_mod_cast this
    have hjwin1 : xout - 2 + (j : ℝ) / 4 ≤ xs - 3 / 2 := by linarith
    have hjwin2 : xs - 3 / 2 < xout - 2 + (j : ℝ) / 4 + 1 / 4 := by linarith
    obtain ⟨-, htr⟩ := hga hg ⟨i, hi6⟩ ⟨j, hj9⟩
    have him1 : |(Φ (χ u)).im| ≤ H₁ := by
      rw [hΦu]
      have : |u.im| ≤ |ustar.im| + 1 / 4 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le ustar.im, le_abs_self ustar.im]
      linarith
    obtain ⟨n₁, ξ₁, hξ₁1, hξ₁2, hξ₁3, hξ₁4⟩ := htr (χ u) hχuU (by rw [hΦu]; exact hiwin1)
      (by rw [hΦu]; exact hiwin2) him1
    rw [hΦu] at hξ₁4
    -- `n₁ ∈ {n* - 1, n*}`
    have hre1 : |ξ₁.re - (u + (n₁ : ℂ) + τ a).re| ≤ ε₁ :=
      ((Complex.abs_re_le_norm _).trans hξ₁4.le).trans_eq' (by simp [Complex.sub_re])
    rw [abs_le] at hre1
    have hn₁re : (u + (n₁ : ℂ) + τ a).re = xs + (n₁ : ℝ) - nstar := by
      simp only [hxs, Complex.add_re, Complex.natCast_re]
      ring
    rw [hn₁re] at hre1
    have hn₁a : (n₁ : ℝ) - nstar < 1 := by
      have := hre1.1
      linarith [hξ₁2]
    have hn₁b : -2 < (n₁ : ℝ) - nstar := by
      have := hre1.2
      linarith [hξ₁1]
    have hn₁ : n₁ = nstar ∨ n₁ + 1 = nstar := by
      have h1 : (n₁ : ℤ) - nstar < 1 := by exact_mod_cast hn₁a
      have h2 : -2 < (n₁ : ℤ) - nstar := by exact_mod_cast hn₁b
      omega
    rcases hn₁ with hn | hn
    · refine ⟨ξ₁, ?_, by rw [← hn]; exact hξ₁3, ?_⟩
      · show ξ₁.re < -R
        linarith [hξ₁2]
      · rw [← hn]; linarith [hξ₁4]
    · -- one more step by the near-conjugacy
      have hξ₁K : ξ₁ ∈ K := by
        refine ⟨by linarith [hξ₁1], by linarith [hξ₁2], ?_⟩
        have him2 : |ξ₁.im - (u + (n₁ : ℂ) + τ a).im| ≤ ε₁ :=
          ((Complex.abs_im_le_norm _).trans hξ₁4.le).trans_eq' (by simp [Complex.sub_im])
        have him3 : (u + (n₁ : ℂ) + τ a).im = u.im + (τ a).im := by
          simp [Complex.add_im]
        rw [him3, abs_le] at him2
        have hu1 : |u.im| ≤ H₁ := by
          have := him1
          rwa [hΦu] at this
        rw [abs_le] at hu1 ⊢
        have hτ1 := abs_le.mp (hτM.trans (le_abs_self M))
        constructor <;> linarith [hu1.1, hu1.2, hτ1.1, hτ1.2, him2.1, him2.2]
      obtain ⟨ξ₂, hξ₂D, hξ₂1, hξ₂2⟩ := hna ξ₁ hξ₁K
      refine ⟨ξ₂, hξ₂D, ?_, ?_⟩
      · rw [← hn, show 10 * (n₁ + 1) = 10 + 10 * n₁ by ring, Function.iterate_add_apply,
          hξ₁3, hξ₂1]
      · rw [← hn]
        calc ‖ξ₂ - (u + ((n₁ + 1 : ℕ) : ℂ) + τ a)‖
            = ‖(ξ₂ - (ξ₁ + 1)) + (ξ₁ - (u + (n₁ : ℂ) + τ a))‖ := by push_cast; ring_nf
          _ ≤ ‖ξ₂ - (ξ₁ + 1)‖ + ‖ξ₁ - (u + (n₁ : ℂ) + τ a)‖ := norm_add_le _ _
          _ < 2 * ε₁ := by linarith
  -- the holomorphic map close to the identity
  set g : ℂ → ℂ := fun u => Ψi ((Tantibar a)^[10 * nstar] (χ u)) - (nstar : ℂ) - τ a with hg
  have hgval : ∀ u ∈ closedBall ustar (1 / 4), ‖g u - (u + 0)‖ ≤ 2 * ε₁ := by
    intro u hu
    obtain ⟨-, ξ', hξ'D, hξ'1, hξ'2⟩ := hdisc u hu
    have : g u = ξ' - (nstar : ℂ) - τ a := by
      simp only [hg]
      rw [hξ'1, hΨiΨ ξ' hξ'D]
    rw [this, add_zero]
    have e : ξ' - (nstar : ℂ) - τ a - u = ξ' - (u + (nstar : ℂ) + τ a) := by ring
    rw [e]
    exact hξ'2.le
  have hgd : DifferentiableOn ℂ g (closedBall ustar (1 / 4)) := by
    intro u hu
    obtain ⟨huU, ξ', hξ'D, hξ'1, -⟩ := hdisc u hu
    have h1 : DifferentiableAt ℂ χ u := (hχd u huU).differentiableAt (hΦUo.mem_nhds huU)
    have h2 : DifferentiableAt ℂ ((Tantibar a)^[10 * nstar]) (χ u) :=
      differentiable_iterate_two_mul a (5 * nstar) _ |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v => by rw [show 2 * (5 * nstar) = 10 * nstar by ring])
    have hmem : (Tantibar a)^[10 * nstar] (χ u) ∈ Ψ '' D := by rw [hξ'1]; exact ⟨ξ', hξ'D, rfl⟩
    have h3 : DifferentiableAt ℂ Ψi ((Tantibar a)^[10 * nstar] (χ u)) :=
      (hΨid _ hmem).differentiableAt (hΨDo.mem_nhds hmem)
    exact (((h3.comp u (h2.comp u h1)).sub_const _).sub_const _).differentiableWithinAt
  have hεsmall : 2 * (2 * ε₁) < 1 / 4 := by linarith
  obtain ⟨u, hu, hgu⟩ := exists_preimage_of_near_translation hgd (by positivity) hεsmall hgval
    ustar (by rw [add_zero, sub_self, norm_zero]; linarith)
  have hu' : u ∈ closedBall ustar (1 / 4) := ball_subset_closedBall hu
  obtain ⟨huU, ξ', hξ'D, hξ'1, hξ'2⟩ := hdisc u hu'
  have hgu' : ξ' = ξs := by
    have : g u = ξ' - (nstar : ℂ) - τ a := by
      simp only [hg]
      rw [hξ'1, hΨiΨ ξ' hξ'D]
    rw [this, hustar] at hgu
    linear_combination hgu
  have hu2 : ‖u - ustar‖ < 1 / 4 := by rw [mem_ball, dist_eq_norm] at hu; exact hu
  have hure2 := (Complex.abs_re_le_norm (u - ustar)).trans hu2.le
  simp only [Complex.sub_re] at hure2
  rw [abs_le] at hure2
  refine ⟨χ u, hχU huU, nstar, ?_, ?_, ?_, ?_⟩
  · rw [hΦχ u huU]
    linarith [hre_u.1, hure2.1]
  · rw [hΦχ u huU]
    linarith [hre_u.2, hure2.2]
  · rw [hξ'1, hgu']
  · rw [hΦχ u huU, ← hgu']
    linarith [hξ'2]

end Submission.Obl.attachment_periodic_access_height
