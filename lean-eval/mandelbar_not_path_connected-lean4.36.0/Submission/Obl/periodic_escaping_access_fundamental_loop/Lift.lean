import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.periodic_escaping_access_fundamental_loop.Affine

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Lifting a periodic access through a normalized outgoing coordinate

Abstract setting: `g : ℂ → ℂ` continuous with `g z = z`, a repelling petal for `g ∘ g` at `z`
(`Petal`), an outgoing coordinate `Ψ` (`Outgoing`) and an access `γ` (`Access`).

* `kext ξ = lim φ (Ψ (ξ - n)) + n` is entire, injective and commutes with `+1`, hence
  `kext ξ = ξ + β`.
* `θ s = lim φ (γ (s - n)) + n` is continuous, injective and commutes with `+1`.
* `η = θ - β` lifts the access: `Ψ (η s) = γ s` far down the access.
-/

open Complex Metric Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.periodic_escaping_access_fundamental_loop

/-- A repelling petal for `g ∘ g` at `z`: a domain `W` with an injective holomorphic repelling
Fatou coordinate `φ`, the local inverse branch `L`, and absorption of backward orbits. -/
structure Petal (g : ℂ → ℂ) (z : ℂ) where
  W : Set ℂ
  φ : ℂ → ℂ
  L : ℂ → ℂ
  ε : ℝ
  ε_pos : 0 < ε
  isOpen : IsOpen W
  ne : ∀ w ∈ W, w ≠ z
  diff : DifferentiableOn ℂ φ W
  inj : InjOn φ W
  step : ∀ w ∈ W, L w ∈ W ∧ g (g (L w)) = w ∧ φ (L w) = φ w - 1
  left : ∀ w : ℂ, ‖w - z‖ < ε → ‖g w - z‖ < ε → L (g (g w)) = w
  absorb : ∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 z) → (∀ n, s n ≠ z) →
    (∀ᶠ n in atTop, g (g (s (n + 1))) = s n) → ∀ᶠ n in atTop, s n ∈ W

/-- A normalized outgoing coordinate. -/
structure Outgoing (g : ℂ → ℂ) (z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) : Prop where
  diff : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}
  inj : InjOn Ψ {ξ : ℂ | ξ.re < -R}
  feq : ∀ ξ : ℂ, ξ.re < -R - 1 → g (Ψ ξ) = Ψ (conj ξ + 1 / 2)
  tend : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)

/-- A periodic access landing at `z`. -/
structure Access (g : ℂ → ℂ) (z : ℂ) (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  inj : Function.Injective γ
  tend : Tendsto γ atBot (𝓝 z)
  feq : ∀ s : ℝ, g (g (γ s)) = γ (s + 1)
  ne : ∀ s : ℝ, γ s ≠ z

/-- The value of an eventually constant sequence. -/
theorem limUnder_eq_of_const {a : ℕ → ℂ} {N : ℕ} (h : ∀ n, N ≤ n → a n = a N) :
    limUnder atTop a = a N :=
  (tendsto_atTop_of_eventually_const h).limUnder_eq

theorem norm_le_norm_sub_ofReal {ζ : ℂ} (hζ : ζ.re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖ζ‖ ≤ ‖ζ - t‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith

section Chain

variable {g : ℂ → ℂ} {z : ℂ} (P : Petal g z)

/-- A backward chain starting in the petal and staying near `z` stays in the petal, and the
Fatou coordinate drops by one at each step. -/
theorem Petal.chain {x : ℕ → ℂ} (hx0 : x 0 ∈ P.W) (hrec : ∀ j, g (g (x (j + 1))) = x j)
    (hnear : ∀ j, ‖x (j + 1) - z‖ < P.ε ∧ ‖g (x (j + 1)) - z‖ < P.ε) :
    ∀ j : ℕ, x j ∈ P.W ∧ P.φ (x j) = P.φ (x 0) - j := by
  intro j
  induction j with
  | zero => simp [hx0]
  | succ j ih =>
    have h1 : x (j + 1) = P.L (x j) := by
      rw [← hrec j]
      exact (P.left _ (hnear j).1 (hnear j).2).symm
    obtain ⟨h2, -, h3⟩ := P.step _ ih.1
    rw [h1]
    refine ⟨h2, ?_⟩
    rw [h3, ih.2]
    push_cast
    ring

end Chain

section OutgoingLemmas

variable {g : ℂ → ℂ} {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

theorem Outgoing.feq2 (hΨ : Outgoing g z Ψ R) {ξ : ℂ} (hξ : ξ.re < -R - 3 / 2) :
    g (g (Ψ ξ)) = Ψ (ξ + 1) := by
  rw [hΨ.feq ξ (by linarith), hΨ.feq _ (by simp; linarith)]
  congr 1
  simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
  ring

theorem Outgoing.ne (hΨ : Outgoing g z Ψ R) (hgz : g z = z) {ξ : ℂ} (hξ : ξ.re < -R - 3 / 2) :
    Ψ ξ ≠ z := by
  intro h
  have h1 := hΨ.feq2 hξ
  rw [h, hgz, hgz] at h1
  have h2 : ξ + 1 = ξ := hΨ.inj (show (ξ + 1).re < -R by simp; linarith)
    (show ξ.re < -R by linarith) (by rw [← h1, h])
  have h3 := congrArg Complex.re h2
  simp at h3

theorem Outgoing.near (hΨ : Outgoing g z Ψ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ ζ : ℂ, ζ.re < -R → M < ‖ζ‖ → ‖Ψ ζ - z‖ < ε := by
  have h1 := hΨ.tend (Metric.ball_mem_nhds z hε)
  rw [Filter.mem_map, Filter.mem_inf_principal, ← Metric.cobounded_eq_cocompact] at h1
  obtain ⟨M, -, hM⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp h1
  refine ⟨M, fun ζ hζ hM' => ?_⟩
  have h2 := hM (show ζ ∈ (closedBall (0 : ℂ) M)ᶜ by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hM')
  have h3 : Ψ ζ ∈ ball z ε := h2 hζ
  rwa [mem_ball, dist_eq_norm] at h3

theorem Outgoing.iterate (hΨ : Outgoing g z Ψ R) {ζ : ℂ} (hζ : ζ.re < -R - 1 / 2) :
    ∀ n : ℕ, (fun w => g (g w))^[n] (Ψ (ζ - n)) = Ψ ζ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h1 : g (g (Ψ (ζ - ((n + 1 : ℕ) : ℂ)))) = Ψ (ζ - n) := by
      rw [hΨ.feq2 (by push_cast; simp; linarith)]
      congr 1
      push_cast
      ring
    rw [h1, ih]

end OutgoingLemmas

theorem Access.iterate {g : ℂ → ℂ} {z : ℂ} {γ : ℝ → ℂ} (hγ : Access g z γ) (s : ℝ) :
    ∀ n : ℕ, (fun w => g (g w))^[n] (γ (s - n)) = γ s := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h1 : g (g (γ (s - ((n + 1 : ℕ) : ℝ)))) = γ (s - n) := by
      rw [hγ.feq]
      congr 1
      push_cast
      ring
    rw [h1, ih]

section Kext

variable {g : ℂ → ℂ} {z : ℂ} (P : Petal g z) {Ψ : ℂ → ℂ} {R : ℝ}

/-- The comparison of `Ψ` with the petal coordinate, extended to `ℂ` by translation. -/
noncomputable def kext (P : Petal g z) (Ψ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  limUnder atTop (fun n : ℕ => P.φ (Ψ (ξ - n)) + n)

/-- The backward chain of `Ψ` far out in the half-plane. -/
theorem Petal.psi_chain (hΨ : Outgoing g z Ψ R) {M : ℝ}
    (hM : ∀ ζ : ℂ, ζ.re < -R → M < ‖ζ‖ → ‖Ψ ζ - z‖ < P.ε) {ζ : ℂ} (hre : ζ.re < -R - 1)
    (hre0 : ζ.re ≤ 0) (hnorm : M < ‖ζ‖) (hW : Ψ ζ ∈ P.W) :
    ∀ j : ℕ, Ψ (ζ - j) ∈ P.W ∧ P.φ (Ψ (ζ - j)) = P.φ (Ψ ζ) - j := by
  have h := P.chain (x := fun j : ℕ => Ψ (ζ - j)) (by simpa using hW) ?_ ?_
  · intro j
    simpa using h j
  · intro j
    show g (g (Ψ (ζ - ((j + 1 : ℕ) : ℂ)))) = Ψ (ζ - (j : ℂ))
    rw [hΨ.feq2 (by push_cast; simp; linarith)]
    congr 1
    push_cast
    ring
  · intro j
    show ‖Ψ (ζ - ((j + 1 : ℕ) : ℂ)) - z‖ < P.ε ∧ ‖g (Ψ (ζ - ((j + 1 : ℕ) : ℂ))) - z‖ < P.ε
    have hj1 : ‖ζ‖ ≤ ‖ζ - ((j + 1 : ℕ) : ℝ)‖ := norm_le_norm_sub_ofReal hre0 (by positivity)
    have hj2 : ‖ζ‖ ≤ ‖ζ - ((j : ℝ) + 1 / 2 : ℝ)‖ := norm_le_norm_sub_ofReal hre0 (by positivity)
    push_cast at hj1 hj2
    refine ⟨hM _ (by simp; linarith) (by push_cast; linarith), ?_⟩
    rw [hΨ.feq _ (by simp; linarith)]
    apply hM _ (by simp; linarith)
    have : starRingEnd ℂ (ζ - ((j + 1 : ℕ) : ℂ)) + 1 / 2 =
        starRingEnd ℂ (ζ - ((j : ℂ) + 1 / 2)) := by
      simp only [map_sub, map_add, map_natCast, map_div₀, map_one, map_ofNat]
      push_cast
      ring
    rw [this, Complex.norm_conj]
    linarith

/-- `N` is a good backward index for `ξ`. -/
def Petal.Works (P : Petal g z) (Ψ : ℂ → ℂ) (R M : ℝ) (ξ : ℂ) (N : ℕ) : Prop :=
  (ξ - N).re < -R - 1 ∧ (ξ - N).re ≤ 0 ∧ M < ‖ξ - N‖ ∧ Ψ (ξ - N) ∈ P.W

theorem Petal.works_chain (hΨ : Outgoing g z Ψ R) {M : ℝ}
    (hM : ∀ ζ : ℂ, ζ.re < -R → M < ‖ζ‖ → ‖Ψ ζ - z‖ < P.ε) {ξ : ℂ} {N : ℕ}
    (h : P.Works Ψ R M ξ N) (j : ℕ) :
    P.Works Ψ R M ξ (N + j) ∧ P.φ (Ψ (ξ - (N + j : ℕ))) = P.φ (Ψ (ξ - N)) - j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := P.psi_chain hΨ hM h1 h2 h3 h4 j
  have e : ξ - ((N + j : ℕ) : ℂ) = ξ - N - j := by push_cast; ring
  have hn : ‖ξ - N‖ ≤ ‖ξ - N - (j : ℝ)‖ := norm_le_norm_sub_ofReal h2 (by positivity)
  push_cast at hn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hre : (ξ - N - j).re = (ξ - N).re - j := by simp
  unfold Petal.Works
  rw [e]
  exact ⟨⟨by rw [hre]; linarith, by rw [hre]; linarith, by linarith, h5⟩, h6⟩

theorem Petal.works_mono (hΨ : Outgoing g z Ψ R) {M : ℝ}
    (hM : ∀ ζ : ℂ, ζ.re < -R → M < ‖ζ‖ → ‖Ψ ζ - z‖ < P.ε) {ξ : ℂ} {N n : ℕ}
    (h : P.Works Ψ R M ξ N) (hn : N ≤ n) : P.Works Ψ R M ξ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (P.works_chain hΨ hM h j).1

theorem Petal.kext_eq (hΨ : Outgoing g z Ψ R) {M : ℝ}
    (hM : ∀ ζ : ℂ, ζ.re < -R → M < ‖ζ‖ → ‖Ψ ζ - z‖ < P.ε) {ξ : ℂ} {N : ℕ}
    (h : P.Works Ψ R M ξ N) : kext P Ψ ξ = P.φ (Ψ (ξ - N)) + N := by
  apply limUnder_eq_of_const
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [(P.works_chain hΨ hM h j).2]
  push_cast
  ring

theorem tendsto_sub_nat_cocompact (ξ : ℂ) :
    Tendsto (fun n : ℕ => ξ - n) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact]
  apply tendsto_norm_atTop_iff_cobounded.1
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + -‖ξ‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) h1
  have := norm_sub_norm_le (n : ℂ) ξ
  rw [norm_sub_rev, Complex.norm_natCast] at this
  linarith

theorem Petal.works_exists (hgz : g z = z) (hΨ : Outgoing g z Ψ R) {M : ℝ}
    (_hM : ∀ ζ : ℂ, ζ.re < -R → M < ‖ζ‖ → ‖Ψ ζ - z‖ < P.ε) (ξ : ℂ) :
    ∃ N : ℕ, P.Works Ψ R M ξ N := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (ξ.re + |R| + 2)
  have hre : ∀ n : ℕ, (ξ - N₀ - n).re < -R - 3 / 2 ∧ (ξ - N₀ - n).re ≤ 0 := by
    intro n
    simp only [Complex.sub_re, Complex.natCast_re]
    have := le_abs_self R
    have := neg_abs_le R
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor <;> linarith
  set s : ℕ → ℂ := fun n => Ψ (ξ - N₀ - n) with hs
  have hst : Tendsto (fun n : ℕ => ξ - N₀ - n) atTop (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) :=
    tendsto_inf.2 ⟨tendsto_sub_nat_cocompact _, tendsto_principal.2
      (Eventually.of_forall fun n => show (ξ - N₀ - n).re < -R by linarith [(hre n).1])⟩
  have habs := P.absorb s (hΨ.tend.comp hst) (fun n => hΨ.ne hgz (hre n).1)
    (Eventually.of_forall fun n => by
      simp only [hs]
      rw [hΨ.feq2 (by have := (hre (n + 1)).1; push_cast at this ⊢; linarith)]
      congr 1
      push_cast
      ring)
  have hnorm : ∀ᶠ n : ℕ in atTop, M < ‖ξ - N₀ - n‖ :=
    (tendsto_norm_atTop_iff_cobounded.2
      (Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_sub_nat_cocompact (ξ - N₀))).eventually
      (eventually_gt_atTop M)
  obtain ⟨n, hn1, hn2⟩ := (habs.and hnorm).exists
  refine ⟨N₀ + n, ?_, ?_, ?_, ?_⟩
  · have := (hre n).1; push_cast; rw [← sub_sub]; linarith
  · have := (hre n).2; push_cast; rw [← sub_sub]; exact this
  · push_cast; rw [← sub_sub]; exact hn2
  · push_cast; rw [← sub_sub]; exact hn1

theorem Petal.kext_add_one (hgz : g z = z) (hΨ : Outgoing g z Ψ R) (ξ : ℂ) :
    kext P Ψ (ξ + 1) = kext P Ψ ξ + 1 := by
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  obtain ⟨N, hN⟩ := P.works_exists hgz hΨ hM ξ
  have e : ξ + 1 - ((N + 1 : ℕ) : ℂ) = ξ - N := by push_cast; ring
  have hN' : P.Works Ψ R M (ξ + 1) (N + 1) := by
    unfold Petal.Works; rw [e]; exact hN
  rw [P.kext_eq hΨ hM hN', P.kext_eq hΨ hM hN, e]
  push_cast
  ring

theorem Petal.kext_injective (hgz : g z = z) (hΨ : Outgoing g z Ψ R) :
    Function.Injective (kext P Ψ) := by
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  intro ξ₁ ξ₂ heq
  obtain ⟨N₁, h₁⟩ := P.works_exists hgz hΨ hM ξ₁
  obtain ⟨N₂, h₂⟩ := P.works_exists hgz hΨ hM ξ₂
  have h₁' := P.works_mono hΨ hM h₁ (le_max_left N₁ N₂)
  have h₂' := P.works_mono hΨ hM h₂ (le_max_right N₁ N₂)
  rw [P.kext_eq hΨ hM h₁', P.kext_eq hΨ hM h₂', add_left_inj] at heq
  have h3 := P.inj h₁'.2.2.2 h₂'.2.2.2 heq
  have h4 := hΨ.inj (show (ξ₁ - _).re < -R by linarith [h₁'.1])
    (show (ξ₂ - _).re < -R by linarith [h₂'.1]) h3
  exact sub_left_inj.1 h4

theorem Petal.kext_differentiable (hgz : g z = z) (hΨ : Outgoing g z Ψ R) :
    Differentiable ℂ (kext P Ψ) := by
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  intro ξ₀
  obtain ⟨N₀, h₀⟩ := P.works_exists hgz hΨ hM ξ₀
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * ‖ξ₀ - N₀‖ + |R| + |M| + 3)
  set N := N₀ + j with hNdef
  have hW := P.works_mono hΨ hM h₀ (Nat.le_add_right N₀ j)
  have e : ξ₀ - (N : ℂ) = ξ₀ - N₀ - j := by rw [hNdef]; push_cast; ring
  have hr0 := Complex.re_le_norm (ξ₀ - N₀)
  have hR0 := le_abs_self R
  have hM0 := le_abs_self M
  have hn0 := norm_nonneg (ξ₀ - N₀)
  have hre1 : (ξ₀ - N).re < -R - 2 := by
    rw [e]; simp only [Complex.sub_re, Complex.natCast_re] at hr0 ⊢
    have := norm_nonneg (ξ₀ - N₀); have := abs_nonneg M; linarith
  have hre2 : (ξ₀ - N).re ≤ -1 := by
    rw [e]; simp only [Complex.sub_re, Complex.natCast_re] at hr0 ⊢
    have := abs_nonneg R; have := norm_nonneg (ξ₀ - N₀); have := abs_nonneg M; linarith
  have hnorm : M + 1 < ‖ξ₀ - N‖ := by
    rw [e]
    have := norm_sub_norm_le (j : ℂ) (ξ₀ - N₀)
    rw [Complex.norm_natCast, norm_sub_rev (j : ℂ)] at this
    have := abs_nonneg R
    linarith
  have hopen : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hΨd : DifferentiableAt ℂ Ψ (ξ₀ - N) :=
    hΨ.diff.differentiableAt (hopen.mem_nhds (show (ξ₀ - N).re < -R by linarith))
  have hφd : DifferentiableAt ℂ P.φ (Ψ (ξ₀ - N)) :=
    P.diff.differentiableAt (P.isOpen.mem_nhds hW.2.2.2)
  have hcont : ContinuousAt (fun ξ : ℂ => Ψ (ξ - N)) ξ₀ :=
    ContinuousAt.comp (f := fun ξ : ℂ => ξ - (N : ℂ)) hΨd.continuousAt
      (continuous_sub_right _).continuousAt
  have hev : ∀ᶠ ξ in 𝓝 ξ₀, kext P Ψ ξ = P.φ (Ψ (ξ - N)) + N := by
    filter_upwards [ball_mem_nhds ξ₀ one_pos, hcont.preimage_mem_nhds
      (P.isOpen.mem_nhds hW.2.2.2)] with ξ hξ hξW
    rw [mem_ball, dist_eq_norm] at hξ
    have hre : |(ξ - ξ₀).re| ≤ ‖ξ - ξ₀‖ := Complex.abs_re_le_norm _
    have e2 : ξ - (N : ℂ) = (ξ₀ - N) + (ξ - ξ₀) := by ring
    apply P.kext_eq hΨ hM
    refine ⟨?_, ?_, ?_, hξW⟩
    · rw [e2, Complex.add_re]; linarith [le_abs_self (ξ - ξ₀).re]
    · rw [e2, Complex.add_re]; linarith [le_abs_self (ξ - ξ₀).re]
    · rw [e2]
      have := norm_sub_norm_le (ξ₀ - N) (-(ξ - ξ₀))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => P.φ (Ψ (ξ - N)) + N) ξ₀ :=
    (hφd.comp ξ₀ (hΨd.comp ξ₀ (differentiableAt_id.sub_const _))).add_const _
  exact hd.congr_of_eventuallyEq hev

theorem Petal.kext_affine (hgz : g z = z) (hΨ : Outgoing g z Ψ R) :
    ∃ β : ℂ, ∀ ξ, kext P Ψ ξ = ξ + β := by
  obtain ⟨α, β, h⟩ := affine_of_injective_entire (P.kext_differentiable hgz hΨ)
    (P.kext_injective hgz hΨ)
  have h1 := P.kext_add_one hgz hΨ 0
  rw [h, h, zero_add, mul_one, mul_zero, zero_add] at h1
  have hα : α = 1 := by linear_combination h1
  refine ⟨β, fun ξ => ?_⟩
  rw [h, hα, one_mul]

end Kext

section Theta

variable {g : ℂ → ℂ} {z : ℂ} (P : Petal g z) {γ : ℝ → ℂ}

/-- The petal coordinate of the access, normalized along backward orbits. -/
noncomputable def theta (P : Petal g z) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  limUnder atTop (fun n : ℕ => P.φ (γ (s - n)) + n)

theorem Access.near (hg : Continuous g) (hgz : g z = z) (hγ : Access g z γ) {ε : ℝ}
    (hε : 0 < ε) : ∃ a₁ : ℝ, ∀ t ≤ a₁, ‖γ t - z‖ < ε ∧ ‖g (γ t) - z‖ < ε := by
  have h1 : ∀ᶠ t in atBot, ‖γ t - z‖ < ε :=
    (Metric.tendsto_nhds.1 hγ.tend ε hε).mono fun t ht => by rwa [← dist_eq_norm]
  have h3 : Tendsto (fun t => g (γ t)) atBot (𝓝 z) := by
    have := (hg.tendsto z).comp hγ.tend
    rwa [hgz] at this
  have h2 : ∀ᶠ t in atBot, ‖g (γ t) - z‖ < ε :=
    (Metric.tendsto_nhds.1 h3 ε hε).mono fun t ht => by rwa [← dist_eq_norm]
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.1 (h1.and h2)
  exact ⟨a₁, ha₁⟩

/-- `N` is a good backward index for the access at `s`. -/
def Petal.WorksG (P : Petal g z) (γ : ℝ → ℂ) (a₁ : ℝ) (s : ℝ) (N : ℕ) : Prop :=
  s - N ≤ a₁ ∧ γ (s - N) ∈ P.W

theorem Petal.gamma_chain (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) {t : ℝ} (ht : t ≤ a₁)
    (hW : γ t ∈ P.W) : ∀ j : ℕ, γ (t - j) ∈ P.W ∧ P.φ (γ (t - j)) = P.φ (γ t) - j := by
  have h := P.chain (x := fun j : ℕ => γ (t - j)) (by simpa using hW) ?_ ?_
  · intro j
    simpa using h j
  · intro j
    show g (g (γ (t - ((j + 1 : ℕ) : ℝ)))) = γ (t - (j : ℝ))
    rw [hγ.feq]
    congr 1
    push_cast
    ring
  · intro j
    show ‖γ (t - ((j + 1 : ℕ) : ℝ)) - z‖ < P.ε ∧ ‖g (γ (t - ((j + 1 : ℕ) : ℝ))) - z‖ < P.ε
    apply ha₁
    have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

theorem Petal.worksG_chain (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) {s : ℝ} {N : ℕ}
    (h : P.WorksG γ a₁ s N) (j : ℕ) :
    P.WorksG γ a₁ s (N + j) ∧ P.φ (γ (s - (N + j : ℕ))) = P.φ (γ (s - N)) - j := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h5, h6⟩ := P.gamma_chain hγ ha₁ h1 h2 j
  have e : s - ((N + j : ℕ) : ℝ) = s - N - j := by push_cast; ring
  unfold Petal.WorksG
  rw [e]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact ⟨⟨by linarith, h5⟩, h6⟩

theorem Petal.worksG_mono (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) {s : ℝ} {N n : ℕ}
    (h : P.WorksG γ a₁ s N) (hn : N ≤ n) : P.WorksG γ a₁ s n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (P.worksG_chain hγ ha₁ h j).1

theorem Petal.theta_eq (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) {s : ℝ} {N : ℕ}
    (h : P.WorksG γ a₁ s N) : theta P γ s = P.φ (γ (s - N)) + N := by
  apply limUnder_eq_of_const
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [(P.worksG_chain hγ ha₁ h j).2]
  push_cast
  ring

theorem tendsto_sub_nat_atBot (s : ℝ) : Tendsto (fun n : ℕ => s - n) atTop atBot := by
  have := tendsto_atBot_add_const_left atTop s
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa [sub_eq_add_neg] using this

theorem Petal.worksG_exists (hγ : Access g z γ) {a₁ : ℝ}
    (_ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) (s : ℝ) :
    ∃ N : ℕ, P.WorksG γ a₁ s N := by
  have hst := tendsto_sub_nat_atBot s
  have habs := P.absorb (fun n => γ (s - n)) (hγ.tend.comp hst) (fun n => hγ.ne _)
    (Eventually.of_forall fun n => by
      show g (g (γ (s - ((n + 1 : ℕ) : ℝ)))) = γ (s - (n : ℝ))
      rw [hγ.feq]
      congr 1
      push_cast
      ring)
  have hle : ∀ᶠ n : ℕ in atTop, s - n ≤ a₁ := hst.eventually (eventually_le_atBot a₁)
  obtain ⟨n, hn1, hn2⟩ := (habs.and hle).exists
  exact ⟨n, hn2, hn1⟩

theorem Petal.theta_add_one (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) (s : ℝ) :
    theta P γ (s + 1) = theta P γ s + 1 := by
  obtain ⟨N, hN⟩ := P.worksG_exists hγ ha₁ s
  have e : s + 1 - ((N + 1 : ℕ) : ℝ) = s - N := by push_cast; ring
  have hN' : P.WorksG γ a₁ (s + 1) (N + 1) := by
    unfold Petal.WorksG; rw [e]; exact hN
  rw [P.theta_eq hγ ha₁ hN', P.theta_eq hγ ha₁ hN, e]
  push_cast
  ring

theorem Petal.theta_injective (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) :
    Function.Injective (theta P γ) := by
  intro s₁ s₂ heq
  obtain ⟨N₁, h₁⟩ := P.worksG_exists hγ ha₁ s₁
  obtain ⟨N₂, h₂⟩ := P.worksG_exists hγ ha₁ s₂
  have h₁' := P.worksG_mono hγ ha₁ h₁ (le_max_left N₁ N₂)
  have h₂' := P.worksG_mono hγ ha₁ h₂ (le_max_right N₁ N₂)
  rw [P.theta_eq hγ ha₁ h₁', P.theta_eq hγ ha₁ h₂', add_left_inj] at heq
  have h3 := hγ.inj (P.inj h₁'.2 h₂'.2 heq)
  exact sub_left_inj.1 h3

theorem Petal.theta_continuous (hγ : Access g z γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ‖γ t - z‖ < P.ε ∧ ‖g (γ t) - z‖ < P.ε) :
    Continuous (theta P γ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨N₀, h₀⟩ := P.worksG_exists hγ ha₁ s₀
  obtain ⟨j, hj⟩ := exists_nat_gt (s₀ - a₁ + 1)
  set N := N₀ + j with hNdef
  have hW := P.worksG_mono hγ ha₁ h₀ (Nat.le_add_right N₀ j)
  have hN : s₀ - N ≤ a₁ - 1 := by
    rw [hNdef]
    push_cast
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
    linarith
  have hcont : ContinuousAt (fun s : ℝ => γ (s - N)) s₀ :=
    ContinuousAt.comp (f := fun s : ℝ => s - (N : ℝ)) hγ.cont.continuousAt
      (continuous_sub_right _).continuousAt
  have hφc : ContinuousAt P.φ (γ (s₀ - N)) :=
    (P.diff.differentiableAt (P.isOpen.mem_nhds hW.2)).continuousAt
  have hev : ∀ᶠ s in 𝓝 s₀, theta P γ s = P.φ (γ (s - N)) + N := by
    filter_upwards [Metric.ball_mem_nhds s₀ one_pos, hcont.preimage_mem_nhds
      (P.isOpen.mem_nhds hW.2)] with s hs hsW
    rw [Metric.mem_ball, Real.dist_eq] at hs
    apply P.theta_eq hγ ha₁
    refine ⟨?_, hsW⟩
    have := le_abs_self (s - s₀)
    linarith
  have hc : ContinuousAt (fun s : ℝ => P.φ (γ (s - N)) + N) s₀ :=
    (ContinuousAt.comp (f := fun s : ℝ => γ (s - N)) hφc hcont).add continuousAt_const
  exact hc.congr (hev.mono fun s hs => hs.symm)

end Theta

section Lift

variable {g : ℂ → ℂ} {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {γ : ℝ → ℂ}

/-- The lift of the access through the outgoing coordinate. -/
theorem exists_lift (hg : Continuous g) (hgz : g z = z) (P : Petal g z)
    (hΨ : Outgoing g z Ψ R) (hγ : Access g z γ) :
    ∃ (a : ℝ) (η : ℝ → ℂ), Continuous η ∧ (∀ s, η (s + 1) = η s + 1) ∧
      Function.Injective η ∧ ∀ s ≤ a, (η s).re < -R - 2 ∧ Ψ (η s) = γ s := by
  obtain ⟨β, hβ⟩ := P.kext_affine hgz hΨ
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  obtain ⟨a₁, ha₁⟩ := hγ.near hg hgz P.ε_pos
  have hθc : Continuous (theta P γ) := P.theta_continuous hγ ha₁
  have hθ1 : ∀ s, theta P γ (s + 1) = theta P γ s + 1 := P.theta_add_one hγ ha₁
  have hθi : Function.Injective (theta P γ) := P.theta_injective hγ ha₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ Icc (-1 : ℝ) 0, (theta P γ s).re ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).bddAbove_image
      (f := fun s => (theta P γ s).re) (Complex.continuous_re.comp hθc).continuousOn
    exact ⟨B, fun s hs => hB ⟨s, hs, rfl⟩⟩
  have hθnat : ∀ (s : ℝ) (n : ℕ), theta P γ (s + n) = theta P γ s + n := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, hθ1, ih]
      ring
  refine ⟨min (-1) (-R - 4 - B + β.re), fun s => theta P γ s - β,
    hθc.sub continuous_const, fun s => by simp only; rw [hθ1]; ring,
    fun s t h => hθi (sub_left_inj.1 h), ?_⟩
  intro s hs
  have hs1 : s ≤ -1 := hs.trans (min_le_left _ _)
  have hs2 : s ≤ -R - 4 - B + β.re := hs.trans (min_le_right _ _)
  have hre : (theta P γ s - β).re < -R - 2 := by
    set n := ⌊-s⌋₊ with hn
    have hn1 : (n : ℝ) ≤ -s := Nat.floor_le (by linarith)
    have hn2 : -s < n + 1 := Nat.lt_floor_add_one _
    have h1 := hB (s + n) ⟨by linarith, by linarith⟩
    have h3 : (theta P γ s).re = (theta P γ (s + n)).re - n := by rw [hθnat]; simp
    simp only [Complex.sub_re]
    linarith
  refine ⟨hre, ?_⟩
  set ζ := theta P γ s - β with hζ
  have hk : kext P Ψ ζ = theta P γ s := by rw [hβ, hζ, sub_add_cancel]
  obtain ⟨N₁, h₁⟩ := P.works_exists hgz hΨ hM ζ
  obtain ⟨N₂, h₂⟩ := P.worksG_exists hγ ha₁ s
  have h₁' := P.works_mono hΨ hM h₁ (le_max_left N₁ N₂)
  have h₂' := P.worksG_mono hγ ha₁ h₂ (le_max_right N₁ N₂)
  rw [P.kext_eq hΨ hM h₁', P.theta_eq hγ ha₁ h₂', add_left_inj] at hk
  have h3 := P.inj h₁'.2.2.2 h₂'.2 hk
  show Ψ ζ = γ s
  rw [← hΨ.iterate (by linarith) (max N₁ N₂), ← hγ.iterate s (max N₁ N₂), h3]

end Lift

end Submission.Obl.periodic_escaping_access_fundamental_loop
