import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Defs
import Submission.Obl.root_essential_loop_component_classification.Uniqueness
import Submission.Obl.normalized_fatou_coordinates_five.Main
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The flower, abstract part: uniqueness of the repelling parametrisation

`FlowerRepData c z a Gr Pr φr` collects the properties of a repelling Fatou coordinate
`φr` on a repelling petal `Pr`, in the coordinate `s = -kap a z w` at the parabolic point `z`,
for the inverse branch `Gr ∘ Gr` of `F = f^10` near `z`, together with the covering property
(escaping points close to `z` lie in `Pr`, deep in the petal).

Given such data, for an arbitrary repelling parametrisation `Ψ` (`RepHyp c z Ψ R`) the
function `Θ ξ = lim (m - φr (-kap a z (Ψ (ξ - m))))` is entire, injective and commutes with
`+1`, hence is a translation (`exists_add_const_of_injective_of_add_one`). This identifies
`Ψ` with the inverse of `φr`, and every escaping point near `z` is a value of `Ψ`.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five

/-- Abstract repelling data at the parabolic point `z`, in the coordinate `s = -kap a z w`. -/
structure FlowerRepData (c z a : ℂ) (Gr : ℂ → ℂ) (Pr : Set ℂ) (φr : ℂ → ℂ) : Prop where
  a_ne : a ≠ 0
  isOpen : IsOpen Pr
  maps : ∀ s ∈ Pr, Gr (Gr s) ∈ Pr
  phi_step : ∀ s ∈ Pr, φr (Gr (Gr s)) = φr s + 1
  injOn : InjOn φr Pr
  diff : DifferentiableOn ℂ φr Pr
  zero_nmem : (0 : ℂ) ∉ Pr
  absorb : ∀ s : ℕ → ℂ, (∀ᶠ n in atTop, s (n + 1) = Gr (Gr (s n))) →
    Tendsto s atTop (cocompact ℂ) → ∀ᶠ n in atTop, s n ∈ Pr
  inv_branch : ∀ s ∈ Pr, (Tantibar c)^[10] (kapInv a z (-(Gr (Gr s)))) = kapInv a z (-s)
  local_rel : ∃ δ > 0, ∀ w : ℂ, w ≠ z → (Tantibar c)^[10] w ≠ z → ‖w - z‖ < δ →
    -kap a z w = Gr (Gr (-kap a z ((Tantibar c)^[10] w)))
  cover : ∀ T : ℝ, ∃ ε > 0, ∀ y : ℂ, dist y z < ε → y ∉ Kset c →
    -kap a z y ∈ Pr ∧ T < (φr (-kap a z y)).re

section

variable {c z a : ℂ} {Gr : ℂ → ℂ} {Pr : Set ℂ} {φr : ℂ → ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

theorem flower_iterate_ten_z (hData : DataHyp c z) : (Tantibar c)^[10] z = z := by
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hData.2.2.1, hData.2.2.1]

/-- The translation identity (in the range where it follows directly from `RepHyp`). -/
theorem flower_iterate_ten_Ψ (hRep : RepHyp c z Ψ R) {ξ : ℂ} (hξ : ξ.re < -R - 2) :
    (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  have h1 : (conj ξ + 1 / 2).re < -R - 1 := by
    simp only [Complex.add_re, Complex.conj_re]
    norm_num
    linarith
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hRep.2.2.1 ξ (by linarith),
    hRep.2.2.1 _ h1]
  congr 1
  simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
  ring

theorem flower_Ψ_ne (hData : DataHyp c z) (hRep : RepHyp c z Ψ R) {ξ : ℂ}
    (hξ : ξ.re < -R - 2) : Ψ ξ ≠ z := by
  intro h
  have h1 := flower_iterate_ten_Ψ hRep hξ
  rw [h, flower_iterate_ten_z hData] at h1
  have h2 : ξ + 1 = ξ := hRep.2.1 (show (ξ + 1).re < -R by simp; linarith)
    (show ξ.re < -R by linarith) (h1.symm.trans h.symm)
  have h3 : (1 : ℂ) = 0 := by linear_combination h2
  exact one_ne_zero h3

theorem flower_Ψ_close (hRep : RepHyp c z Ψ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, ∀ η : ℂ, η.re < -R → r < ‖η‖ → ‖Ψ η - z‖ < δ := by
  have h1 : {η | η ∈ {ξ : ℂ | ξ.re < -R} → η ∈ Ψ ⁻¹' Metric.ball z δ} ∈ cocompact ℂ := by
    rw [← mem_inf_principal]
    exact hRep.2.2.2 (Metric.ball_mem_nhds z hδ)
  rw [← Metric.cobounded_eq_cocompact] at h1
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 h1
  refine ⟨r, fun η hη hr' => ?_⟩
  have h2 : η ∈ (Metric.closedBall (0 : ℂ) r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    exact hr'
  have h3 := hr h2 hη
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at h3
  exact h3

theorem flower_tendsto_sub_nat (ξ : ℂ) :
    Tendsto (fun m : ℕ => ξ - m) atTop (cocompact ℂ ⊓ 𝓟 {η : ℂ | η.re < -R}) := by
  rw [tendsto_inf, tendsto_principal]
  constructor
  · apply tendsto_cocompact_of_norm
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + -‖ξ‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun m => ?_) h1
    have := norm_sub_norm_le (m : ℂ) ξ
    rw [norm_sub_rev, Complex.norm_natCast] at this
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (ξ.re + R)
    filter_upwards [eventually_ge_atTop N] with m hm
    show (ξ - m).re < -R
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith

theorem flower_tendsto_s (hData : DataHyp c z) (hRep : RepHyp c z Ψ R) (ha : a ≠ 0) (ξ : ℂ) :
    Tendsto (fun m : ℕ => -kap a z (Ψ (ξ - m))) atTop (cocompact ℂ) := by
  have h1 : Tendsto (fun m : ℕ => Ψ (ξ - m)) atTop (𝓝 z) :=
    hRep.2.2.2.comp (flower_tendsto_sub_nat ξ)
  have h2 : ∀ᶠ m : ℕ in atTop, Ψ (ξ - m) ∈ ({z}ᶜ : Set ℂ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (ξ.re + R + 2)
    filter_upwards [eventually_ge_atTop N] with m hm
    apply flower_Ψ_ne hData hRep
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have h3 : Tendsto (fun m : ℕ => Ψ (ξ - m)) atTop (𝓝[≠] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 h2
  exact tendsto_cocompact_neg ((tendsto_kap ha).comp h3)

/-- Local uniform absorption: near any `ξ₀`, from some `m₀` on, the points
`-kap a z (Ψ (ξ - m))` lie in the petal and `m - φr (·)` is constant in `m`. -/
theorem flower_local (hD : FlowerRepData c z a Gr Pr φr) (hData : DataHyp c z)
    (hRep : RepHyp c z Ψ R) (ξ₀ : ℂ) :
    ∃ U ∈ 𝓝 ξ₀, ∃ m₀ : ℕ, ∀ ξ ∈ U, ∀ m : ℕ, m₀ ≤ m →
      (ξ - m).re < -R - 2 ∧ -kap a z (Ψ (ξ - m)) ∈ Pr ∧
      (m : ℂ) - φr (-kap a z (Ψ (ξ - m))) = m₀ - φr (-kap a z (Ψ (ξ - m₀))) := by
  obtain ⟨δ, hδ, hrel⟩ := hD.local_rel
  obtain ⟨r, hr⟩ := flower_Ψ_close hRep hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (‖ξ₀‖ + 1 + |r| + |R| + 4)
  have hgood : ∀ ξ ∈ Metric.ball ξ₀ 1, ∀ m : ℕ, M ≤ m →
      (ξ - m).re < -R - 3 ∧ r < ‖ξ - m‖ := by
    intro ξ hξ m hm
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
      have := norm_sub_norm_le ξ ξ₀
      linarith
    have h2 : ξ.re ≤ ‖ξ‖ := Complex.re_le_norm ξ
    constructor
    · simp only [Complex.sub_re, Complex.natCast_re]
      linarith [le_abs_self R, abs_nonneg r]
    · have := norm_sub_norm_le (m : ℂ) ξ
      rw [Complex.norm_natCast, norm_sub_rev] at this
      linarith [le_abs_self r, abs_nonneg R]
  have hrec : ∀ ξ ∈ Metric.ball ξ₀ 1, ∀ m : ℕ, M ≤ m →
      -kap a z (Ψ (ξ - (m + 1 : ℕ))) = Gr (Gr (-kap a z (Ψ (ξ - m)))) := by
    intro ξ hξ m hm
    obtain ⟨h1, h2⟩ := hgood ξ hξ (m + 1) (by omega)
    obtain ⟨h3, -⟩ := hgood ξ hξ m hm
    have hF : (Tantibar c)^[10] (Ψ (ξ - (m + 1 : ℕ))) = Ψ (ξ - m) := by
      rw [flower_iterate_ten_Ψ hRep (by linarith)]
      congr 1
      push_cast
      ring
    have := hrel (Ψ (ξ - (m + 1 : ℕ))) (flower_Ψ_ne hData hRep (by linarith))
      (by rw [hF]; exact flower_Ψ_ne hData hRep (by linarith))
      (hr _ (by linarith) h2)
    rw [this, hF]
  -- the sequence at `ξ₀` is eventually in the petal
  have hseq := hD.absorb (fun m : ℕ => -kap a z (Ψ (ξ₀ - m)))
    (by
      filter_upwards [eventually_ge_atTop M] with m hm
      exact hrec ξ₀ (Metric.mem_ball_self one_pos) m hm)
    (flower_tendsto_s hData hRep hD.a_ne ξ₀)
  obtain ⟨m₀, hm₀P, hm₀M⟩ := (hseq.and (eventually_ge_atTop M)).exists
  -- continuity in `ξ`
  have hH : IsOpen {η : ℂ | η.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hcont : ContinuousAt (fun ξ : ℂ => -kap a z (Ψ (ξ - m₀))) ξ₀ := by
    have h1 := (hgood ξ₀ (Metric.mem_ball_self one_pos) m₀ hm₀M).1
    have hΨ : ContinuousAt Ψ (ξ₀ - m₀) :=
      (hRep.1.differentiableAt (hH.mem_nhds (by show (ξ₀ - m₀).re < -R; linarith))).continuousAt
    have hk : ContinuousAt (kap a z) (Ψ (ξ₀ - m₀)) :=
      (differentiableAt_kap hD.a_ne (flower_Ψ_ne hData hRep (by linarith))).continuousAt
    have h2 : ContinuousAt (fun ξ : ℂ => ξ - (m₀ : ℂ)) ξ₀ :=
      continuousAt_id.sub continuousAt_const
    exact (hk.comp (f := fun ξ : ℂ => Ψ (ξ - (m₀ : ℂ)))
      (hΨ.comp (f := fun ξ : ℂ => ξ - (m₀ : ℂ)) h2)).neg
  have hU : (fun ξ : ℂ => -kap a z (Ψ (ξ - m₀))) ⁻¹' Pr ∈ 𝓝 ξ₀ :=
    hcont.preimage_mem_nhds (hD.isOpen.mem_nhds hm₀P)
  refine ⟨_ ∩ Metric.ball ξ₀ 1, Filter.inter_mem hU (Metric.ball_mem_nhds ξ₀ one_pos), m₀, ?_⟩
  rintro ξ ⟨hξU, hξB⟩ m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨by linarith [(hgood ξ hξB m₀ hm₀M).1], hξU, rfl⟩
  | succ m hm ih =>
    obtain ⟨-, ih2, ih3⟩ := ih
    have hrec' := hrec ξ hξB m (le_trans hm₀M hm)
    refine ⟨by linarith [(hgood ξ hξB (m + 1) (by omega)).1], ?_, ?_⟩
    · rw [hrec']
      exact hD.maps _ ih2
    · rw [hrec', hD.phi_step _ ih2, ← ih3]
      push_cast
      ring

/-- The comparison function `Θ ξ = lim (m - φr (-kap a z (Ψ (ξ - m))))`. -/
noncomputable def flowerTheta (a z : ℂ) (φr Ψ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  limUnder atTop (fun m : ℕ => (m : ℂ) - φr (-kap a z (Ψ (ξ - m))))

theorem flowerTheta_eq (hD : FlowerRepData c z a Gr Pr φr) (hData : DataHyp c z)
    (hRep : RepHyp c z Ψ R) (ξ₀ : ℂ) :
    ∃ U ∈ 𝓝 ξ₀, ∃ m₀ : ℕ, ∀ ξ ∈ U, ∀ m : ℕ, m₀ ≤ m →
      (ξ - m).re < -R - 2 ∧ -kap a z (Ψ (ξ - m)) ∈ Pr ∧
      flowerTheta a z φr Ψ ξ = m - φr (-kap a z (Ψ (ξ - m))) := by
  obtain ⟨U, hU, m₀, h⟩ := flower_local hD hData hRep ξ₀
  refine ⟨U, hU, m₀, fun ξ hξ m hm => ⟨(h ξ hξ m hm).1, (h ξ hξ m hm).2.1, ?_⟩⟩
  have hlim : Tendsto (fun m : ℕ => (m : ℂ) - φr (-kap a z (Ψ (ξ - m)))) atTop
      (𝓝 ((m₀ : ℂ) - φr (-kap a z (Ψ (ξ - m₀))))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m₀] with k hk
    exact ((h ξ hξ k hk).2.2).symm
  rw [flowerTheta, hlim.limUnder_eq, (h ξ hξ m hm).2.2]

theorem flowerTheta_differentiable (hD : FlowerRepData c z a Gr Pr φr) (hData : DataHyp c z)
    (hRep : RepHyp c z Ψ R) : Differentiable ℂ (flowerTheta a z φr Ψ) := by
  intro ξ₀
  obtain ⟨U, hU, m₀, h⟩ := flowerTheta_eq hD hData hRep ξ₀
  obtain ⟨h1, h2, -⟩ := h ξ₀ (mem_of_mem_nhds hU) m₀ le_rfl
  have hH : IsOpen {η : ℂ | η.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hΨ : DifferentiableAt ℂ Ψ (ξ₀ - m₀) :=
    hRep.1.differentiableAt (hH.mem_nhds (by show (ξ₀ - m₀).re < -R; linarith))
  have hk : DifferentiableAt ℂ (kap a z) (Ψ (ξ₀ - m₀)) :=
    differentiableAt_kap hD.a_ne (flower_Ψ_ne hData hRep h1)
  have hφ : DifferentiableAt ℂ φr (-kap a z (Ψ (ξ₀ - m₀))) :=
    hD.diff.differentiableAt (hD.isOpen.mem_nhds h2)
  have hsub : DifferentiableAt ℂ (fun ξ : ℂ => ξ - (m₀ : ℂ)) ξ₀ :=
    differentiableAt_id.sub_const _
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => (m₀ : ℂ) - φr (-kap a z (Ψ (ξ - m₀)))) ξ₀ :=
    (differentiableAt_const _).sub (hφ.comp ξ₀ ((hk.comp ξ₀ (hΨ.comp ξ₀ hsub)).neg))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hU] with ξ hξ
  exact (h ξ hξ m₀ le_rfl).2.2

theorem flowerTheta_add_one (hD : FlowerRepData c z a Gr Pr φr) (hData : DataHyp c z)
    (hRep : RepHyp c z Ψ R) (ξ : ℂ) :
    flowerTheta a z φr Ψ (ξ + 1) = flowerTheta a z φr Ψ ξ + 1 := by
  obtain ⟨U, hU, m₀, h⟩ := flowerTheta_eq hD hData hRep ξ
  obtain ⟨U', hU', m₁, h'⟩ := flowerTheta_eq hD hData hRep (ξ + 1)
  have e1 := (h ξ (mem_of_mem_nhds hU) (m₀ + m₁) (by omega)).2.2
  have e2 := (h' (ξ + 1) (mem_of_mem_nhds hU') (m₀ + m₁ + 1) (by omega)).2.2
  rw [e1, e2]
  have : ξ + 1 - ((m₀ + m₁ + 1 : ℕ) : ℂ) = ξ - ((m₀ + m₁ : ℕ) : ℂ) := by
    push_cast
    ring
  rw [this]
  push_cast
  ring

theorem flowerTheta_injective (hD : FlowerRepData c z a Gr Pr φr) (hData : DataHyp c z)
    (hRep : RepHyp c z Ψ R) : Function.Injective (flowerTheta a z φr Ψ) := by
  intro ξ₁ ξ₂ heq
  obtain ⟨U, hU, m₀, h⟩ := flowerTheta_eq hD hData hRep ξ₁
  obtain ⟨U', hU', m₁, h'⟩ := flowerTheta_eq hD hData hRep ξ₂
  obtain ⟨hr1, hP1, e1⟩ := h ξ₁ (mem_of_mem_nhds hU) (m₀ + m₁) (by omega)
  obtain ⟨hr2, hP2, e2⟩ := h' ξ₂ (mem_of_mem_nhds hU') (m₀ + m₁) (by omega)
  rw [e1, e2] at heq
  have h1 : φr (-kap a z (Ψ (ξ₁ - ((m₀ + m₁ : ℕ) : ℂ)))) =
      φr (-kap a z (Ψ (ξ₂ - ((m₀ + m₁ : ℕ) : ℂ)))) := by
    linear_combination -heq
  have h2 := hD.injOn hP1 hP2 h1
  have h3 : Ψ (ξ₁ - ((m₀ + m₁ : ℕ) : ℂ)) = Ψ (ξ₂ - ((m₀ + m₁ : ℕ) : ℂ)) := by
    have h4 := congrArg (fun x => kapInv a z (-x)) h2
    simp only [neg_neg] at h4
    rwa [kapInv_kap hD.a_ne (flower_Ψ_ne hData hRep hr1),
      kapInv_kap hD.a_ne (flower_Ψ_ne hData hRep hr2)] at h4
  have h4 := hRep.2.1 (show (ξ₁ - ((m₀ + m₁ : ℕ) : ℂ)).re < -R by linarith)
    (show (ξ₂ - ((m₀ + m₁ : ℕ) : ℂ)).re < -R by linarith) h3
  linear_combination h4

/-- Pushing `Ψ` forward along the orbit. -/
theorem flower_push_Ψ (hRep : RepHyp c z Ψ R) {ξ : ℂ} (hξ : ξ.re < -R - 1) (n : ℕ) :
    (Tantibar c)^[10 * n] (Ψ (ξ - n)) = Ψ ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (ξ - ((n + 1 : ℕ) : ℂ)).re < -R - 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [Complex.sub_re, Complex.natCast_re]
      push_cast
      linarith
    rw [show 10 * (n + 1) = 10 * n + 10 by ring, Function.iterate_add_apply,
      flower_iterate_ten_Ψ hRep h1]
    rw [← ih]
    congr 2
    push_cast
    ring

/-- Pushing the inverse branch forward. -/
theorem flower_push_Gr (hD : FlowerRepData c z a Gr Pr φr) (n : ℕ) :
    ∀ t ∈ Pr, (Tantibar c)^[10 * n] (kapInv a z (-((fun t => Gr (Gr t))^[n] t))) =
      kapInv a z (-t) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    rw [show 10 * (n + 1) = 10 + 10 * n by ring, Function.iterate_add_apply,
      Function.iterate_succ_apply (fun t => Gr (Gr t)) n t, ih _ (hD.maps t ht),
      hD.inv_branch t ht]

theorem flower_of_repData (hD : FlowerRepData c z a Gr Pr φr) (hData : DataHyp c z)
    (hRep : RepHyp c z Ψ R) :
    ∃ ε > 0, ∀ y : ℂ, dist y z < ε → y ∉ Kset c → ∃ ξ : ℂ, ξ.re < -R ∧ Ψ ξ = y := by
  obtain ⟨c₀, hc₀⟩ := exists_add_const_of_injective_of_add_one
    (flowerTheta_differentiable hD hData hRep) (flowerTheta_injective hD hData hRep)
    (flowerTheta_add_one hD hData hRep)
  obtain ⟨ε, hε, hcov⟩ := hD.cover (R - c₀.re + 3)
  refine ⟨ε, hε, fun y hy hyK => ?_⟩
  obtain ⟨hyP, hyT⟩ := hcov y hy hyK
  have hyz : y ≠ z := by
    intro h
    rw [h, kap_self, neg_zero] at hyP
    exact hD.zero_nmem hyP
  set s := -kap a z y with hs
  set ζ := φr s with hζ
  have hξre : (-ζ - c₀).re < -R - 3 := by
    simp only [Complex.sub_re, Complex.neg_re]
    linarith
  refine ⟨-ζ - c₀, by linarith, ?_⟩
  obtain ⟨U, hU, m₀, h⟩ := flowerTheta_eq hD hData hRep (-ζ - c₀)
  obtain ⟨hr, hP, e⟩ := h (-ζ - c₀) (mem_of_mem_nhds hU) m₀ le_rfl
  have horb : ∀ n : ℕ, (fun t => Gr (Gr t))^[n] s ∈ Pr ∧
      φr ((fun t => Gr (Gr t))^[n] s) = ζ + n := by
    intro n
    induction n with
    | zero => exact ⟨hyP, by simp [hζ]⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hD.maps _ ih.1, ?_⟩
      rw [hD.phi_step _ ih.1, ih.2]
      push_cast
      ring
  have heqs : -kap a z (Ψ (-ζ - c₀ - m₀)) = (fun t => Gr (Gr t))^[m₀] s := by
    apply hD.injOn hP (horb m₀).1
    rw [(horb m₀).2]
    rw [hc₀] at e
    linear_combination e
  have hΨ : Ψ (-ζ - c₀ - m₀) = kapInv a z (-((fun t => Gr (Gr t))^[m₀] s)) := by
    rw [← heqs, neg_neg, kapInv_kap hD.a_ne (flower_Ψ_ne hData hRep hr)]
  have h1 := flower_push_Ψ hRep (show (-ζ - c₀).re < -R - 1 by linarith) m₀
  rw [hΨ, flower_push_Gr hD m₀ s hyP, hs, neg_neg, kapInv_kap hD.a_ne hyz] at h1
  exact h1.symm

end

end Submission.Obl.root_essential_loop_component_classification
