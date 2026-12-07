import Submission.Port.RealIrreducible
import Submission.Obl.periodic_access_height_normalization.StandardRepelling

/-!
# Uniqueness of normalized repelling parametrizations

Let `Ψ₀` be a normalized repelling parametrization whose image absorbs every backward orbit
of `F = f_c^10` converging to `z` (`standard_repelling`). Then every normalized repelling
parametrization `Ψ` (the frozen hypothesis `Rep c z Ψ R`) is a real translate of `Ψ₀` on a far
left half-plane: `Ψ ξ = Ψ₀ (ξ + b)` with `b` real.

Proof. Far to the left both maps take values in a neighborhood of `z` where `F` is
injective, so `T = Ψ₀⁻¹ ∘ Ψ` (defined where the values of `Ψ` lie in the image of `Ψ₀`)
commutes with the translation `ξ ↦ ξ - 1`, and its domain absorbs every left translate orbit.
Its orbit continuation is univalent and commutes with unit translation on a half-plane, hence
is a translation (`halfplane_translation`). The odd return makes the translation real.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_access_height_normalization

open Submission.Obl.normalized_fatou_coordinates_five
open Submission.Obl.marked_parabolic_fatou_reflection
open Submission.Obl.continued_equator_contains_critical_tail

/-- The image of an open set under an injective holomorphic map is open. -/
theorem isOpen_image_of_injOn {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) : IsOpen (f '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hA : AnalyticAt ℂ f x := hf.analyticAt (hD.mem_nhds hx)
  rcases hA.eventually_constant_or_nhds_le_map_nhds_aux with h | h
  · exfalso
    have h1 : ∀ᶠ y in 𝓝[≠] x, False := by
      have h2 : ∀ᶠ y in 𝓝 x, y ≠ x → False := by
        filter_upwards [h, hD.mem_nhds hx] with y hy hyD hne
        exact hne (hi hyD hx hy)
      exact eventually_nhdsWithin_iff.mpr h2
    obtain ⟨y, hy⟩ := h1.exists
    exact hy
  · exact h (image_mem_map (hD.mem_nhds hx))

/-- The odd-return equation of a normalized repelling parametrization gives the even one. -/
theorem rep_step {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} (h : Rep c z Ψ R) {ξ : ℂ}
    (hξ : ξ.re < -R - 2) : (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  obtain ⟨-, -, he, -⟩ := h
  have h1 : (conj ξ + 1 / 2).re < -R - 1 := by
    simp only [add_re, conj_re, div_ofNat_re, one_re]
    linarith
  rw [iterate_ten_apply, he ξ (by linarith), he _ h1]
  congr 1
  simp only [map_add, conj_conj, map_div₀, map_one, map_ofNat]
  ring

/-- Far to the left, a normalized repelling parametrization takes values near `z`. -/
theorem rep_far {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} (h : Rep c z Ψ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, R ≤ L ∧ ∀ ξ : ℂ, ξ.re < -L → dist (Ψ ξ) z < ε := by
  obtain ⟨-, -, -, ht⟩ := h
  have hmem := ht (Metric.ball_mem_nhds z hε)
  rw [mem_map, mem_inf_principal, mem_cocompact] at hmem
  obtain ⟨K, hK, hKs⟩ := hmem
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  refine ⟨max (max r R) 0, le_trans (le_max_right r R) (le_max_left _ _), fun ξ hξ => ?_⟩
  have h0 := le_max_right (max r R) 0
  have h3 := le_trans (le_max_left r R) (le_max_left (max r R) 0)
  have h4 := le_trans (le_max_right r R) (le_max_left (max r R) 0)
  have hξK : ξ ∉ K := by
    intro hm
    have h1 := hr hm
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := Complex.abs_re_le_norm ξ
    rw [abs_of_neg (by linarith : ξ.re < 0)] at h2
    linarith
  have hD : ξ ∈ {ξ : ℂ | ξ.re < -R} := by
    show ξ.re < -R
    linarith
  exact hKs hξK hD

/-- A normalized repelling parametrization never takes the value `z` far to the left. -/
theorem rep_ne {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} (hz5 : (Tantibar c)^[5] z = z)
    (h : Rep c z Ψ R) {ξ : ℂ} (hξ : ξ.re < -R - 2) : Ψ ξ ≠ z := by
  intro he
  have h1 := rep_step h hξ
  have hz10 : (Tantibar c)^[10] z = z := by rw [iterate_ten_apply, hz5, hz5]
  rw [he, hz10] at h1
  have h2 := h.2.1 (show ξ.re < -R by linarith) (show (ξ + 1).re < -R by
    simp only [add_re, one_re]; linarith) (he.trans h1)
  have h3 := congrArg Complex.re h2
  simp only [add_re, one_re] at h3
  linarith

/-- Left translates tend to `z` under a normalized repelling parametrization. -/
theorem rep_backward_tendsto {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} (h : Rep c z Ψ R) (ξ : ℂ) :
    Tendsto (fun n : ℕ => Ψ (ξ - n)) atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, -, hL⟩ := rep_far h hε
  obtain ⟨N, hN⟩ := exists_nat_gt (ξ.re + L)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply hL
  simp only [sub_re, natCast_re]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem iterate_sub_one (n : ℕ) (ξ : ℂ) : (fun w : ℂ => w - 1)^[n] ξ = ξ - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    push_cast
    ring

/-- **Uniqueness of normalized repelling parametrizations.** If the image of `Ψ₀` absorbs all
backward orbits converging to `z`, every normalized repelling parametrization is a real
translate of `Ψ₀` on a far left half-plane. -/
theorem rep_eq_translate {c z : ℂ} (hz5 : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    {Ψ₀ : ℂ → ℂ} {R₀ : ℝ} (h₀ : Rep c z Ψ₀ R₀)
    (habs : ∀ s : ℕ → ℂ, (∀ n, (Tantibar c)^[10] (s (n + 1)) = s n) → Tendsto s atTop (𝓝 z) →
      (∀ n, s n ≠ z) → ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ ξ : ℂ, ξ.re < -M ∧ Ψ₀ ξ = s n)
    {Ψ : ℂ → ℂ} {R : ℝ} (h : Rep c z Ψ R) :
    ∃ b : ℝ, ∃ M : ℝ, ∀ ξ : ℂ, ξ.re < -M → Ψ ξ = Ψ₀ (ξ + b) := by
  obtain ⟨ε', hε', hinj⟩ := return_locally_injective hd1
  obtain ⟨L₀, hL₀R, hL₀⟩ := rep_far h₀ hε'
  obtain ⟨L, hLR, hL⟩ := rep_far h hε'
  set A₀ : ℝ := L₀ + 3 with hA₀
  set A : ℝ := L + 3 with hA
  set D₀ : Set ℂ := {η : ℂ | η.re < -A₀} with hD₀
  have hD₀o : IsOpen D₀ := isOpen_lt continuous_re continuous_const
  have hΨ₀d := h₀.1
  have hΨ₀i := h₀.2.1
  have hΨd := h.1
  have hΨi := h.2.1
  have hΨe := h.2.2.1
  have hD₀sub : D₀ ⊆ {ξ : ℂ | ξ.re < -R₀} := fun η hη => by
    simp only [hD₀, mem_ofPred_eq] at hη ⊢; linarith
  have hΨ₀dD : DifferentiableOn ℂ Ψ₀ D₀ := hΨ₀d.mono hD₀sub
  have hΨ₀iD : InjOn Ψ₀ D₀ := hΨ₀i.mono hD₀sub
  set V : Set ℂ := {ξ : ℂ | ξ.re < -A ∧ Ψ ξ ∈ Ψ₀ '' D₀} with hV
  set T : ℂ → ℂ := fun ξ => invFunOn Ψ₀ D₀ (Ψ ξ) with hT
  have hTV : ∀ ξ ∈ V, T ξ ∈ D₀ ∧ Ψ₀ (T ξ) = Ψ ξ := fun ξ hξ =>
    ⟨invFunOn_mem hξ.2, invFunOn_eq hξ.2⟩
  have hTuniq : ∀ ξ ∈ V, ∀ η ∈ D₀, Ψ₀ η = Ψ ξ → T ξ = η := fun ξ hξ η hη he =>
    hΨ₀iD (hTV ξ hξ).1 hη ((hTV ξ hξ).2.trans he.symm)
  -- `V` is open
  have hVo : IsOpen V := by
    have himg : IsOpen (Ψ₀ '' D₀) := isOpen_image_of_injOn hD₀o hΨ₀dD hΨ₀iD
    have hc : ContinuousOn Ψ {ξ : ℂ | ξ.re < -A} :=
      (hΨd.mono fun ξ hξ => by simp only [mem_ofPred_eq] at hξ ⊢; linarith).continuousOn
    exact hc.isOpen_inter_preimage (isOpen_lt continuous_re continuous_const) himg
  -- the left translation preserves `V`, and `T` commutes with it
  have hVstep : ∀ ξ ∈ V, ξ - 1 ∈ V ∧ T (ξ - 1) = T ξ - 1 := by
    intro ξ hξ
    obtain ⟨hTD, hTe⟩ := hTV ξ hξ
    have hre : (ξ - 1).re < -A := by simp only [sub_re, one_re]; linarith [hξ.1]
    have hre' : (T ξ - 1).re < -A₀ := by
      simp only [sub_re, one_re]; simp only [hD₀, mem_ofPred_eq] at hTD; linarith
    have h1 : (Tantibar c)^[10] (Ψ (ξ - 1)) = Ψ ξ := by
      rw [rep_step h (by linarith), sub_add_cancel]
    have h2 : (Tantibar c)^[10] (Ψ₀ (T ξ - 1)) = Ψ₀ (T ξ) := by
      rw [rep_step h₀ (by linarith), sub_add_cancel]
    have hd1' : dist (Ψ (ξ - 1)) z < ε' := hL _ (by linarith)
    have hd2' : dist (Ψ₀ (T ξ - 1)) z < ε' := hL₀ _ (by linarith)
    have heq : Ψ (ξ - 1) = Ψ₀ (T ξ - 1) := hinj _ _ hd1' hd2' (by rw [h1, h2, hTe])
    have hmem : ξ - 1 ∈ V := ⟨hre, T ξ - 1, hre', heq.symm⟩
    exact ⟨hmem, hTuniq _ hmem _ hre' heq.symm⟩
  have hVsteps : ∀ ξ ∈ V, ∀ k : ℕ, ξ - k ∈ V := by
    intro ξ hξ k
    induction k with
    | zero => simpa using hξ
    | succ k ih =>
      have := (hVstep _ ih).1
      rwa [show ξ - (k : ℂ) - 1 = ξ - ((k + 1 : ℕ) : ℂ) by push_cast; ring] at this
  -- every far point has a left translate in `V`
  have hreach : ∀ ξ : ℂ, ξ.re < -A → ∃ n : ℕ, ξ - n ∈ V := by
    intro ξ hξ
    have hs : ∀ n : ℕ, (Tantibar c)^[10] (Ψ (ξ - (n + 1 : ℕ))) = Ψ (ξ - n) := by
      intro n
      rw [rep_step h (by simp only [sub_re, natCast_re]; push_cast; linarith)]
      congr 1
      push_cast
      ring
    have hne : ∀ n : ℕ, Ψ (ξ - n) ≠ z := fun n =>
      rep_ne hz5 h (by simp only [sub_re, natCast_re]; linarith [
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    obtain ⟨n, η, hη, he⟩ := (habs (fun n => Ψ (ξ - n)) hs
      (rep_backward_tendsto h ξ) hne A₀).exists
    refine ⟨n, ?_, η, hη, he⟩
    simp only [sub_re, natCast_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- the orbit continuation of `-T` along `ξ ↦ ξ - 1`
  set Fm : ℂ → ℂ := fun w => w - 1 with hFm
  set φ' : ℂ → ℂ := fun ξ => -(T ξ) with hφ'
  have hFmd : Differentiable ℂ Fm := differentiable_id.sub_const 1
  have hmV : MapsTo Fm V V := fun ξ hξ => (hVstep ξ hξ).1
  have heV : ∀ ξ ∈ V, φ' (Fm ξ) = φ' ξ + 1 := by
    intro ξ hξ
    simp only [hφ', hFm, (hVstep ξ hξ).2]
    ring
  have hφ'd : DifferentiableOn ℂ φ' V := by
    intro ξ hξ
    obtain ⟨hTD, hTe⟩ := hTV ξ hξ
    have hA1 : AnalyticAt ℂ (invFunOn Ψ₀ D₀) (Ψ ξ) := by
      rw [← hTe]
      exact analyticAt_invFunOn hD₀o hΨ₀dD hΨ₀iD hTD
    have hΨξ : DifferentiableAt ℂ Ψ ξ :=
      hΨd.differentiableAt ((isOpen_lt continuous_re continuous_const).mem_nhds
        (show ξ.re < -R by linarith [hξ.1]))
    exact ((hA1.differentiableAt.comp ξ hΨξ).neg).differentiableWithinAt
  have hφ'i : InjOn φ' V := by
    intro ξ1 h1 ξ2 h2 he
    have he' : T ξ1 = T ξ2 := neg_inj.mp he
    have := congrArg Ψ₀ he'
    rw [(hTV ξ1 h1).2, (hTV ξ2 h2).2] at this
    exact hΨi (show ξ1.re < -R by linarith [h1.1]) (show ξ2.re < -R by linarith [h2.1]) this
  set H : Set ℂ := {ξ : ℂ | ξ.re < -A} with hH
  have hHa : ∀ ξ ∈ H, ∃ n : ℕ, Fm^[n] ξ ∈ V := by
    intro ξ hξ
    obtain ⟨n, hn⟩ := hreach ξ hξ
    exact ⟨n, by rw [hFm, iterate_sub_one]; exact hn⟩
  have hmH : MapsTo Fm H H := by
    intro ξ hξ
    simp only [hH, hFm, mem_ofPred_eq, sub_re, one_re] at hξ ⊢
    linarith
  set O := orbitCoordinate Fm φ' V with hO
  have hOa : ∀ ξ ∈ H, AnalyticAt ℂ O ξ := fun ξ hξ =>
    orbitCoordinate_analytic hFmd hVo hφ'd hmV heV (hHa ξ hξ)
  have hOi : InjOn O H :=
    orbitCoordinate_injOn (Φ := fun ξ => -ξ) hmV heV hφ'i hmH
      (fun ξ _ => by simp only [hFm]; ring) (fun ξ1 _ ξ2 _ he => neg_inj.mp he) hHa
  have hOs : ∀ ξ ∈ H, O (ξ - 1) = O ξ + 1 := fun ξ hξ =>
    orbitCoordinate_step hmV heV (hHa ξ hξ)
  -- transfer to a right half-plane and use `halfplane_translation`
  set t : ℂ → ℂ := fun w => O (-w) with htdef
  have hnegH : ∀ w : ℂ, A < w.re → -w ∈ H := by
    intro w hw
    simp only [hH, mem_ofPred_eq, neg_re]
    linarith
  have htd : DifferentiableOn ℂ t {w : ℂ | A < w.re} := by
    intro w hw
    exact ((hOa _ (hnegH w hw)).differentiableAt.comp w differentiableAt_id.neg).differentiableWithinAt
  have hti : InjOn t {w : ℂ | A < w.re} := by
    intro w1 h1 w2 h2 he
    exact neg_inj.mp (hOi (hnegH w1 h1) (hnegH w2 h2) he)
  have hts : ∀ w : ℂ, A < w.re → t (w + 1) = t w + 1 := by
    intro w hw
    simp only [htdef]
    rw [show -(w + 1) = -w - 1 by ring]
    exact hOs _ (hnegH w hw)
  obtain ⟨b', hb'⟩ := halfplane_translation htd hti hts
  -- so `T ξ = ξ - b'` on `V`
  have hTform : ∀ ξ ∈ V, T ξ = ξ - b' := by
    intro ξ hξ
    have h1 := hb' (-ξ) (by simp only [neg_re]; linarith [hξ.1])
    simp only [htdef, neg_neg] at h1
    have h2 : O ξ = φ' ξ := orbitCoordinate_of_mem hmV heV hξ
    rw [h2] at h1
    simp only [hφ'] at h1
    linear_combination -h1
  -- the translation is real
  have hreal : b'.im = 0 := by
    obtain ⟨n1, hn1⟩ := hreach (((-A - 1 : ℝ)) : ℂ) (by simp)
    obtain ⟨n2, hn2⟩ := hreach ((((-A - 1 : ℝ)) : ℂ) + 1 / 2) (by
      simp only [add_re, ofReal_re, div_ofNat_re, one_re]; linarith)
    set ξ : ℂ := (((-A - 1 : ℝ)) : ℂ) - ((n1 + n2 : ℕ) : ℂ) with hξdef
    have hξV : ξ ∈ V := by
      have := hVsteps _ hn1 n2
      rwa [show (((-A - 1 : ℝ)) : ℂ) - (n1 : ℂ) - (n2 : ℂ) = ξ by rw [hξdef]; push_cast; ring]
        at this
    have hξV' : ξ + 1 / 2 ∈ V := by
      have := hVsteps _ hn2 n1
      rwa [show (((-A - 1 : ℝ)) : ℂ) + 1 / 2 - (n2 : ℂ) - (n1 : ℂ) = ξ + 1 / 2 by
        rw [hξdef]; push_cast; ring] at this
    have hξim : ξ.im = 0 := by simp [hξdef]
    have hconjξ : conj ξ = ξ := by
      apply Complex.ext <;> simp [hξim]
    -- `g (Ψ ξ)` computed in two ways
    have he1 : (Tantibar c)^[5] (Ψ ξ) = Ψ (ξ + 1 / 2) := by
      rw [hΨe ξ (by linarith [hξV.1]), hconjξ]
    have hT1 := hTV ξ hξV
    have hT2 := hTV _ hξV'
    rw [hTform ξ hξV] at hT1
    rw [hTform _ hξV'] at hT2
    have hTD1 : (ξ - b').re < -A₀ := hT1.1
    have he2 : (Tantibar c)^[5] (Ψ₀ (ξ - b')) = Ψ₀ (conj (ξ - b') + 1 / 2) :=
      h₀.2.2.1 _ (by linarith)
    rw [hT1.2, he1, ← hT2.2] at he2
    have hmem1 : ξ + 1 / 2 - b' ∈ {ξ : ℂ | ξ.re < -R₀} := by
      have := hT2.1; simp only [hD₀, mem_ofPred_eq] at this
      change (ξ + 1 / 2 - b').re < -R₀; linarith
    have hmem2 : conj (ξ - b') + 1 / 2 ∈ {ξ : ℂ | ξ.re < -R₀} := by
      change (conj (ξ - b') + 1 / 2).re < -R₀
      simp only [add_re, conj_re, div_ofNat_re, one_re]
      linarith
    have := hΨ₀i hmem1 hmem2 he2
    have him := congrArg Complex.im this
    simp only [sub_im, add_im, conj_im, div_ofNat_im, one_im, hξim] at him
    linarith
  -- extend from `V` to a whole far half-plane by pushing forward
  set b : ℝ := -b'.re with hbdef
  have hbb : (b : ℂ) = -b' := by
    apply Complex.ext <;> simp [hbdef, hreal]
  refine ⟨b, max A (A₀ + |b|) + 3, fun ξ hξ => ?_⟩
  have hM1 := le_max_left A (A₀ + |b|)
  have hM2 := le_max_right A (A₀ + |b|)
  have hξA : ξ.re < -A := by linarith
  obtain ⟨n, hn⟩ := hreach ξ hξA
  have key : ∀ j : ℕ, j ≤ n → Ψ (ξ - n + j) = Ψ₀ (ξ - n + j + b) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have h1 := hTV _ hn
      rw [hTform _ hn] at h1
      rw [← h1.2, hbb]
      ring_nf
    | succ j ih =>
      have ih' := ih (by omega)
      have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have hre1 : (ξ - n + j).re < -R - 2 := by
        simp only [add_re, sub_re, natCast_re]; linarith [hLR, hM1]
      have hre2 : (ξ - n + j + b).re < -R₀ - 2 := by
        simp only [add_re, sub_re, natCast_re, ofReal_re]
        linarith [le_abs_self b, hL₀R, hM2]
      have h1 := rep_step h hre1
      have h2 := rep_step h₀ hre2
      push_cast
      rw [show ξ - n + (j + 1) = ξ - n + j + 1 by ring, ← h1, ih', h2]
      ring_nf
  have := key n le_rfl
  simpa only [sub_add_cancel] using this

end Submission.Obl.periodic_access_height_normalization
