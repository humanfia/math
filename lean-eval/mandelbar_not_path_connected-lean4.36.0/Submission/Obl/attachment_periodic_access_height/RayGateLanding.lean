import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.TransitCurve
import Submission.Obl.attachment_periodic_access_height.RayIdentification

/-!
# Rays of open-gate parameters land at the end of the middle strip

Setting at a simple parabolic parameter `c ∈ Mandelbar`: the incoming Fatou coordinate `Φ` on `U`,
the repelling parametrization `Ψ`, a forward transit `τ` (`ForwardTransit`) whose phase becomes real
(`hτ0`, o050), and the single-parameter strip package: a chart `χ` of the strip `{|Im ζ| < h}`
conjugating `F_c` to `ζ ↦ ζ + 1`, extending `Φ⁻¹`, with `χ ζ → P` (a repelling fixed point of `F_c`)
as `Re ζ → -∞`. Let the ray of angle `k / 1023` of `c` have its tail in `Ψ`-coordinates at heights
`|Im| ≤ L < h`.

Then for every open-gate `a ∈ Mandelbar` near `c`, the ray of `a` lands at the fixed point `q(a)` of
`F_a` near `P` (`ray_lands_through_strip`). Proof: the outgoing arc of the ray of `a` is close to that
of `c` (ray continuity), is pulled back through the gate (`transit_curve`) into the strip at heights
`< h` (the phase is almost real), continued to `q(a)` (`strip_tail`), pushed forward again, and
identified with the ray (`ray_tendsto_of_equivariant`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma escaping_of_iterate {a w : ℂ} {m : ℕ} (h : (Tantibar a)^[m] w ∈ Escaping a) :
    w ∈ Escaping a := by
  rintro ⟨B, hB⟩
  apply h
  refine ⟨B, fun n => ?_⟩
  rw [← Function.iterate_add_apply]
  exact hB (n + m)

/-- Points close to the image of a compact set under a chart have chart coordinates close by. -/
lemma inverse_close_of_compact {Ψ Ψi : ℂ → ℂ} {D C : Set ℂ} (hΨDo : IsOpen (Ψ '' D))
    (hΨic : ContinuousOn Ψi (Ψ '' D)) (hleft : ∀ ζ ∈ D, Ψi (Ψ ζ) = ζ)
    (hC : IsCompact C) (hCD : C ⊆ D) (hΨc : ContinuousOn Ψ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ζ ∈ C, ∀ y : ℂ, dist y (Ψ ζ) < η → y ∈ Ψ '' D ∧ ‖Ψi y - ζ‖ < ε := by
  have hK : IsCompact (Ψ '' C) := hC.image_of_continuousOn hΨc
  obtain ⟨η₀, hη₀, hη₀sub⟩ := hK.exists_cthickening_subset_open hΨDo (image_mono hCD)
  have hthc : IsCompact (cthickening η₀ (Ψ '' C)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have huc := hthc.uniformContinuousOn_of_continuous (hΨic.mono hη₀sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₁, hη₁, hη₁c⟩ := huc ε hε
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun ζ hζ y hy => ?_⟩
  have hy₀ : Ψ ζ ∈ Ψ '' C := ⟨ζ, hζ, rfl⟩
  have hyth : y ∈ cthickening η₀ (Ψ '' C) :=
    mem_cthickening_of_dist_le y (Ψ ζ) η₀ _ hy₀ (hy.le.trans (min_le_left _ _))
  refine ⟨hη₀sub hyth, ?_⟩
  have h1 := hη₁c y hyth (Ψ ζ) (self_subset_cthickening _ hy₀)
    (lt_of_lt_of_le hy (min_le_right _ _))
  rwa [hleft ζ (hCD hζ), dist_eq_norm] at h1

theorem ray_lands_through_strip {c P : ℂ} {gate : ℝ → ℂ → Prop} {Φ Ψ : ℂ → ℂ} {U : Set ℂ}
    {R : ℝ} {τ : ℂ → ℂ} {M : ℝ}
    (hUo : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hU5 : MapsTo ((Tantibar c)^[5]) U U)
    (hΦ5 : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2)
    (hcover : ∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨf : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hTT : ForwardTransit c gate Φ Ψ U τ M)
    (hτ0 : ∀ ρ η : ℝ, 0 < ρ → 0 < η → ∀ᶠ a in 𝓝 c, gate ρ a → |(τ a).im| < η)
    (hP : (Tantibar c)^[10] P = P) (hrep : 1 < ‖deriv ((Tantibar c)^[10]) P‖)
    {χ : ℂ → ℂ} {S : Set ℂ} {h : ℝ} (hSo : IsOpen S) (hχd : DifferentiableOn ℂ χ S)
    (hχi : InjOn χ S) (hχF : ∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    (hS : ∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S)
    (hlim : ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| < h → ‖χ ζ - P‖ < ε)
    (hχΦ : ∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h → χ ζ ∈ U ∧ Φ (χ ζ) = ζ)
    (hc : c ∈ Mandelbar) {L : ℝ} (hLh : L < h) (k : ℤ) {ξc : ℝ → ℂ} {s₁ : ℝ}
    (hξc : ContinuousOn ξc (Iic s₁))
    (hray : ∀ s ≤ s₁, (ξc s).re < -R - 2 ∧ ray (bchart c) k s = Ψ (ξc s))
    (hheight : ∀ s ≤ s₁, |(ξc s).im| ≤ L) :
    ∃ r₀ > 0, ∀ ε > 0, ∀ ρ > 0, ∀ᶠ a in 𝓝 c, gate ρ a → a ∈ Mandelbar →
      ∃ q : ℂ, (Tantibar a)^[10] q = q ∧ ‖q - P‖ < ε ∧
        (∀ q' : ℂ, (Tantibar a)^[10] q' = q' → ‖q' - P‖ ≤ r₀ → q' = q) ∧
        Tendsto (ray (bchart a) k) atBot (𝓝 q) := by
  obtain ⟨r₀, hr₀, hstrip⟩ := strip_tail hP hrep hSo hχd hχi hχF hS hlim
  refine ⟨r₀, hr₀, fun ε hε ρ hρ => ?_⟩
  obtain ⟨R₁, hR₁⟩ := hχΦ
  set D : Set ℂ := {ξ : ℂ | ξ.re < -R} with hD
  have hDo : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨Ψi, hΨDo, hΨiD, hΨiΨ, hΨΨi, hΨid⟩ := exists_holomorphic_inverse hDo hΨd hΨi
  have hbc := bchart_bottcher hc
  -- periodicity of the tail at `c`
  have hFΨ : ∀ ξ : ℂ, ξ.re < -R - 2 → (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
    intro ξ hξ
    have e1 := hΨf ξ (by linarith)
    have e2 := hΨf (conj ξ + 1 / 2) (by
      simp only [Complex.add_re, Complex.conj_re]
      norm_num
      linarith)
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, e1, e2]
    congr 1
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  have hper1 : ∀ s ≤ s₁ - 1, ξc (s + 1) = ξc s + 1 := by
    intro s hs
    have h1 := hray s (by linarith)
    have h2 := hray (s + 1) (by linarith)
    apply hΨi (show (ξc (s + 1)).re < -R by linarith [h2.1])
      (show (ξc s + 1).re < -R by simp only [Complex.add_re, Complex.one_re]; linarith [h1.1])
    rw [← h2.2, ← hFΨ _ h1.1, ← h1.2, hbc.ray_ten]
  have hper : ∀ j : ℕ, ∀ s ≤ s₁, ξc (s - j) = ξc s - j := by
    intro j
    induction j with
    | zero => intro s _; simp
    | succ j ih =>
      intro s hs
      have h1 := hper1 (s - (j + 1 : ℕ)) (by push_cast; linarith)
      rw [show s - (j + 1 : ℕ) + 1 = s - j by push_cast; ring, ih s hs] at h1
      push_cast at h1 ⊢
      linear_combination -h1
  -- the base arc is bounded
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := s₁ - 1) (b := s₁)).exists_bound_of_continuousOn
    (hξc.mono fun s hs => hs.2)
  set B₀ : ℝ := max C₀ 0 with hB₀
  have hB₀0 : 0 ≤ B₀ := le_max_right _ _
  have hbase : ∀ s ∈ Icc (s₁ - 1) s₁, ‖ξc s‖ ≤ B₀ := fun s hs => (hC₀ s hs).trans (le_max_left _ _)
  -- constants
  set e : ℝ := min 1 ((h - L) / 8) with he
  have hepos : 0 < e := lt_min one_pos (by linarith)
  have he1 : e ≤ 1 := min_le_left _ _
  have heh : e ≤ (h - L) / 8 := min_le_right _ _
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hheight s₁ le_rfl)
  set H : ℝ := L + 1 with hH
  have hHpos : 0 < H := by linarith
  set B : ℝ := 2 * B₀ + 4 with hB
  obtain ⟨X, hX⟩ := transit_curve hUo hΦd hΦi hU5 hΦ5 hcover hΨd hΨi hΨf hTT
    (show (0 : ℝ) ≤ B by linarith) ρ H e hρ hHpos hepos
  -- the outgoing position
  set m : ℕ := ⌈|X|⌉₊ with hm
  have hmX : |X| ≤ m := Nat.le_ceil _
  set xout : ℝ := -B₀ - m - 1 with hxout
  set xin : ℝ := max X (R₁ + 5) + 1 with hxin
  have hxoutX : xout ≤ -X := by
    have := le_abs_self X; linarith
  have hxinX : X ≤ xin := by have := le_max_left X (R₁ + 5); linarith
  have hxinR : R₁ + 5 < xin := by have := le_max_right X (R₁ + 5); linarith
  set s₀ : ℝ := s₁ - 1 - m with hs₀
  have hs₀s₁ : s₀ + 1 ≤ s₁ := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hs₀]; linarith
  -- the outgoing arc of `c`
  have harc : ∀ t ∈ Icc s₀ (s₀ + 1), xout + 1 ≤ (ξc t).re ∧ (ξc t).re ≤ xout + 2 * B₀ + 1 ∧
      |(ξc t).im| ≤ L := by
    intro t ht
    have ht' : t + m ∈ Icc (s₁ - 1) s₁ := by
      rw [hs₀] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have he1 := hper m (t + m) ht'.2
    rw [add_sub_cancel_right] at he1
    have hb := hbase _ ht'
    have hre := (Complex.abs_re_le_norm _).trans hb
    rw [abs_le] at hre
    refine ⟨?_, ?_, hheight t (by linarith [ht.2])⟩
    · rw [he1]; simp only [Complex.sub_re, Complex.natCast_re]; rw [hxout]; linarith
    · rw [he1]; simp only [Complex.sub_re, Complex.natCast_re]; rw [hxout]; linarith
  -- ray continuity on the outgoing arc
  have hCD : ξc '' Icc s₀ (s₀ + 1) ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    show (ξc t).re < -R
    linarith [(hray t (by linarith [ht.2])).1]
  have hCc : IsCompact (ξc '' Icc s₀ (s₀ + 1)) :=
    isCompact_Icc.image_of_continuousOn (hξc.mono fun t ht => by
      show t ≤ s₁; linarith [ht.2])
  obtain ⟨η, hη, hηc⟩ := inverse_close_of_compact hΨDo hΨid.continuousOn hΨiΨ hCc hCD
    (hΨd.continuousOn.mono hCD) hepos
  have hrc : ∀ᶠ a in 𝓝 c, ∀ t ∈ Icc s₀ (s₀ + 1),
      dist (ray (bchart c) k t) (ray (bchart a) k t) < η :=
    Metric.tendstoUniformlyOn_iff.mp (bchart_ray_tendstoUniformlyOn k hc isCompact_Icc) η hη
  set x₁ : ℝ := xin - 3 with hx₁
  set x₂ : ℝ := xin + B + 2 with hx₂
  set h' : ℝ := L + 3 * e with hh'
  have hh'h : h' < h := by rw [hh']; linarith
  filter_upwards [hrc, hX xin xout hxinX hxoutX, hstrip x₁ x₂ h' hh'h ε hε,
    hτ0 ρ e hρ hepos] with a ha1 ha2 ha3 ha4
  intro hg haM
  have hba := bchart_bottcher haM
  obtain ⟨-, n, hn1, hn2, htc⟩ := ha2 hg
  obtain ⟨q, hFq, hqP, hquniq, hext⟩ := ha3
  have hτa := ha4 hg
  refine ⟨q, hFq, hqP, hquniq, ?_⟩
  -- the outgoing arc of `a` in the coordinate `Ψ`
  have hξa : ∀ t ∈ Icc s₀ (s₀ + 1), ray (bchart a) k t ∈ Ψ '' D ∧
      ‖Ψi (ray (bchart a) k t) - ξc t‖ < e := by
    intro t ht
    have h1 := ha1 t ht
    rw [(hray t (by linarith [ht.2])).2, dist_comm] at h1
    exact hηc (ξc t) ⟨t, ht, rfl⟩ _ h1
  set ξa : ℝ → ℂ := fun t => Ψi (ray (bchart a) k t) with hξadef
  have hξac : ContinuousOn ξa (Icc s₀ (s₀ + 1)) :=
    hΨid.continuousOn.comp (hba.continuous_ray k).continuousOn fun t ht => (hξa t ht).1
  have hξaΨ : ∀ t ∈ Icc s₀ (s₀ + 1), Ψ (ξa t) = ray (bchart a) k t := fun t ht =>
    hΨΨi _ (hξa t ht).1
  have hξawin : ∀ t ∈ Icc s₀ (s₀ + 1), xout + 0 ≤ (ξa t).re ∧ (ξa t).re ≤ xout + B ∧
      |(ξa t).im| ≤ H ∧ |(ξa t).im| ≤ L + e := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := harc t ht
    have hd := (hξa t ht).2
    have hre := (Complex.abs_re_le_norm _).trans hd.le
    have him := (Complex.abs_im_le_norm _).trans hd.le
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    rw [abs_le] at hre
    have him' : |(ξa t).im| ≤ L + e := by
      have := abs_sub_abs_le_abs_sub (ξa t).im (ξc t).im
      linarith
    refine ⟨by linarith, by rw [hB]; linarith, by linarith, him'⟩
  have hs₀I : s₀ ∈ Icc s₀ (s₀ + 1) := ⟨le_rfl, by linarith⟩
  have hs₁I : s₀ + 1 ∈ Icc s₀ (s₀ + 1) := ⟨by linarith, le_rfl⟩
  have hjunc : (Tantibar a)^[10] (Ψ (ξa s₀)) = Ψ (ξa (s₀ + 1)) := by
    rw [hξaΨ s₀ hs₀I, hξaΨ (s₀ + 1) hs₁I, hba.ray_ten]
  obtain ⟨σ, hσc, hσprop, hσjunc⟩ := htc ξa s₀ hξac
    (fun t ht => ⟨(hξawin t ht).1, (hξawin t ht).2.1, (hξawin t ht).2.2.1⟩) hjunc
  -- the incoming arc lies in the strip rectangle
  have hσrect : ∀ t ∈ Icc s₀ (s₀ + 1), σ t ∈ χ '' rect x₁ x₂ h' := by
    intro t ht
    obtain ⟨hσU, hσd, -⟩ := hσprop t ht
    obtain ⟨h1, h2, -, h4⟩ := hξawin t ht
    set u := Φ (σ t) with hu
    have hre := (Complex.abs_re_le_norm _).trans hσd
    have him := (Complex.abs_im_le_norm _).trans hσd
    simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      sub_zero] at hre him
    rw [abs_le] at hre
    have him' : |u.im| ≤ h' := by
      have h5 := abs_sub_abs_le_abs_sub u.im ((ξa t).im - (τ a).im)
      have h6 := abs_sub (ξa t).im (τ a).im
      rw [hh']
      linarith
    have hur : u ∈ rect x₁ x₂ h' := ⟨by rw [hx₁]; linarith, by rw [hx₂]; linarith, him'⟩
    obtain ⟨hχU, hΦχ⟩ := hR₁ u (by rw [hx₁] at hur; linarith [hur.1]) (by linarith)
    refine ⟨u, hur, ?_⟩
    exact hΦi hχU hσU (by rw [hΦχ])
  obtain ⟨ηc, hηcc, hηeq, hηF, hηlim⟩ := hext σ s₀ hσc hσrect hσjunc
  -- push forward by `F_a^n` and identify with the ray
  set Γ : ℝ → ℂ := fun t => (Tantibar a)^[10 * n] (ηc t) with hΓ
  have hdiffn : Differentiable ℂ ((Tantibar a)^[10 * n]) := by
    rw [show 10 * n = 2 * (5 * n) by ring]
    exact differentiable_iterate_two_mul a (5 * n)
  have hcomm : ∀ x, (Tantibar a)^[10 * n] ((Tantibar a)^[10] x) =
      (Tantibar a)^[10] ((Tantibar a)^[10 * n] x) := by
    intro x
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  have hΓc : ContinuousOn Γ (Iic (s₀ + 1)) := hdiffn.continuous.comp_continuousOn hηcc
  have hΓF : ∀ t ≤ s₀ + 1 - 1, (Tantibar a)^[10] (Γ t) = Γ (t + 1) := by
    intro t ht
    simp only [hΓ]
    rw [← hcomm, hηF t (by linarith)]
  have hΓray : ∀ t ∈ Icc (s₀ + 1 - 1) (s₀ + 1), Γ t = ray (bchart a) k t := by
    intro t ht
    rw [add_sub_cancel_right] at ht
    simp only [hΓ]
    rw [hηeq t ht, (hσprop t ht).2.2, hξaΨ t ht]
  have hΓiter : ∀ j : ℕ, ∀ t, t + j ≤ s₀ + 1 →
      (Tantibar a)^[10 * j] (Γ t) = Γ (t + j) := by
    intro j
    induction j with
    | zero => intro t _; simp
    | succ j ih =>
      intro t ht
      push_cast at ht
      rw [show 10 * (j + 1) = 10 + 10 * j by ring, Function.iterate_add_apply,
        ih t (by linarith), hΓF (t + j) (by linarith)]
      push_cast
      ring_nf
  have hΓesc : ∀ t ≤ s₀ + 1, Γ t ∈ Escaping a := by
    intro t ht
    obtain ⟨j, hj⟩ := exists_nat_ge (s₀ - t)
    by_cases hts : s₀ ≤ t
    · rw [hΓray t ⟨by linarith, ht⟩]
      exact hba.ray_mem k t
    · push Not at hts
      set j' : ℕ := ⌈s₀ - t⌉₊ with hj'
      have hj'1 : s₀ - t ≤ j' := Nat.le_ceil _
      have hj'2 : (j' : ℝ) < s₀ - t + 1 := Nat.ceil_lt_add_one (by linarith)
      apply escaping_of_iterate (m := 10 * j')
      rw [hΓiter j' t (by linarith), hΓray (t + j') ⟨by linarith, by linarith⟩]
      exact hba.ray_mem k _
  have hΓlim : Tendsto Γ atBot (𝓝 q) := by
    have hfix : (Tantibar a)^[10 * n] q = q := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hFq n
    have := (hdiffn.continuous.tendsto q).comp hηlim
    rwa [hfix] at this
  exact ray_tendsto_of_equivariant hba k hΓc hΓesc hΓF hΓray hΓlim

end Submission.Obl.attachment_periodic_access_height
