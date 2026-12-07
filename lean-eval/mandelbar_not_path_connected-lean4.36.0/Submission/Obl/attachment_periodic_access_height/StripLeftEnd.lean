import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.StripInverse
import Submission.Obl.attachment_periodic_access_height.StripEnd
import Submission.Obl.attachment_periodic_access_height.HeightAttachment
import Submission.Obl.attachment_periodic_access_height.RayCore
import Submission.Obl.attachment_periodic_access_height.Landing
import Submission.Obl.attachment_periodic_access_height.BottcherGlobal

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The left end of the middle strip

At a simple parabolic parameter, the inverse Fatou coordinate continued along the strip
`{|Im ζ| < h}`, `0 < h ≤ |t|` (`exists_strip_inverse`), converges at the left end to a fixed
point `P` of `F_c = f_c^10`, uniformly on closed substrips (`exists_strip_left_end`; the abstract
convergence is `strip_end`). This gives the single-parameter strip package except the repelling
property of `P` (`IsStripEnd`, `stripPackage_of_repelling`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- `P` is the left end of the strip `{|Im ζ| < h}` of a continuation of `Φ⁻¹`. -/
def IsStripEnd (c : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (h : ℝ) (P : ℂ) : Prop :=
  ∃ (χ : ℂ → ℂ) (S : Set ℂ), IsOpen S ∧ DifferentiableOn ℂ χ S ∧ InjOn χ S ∧
    (∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1)) ∧
    (∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S) ∧
    (∀ h' < h, ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| ≤ h' → ‖χ ζ - P‖ < ε) ∧
    (∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h → χ ζ ∈ U ∧ Φ (χ ζ) = ζ)

theorem stripPackage_of_repelling {c : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} {h : ℝ} {P : ℂ}
    (hend : IsStripEnd c Φ U h P) (hP : (Tantibar c)^[10] P = P)
    (hrep : 1 < ‖deriv ((Tantibar c)^[10]) P‖) : StripPackage c Φ U h := by
  obtain ⟨χ, S, hSo, hχd, hχi, hχF, hS, hlim, hχΦ⟩ := hend
  exact ⟨P, χ, S, hP, hrep, hSo, hχd, hχi, hχF, hS, hlim, hχΦ⟩

/-- Points whose orbit converges are not escaping, hence lie in the escape disc. -/
lemma norm_lt_escR_of_tendsto {c w z : ℂ}
    (hw : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) : ‖w‖ < escR c := by
  by_contra hcon
  push Not at hcon
  apply not_bounded_of_escR_le hcon
  -- the orbit is bounded
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hw) 1 one_pos)
  have hcont : ∀ j : ℕ, Continuous ((Tantibar c)^[j]) := fun j =>
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar j).comp
      (continuous_const.prodMk continuous_id)
  -- iterates after `10 N` stay near the images of the ball around `z`
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ j < 10, ∀ v ∈ closedBall z 1, ‖(Tantibar c)^[j] v‖ ≤ C₁ := by
    have hK : IsCompact (⋃ j ∈ Finset.range 10, (Tantibar c)^[j] '' closedBall z 1) :=
      (Finset.range 10).isCompact_biUnion fun j _ =>
        (isCompact_closedBall z 1).image (hcont j)
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    exact ⟨C, fun j hj v hv => hC _ (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨v, hv, rfl⟩)⟩
  refine ⟨max C₁ (∑ i ∈ Finset.range (10 * N + 10), ‖(Tantibar c)^[i] w‖), fun n => ?_⟩
  by_cases hn : n < 10 * N + 10
  · exact (Finset.single_le_sum (f := fun i => ‖(Tantibar c)^[i] w‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · push Not at hn
    have hdec : n = n % 10 + 10 * (n / 10) := by omega
    have hq : N ≤ n / 10 := by omega
    have h1 := hN (n / 10) hq
    rw [hdec, Function.iterate_add_apply]
    exact (hC₁ (n % 10) (Nat.mod_lt _ (by norm_num)) _
      (mem_closedBall.mpr h1.le)).trans (le_max_left _ _)

theorem exists_strip_left_end {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hD : Data c z)
    (hA : Att c z Φ U) {t₀ : ℝ}
    (ht₀ : ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀)
    {h : ℝ} (hh : 0 < h) (hht : h ≤ |t₀|) :
    ∃ P : ℂ, (Tantibar c)^[10] P = P ∧ IsStripEnd c Φ U h P := by
  obtain ⟨χ, hχd, hχi, hχF, R₁, hR₁⟩ := exists_strip_inverse hD hA ht₀ hh hht
  set S : Set ℂ := {ξ : ℂ | |ξ.im| < h} with hSdef
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hSconv : Convex ℝ S := by
    have e : S = Complex.imLm ⁻¹' Ioo (-h) h := by
      ext ξ
      simp only [hSdef, mem_ofPred_eq, mem_preimage, Complex.imLm_coe, mem_Ioo, abs_lt]
    rw [e]
    exact (convex_Ioo _ _).linear_preimage _
  have hSl : ∀ ζ ∈ S, ζ - 1 ∈ S := fun ζ hζ => by
    show |(ζ - 1).im| < h
    rw [Complex.sub_im, Complex.one_im, sub_zero]; exact hζ
  have hSr : ∀ ζ ∈ S, ζ + 1 ∈ S := fun ζ hζ => by
    show |(ζ + 1).im| < h
    rw [Complex.add_im, Complex.one_im, add_zero]; exact hζ
  have h0S : (0 : ℂ) ∈ S := by show |(0 : ℂ).im| < h; simpa using hh
  -- `χ` is bounded: its orbits converge to `z`
  obtain ⟨-, -, -, hUz, -, -, -, -, -⟩ := hA
  have hχB : MapsTo χ S (closedBall 0 (escR c)) := by
    intro ξ hξ
    have hξ' : |ξ.im| < h := hξ
    rw [mem_closedBall, dist_zero_right]
    apply le_of_lt
    apply norm_lt_escR_of_tendsto (z := z)
    -- `F^n (χ ξ) = χ (ξ + n)` lies in `U` for large `n`
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, R₁ < (ξ + n₀).re := by
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (R₁ - ξ.re)
      exact ⟨n₀, by rw [Complex.add_re, Complex.natCast_re]; linarith⟩
    have hiter : ∀ n : ℕ, (Tantibar c)^[10 * n] (χ ξ) = χ (ξ + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 10 * (n + 1) = 10 + 10 * n by ring, Function.iterate_add_apply, ih,
          hχF _ (by show |(ξ + n).im| < h; simpa using hξ')]
        push_cast
        ring_nf
    have hU : χ (ξ + n₀) ∈ U := (hR₁ _ hn₀ (by simpa using hξ')).1
    have := hUz _ hU
    have hshift : Tendsto (fun n : ℕ => (Tantibar c)^[10 * (n + n₀)] (χ ξ)) atTop (𝓝 z) := by
      refine this.congr (fun n => ?_)
      rw [hiter, show (Tantibar c)^[10 * n] (χ (ξ + n₀)) = χ (ξ + n₀ + n) by
        rw [← hiter n₀]
        rw [← Function.iterate_add_apply, show 10 * n + 10 * n₀ = 10 * (n + n₀) by ring, hiter]
        push_cast
        ring_nf]
      push_cast
      ring_nf
    exact (tendsto_add_atTop_iff_nat n₀).mp hshift
  -- finitely many fixed points
  obtain ⟨b, hb⟩ := exists_bottcher hD
  have hfin := hb.finite_fixed
  have hFc : Continuous ((Tantibar c)^[10]) := (differentiable_iterate_ten c).continuous
  obtain ⟨P, hP, hconv⟩ := strip_end hSo hSconv.isPreconnected hSl hSr h0S hχd hχi hχB hFc
    (fun ζ hζ => hχF ζ hζ) hfin
  refine ⟨P, hP, χ, S, hSo, hχd, hχi, fun ζ hζ _ => hχF ζ hζ, fun ζ hζ => hζ, ?_, R₁, hR₁⟩
  intro h' hh' ε hε
  -- uniform convergence on the closed unit rectangle `[0, 1] × [-h', h']`
  set Q : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re ∧ ζ.re ≤ 1 ∧ |ζ.im| ≤ h'} with hQ
  have hQc : IsCompact Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.and (isClosed_le continuous_const Complex.continuous_re)
      apply IsClosed.and (isClosed_le Complex.continuous_re continuous_const)
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 + |h'|, fun ζ hζ => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      obtain ⟨h1, h2, h3⟩ := hζ
      calc ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
        _ ≤ 1 + |h'| := by
          rw [abs_of_nonneg h1]
          linarith [le_abs_self h']
  have hQS : Q ⊆ S := fun ζ hζ => lt_of_le_of_lt hζ.2.2 hh'
  have hunif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hSo).mp hconv) Q hQS hQc
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
  refine ⟨-(K : ℝ), fun ζ hre him => ?_⟩
  -- write `ζ = ζ' - k` with `ζ' ∈ Q`
  set k : ℕ := ⌈-ζ.re⌉₊ with hk
  have hk1 : -ζ.re ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < -ζ.re + 1 := Nat.ceil_lt_add_one (by linarith)
  have hkK : K ≤ k := by
    have : (K : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hζ' : ζ + k ∈ Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.add_re, Complex.natCast_re]; linarith
    · rw [Complex.add_re, Complex.natCast_re]; linarith
    · rw [Complex.add_im, Complex.natCast_im, add_zero]; exact him
  have := hK k hkK (ζ + k) hζ'
  rw [add_sub_cancel_right, dist_comm, dist_eq_norm] at this
  exact this

end Submission.Obl.attachment_periodic_access_height
