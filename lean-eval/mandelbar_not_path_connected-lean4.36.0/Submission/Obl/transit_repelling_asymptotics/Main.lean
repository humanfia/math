import Submission.Port.RealIrreducible
import Submission.Obl.transit_repelling_asymptotics.Orbit
import Submission.Obl.transit_repelling_asymptotics.LocalInverse

/-!
# Assembly

With `v = -kap q z w` (so `u w = -v`), the out-region is `1 + |Im v| < Re v` and
`ψo w = -(v + β log v)`. The Fatou coordinate `φ` of the local inverse `Gr` satisfies
`φ v = v + β log v + C₁ + o(1)` in that sector (`fatou_package`, with `bcoef e = -β` from
`repelling_setup`), and the supplied `Ψ` is matched with it by `orbit_matching`:
`-kap q z (Ψ ξ) = v` whenever `v ∈ P` and `φ v = -ξ + b₁`. Hence `Co = b₁ - C₁`.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_repelling_asymptotics

open Submission.Obl.normalized_fatou_coordinates_five

/-- `Re (v + β log v) ≤ Re v + |β| (log (2 Re v) + π)` in the sector `1 + |Im v| < Re v`. -/
theorem re_add_mul_log_le {v β : ℂ} (hv : 1 + |v.im| < v.re) :
    (v + β * log v).re ≤ v.re + ‖β‖ * (Real.log (2 * v.re) + Real.pi) := by
  have hre : 1 < v.re := by linarith [abs_nonneg v.im]
  have hn1 : 1 ≤ ‖v‖ := le_trans hre.le (Complex.re_le_norm v)
  have hn2 : ‖v‖ ≤ 2 * v.re := by
    have := Complex.norm_le_abs_re_add_abs_im v
    rw [abs_of_pos (by linarith : (0 : ℝ) < v.re)] at this
    linarith
  have hlog : ‖log v‖ ≤ Real.log (2 * v.re) + Real.pi := by
    refine (norm_log_le hn1).trans ?_
    have := Real.log_le_log (by linarith) hn2
    linarith
  have h1 : (β * log v).re ≤ ‖β * log v‖ := Complex.re_le_norm _
  rw [norm_mul] at h1
  have h2 : ‖β‖ * ‖log v‖ ≤ ‖β‖ * (Real.log (2 * v.re) + Real.pi) :=
    mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
  rw [Complex.add_re]
  linarith

theorem main (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ)
    (h_fix : (Tantibar c)^[5] z = z)
    (h_d1 : deriv ((Tantibar c)^[10]) z = 1)
    (h_d2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (q β : ℂ) (u ψo : ℂ → ℂ)
    (hq : q = deriv (deriv ((Tantibar c)^[10])) z / 2)
    (hβ : β = 1 - deriv (deriv (deriv ((Tantibar c)^[10]))) z / (6 * q ^ 2))
    (hu : ∀ w : ℂ, u w = -1 / (q * (w - z)))
    (hψo : ∀ w : ℂ, ψo w = u w - β * log (-u w)) :
    ∃ Co : ℂ, ∀ ε H : ℝ, 0 < ε → 0 < H → ∃ X : ℝ,
      (∀ ξ : ℂ, ξ.re ≤ -X → |ξ.im| ≤ H →
        1 + |(u (Ψ ξ)).im| < -(u (Ψ ξ)).re ∧ ‖ψo (Ψ ξ) - (ξ - Co)‖ < ε) ∧
      ∀ v : ℂ, 1 + |(u v).im| < -(u v).re → (ψo v).re ≤ -X → |(ψo v).im| ≤ H →
        ∃ ξ : ℂ, ξ.re < -R ∧ Ψ ξ = v ∧ ‖ξ - (ψo v + Co)‖ < ε := by
  obtain ⟨Gr, k, e, R2, C2, δ, ha0, hk, hR2, hC2, hδ, hGra, hGrd, hGri, hGrg, hb⟩ :=
    repelling_setup h_fix h_d1 h_d2 hq
  obtain ⟨P, φ, C₁, hPo, hPn, hPm, hPabs, hφd, hφi, hφF, hasym, hloc⟩ :=
    fatou_package hk hR2 hC2 hGra hGrd
  obtain ⟨R₃, b₁, hR₃, hmatch⟩ := orbit_matching ha0 (by linarith : (0 : ℝ) < R2) hδ h_fix hΨd
    hΨi hΨeq hΨt hGri hGrg hPo hPn hPm hPabs hφd hφi hφF
  have hukap : ∀ w, u w = kap q z w := fun w => by rw [hu, kap]
  have hbβ : (bcoef e : ℂ) = -β := by rw [hb, hβ]
  -- `ψo` in the flipped coordinate
  have hψ' : ∀ w, ψo w = -((-kap q z w) - (bcoef e : ℂ) * log (-kap q z w)) := by
    intro w
    rw [hψo, hukap, hbβ]
    ring
  refine ⟨b₁ - C₁, fun ε H hε hH => ?_⟩
  obtain ⟨M, hM⟩ := hasym ε hε
  obtain ⟨X₁, hX₁⟩ := hloc (H + |b₁.im|) M
  set M' := max M 1 with hM'
  set X₂ := M' + ‖β‖ * (Real.log (2 * M') + Real.pi) with hX₂
  set X := max (max (X₁ + ‖b₁‖) (R₃ + 1)) (max X₂ (R₃ + ‖C₁‖ + ε + ‖b₁‖ + 1)) with hX
  have hXa : X₁ + ‖b₁‖ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hXb : R₃ + 1 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hXc : X₂ ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXd : R₃ + ‖C₁‖ + ε + ‖b₁‖ + 1 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb1re : |b₁.re| ≤ ‖b₁‖ := Complex.abs_re_le_norm b₁
  have hC1re : |C₁.re| ≤ ‖C₁‖ := Complex.abs_re_le_norm C₁
  refine ⟨X, ?_, ?_⟩
  · -- (i) points of the box are in the out-region and matched
    intro ξ hξ hξim
    have hη1 : X₁ ≤ (-ξ + b₁).re := by
      rw [Complex.add_re, Complex.neg_re]
      have := (abs_le.mp hb1re).1
      linarith
    have hη2 : |(-ξ + b₁).im| ≤ H + |b₁.im| := by
      rw [Complex.add_im, Complex.neg_im]
      have := abs_add_le (-ξ.im) b₁.im
      rw [abs_neg] at this
      linarith
    obtain ⟨v, hvP, hφv, hvin, hvM⟩ := hX₁ _ hη1 hη2
    have hξR₃ : ξ.re < -R₃ := by linarith
    have hS := hmatch ξ hξR₃ v hvP hφv
    have hu' : u (Ψ ξ) = -v := by
      rw [hukap, ← hS, neg_neg]
    refine ⟨?_, ?_⟩
    · rw [hu', Complex.neg_im, Complex.neg_re, abs_neg, neg_neg]
      exact hvin
    · rw [hψ' (Ψ ξ), hS]
      have hid : -(v - (bcoef e : ℂ) * log v) - (ξ - (b₁ - C₁)) =
          φ v - (v - (bcoef e : ℂ) * log v) - C₁ := by
        rw [hφv]
        ring
      rw [hid]
      exact (hM v hvin hvM).2
  · -- (ii) far points of the out-region are matched
    intro w hw hwre hwim
    set v := -kap q z w with hv
    have hvin : 1 + |v.im| < v.re := by
      rw [hukap] at hw
      rw [hv, Complex.neg_im, Complex.neg_re, abs_neg]
      exact hw
    have hψw : ψo w = -(v - (bcoef e : ℂ) * log v) := hψ' w
    have hre' : X ≤ (v - (bcoef e : ℂ) * log v).re := by
      have : (ψo w).re = -(v - (bcoef e : ℂ) * log v).re := by
        rw [hψw, Complex.neg_re]
      linarith
    have hvM' : M' ≤ v.re := by
      by_contra hcon
      replace hcon : v.re < M' := lt_of_not_ge hcon
      have h1 : v - (bcoef e : ℂ) * log v = v + β * log v := by rw [hbβ]; ring
      have h2 := re_add_mul_log_le (β := β) hvin
      rw [← h1] at h2
      have hre1 : 1 < v.re := by linarith [abs_nonneg v.im]
      have h3 : Real.log (2 * v.re) ≤ Real.log (2 * M') :=
        Real.log_le_log (by linarith) (by linarith)
      have h4 : ‖β‖ * (Real.log (2 * v.re) + Real.pi) ≤ ‖β‖ * (Real.log (2 * M') + Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      linarith
    have hvM : M ≤ v.re := le_trans (le_max_left _ _) hvM'
    obtain ⟨hvP, hlt⟩ := hM v hvin hvM
    set ξ := -φ v + b₁ with hξdef
    have hφre : (v - (bcoef e : ℂ) * log v).re + C₁.re - ε < (φ v).re := by
      have h1 : |(φ v - (v - (bcoef e : ℂ) * log v) - C₁).re| < ε :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
      rw [Complex.sub_re, Complex.sub_re] at h1
      have := (abs_lt.mp h1).1
      linarith
    have hξre : ξ.re < -R₃ := by
      rw [hξdef, Complex.add_re, Complex.neg_re]
      have := (abs_le.mp hC1re).1
      have := (abs_le.mp hb1re).2
      linarith
    have hS := hmatch ξ hξre v hvP (by rw [hξdef]; ring)
    have hΨne : Ψ ξ ≠ z := by
      intro h
      rw [h, kap_self, neg_zero] at hS
      rw [← hS] at hvin
      simp at hvin
      linarith [abs_nonneg (0 : ℝ)]
    have hwne : w ≠ z := by
      intro h
      rw [h, kap_self, neg_zero] at hv
      rw [hv] at hvin
      simp at hvin
      linarith
    refine ⟨ξ, by linarith, ?_, ?_⟩
    · exact kap_injOn ha0 hΨne hwne (neg_inj.mp hS)
    · rw [hψw]
      have hid : ξ - (-(v - (bcoef e : ℂ) * log v) + (b₁ - C₁)) =
          -(φ v - (v - (bcoef e : ℂ) * log v) - C₁) := by
        rw [hξdef]
        ring
      rw [hid, norm_neg]
      exact hlt

end Submission.Obl.transit_repelling_asymptotics
