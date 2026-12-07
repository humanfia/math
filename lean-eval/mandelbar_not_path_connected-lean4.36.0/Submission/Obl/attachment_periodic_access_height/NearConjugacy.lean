import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NearTranslation
import Submission.Seed.Mandelbar.Basic
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# Near-conjugacy in the repelling Fatou coordinate

Let `Ψ` be injective holomorphic on `{Re ξ < -R}` with `f_c^5 ∘ Ψ = Ψ ∘ (ξ ↦ ξ̄ + 1/2)`, so that
`F_c ∘ Ψ = Ψ ∘ (· + 1)` for `F = f^10`. For parameters `a` close to `c`, `F_a ∘ Ψ` stays close to
`Ψ ∘ (· + 1)` on compact windows in the coordinate: `F_a (Ψ ξ) = Ψ ξ'` with `ξ' ≈ ξ + 1`
(`repelling_near_conjugacy`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

theorem repelling_near_conjugacy {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨf : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {K : Set ℂ} (hK : IsCompact K) (hKR : ∀ ξ ∈ K, ξ.re < -R - 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∀ ξ ∈ K, ∃ ξ' : ℂ, ξ'.re < -R ∧ (Tantibar a)^[10] (Ψ ξ) = Ψ ξ' ∧
      ‖ξ' - (ξ + 1)‖ < ε := by
  set D : Set ℂ := {ξ : ℂ | ξ.re < -R} with hD
  have hDo : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨Ψi, hΨDo, hΨiD, hΨiΨ, hΨΨi, hΨid⟩ := exists_holomorphic_inverse hDo hΨd hΨi
  -- the exact conjugacy at `c`
  have hconj : ∀ ξ ∈ K, (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
    intro ξ hξ
    have h1 := hKR ξ hξ
    have e1 := hΨf ξ (by linarith)
    have e2 := hΨf (conj ξ + 1 / 2) (by
      simp only [Complex.add_re, Complex.conj_re]
      norm_num
      linarith)
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, e1, e2]
    congr 1
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  -- the image of the shifted window and a thickening inside `Ψ '' D`
  set K₁ : Set ℂ := (fun ξ => ξ + 1) '' K with hK₁
  have hK₁c : IsCompact K₁ := hK.image (continuous_id.add continuous_const)
  have hK₁D : K₁ ⊆ D := by
    rintro _ ⟨ξ, hξ, rfl⟩
    show (ξ + 1).re < -R
    rw [Complex.add_re, Complex.one_re]
    linarith [hKR ξ hξ]
  have hΨK₁c : IsCompact (Ψ '' K₁) := hK₁c.image_of_continuousOn (hΨd.continuousOn.mono hK₁D)
  obtain ⟨η₀, hη₀, hη₀sub⟩ :=
    hΨK₁c.exists_cthickening_subset_open hΨDo (image_mono hK₁D)
  -- uniform continuity of the inverse on the thickening
  have hthc : IsCompact (cthickening η₀ (Ψ '' K₁)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hΨK₁c.isBounded.cthickening
  have huc := hthc.uniformContinuousOn_of_continuous (hΨid.continuousOn.mono hη₀sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₁, hη₁, hη₁c⟩ := huc ε hε
  set η : ℝ := min η₀ η₁ with hη
  have hηpos : 0 < η := lt_min hη₀ hη₁
  -- `F_a` is uniformly close to `F_c` on `Ψ '' K`
  have hΨKc : IsCompact (Ψ '' K) := hK.image_of_continuousOn
    (hΨd.continuousOn.mono fun ξ hξ => show ξ.re < -R by linarith [hKR ξ hξ])
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ, G = fun p => (Tantibar p.1)^[10] p.2 := ⟨_, rfl⟩
  have hcont : Continuous G := by rw [hG]; exact Submission.Seed.Mandelbar.continuous_iterate_tantibar 10
  have hGapp : ∀ a w, G (a, w) = (Tantibar a)^[10] w := fun a w => by rw [hG]
  have hclose : ∀ᶠ a in 𝓝 c, ∀ w ∈ Ψ '' K, dist (G (a, w)) (G (c, w)) < η := by
    apply hΨKc.eventually_forall_of_forall_eventually
    intro w _
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, w), dist (G p) (G (c, w)) < η / 2 :=
      (Metric.tendsto_nhds.mp hcont.continuousAt) _ (half_pos hηpos)
    have hc2 : Continuous (fun p : ℂ × ℂ => G (c, p.2)) :=
      hcont.comp (continuous_const.prodMk continuous_snd)
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, w), dist (G (c, p.2)) (G (c, w)) < η / 2 :=
      (Metric.tendsto_nhds.mp hc2.continuousAt) _ (half_pos hηpos)
    filter_upwards [h1, h2] with p hp1 hp2
    calc dist (G (p.1, p.2)) (G (c, p.2)) ≤ dist (G p) (G (c, w)) + dist (G (c, p.2)) (G (c, w)) :=
          dist_triangle_right _ _ _
      _ < η := by linarith
  filter_upwards [hclose] with a ha
  intro ξ hξ
  have hy₀ : Ψ (ξ + 1) ∈ Ψ '' K₁ := ⟨ξ + 1, ⟨ξ, hξ, rfl⟩, rfl⟩
  set y := (Tantibar a)^[10] (Ψ ξ) with hy
  have hyd : dist y (Ψ (ξ + 1)) < η := by
    have h1 := ha (Ψ ξ) ⟨ξ, hξ, rfl⟩
    rw [hGapp, hGapp, hconj ξ hξ] at h1
    exact h1
  have hyth : y ∈ cthickening η₀ (Ψ '' K₁) :=
    mem_cthickening_of_dist_le y (Ψ (ξ + 1)) η₀ _ hy₀ (hyd.le.trans (min_le_left _ _))
  have hy₀th : Ψ (ξ + 1) ∈ cthickening η₀ (Ψ '' K₁) := self_subset_cthickening _ hy₀
  have hyD := hη₀sub hyth
  refine ⟨Ψi y, hΨiD hyD, (hΨΨi y hyD).symm, ?_⟩
  have h1 := hη₁c y hyth (Ψ (ξ + 1)) hy₀th (lt_of_lt_of_le hyd (min_le_right _ _))
  rw [hΨiΨ (ξ + 1) (hK₁D ⟨ξ, hξ, rfl⟩), dist_eq_norm] at h1
  exact h1

end Submission.Obl.attachment_periodic_access_height
