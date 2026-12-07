import Submission.Port.RealIrreducible
import Submission.Obl.marked_parabolic_fatou_reflection.Symmetry
import Submission.Obl.marked_parabolic_fatou_reflection.Setup

-- v4.36 port: noncomputable section
noncomputable section


open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

/-- A sufficiently far-out petal lies in any prescribed neighborhood of infinity. -/
theorem eventually_on_petal {D : ℂ → Prop} (hD : ∀ᶠ u in cocompact ℂ, D u) :
    ∃ S : ℝ, ∀ u ∈ petal S, D u := by
  rw [← Metric.cobounded_eq_cocompact] at hD
  obtain ⟨t, _, ht⟩ := hasBasis_cobounded_norm.eventually_iff.mp hD
  refine ⟨2 * t, fun u hu => ht ?_⟩
  change 2 * t < rho u at hu
  have hb := rho_le_two_mul_norm u
  change t ≤ ‖u‖
  linarith

/-- Quantitative petal and inverse data with the normalized reflection symmetry. -/
structure SymmetricPetal (G B : ℂ → ℂ) (e : ℂ) (R1 : ℝ) (D : ℂ → Prop) where
  R : ℝ
  K : ℝ
  H : ℝ
  χ : ℂ → ℂ
  good : Good G e R1 R K
  property : ∀ u ∈ petal R, D u
  inverse : ∀ ξ : ℂ, H < ξ.re → χ ξ ∈ petal R ∧ phi G e (χ ξ) = ξ
  diff_inverse : DifferentiableOn ℂ χ {ξ : ℂ | H < ξ.re}
  tendsto_inverse : Tendsto χ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | H < ξ.re}) (cocompact ℂ)
  reflection : ∀ u ∈ petal R, phi G e (B u) = conj (phi G e u)
  reflection_mem : ∀ u ∈ petal R, H < (phi G e u).re → B u ∈ petal R

/-- The normalized commuting reflection preserves a half-plane Fatou chart. -/
theorem exists_symmetric_petal {G B : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} {D : ℂ → Prop}
    (hF : FatouHyp G e R1 C)
    (hB : Tendsto (fun u => B u - conj u) (cocompact ℂ) (𝓝 0))
    (hc : ∀ᶠ u in cocompact ℂ, B (G u) = G (B u))
    (hD : ∀ᶠ u in cocompact ℂ, D u) : Nonempty (SymmetricPetal G B e R1 D) := by
  obtain ⟨K, R0, hg⟩ := hF.exists_good
  have hg0 := hg R0 le_rfl
  have hb : ∀ᶠ u in cocompact ℂ, ‖B u - conj u‖ ≤ 1 := by
    exact (hB.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < (1 : ℝ)))).mono fun u hu => hu.le
  obtain ⟨S, hS⟩ := eventually_on_petal (hb.and (hc.and hD))
  let R := max S (max R0 (R0 + 4))
  have hRS : S ≤ R := le_max_left _ _
  have hR0 : R0 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRgap : R0 + 4 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hgR := hg R hR0
  have hdata : ∀ u ∈ petal R, ‖B u - conj u‖ ≤ 1 ∧ B (G u) = G (B u) ∧ D u :=
    fun u hu => hS u (petal_anti hRS hu)
  have hBm : MapsTo B (petal R) (petal R0) := by
    intro u hu
    have hbound := (hdata u hu).1
    have hrho := (abs_le.mp (abs_rho_sub_le (B u) (conj u))).1
    rw [rho_conj] at hrho
    change R < rho u at hu
    change R0 < rho (B u)
    linarith
  have hrefl : ∀ u ∈ petal R, phi G e (B u) = conj (phi G e u) := by
    intro u hu
    apply phi_reflection_of_orbits hg0 (petal_anti hR0 hu) (hBm hu) _ hB
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hv := hgR.iterate_mem hu n
      have hvG := hgR.mapsG hv
      change G (G (B ((Fmap G)^[n] u))) = B (G (G ((Fmap G)^[n] u)))
      rw [← (hdata _ hv).2.1, ← (hdata _ hvG).2.1]
  obtain ⟨χ, H, hχ, hdχ, htχ⟩ := hgR.exists_chi
  have hpres : ∀ u ∈ petal R, H < (phi G e u).re → B u ∈ petal R := by
    intro u hu hheight
    have hξ : H < (conj (phi G e u)).re := by simpa only [conj_re] using hheight
    obtain ⟨hmem, heq⟩ := hχ (conj (phi G e u)) hξ
    have hpoint : B u = χ (conj (phi G e u)) :=
      hg0.phi_injOn (hBm hu) (petal_anti hR0 hmem) ((hrefl u hu).trans heq.symm)
    rwa [hpoint]
  exact ⟨⟨R, K, H, χ, hgR, fun u hu => (hdata u hu).2.2, hχ, hdχ, htχ, hrefl, hpres⟩⟩

namespace SymmetricPetal

variable {G B : ℂ → ℂ} {e : ℂ} {R1 : ℝ} {D : ℂ → Prop}
variable (p : SymmetricPetal G B e R1 D)

def source : Set ℂ := {u | u ∈ petal p.R ∧ p.H < (phi G e u).re}

theorem open_source : IsOpen p.source := by
  exact (Complex.continuous_re.comp_continuousOn p.good.differentiableOn_phi.continuousOn).isOpen_inter_preimage
    (isOpen_petal p.R) isOpen_Ioi

theorem mapsG : MapsTo G p.source p.source := by
  intro u hu
  refine ⟨p.good.mapsG hu.1, ?_⟩
  rw [p.good.phi_G hu.1]
  simp only [add_re, conj_re, div_ofNat_re, one_re]
  linarith [hu.2]

theorem mapsB : MapsTo B p.source p.source := by
  intro u hu
  refine ⟨p.reflection_mem u hu.1 hu.2, ?_⟩
  rw [p.reflection u hu.1, conj_re]
  exact hu.2

theorem inverse_mem {ξ : ℂ} (hξ : p.H < ξ.re) : p.χ ξ ∈ p.source :=
  ⟨(p.inverse ξ hξ).1, by rw [(p.inverse ξ hξ).2]; exact hξ⟩

theorem left_inverse {u : ℂ} (hu : u ∈ p.source) : p.χ (phi G e u) = u := by
  exact p.good.phi_injOn (p.inverse _ hu.2).1 hu.1 (p.inverse _ hu.2).2

theorem source_eq_image : p.source = p.χ '' {ξ : ℂ | p.H < ξ.re} := by
  ext u
  constructor
  · intro hu
    exact ⟨phi G e u, hu.2, p.left_inverse hu⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact p.inverse_mem hξ

theorem connected_source : IsConnected p.source := by
  rw [p.source_eq_image]
  apply IsConnected.image _ _ p.diff_inverse.continuousOn
  refine ⟨⟨((p.H + 1 : ℝ) : ℂ), by simp⟩, ?_⟩
  have hl : IsLinearMap ℝ Complex.re :=
    ⟨fun x y => rfl, fun t x => by simp⟩
  exact (convex_halfSpace_gt hl p.H).isPreconnected

/-- The chart at infinity, before transporting back to the dynamical plane. -/
noncomputable def chart : OpenPartialHomeomorph ℂ ℂ where
  toFun := phi G e
  invFun := p.χ
  source := p.source
  target := {ξ : ℂ | p.H < ξ.re}
  map_source' := fun _ hu => hu.2
  map_target' := fun _ hξ => p.inverse_mem hξ
  left_inv' := fun _ hu => p.left_inverse hu
  right_inv' := fun _ hξ => (p.inverse _ hξ).2
  open_source := p.open_source
  open_target := isOpen_lt continuous_const Complex.continuous_re
  continuousOn_toFun := p.good.differentiableOn_phi.continuousOn.mono fun _ hu => hu.1
  continuousOn_invFun := p.diff_inverse.continuousOn

theorem analytic_chart : AnalyticOnNhd ℂ (fun u => p.chart u) p.chart.source := by
  exact (p.good.differentiableOn_phi.mono fun x (hu : x ∈ p.chart.source) => hu.1).analyticOnNhd p.open_source

theorem analytic_inverse_chart : AnalyticOnNhd ℂ (fun ξ => p.chart.symm ξ) p.chart.target :=
  p.diff_inverse.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

end SymmetricPetal

end Submission.Obl.marked_parabolic_fatou_reflection
