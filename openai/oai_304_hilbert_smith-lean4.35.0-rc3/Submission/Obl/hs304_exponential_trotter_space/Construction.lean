import Submission.Obl.hs304_exponential_trotter_space.Basic
import Submission.Obl.hs304_exponential_trotter_space.Algebra
import Submission.Obl.hs304_exponential_trotter_space.Hom

namespace Submission.Obl.hs304_exponential_trotter_space

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]

attribute [local irreducible] trotterLim

theorem GaugeHyp.exists_trotter_addition {l : GroupNorm G} {R C : ℝ} (h : GaugeHyp l R C) :
    ∃ A : Curves G → Curves G → Curves G, TrotterLaw A ∧
      (∀ u v w, A (A u v) w = A u (A v w)) ∧ (∀ v w, A v w = A w v) ∧
      Continuous (fun p : Curves G × Curves G => A p.1 p.2) := by
  have hA1 := trotterCauchyStatement l h.R_pos h.C_nonneg h.comm
  let γ : Curves G → Curves G → ℝ → G := fun v w t => trotterLim (curve v) (curve w) t
  have hc : Continuous (fun z : (Curves G × Curves G) × ℝ => γ z.1.1 z.1.2 z.2) :=
    h.continuous_trotterLim hA1
  have hcvw (v w : Curves G) : Continuous (γ v w) := by
    have hp : Continuous (fun t : ℝ => ((v, w), t)) := continuous_const.prodMk continuous_id
    exact (hc.comp hp).congr (fun _ => rfl)
  have hspeeds (v w : Curves G) : ∃ L : ℝ, SpeedLE l (curve v) L ∧ SpeedLE l (curve w) L := by
    obtain ⟨Lv, hLv, hv⟩ := h.exists_speed v
    obtain ⟨Lw, hLw, hw⟩ := h.exists_speed w
    have hv' : SpeedLE l (curve v) Lv := hv.self_of_nhds
    have hw' : SpeedLE l (curve w) Lw := hw.self_of_nhds
    exact ⟨max Lv Lw, SpeedLE.mono hv' (le_max_left _ _),
      SpeedLE.mono hw' (le_max_right _ _)⟩
  have hγ (v w : Curves G) : OneParam (γ v w) := by
    obtain ⟨L, hv, hw⟩ := hspeeds v w
    exact h.trotterLim_add hA1 (curve_oneParam v) (curve_oneParam w) hv hw (hcvw v w)
  have hlim (v w : Curves G) (t : ℝ) : Tendsto (approximant v w t) atTop (𝓝 (γ v w t)) := by
    obtain ⟨L, hv, hw⟩ := hspeeds v w
    exact (h.tendsto_trotter hA1 (curve_oneParam v) (curve_oneParam w) hv hw t).comp
      (tendsto_add_atTop_nat 1)
  let A : Curves G → Curves G → Curves G := fun v w => ofRealCurve ⟨γ v w, hcvw v w⟩ (hγ v w)
  have hA : TrotterLaw A := by
    intro v w t
    change Tendsto (approximant v w t) atTop (𝓝 (γ v w t))
    exact hlim v w t
  have hAc : Continuous (fun p : Curves G × Curves G => A p.1 p.2) := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    change Continuous (fun z : (Curves G × Curves G) × Multiplicative ℝ =>
      γ z.1.1 z.1.2 (Multiplicative.toAdd z.2))
    have hp : Continuous (fun z : (Curves G × Curves G) × Multiplicative ℝ =>
        (z.1, Multiplicative.toAdd z.2)) := by fun_prop
    exact (hc.comp hp).congr (fun _ => rfl)
  obtain ⟨hassoc, hcomm⟩ := trotter_associative_commutative l h.cont h.R_pos h.one_le_C h.escape h.comm A hA
  exact ⟨A, hA, hassoc, hcomm, hAc⟩

end Submission.Obl.hs304_exponential_trotter_space
