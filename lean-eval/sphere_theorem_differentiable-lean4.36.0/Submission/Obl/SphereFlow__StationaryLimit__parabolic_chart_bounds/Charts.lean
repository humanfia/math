import Mathlib

/-!
# Smooth chart representatives and compact time slabs

The lemmas in this file use only positive-time smoothness. Their bounds on a
compact time interval can depend on both endpoints; they do not assert the
uniform parabolic estimate needed for the main obligation.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial jets of a jointly smooth function are jointly smooth. -/
theorem contDiffAt_spatialJet {f : ℝ × E → F} {p : ℝ × E}
    (hf : ContDiffAt ℝ ∞ f p) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E =>
      iteratedFDeriv ℝ m (fun z : E => f (q.1, z)) q.2) p := by
  induction m with
  | zero =>
    change ContDiffAt ℝ ∞ (fun q => (continuousMultilinearCurryFin0 ℝ E F).symm (f q)) p
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt.comp p hf
  | succ m ih =>
    have hc : ContDiffAt ℝ ∞
        (fun q : (ℝ × E) × E =>
          iteratedFDeriv ℝ m (fun z : E => f (q.1.1, z)) q.2) (p, p.2) :=
      ih.comp (p, p.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have hd := ContDiffAt.fderiv
      (f := fun (q : ℝ × E) (z : E) => iteratedFDeriv ℝ m (fun y => f (q.1, y)) z)
      (g := fun q : ℝ × E => q.2) (x₀ := p) (n := ∞) (m := ∞)
      hc contDiffAt_snd (by simp)
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm :
        (E →L[ℝ] E [×m]→L[ℝ] F) →L[ℝ] E [×(m + 1)]→L[ℝ] F)

/-- Differentiation in the time variable preserves joint smoothness. -/
theorem contDiffAt_timeDeriv {f : ℝ × E → F} {p : ℝ × E}
    (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => deriv (fun t : ℝ => f (t, q.2)) q.1) p := by
  have hc : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × ℝ => f (q.2, q.1.2)) (p, p.1) :=
    hf.comp (p, p.1) (contDiffAt_snd.prodMk (contDiffAt_fst.snd))
  exact (hc.fderiv (g := fun q : ℝ × E => q.1) contDiffAt_fst
    (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The two families of spatial jets are bounded on every compact subset of an
open region on which the space-time function is smooth. -/
theorem compact_spatialJet_bounds {f : ℝ × E → F} {Ω K : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (m : ℕ) :
    ∃ B : ℝ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ m (fun z : E => f (p.1, z)) p.2‖ ≤ B ∧
      ‖iteratedFDeriv ℝ m
        (fun z : E => deriv (fun t : ℝ => f (t, z)) p.1) p.2‖ ≤ B := by
  have hsm (p : ℝ × E) (hp : p ∈ K) : ContDiffAt ℝ ∞ f p :=
    hf.contDiffAt (hΩ.mem_nhds (hKΩ hp))
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    (fun p hp => (contDiffAt_spatialJet (hsm p hp) m).continuousAt.continuousWithinAt)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (fun p hp => (contDiffAt_spatialJet (contDiffAt_timeDeriv (hsm p hp)) m).continuousAt.continuousWithinAt)
  exact ⟨max B₁ B₂, fun p hp =>
    ⟨(hB₁ p hp).trans (le_max_left _ _), (hB₂ p hp).trans (le_max_right _ _)⟩⟩

end Euclidean

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint smoothness is preserved by passage to any fixed spatial chart. -/
theorem contDiffOn_chart {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1}) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => w p.1 ((extChartAt I x₀).symm p.2))
      (Ioi (0 : ℝ) ×ˢ (extChartAt I x₀).target) := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞
      (fun p : ℝ × E => (extChartAt I x₀).symm p.2)
      (Ioi (0 : ℝ) ×ˢ (extChartAt I x₀).target) :=
    (contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp => hp.2)
  exact (hw.comp ((contDiff_fst.contMDiff.contMDiffOn).prodMk hs)
    (fun _ hp => hp.1)).contDiffOn

/-- One relatively compact coordinate neighbourhood works for every derivative
order and every compact positive-time interval. The bound may depend on the
interval; no equation for `w` is assumed here. -/
theorem compact_timeSlab_chart_bounds [FiniteDimensional ℝ E] [I.Boundaryless]
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1}) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∀ a b : ℝ, 0 < a → ∀ m : ℕ, ∃ B : ℝ,
      ∀ t ∈ Icc a b, ∀ y ∈ U,
        ‖iteratedFDeriv ℝ m (fun z : E => w t ((extChartAt I x₀).symm z))
          (extChartAt I x₀ y)‖ ≤ B ∧
        ‖iteratedFDeriv ℝ m
          (fun z : E => deriv (fun s : ℝ => w s ((extChartAt I x₀).symm z)) t)
          (extChartAt I x₀ y)‖ ≤ B := by
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (extChartAt_target_mem_nhds (I := I) x₀)
  let U : Set M := (extChartAt I x₀) ⁻¹' Metric.closedBall (extChartAt I x₀ x₀) r
  refine ⟨U, ?_, ?_⟩
  · exact (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr)
  · intro a b ha m
    obtain ⟨B, hB⟩ := compact_spatialJet_bounds
      (isOpen_Ioi.prod (isOpen_extChartAt_target x₀)) (contDiffOn_chart hw x₀)
      (isCompact_Icc.prod (isCompact_closedBall (extChartAt I x₀ x₀) r))
      (fun p hp => ⟨ha.trans_le hp.1.1, hrt hp.2⟩) m
    exact ⟨B, fun t ht y hy => hB (t, extChartAt I x₀ y) ⟨ht, hy⟩⟩

end Manifold

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
