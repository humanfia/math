import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SegmentRegularDef
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EndpointManifold
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MetricSegmentExistence
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.RealPathLength
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GeodesicInterfaces

/-!
# Minimizing curves from the regularity of metric segments

Step (E) of the insurance proof of o121 inside o083: `MinimizingCurveExists I M` (the frozen
statement of o121 at our `I, M`) follows from `SegmentRegular` (x0270's interface: unit-speed
metric segments are smooth inside, of unit speed, and solve a smooth second order equation in the
chart at their left end). The metric segment is x0300's `exists_unit_metric_segment`; applied to
the reflected segment, `SegmentRegular` gives the data at the right end; `EndpointManifold`
extends past both ends and makes the curve smooth on `ℝ`; unit speed passes to `[0, L]` by
continuity; minimality of initial arcs is x0300's `unit_speed_curve_minimal`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter Function Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- o121's frozen statement from the regularity of unit-speed metric segments. -/
theorem minimizingCurveExists_of_segmentRegular
    (hreg : ∀ g : RiemannianMetric (TangentSpace I : M → Type _),
      ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
      SegmentRegularity.SegmentRegular g) :
    GeodesicInterfaces.MinimizingCurveExists I M := by
  intro h hweak x y hxy
  have hsec : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)) :=
    Submission.SphereFlow.metric_regularity h hweak
  have hcont : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)) :=
    hsec.continuous
  -- the unit-speed metric segment from `x` to `y`
  obtain ⟨L, c, hL, -, hc0, hcL, hseg⟩ := exists_unit_metric_segment h hcont x y hxy
  have hR := hreg h hsec
  -- interior regularity and the left end
  obtain ⟨hcs, hunit, htend0, s₁, hs₁, hs₁L, U, hU, hUt, hU0, Φ, hΦ, y', B, hsrc, hy, hB⟩ :=
    hR c L hL hseg
  obtain ⟨δ₀, hδ₀, γ₀, hγ₀, hγ₀0, hγ₀c⟩ :=
    EndpointODE.extend_curve_left hs₁ htend0 hsrc hU hUt hU0 hΦ hy hB
  -- the right end, through the reflected segment
  set cr : ℝ → M := fun s => c (L - s) with hcrdef
  have hsegr : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
      ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        riemannianEDist I (cr s) (cr t) = ENNReal.ofReal |s - t| := by
    intro s hs t ht
    have := hseg (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [show L - s - (L - t) = -(s - t) by ring, abs_neg] at this
    exact this
  obtain ⟨-, -, htendr, s₂, hs₂, hs₂L, U₂, hU₂, hU₂t, hU₂0, Φ₂, hΦ₂, y₂', B₂, hsrc₂, hy₂,
    hB₂⟩ := hR cr L hL hsegr
  obtain ⟨δ₁, hδ₁, γ₁', hγ₁', hγ₁'0, hγ₁'c⟩ :=
    EndpointODE.extend_curve_left hs₂ htendr hsrc₂ hU₂ hU₂t hU₂0 hΦ₂ hy₂ hB₂
  have hcr0 : cr 0 = c L := by simp only [hcrdef, sub_zero]
  set γ₁ : ℝ → M := fun s => γ₁' (L - s) with hγ₁def
  have hγ₁ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ γ₁ (Ioo (L - s₂) (L + δ₁)) := by
    have hrefl : ContMDiffOn (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
        (fun s : ℝ => L - s) (Ioo (L - s₂) (L + δ₁)) :=
      (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
    exact hγ₁'.comp hrefl (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hγ₁L : γ₁ L = c L := by
    simp only [hγ₁def, sub_self]
    rw [hγ₁'0, hcr0]
  have hγ₁c : EqOn γ₁ c (Ioo (L - s₂) L) := by
    intro s hs
    have hm : L - s ∈ Ioo 0 s₂ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [hγ₁def]
    rw [hγ₁'c hm]
    simp only [hcrdef, sub_sub_cancel]
  -- glue and make smooth on `ℝ`
  obtain ⟨γ, hγ, hγc, hγloc⟩ := EndpointODE.glue_and_clamp hL hcs hδ₀ hs₁ hs₁L hγ₀ hγ₀0 hγ₀c
    hδ₁ (by linarith) (by linarith) hγ₁ hγ₁L hγ₁c
  have hγ1 : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ := hγ.of_le (by exact_mod_cast le_top)
  -- unit speed on `(0, L)`, then on `[0, L]`
  have hunitγ : ∀ s ∈ Ioo 0 L, h.inner (γ s) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1) = 1 := by
    intro s hs
    rw [(hγloc s hs).mfderiv_eq, (hγloc s hs).eq_of_nhds]
    exact hunit s hs
  have hspeed := EndpointODE.unit_speed_Icc_of_Ioo h hcont hγ1 hL hunitγ
  have hγ0 : γ 0 = x := (hγc ⟨le_rfl, hL.le⟩).trans hc0
  have hγL : γ L = y := (hγc ⟨hL.le, le_rfl⟩).trans hcL
  refine ⟨L, γ, hL, hγ, hγ0, hγL, hspeed, ?_⟩
  -- minimality of initial arcs
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨h.inner, hcont, fun _ _ _ => rfl⟩
  have hlen : (pathELength I γ 0 L).toReal = L := by
    rw [pathLength_eq_integral_sqrt h hcont hL.le hγ1.contMDiffOn]
    calc _ = ∫ u in (0 : ℝ)..L, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hL.le] at hu
          simp only
          rw [hspeed u hu, Real.sqrt_one]
      _ = L := by simp
  have hfin : pathELength I γ 0 L ≠ ⊤ := pathELength_ne_top_of_contMDiffOn hL.le hγ1.contMDiffOn
  have hdist : riemannianEDist I (γ 0) (γ L) = ENNReal.ofReal L := by
    rw [hγc ⟨le_rfl, hL.le⟩, hγc ⟨hL.le, le_rfl⟩]
    have := hseg 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩
    rw [zero_sub, abs_neg, abs_of_pos hL] at this
    exact this
  have hmin : pathELength I γ 0 L = riemannianEDist I (γ 0) (γ L) := by
    rw [hdist]
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [hlen]
  intro t ht σ a b hab hσ hσa hσb
  exact unit_speed_curve_minimal h hcont hL.le hγ1 hspeed hmin t ht σ a b hab hσ
    (hσa.trans hγ0.symm) hσb

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
