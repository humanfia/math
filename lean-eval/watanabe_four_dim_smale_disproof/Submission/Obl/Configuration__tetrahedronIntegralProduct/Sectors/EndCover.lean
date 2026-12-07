import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ChartErrors

/-! # Covering the four one-point ends of the clutching cylinder -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open WeightedStokes CylinderSector Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section
variable {p q : SmoothLoop} (H : SmoothFamily p q) {u : Propagator p} {v : Propagator q}

private def familyPosition (z : ℝ × Base × E) : E := interpolatedVertex (H.slice z.1) z.2.1 z.2.2

private theorem smooth_familyPosition : ContDiff ℝ ∞ (familyPosition H) := by
  have hm : ContDiff ℝ ∞ (fun z : ℝ × Base × E ↦ (H.slice z.1).motion (z.2.1.2,z.2.2)) :=
    H.smooth_motion.comp (show ContDiff ℝ ∞ (fun z : ℝ × Base × E ↦ (z.1,z.2.1.2,z.2.2)) by fun_prop)
  unfold familyPosition interpolatedVertex
  fun_prop

private theorem exists_uniform_end_bound (R Rw : ℝ) : ∃ M : ℝ, R ≤ M ∧ Rw < M ∧ 1 ≤ M ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ b ∈ square, ∀ y : E, ‖y‖ ≤ R →
      Real.exp 1 + ‖y‖ ≤ M ∧ 2 * ‖interpolatedVertex (H.slice τ) b y‖ ≤ M := by
  let K := Icc (0 : ℝ) 1 ×ˢ square ×ˢ Metric.closedBall (0:E) R
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (smooth_familyPosition H).continuous.continuousOn
  refine ⟨max (max 1 (Rw+1)) (max (Real.exp 1 + R) (2*B)),?_,?_,?_,?_⟩
  · exact (le_add_of_nonneg_left (Real.exp_pos _).le).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (lt_add_one Rw).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · intro τ hτ b hb y hy
    have hmem : (τ,b,y) ∈ K := ⟨hτ,hb,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy⟩
    exact ⟨(add_le_add (le_refl (Real.exp 1)) hy).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (mul_le_mul_of_nonneg_left (hB (τ,b,y) hmem) (by norm_num : (0:ℝ) ≤ 2)).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩

private abbrev EndIndex (i : Fin 4) :=
  (ℝ × ℝ) × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 3) × {a : Fin 4 // a ≠ i}

private def indexedEnd (i : Fin 4) (j : EndIndex i) : FarSector :=
  ⟨j.1,j.2.1,j.2.2.1,i,j.2.2.2.val,j.2.2.2.prop⟩

/-- Every configuration with a single distant vertex is in an open part
of an end chart. All constants are uniform on the homotopy and square. -/
theorem oneEscape_errors (w : Extension H u v) (R : ℝ) :
    ∃ M ≥ R, ∀ i, Tendsto (fun m ↦ ∫ x in oneEscape R M i, |cutoffError m w.form x|) atTop (𝓝 0) := by
  classical
  obtain ⟨Rw,hw,hext⟩ := w.exterior
  obtain ⟨M,hRM,hwM,hM,hbound⟩ := exists_uniform_end_bound H R Rw
  obtain ⟨charts,hcover⟩ := finite_far_cover
  choose D _ hbox using fun s ↦ exists_chart_box_bound s (R+1)
  refine ⟨M,hRM,?_⟩
  intro i
  let T : Finset (EndIndex i) := charts ×ˢ Finset.univ
  let U (j : EndIndex i) := (indexedEnd i j).decode '' (indexedEnd i j).chartOpen H Rw (D j.1)
  apply SectorCutoffIntegration.tendsto_abs_of_finite_cover T (measurable_oneEscape R M i) U
    (fun j _ ↦ (indexedEnd i j).measurable_image H Rw (D j.1)) _
    (fun m j _ ↦ (error_integrableOn w m).mono_set ((indexedEnd i j).image_subset H Rw (D j.1)))
    (fun j _ ↦ far_error_limit (indexedEnd i j) w hw hext (D j.1))
  apply Eventually.of_forall
  intro x h
  obtain ⟨hx,hfar,hnear⟩ := h
  have hconf : cylinderSpace x ∈ configurations := ⟨closed_base_of_open hx.2.1,hx.2.2⟩
  obtain ⟨s,hs,π,ρ,a,z,hz,he⟩ := hcover R M (cylinderSpace x) i hM hconf hfar.le hnear
  let j : EndIndex i := (s,π,ρ,a)
  let c := indexedEnd i j
  let y := cylinderPack (x 0) z
  have he' : c.toConfiguration z = cylinderSpace x := he
  have hy : c.decode y = x := by
    simp only [y,FarSector.decode,cylinderPack_time,cylinderSpace_pack,he',cylinderPack_eta]
  have hbase : parameter z = parameter (cylinderSpace x) := by
    rw [← he',c.base_eq]
  have hraw (k : Fin 4) : c.raw k y = cartVertices x k := congrArg (fun w ↦ vertex (cylinderSpace w) k) hy
  have hpoint (k : Fin 4) (hk : k ≠ i) : c.sector.point k y = cartVertices x k :=
    (c.nearPoint_eq hk y).symm.trans (hraw k)
  have htrans (k : Fin 4) (hk : k ≠ i) : c.transformed H k y =
      interpolatedVertex (H.slice (x 0)) (parameter (cylinderSpace x)) (cartVertices x k) := by
    change interpolatedVertex (H.slice (x 0)) (parameter (cylinderSpace (cylinderPack (x 0) z))) _ = _
    rw [cylinderSpace_pack,hbase,hpoint k hk]
  refine ⟨j,Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩,y,?_,hy⟩
  change y ∈ c.chartOpen H Rw (D s)
  refine ⟨hbox s hx.1 (hbase.symm ▸ hx.2.1) hz.2,?_,?_⟩
  · rw [hraw]
    exact hwM.trans hfar
  · intro k hk
    rw [hpoint k hk,hraw,htrans k hk]
    have hb := hbound (x 0) ⟨hx.1.1.le,hx.1.2.le⟩ _ (closed_base_of_open hx.2.1) _ (hnear k hk)
    exact ⟨hb.1.trans_lt hfar,hb.2.trans_lt hfar⟩

/-- Stokes comparison for the given two endpoint propagators. -/
theorem cylinder_integrals_equal (w : Extension H u v) : u.integral = v.integral :=
  cylinderStokes_of_one_escape w (fun R _ ↦ oneEscape_errors H w R)

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
