-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/IsotopyOrientation.lean, DifferentialGeometry/Topology/Manifold/BallChartSupportedIsotopy.lean, DifferentialGeometry/Topology/Manifold/BallChartSupportedTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.Manifold.ManifoldIsotopyExtension
import Submission.DG.Topology.Manifold.EmbeddedBallStraightening
import Submission.DG.Topology.ThreeManifold.ConnectedSum.BallChartTransitionDet
import Submission.DG.Topology.Manifold.SupportedPointMotion
import Submission.DG.Topology.ClosedBallComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/IsotopyOrientation.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem pos_of_continuous_ne_zero_of_pos_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hne : ∀ t, f t ≠ 0) (h0 : 0 < f 0) : ∀ t, 0 < f t := by
  intro t
  rcases le_total (0 : ℝ) t with ht | ht
  · by_contra hcon
    have hneg : f t < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne t)
    have hsub := intermediate_value_Icc' (f := f) ht hf.continuousOn
    have hmem : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨le_of_lt hneg, le_of_lt h0⟩
    obtain ⟨c, -, hc⟩ := hsub hmem
    exact hne c hc
  · by_contra hcon
    have hneg : f t < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne t)
    have hsub := intermediate_value_Icc (f := f) ht hf.continuousOn
    have hmem : (0 : ℝ) ∈ Icc (f t) (f 0) := ⟨le_of_lt hneg, le_of_lt h0⟩
    obtain ⟨c, -, hc⟩ := hsub hmem
    exact hne c hc

private theorem orientation_map_coordinates_comp {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (R : Diffeomorph ThreeModel ThreeModel U U ∞)
    (x₀ : U) (T : TangentSpace ThreeModel x₀ ≃ₗ[ℝ] ThreeSpace)
    (T' : TangentSpace ThreeModel (R x₀) ≃ₗ[ℝ] ThreeSpace) (q : Orientation ℝ ThreeSpace (Fin 3))
    (hq : Orientation.map (Fin 3) T (o.orientation x₀) = q) :
    Orientation.map (Fin 3)
        ((T.symm.trans (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans T') q =
      Orientation.map (Fin 3) T'
        (Orientation.map (Fin 3) (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv
          (o.orientation x₀)) := by
  have hsymm : Orientation.map (Fin 3) T.symm (Orientation.map (Fin 3) T (o.orientation x₀)) =
      o.orientation x₀ := by
    rw [← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  rw [← hq]
  calc Orientation.map (Fin 3)
        ((T.symm.trans (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans T')
        (Orientation.map (Fin 3) T (o.orientation x₀))
      = Orientation.map (Fin 3) T' (Orientation.map (Fin 3)
          (T.symm.trans (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv)
          (Orientation.map (Fin 3) T (o.orientation x₀))) :=
        (DifferentialGeometry.VectorBundle.map_orientation_trans_between
          (T.symm.trans (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv) T'
          (Orientation.map (Fin 3) T (o.orientation x₀))).symm
    _ = Orientation.map (Fin 3) T'
          (Orientation.map (Fin 3) (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv
            (o.orientation x₀)) := by
        congr 1
        rw [← DifferentialGeometry.VectorBundle.map_orientation_trans_between T.symm
          (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv
          (Orientation.map (Fin 3) T (o.orientation x₀)), hsymm]

private theorem preservesOrientation_iff_det_pos {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [PreconnectedSpace U]
    {o : ManifoldOrientation ThreeModel U 3} (R : Diffeomorph ThreeModel ThreeModel U U ∞)
    (x₀ : U) (T : TangentSpace ThreeModel x₀ ≃ₗ[ℝ] ThreeSpace)
    (T' : TangentSpace ThreeModel (R x₀) ≃ₗ[ℝ] ThreeSpace) (q : Orientation ℝ ThreeSpace (Fin 3))
    (hq : Orientation.map (Fin 3) T (o.orientation x₀) = q)
    (hq' : Orientation.map (Fin 3) T' (o.orientation (R x₀)) = q) :
    (R.preservesOrientation o o ↔ 0 < LinearMap.det ((T.symm.trans
      (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans T').toLinearMap) := by
  constructor
  · intro hpres
    have hkey := (Diffeomorph.preservesOrientation_iff_eq_at R o o x₀).mp hpres
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ThreeSpace := by simp
    have hmap : Orientation.map (Fin 3)
        ((T.symm.trans (R.mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans T')
        q = q := by
      rw [orientation_map_coordinates_comp R x₀ T T' q hq, hkey, hq']
    exact (Orientation.map_eq_iff_det_pos q _ hcard).mp hmap
  · intro hdet
    refine (Diffeomorph.preservesOrientation_iff_eq_at R o o x₀).mpr ?_
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ThreeSpace := by simp
    have hmap := (Orientation.map_eq_iff_det_pos q _ hcard).2 hdet
    rw [orientation_map_coordinates_comp R x₀ T T' q hq] at hmap
    exact (Orientation.map (Fin 3) T').injective (hmap.trans hq'.symm)

private theorem eventually_preservesOrientation_iff {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [PreconnectedSpace U]
    {o : ManifoldOrientation ThreeModel U 3} {J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞}
    (hJc : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2))
    (t₀ : ℝ) (x₀ : U) :
    ∀ᶠ t in 𝓝 t₀,
      ((J t).preservesOrientation o o ↔ (J t₀).preservesOrientation o o) := by
  classical
  let R : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞ := fun t => (J t).trans (J t₀).symm
  have hR0 : R t₀ = Diffeomorph.refl ThreeModel U ∞ := by simp [R]
  have hR0val : R t₀ x₀ = x₀ := by rw [hR0]; rfl
  have hRapply : ∀ t : ℝ, ∀ x : U, R t x = (J t₀).symm (J t x) := by
    intro t x
    change ((J t).trans (J t₀).symm) x = (J t₀).symm (J t x)
    rfl
  have hRc : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => R q.1 q.2) := by
    have hfun : (fun q : ℝ × U => R q.1 q.2) =
        fun q : ℝ × U => (J t₀).symm (J q.1 q.2) := by
      funext q
      exact hRapply q.1 q.2
    rw [hfun]
    exact ((J t₀).symm.contMDiff).comp hJc
  have hRcont : ContinuousAt (fun t : ℝ => R t x₀) t₀ :=
    hRc.continuous.continuousAt.comp (f := fun t : ℝ => (t, x₀)) (continuousAt_id.prodMk continuousAt_const)
  have hx₀mem : x₀ ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source ThreeSpace x₀
  obtain ⟨V, hVopen, hxV, hVsub, hVconst⟩ := o.locally_constant x₀ x₀ hx₀mem
  have hVev : ∀ᶠ t in 𝓝 t₀, R t x₀ ∈ V :=
    hRcont.preimage_mem_nhds (hVopen.mem_nhds (by rw [hR0val]; exact hxV))
  have hsrcev : ∀ᶠ t in 𝓝 t₀,
      R t x₀ ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet :=
    hRcont.preimage_mem_nhds
      ((Trivialization.open_baseSet _).mem_nhds (by rw [hR0val]; exact hx₀mem))
  let A : ℝ → ThreeSpace →L[ℝ] ThreeSpace := fun t => inTangentCoordinates ThreeModel ThreeModel
    (fun _ : ℝ => x₀) (fun t : ℝ => R t x₀) (fun t : ℝ => mfderiv ThreeModel ThreeModel (R t) x₀)
    t₀ t
  have hAcont : ContinuousAt A t₀ :=
    (ContMDiffAt.mfderiv (I := ThreeModel) (I' := ThreeModel) (J := 𝓘(ℝ, ℝ))
      (f := fun t : ℝ => (R t : U → U)) (g := fun _ : ℝ => x₀) (x₀ := t₀) (n := ∞) (m := 0)
      hRc.contMDiffAt contMDiffAt_const (by simp)).continuousAt
  have hAeq (t : ℝ)
      (hsrc : R t x₀ ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet) :
      (((DifferentialGeometry.tangentChartEquiv ThreeModel U x₀ x₀ hx₀mem).symm.trans
        ((R t).mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans
        (DifferentialGeometry.tangentChartEquiv ThreeModel U x₀ (R t x₀) hsrc)).toLinearMap
      = (A t : ThreeSpace →ₗ[ℝ] ThreeSpace) := by
    have h := ContinuousLinearMap.inCoordinates_eq (F := ThreeSpace) (E := TangentSpace ThreeModel)
      (F' := ThreeSpace) (E' := TangentSpace ThreeModel) (x₀ := x₀) (x := x₀)
      (y₀ := x₀) (y := R t x₀) (ϕ := mfderiv ThreeModel ThreeModel (R t) x₀) hx₀mem hsrc
    have hA : A t = ContinuousLinearMap.inCoordinates ThreeSpace (TangentSpace ThreeModel)
        ThreeSpace (TangentSpace ThreeModel) x₀ x₀ x₀ (R t x₀)
        (mfderiv ThreeModel ThreeModel (R t) x₀) := by
      change inTangentCoordinates ThreeModel ThreeModel (fun _ : ℝ => x₀) (fun t : ℝ => R t x₀)
        (fun t : ℝ => mfderiv ThreeModel ThreeModel (R t) x₀) t₀ t = _
      simp only [inTangentCoordinates]
      rw [hR0val]
    apply LinearMap.ext
    intro v
    rw [hA, h]
    rfl
  have key (t : ℝ)
      (hsrc : R t x₀ ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet)
      (hVt : R t x₀ ∈ V) :
      ((R t).preservesOrientation o o ↔ 0 < LinearMap.det
        ((((DifferentialGeometry.tangentChartEquiv ThreeModel U x₀ x₀ hx₀mem).symm.trans
          ((R t).mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans
          (DifferentialGeometry.tangentChartEquiv ThreeModel U x₀ (R t x₀) hsrc)).toLinearMap)) :=
    preservesOrientation_iff_det_pos (R t) x₀ _ _ _ rfl (hVconst (R t x₀) hVt)
  have hdetcont : ContinuousAt (fun t : ℝ => LinearMap.det
      ((A t : ThreeSpace →L[ℝ] ThreeSpace) : ThreeSpace →ₗ[ℝ] ThreeSpace)) t₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hAcont
  have hsrc₀ : R t₀ x₀ ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet := by
    rw [hR0val]
    exact hx₀mem
  have hpres₀ : (R t₀).preservesOrientation o o := by
    rw [hR0]
    exact Diffeomorph.preservesOrientation_refl o
  have hdetpos₀ : 0 < LinearMap.det ((A t₀ : ThreeSpace →L[ℝ] ThreeSpace) :
      ThreeSpace →ₗ[ℝ] ThreeSpace) := by
    have h := (key t₀ hsrc₀ hVev.self_of_nhds).mp hpres₀
    rwa [hAeq t₀ hsrc₀] at h
  have hpdev : ∀ᶠ t in 𝓝 t₀, 0 < LinearMap.det
      ((A t : ThreeSpace →L[ℝ] ThreeSpace) : ThreeSpace →ₗ[ℝ] ThreeSpace) :=
    hdetcont.eventually (isOpen_Ioi.mem_nhds hdetpos₀)
  have hRpres : ∀ᶠ t in 𝓝 t₀, (R t).preservesOrientation o o := by
    filter_upwards [hpdev, hsrcev, hVev] with t hpos hsrc hVt
    have hpos' : 0 < LinearMap.det
        ((((DifferentialGeometry.tangentChartEquiv ThreeModel U x₀ x₀ hx₀mem).symm.trans
          ((R t).mfderivToContinuousLinearEquiv (by simp) x₀).toLinearEquiv).trans
          (DifferentialGeometry.tangentChartEquiv ThreeModel U x₀ (R t x₀) hsrc)).toLinearMap) := by
      rw [← hAeq t hsrc] at hpos
      exact hpos
    exact (key t hsrc hVt).mpr hpos'
  have hRt (t : ℝ) : (R t).trans (J t₀) = J t := by
    ext x
    change J t₀ (R t x) = J t x
    rw [hRapply t x, Diffeomorph.apply_symm_apply]
  have hsymm_symm (Φ : Diffeomorph ThreeModel ThreeModel U U ∞) : Φ.symm.symm = Φ :=
    Diffeomorph.toEquiv_inj.mp (by simp [Diffeomorph.symm_toEquiv])
  have hRtsym (t : ℝ) : (R t).symm.trans (J t) = J t₀ := by
    ext x
    change J t ((R t).symm x) = J t₀ x
    have hsym : (R t).symm x = (J t).symm (J t₀ x) := by
      change ((J t).trans (J t₀).symm).symm x = _
      rw [Diffeomorph.symm_trans']
      simp [hsymm_symm]
    rw [hsym, Diffeomorph.apply_symm_apply]
  filter_upwards [hRpres] with t hR
  refine ⟨fun ht => ?_, fun ht₀ => ?_⟩
  · rw [← hRtsym t]
    exact Diffeomorph.preservesOrientation_trans (Diffeomorph.preservesOrientation_symm hR) ht
  · rw [← hRt t]
    exact Diffeomorph.preservesOrientation_trans hR ht₀

theorem preservesOrientation_of_jointlySmooth_isotopy {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [PreconnectedSpace U]
    (o : ManifoldOrientation ThreeModel U 3) (J : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞)
    (hJ0 : J 0 = Diffeomorph.refl ThreeModel U ∞)
    (hJc : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => J q.1 q.2)) :
    ∀ t, (J t).preservesOrientation o o := by
  classical
  rcases isEmpty_or_nonempty U with hU | hU
  · intro t x
    exact isEmptyElim x
  · obtain ⟨x₀⟩ := hU
    intro t₁
    let f : ℝ → ℝ := fun t => if (J t).preservesOrientation o o then 1 else -1
    have hloc : ∀ t, ∀ᶠ s in 𝓝 t, f s = f t := by
      intro t
      have h := eventually_preservesOrientation_iff (o := o) hJc t x₀
      filter_upwards [h] with s hs
      simp only [f]
      rw [hs]
    have hfcont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro t
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ => f t) t).congr ?_
      filter_upwards [hloc t] with s hs
      exact hs.symm
    have hfne : ∀ t, f t ≠ 0 := by
      intro t
      simp only [f]
      split <;> norm_num
    have hf0 : 0 < f 0 := by
      simp only [f]
      rw [hJ0]
      simp [Diffeomorph.preservesOrientation_refl]
    have hpos := pos_of_continuous_ne_zero_of_pos_zero hfcont hfne hf0 t₁
    by_contra hcon
    simp only [f, hcon, ite_false] at hpos
    norm_num at hpos

theorem isotopyPreservesOrientation_holds : isotopyPreservesOrientation.{u} := by
  intro U _ _ _ _ _ o J hJ0 hJc _
  exact preservesOrientation_of_jointlySmooth_isotopy o J hJ0 hJc 1

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/IsotopyOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BallChartSupportedIsotopy.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]

private theorem exists_compact_isotopy_eqOn_small_ballCharts_of_center_eq
    (c d : BallChart 3 (𝓡 3) M) (hc : c.chart (0 : E3) = d.chart (0 : E3))
    (hdet : 0 < (fderiv ℝ (fun x : E3 => d.chart.symm (c.chart x)) 0).det)
    {V : Set M} (hV : IsOpen V) (hcV : c.chart '' closedBall 0 2 ⊆ V)
    (hdV : d.chart '' closedBall 0 2 ⊆ V) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∃ J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M M ∞,
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => J q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => (J q.1).symm q.2) ∧
        J 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧
        (∀ x ∈ closedBall (0 : E3) ρ, J 1 (c.chart x) = d.chart x) ∧
        ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
          ∀ t x, x ∉ K → J t x = x ∧ (J t).symm x = x := by
  have h02 : (0 : E3) ∈ closedBall (0 : E3) 2 := mem_closedBall_self (by norm_num)
  have hc0 := c.closedBall_subset_source h02
  have hd0 := d.closedBall_subset_source h02
  have htarget : d.chart.target ∈ 𝓝 (c.chart (0 : E3)) := by
    rw [hc]
    exact d.chart.open_target.mem_nhds (d.chart.map_source hd0)
  have hcont : ContinuousAt (c.chart : E3 → M) 0 :=
    c.chart.contMDiffOn_toFun.continuousOn.continuousAt (c.chart.open_source.mem_nhds hc0)
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hcont.preimage_mem_nhds htarget)
  let ρ := min r 1
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρ2 : ρ ≤ 2 := hρ1.trans (by norm_num)
  have hρr : ρ ≤ r := min_le_left _ _
  have hsub : closedBall (0 : E3) ρ ⊆ closedBall (0 : E3) 2 :=
    closedBall_subset_closedBall hρ2
  have hover (x : E3) (hx : x ∈ closedBall (0 : E3) ρ) : c.chart x ∈ d.chart.target :=
    hrsub (closedBall_subset_closedBall hρr hx)
  let ψ := c.chart.trans d.chart.symm
  let W : Set E3 := d.chart.source ∩ d.chart ⁻¹' V
  have hW : IsOpen W := d.chart.toOpenPartialHomeomorph.isOpen_inter_preimage hV
  have hψsrc : closedBall (0 : E3) ρ ⊆ ψ.source := by
    intro x hx
    rw [PartialDiffeomorph.trans_source]
    exact ⟨c.closedBall_subset_source (hsub hx), hover x hx⟩
  have hψW : ψ '' closedBall (0 : E3) ρ ⊆ W := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨d.chart.symm.map_source (hover x hx), ?_⟩
    change d.chart (d.chart.symm (c.chart x)) ∈ V
    rw [PartialDiffeomorph.apply_symm_apply d.chart (hover x hx)]
    exact hcV ⟨x, hsub hx, rfl⟩
  let e : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) E3 E3 ∞ :=
    (Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞).toPartialDiffeomorph
  have heW : e '' closedBall (0 : E3) ρ ⊆ W := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨d.closedBall_subset_source (hsub hx), hdV ⟨x, hsub hx, rfl⟩⟩
  have hψ0 : ψ (0 : E3) = 0 := by
    change d.chart.symm (c.chart (0 : E3)) = 0
    rw [hc]
    exact d.chart.left_inv hd0
  have he0 : e (0 : E3) = 0 := rfl
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ψ 0 + t • e 0 ∈ W := by
    intro t _
    rw [hψ0, he0, smul_zero, smul_zero, zero_add]
    exact ⟨hd0, hdV ⟨0, h02, rfl⟩⟩
  have hedet : (fderiv ℝ (e : E3 → E3) 0).det = 1 := by
    change (fderiv ℝ (id : E3 → E3) 0).det = 1
    rw [fderiv_id]
    exact map_one _
  have hori : 0 < (fderiv ℝ (ψ : E3 → E3) 0).det * (fderiv ℝ (e : E3 → E3) 0).det := by
    rw [hedet, mul_one]
    exact hdet
  obtain ⟨D, hD, hDi, hD0, hDact, K, hK, hKW, hDfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
      ψ e hρ hψsrc (fun _ _ => mem_univ _) hW hψW heW hseg hori
  obtain ⟨J, hJ, hJi, hJe, hJK, _, hJfix⟩ :=
    exists_diffeomorph_extension_of_partial_chart_family d.chart.symm.toOpenPartialHomeomorph
      d.chart.contMDiffOn_invFun d.chart.contMDiffOn_toFun D hD hDi hK
      (fun z hz => (hKW hz).1) hDfix
  refine ⟨ρ, hρ, hρ1, J, hJ, hJi, ?_, ?_, d.chart '' K, hJK, ?_, hJfix⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 0 x).1, hD0]
    change extendChartById d.chart.symm.toOpenPartialHomeomorph
      (Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞) x = x
    unfold extendChartById
    split_ifs with hx
    · exact d.chart.symm.left_inv hx
    · rfl
  · intro x hx
    rw [(hJe 1 (c.chart x)).1]
    unfold extendChartById
    rw [ite_eq_left (show c.chart x ∈ d.chart.symm.toOpenPartialHomeomorph.source from hover x hx)]
    change d.chart (D 1 (ψ x)) = d.chart x
    rw [hDact x hx]
    rfl
  · rintro x ⟨z, hz, rfl⟩
    exact (hKW hz).2

theorem exists_compact_isotopy_eqOn_ballCharts_of_center_eq
    (c d : BallChart 3 (𝓡 3) M) (hc : c.chart (0 : E3) = d.chart (0 : E3))
    (hdet : 0 < (fderiv ℝ (fun x : E3 => d.chart.symm (c.chart x)) 0).det)
    {V : Set M} (hV : IsOpen V) (hcV : c.chart '' closedBall 0 2 ⊆ V)
    (hdV : d.chart '' closedBall 0 2 ⊆ V) :
    ∃ J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M M ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧
      (∀ x ∈ closedBall (0 : E3) 2, J 1 (c.chart x) = d.chart x) ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
        ∀ t x, x ∉ K → J t x = x ∧ (J t).symm x = x := by
  obtain ⟨ρ, hρ, hρ1, A, hA, hAi, hA0, hAact, KA, hKA, hKAV, hAfix⟩ :=
    exists_compact_isotopy_eqOn_small_ballCharts_of_center_eq c d hc hdet hV hcV hdV
  obtain ⟨C, hC, hCi, hC0, hCact, KC, hKC, hKCV, _, hCfix⟩ :=
    exists_diffeomorphs_contracting_embedded_closedBall c.chart (by norm_num : (0 : ℝ) < 2)
      c.closedBall_subset_source hV hcV
  obtain ⟨D, hD, hDi, hD0, hDact, KD, hKD, hKDV, _, hDfix⟩ :=
    exists_diffeomorphs_contracting_embedded_closedBall d.chart (by norm_num : (0 : ℝ) < 2)
      d.closedBall_subset_source hV hdV
  let ε : ℝ := ρ / 2
  have hε : 0 < ε := half_pos hρ
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  let T : ℝ := -Real.log ε
  have hT : 0 ≤ T := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have hexp : Real.exp (-T) = ε := by simp only [T, neg_neg, Real.exp_log hε]
  let J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M M ∞ :=
    fun t => ((C (t * T)).trans (A t)).trans (D (t * T)).symm
  have htime : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : ℝ × M => q.1 * T) := contMDiff_fst.mul contMDiff_const
  have hJ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => J q.1 q.2) :=
    hDi.comp (htime.prodMk (hA.comp (contMDiff_fst.prodMk
      (hC.comp (htime.prodMk contMDiff_snd)))))
  have hJi : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × M => (J q.1).symm q.2) :=
    hCi.comp (htime.prodMk (hAi.comp (contMDiff_fst.prodMk
      (hD.comp (htime.prodMk contMDiff_snd)))))
  refine ⟨J, hJ, hJi, ?_, ?_, KC ∪ KA ∪ KD, (hKC.union hKA).union hKD,
    union_subset (union_subset hKCV hKAV) hKDV, ?_⟩
  · apply Diffeomorph.ext
    intro x
    change (D (0 * T)).symm (A 0 (C (0 * T) x)) = x
    rw [zero_mul, hC0, hA0, hD0]
    rfl
  · intro x hx
    have hεx : ε • x ∈ closedBall (0 : E3) ρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have hx2 := mem_closedBall_zero_iff.mp hx
      dsimp only [ε]
      nlinarith
    change (D (1 * T)).symm (A 1 (C (1 * T) (c.chart x))) = d.chart x
    rw [one_mul, hCact T x hT hx, hexp, hAact _ hεx]
    have hd := hDact T x hT hx
    rw [hexp] at hd
    rw [← hd, Diffeomorph.symm_apply_apply]
  · intro t x hx
    have hxC : x ∉ KC := fun h => hx (Or.inl (Or.inl h))
    have hxA : x ∉ KA := fun h => hx (Or.inl (Or.inr h))
    have hxD : x ∉ KD := fun h => hx (Or.inr h)
    have he : J t x = x := by
      change (D (t * T)).symm (A t (C (t * T) x)) = x
      rw [(hCfix _ _ hxC).1, (hAfix _ _ hxA).1, (hDfix _ _ hxD).2]
    refine ⟨he, ?_⟩
    have hi := (J t).symm_apply_apply x
    rw [he] at hi
    exact hi

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.OrientedBallChart

universe u

variable {M : ClosedOrientedManifold.{u} 3} [PreconnectedSpace M.Carrier]

theorem exists_compact_diffeomorph_of_center_eq
    (c d : OrientedBallChart M)
    (hc : c.chart (0 : EuclideanSpace ℝ (Fin 3)) = d.chart (0 : EuclideanSpace ℝ (Fin 3)))
    {V : Set M.Carrier} (hV : IsOpen V)
    (hcV : c.chart '' closedBall 0 2 ⊆ V) (hdV : d.chart '' closedBall 0 2 ⊆ V) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞,
      F.preservesOrientation M.orientation M.orientation ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2, F (c.chart x) = d.chart x) ∧
      ∃ K : Set M.Carrier, IsCompact K ∧ K ⊆ V ∧
        ∀ x ∉ K, F x = x ∧ F.symm x = x := by
  obtain ⟨J, hJ, _, hJ0, hJact, K, hK, hKV, hJfix⟩ :=
    Manifold.exists_compact_isotopy_eqOn_ballCharts_of_center_eq c.toBallChart d.toBallChart
      hc (det_fderiv_chartTransition_pos c d (by
        first
        | exact hc
        | rw [hc]
          exact d.chart.map_source (d.closedBall_subset_source (mem_closedBall_self (by norm_num)))))
      hV hcV hdV
  exact ⟨J 1,
    DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.preservesOrientation_of_jointlySmooth_isotopy
      M.orientation J hJ0 hJ 1,
    hJact, K, hK, hKV, hJfix 1⟩

end DifferentialGeometry.Topology.OrientedBallChart
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallChartSupportedIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BallChartSupportedTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace OrientedBallChart

variable {M : ClosedOrientedManifold.{u} 3}

def pushforward (c : OrientedBallChart M) (F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
    (hF : F.preservesOrientation M.orientation M.orientation) : OrientedBallChart M where
  toBallChart := BallChart.pullback c.toBallChart F.symm
  preserves_orientation := OrientationAssembly.ballChart_pullback_preserves_orientation c F.symm
    (Diffeomorph.preservesOrientation_symm hF)

theorem pushforward_apply (c : OrientedBallChart M) (F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
    (hF : F.preservesOrientation M.orientation M.orientation) (x : E3) :
    (c.pushforward F hF).chart x = F (c.chart x) := rfl

variable [PreconnectedSpace M.Carrier]

theorem exists_compact_diffeomorph_of_isPreconnected
    (c d : OrientedBallChart M) (U : Set M.Carrier) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hcU : c.chart '' Metric.closedBall 0 2 ⊆ U) (hdU : d.chart '' Metric.closedBall 0 2 ⊆ U) :
    ∃ F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      F.preservesOrientation M.orientation M.orientation ∧
      (∀ x ∈ Metric.closedBall (0 : E3) 2, F (c.chart x) = d.chart x) ∧
      ∃ K : Set M.Carrier, IsCompact K ∧ K ⊆ U ∧
        ∀ x ∉ K, F x = x ∧ F.symm x = x := by
  have h02 : (0 : E3) ∈ Metric.closedBall (0 : E3) 2 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨F, K, hK, hKU, hFo, hF0, hFfix⟩ :=
    exists_supported_diffeomorph_apply_eq_of_isPreconnected M.orientation U hU hUc
      (c.chart 0) (d.chart 0) (hcU ⟨0, h02, rfl⟩) (hdU ⟨0, h02, rfl⟩)
  let c' := c.pushforward F hFo
  have hc' : c'.chart (0 : E3) = d.chart (0 : E3) := hF0
  have hc'U : c'.chart '' Metric.closedBall 0 2 ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    change F (c.chart x) ∈ U
    by_contra hnot
    have hfix := (hFfix (F (c.chart x)) (fun h => hnot (hKU h))).1
    have he := F.injective hfix
    exact hnot (he.symm ▸ hcU ⟨x, hx, rfl⟩)
  obtain ⟨G, hGo, hG, L, hL, hLU, hGfix⟩ := c'.exists_compact_diffeomorph_of_center_eq d hc' hU hc'U hdU
  refine ⟨F.trans G, Diffeomorph.preservesOrientation_trans hFo hGo, ?_, K ∪ L,
    hK.union hL, union_subset hKU hLU, ?_⟩
  · intro x hx
    exact hG x hx
  · intro x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxL : x ∉ L := fun h => hx (Or.inr h)
    constructor
    · change G (F x) = x
      rw [(hFfix x hxK).1, (hGfix x hxL).1]
    · change F.symm (G.symm x) = x
      rw [(hGfix x hxL).2, (hFfix x hxK).2]

end OrientedBallChart

namespace BallChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]
  [PreconnectedSpace M]

theorem isPathConnected_compl_image_closedBall_two (c : BallChart 3 (𝓡 3) M) :
    IsPathConnected ((c.chart '' Metric.closedBall 0 2)ᶜ : Set M) := by
  let _ := ChartedSpace.locallyPathConnectedSpace E3 M
  exact isPathConnected_compl_image_closedBall c.chart.toOpenPartialHomeomorph
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) (by norm_num) c.closedBall_subset_source

end BallChart

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallChartSupportedTransport.lean ======
