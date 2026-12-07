import Submission.BorderedDiskUniformization.Topology
import Submission.BorderedDiskUniformization.Barriers
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Coordinate annuli in a bordered Riemann surface

This file records the elementary set-theoretic and barrier facts for removing a closed
holomorphic coordinate disk from the interior of an ambient C¹ compact surface.
-/

open LeanEval.Geometry Set Topology Metric
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk

noncomputable section

/-- The interior of the supplied topological disk stays path connected after deleting one
point.  This is the only place where the arbitrary closed-disk homeomorphism is used in the
annular connectedness argument. -/
theorem isPathConnected_interior_sdiff_singleton
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (a : X) (ha : a ∈ interior K.carrier) :
    IsPathConnected (interior K.carrier \ {a}) := by
  let e := interiorHomeomorph K H
  let aU : interior K.carrier := ⟨a, ha⟩
  let p : Metric.ball (0 : ℂ) 1 := e aU
  let b : ℂ := Homeomorph.unitBall.symm p
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hC : IsPathConnected ({b}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank b
  have hB : IsPathConnected ({p}ᶜ : Set (Metric.ball (0 : ℂ) 1)) := by
    apply (Homeomorph.unitBall.isPathConnected_preimage).mp
    have hpreimage :
        Homeomorph.unitBall ⁻¹' ({p}ᶜ : Set (Metric.ball (0 : ℂ) 1)) =
          ({b}ᶜ : Set ℂ) := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
      constructor
      · intro hn hz
        apply hn
        subst z
        simp [b]
      · intro hn hz
        apply hn
        change z = Homeomorph.unitBall.symm p
        exact Homeomorph.unitBall.toEquiv.eq_symm_apply.mpr hz
    rwa [hpreimage]
  have hU : IsPathConnected ({aU}ᶜ : Set (interior K.carrier)) := by
    have hpre := (e.isPathConnected_preimage).mpr hB
    have hpreimage : e ⁻¹' ({p}ᶜ : Set (Metric.ball (0 : ℂ) 1)) =
        ({aU}ᶜ : Set (interior K.carrier)) := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
      change e x ≠ e aU ↔ x ≠ aU
      exact e.injective.ne_iff
    rwa [hpreimage] at hpre
  have himage := hU.image (continuous_subtype_val :
    Continuous ((↑) : interior K.carrier → X))
  have himage_eq :
      ((fun x : interior K.carrier ↦ (x : X)) '' {aU}ᶜ) =
        interior K.carrier \ {a} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      simpa only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff] using hy
    · intro hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      simpa only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff] using hx.2
  rwa [himage_eq] at himage

/-- A nondegenerate open annulus in the complex plane is path connected. -/
theorem isPathConnected_complex_annulus {c : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    IsPathConnected {z : ℂ | r < dist z c ∧ dist z c < R} := by
  have hsphere : IsPathConnected (sphere (0 : ℂ) 1) :=
    isPathConnected_sphere (by
      rw [Complex.rank_real_complex]
      norm_num) 0 zero_le_one
  have hIoo : IsPathConnected (Ioo r R) :=
    (convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr hrR)
  have himage := (hIoo.prod hsphere).image
    (show Continuous (fun p : ℝ × ℂ ↦ c + p.1 • p.2) from
      continuous_const.add (continuous_fst.smul continuous_snd))
  have himage_eq :
      (fun p : ℝ × ℂ ↦ c + p.1 • p.2) ''
          (Ioo r R ×ˢ sphere (0 : ℂ) 1) =
        {z : ℂ | r < dist z c ∧ dist z c < R} := by
    ext z
    constructor
    · rintro ⟨⟨s, v⟩, hp, rfl⟩
      obtain ⟨hs, hv⟩ := hp
      have hs0 : 0 < s := lt_of_le_of_lt hr hs.1
      have hd : dist (c + s • v) c = s := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          mem_sphere_zero_iff_norm.mp hv, mul_one, Real.norm_eq_abs,
          abs_of_pos hs0]
      change r < dist (c + s • v) c ∧ dist (c + s • v) c < R
      rw [hd]
      exact hs
    · rintro ⟨h1, h2⟩
      have hd0 : 0 < dist z c := lt_of_le_of_lt hr h1
      have hnorm : ‖z - c‖ ≠ 0 := by
        rw [← dist_eq_norm]
        exact ne_of_gt hd0
      refine ⟨(dist z c, ‖z - c‖⁻¹ • (z - c)),
        ⟨mem_Ioo.mpr ⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm]
      · change c + dist z c • (‖z - c‖⁻¹ • (z - c)) = z
        rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
        ring
  rwa [himage_eq] at himage

/-- Radially push a noncentral planar point out to radius `ρ`, leaving points already farther
away fixed.  Its value at the center is immaterial; continuity is asserted only off the center. -/
def radialPush (z0 : ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  z0 + (max ρ ‖z - z0‖ / ‖z - z0‖) • (z - z0)

theorem continuousOn_radialPush (z0 : ℂ) (ρ : ℝ) :
    ContinuousOn (radialPush z0 ρ) ({z0}ᶜ : Set ℂ) := by
  intro z hz
  have hn : ‖z - z0‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact sub_ne_zero.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using hz)
  unfold radialPush
  fun_prop

theorem radialPush_eq_self {z0 z : ℂ} {ρ : ℝ} (hρ : ρ ≤ ‖z - z0‖)
    (hz : z ≠ z0) : radialPush z0 ρ z = z := by
  rw [radialPush, max_eq_right hρ, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),
    one_smul, add_sub_cancel]

theorem dist_radialPush_center {z0 z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hz : z ≠ z0) : dist (radialPush z0 ρ z) z0 = max ρ ‖z - z0‖ := by
  have hn : 0 < ‖z - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hmax : 0 ≤ max ρ ‖z - z0‖ := hρ.trans (le_max_left _ _)
  rw [radialPush, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hmax hn.le), div_mul_cancel₀ _ hn.ne']

/-- Radial push transported through a coordinate disk and extended by the identity outside the
closed coordinate disk. -/
def coordinateRadialPush
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) (ρ : ℝ) : X → X := by
  classical
  exact D.carrier.piecewise
    (fun x ↦ D.chart.symm (radialPush (D.chart D.center) ρ (D.chart x))) id

theorem coordinateRadialPush_of_mem
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) (ρ : ℝ) {x : X} (hx : x ∈ D.carrier) :
    coordinateRadialPush D ρ x =
      D.chart.symm (radialPush (D.chart D.center) ρ (D.chart x)) := by
  simp [coordinateRadialPush, hx]

theorem coordinateRadialPush_of_notMem
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) (ρ : ℝ) {x : X} (hx : x ∉ D.carrier) :
    coordinateRadialPush D ρ x = x := by
  simp [coordinateRadialPush, hx]

theorem radialPush_chart_mem_target
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ D.radius)
    {x : X} (hxD : x ∈ D.carrier) (hxa : x ≠ D.center) :
    radialPush (D.chart D.center) ρ (D.chart x) ∈ D.chart.target := by
  have hxsource : x ∈ D.chart.source := D.carrier_subset_source hxD
  have hcenterSource : D.center ∈ D.chart.source := mem_chart_source ℂ D.center
  have hcoordNe : D.chart x ≠ D.chart D.center := fun h ↦
    hxa (D.chart.injOn hxsource hcenterSource h)
  apply D.closedBall_subset_target
  rw [Metric.mem_closedBall,
    dist_radialPush_center hρ hcoordNe]
  apply max_le hρR
  simpa [dist_eq_norm] using
    Metric.mem_closedBall.mp ((D.isImage_carrier.apply_mem_iff hxsource).mpr hxD)

theorem coordinateRadialPush_eq_self_of_mem_frontier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) {ρ : ℝ} (hρR : ρ ≤ D.radius)
    {x : X} (hx : x ∈ frontier D.carrier) :
    coordinateRadialPush D ρ x = x := by
  have hxD : x ∈ D.carrier := by
    rw [← D.isCompact_carrier.isClosed.closure_eq]
    exact frontier_subset_closure hx
  have hxsource : x ∈ D.chart.source := D.carrier_subset_source hxD
  have hcoordSphere : D.chart x ∈
      sphere (D.chart D.center) D.radius := by
    rw [D.frontier_carrier_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzt : z ∈ D.chart.target := D.sphere_subset_target hz
    simpa only [D.chart.right_inv hzt] using hz
  rw [coordinateRadialPush_of_mem D ρ hxD,
    radialPush_eq_self]
  · exact D.chart.left_inv hxsource
  · simpa [dist_eq_norm] using hρR.trans_eq (Metric.mem_sphere.mp hcoordSphere).symm
  · intro hEq
    have hr := Metric.mem_sphere.mp hcoordSphere
    rw [hEq, dist_self] at hr
    exact D.radius_pos.ne' hr.symm

theorem continuousOn_coordinateRadialPush
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ D.radius) :
    ContinuousOn (coordinateRadialPush D ρ) ({D.center}ᶜ : Set X) := by
  classical
  let f : X → X := fun x ↦
    D.chart.symm (radialPush (D.chart D.center) ρ (D.chart x))
  have hf : ContinuousOn f ({D.center}ᶜ ∩ closure D.carrier) := by
    rw [D.isCompact_carrier.isClosed.closure_eq]
    have hc : ContinuousOn D.chart ({D.center}ᶜ ∩ D.carrier) :=
      D.chart.continuousOn.mono (fun _ hx ↦ D.carrier_subset_source hx.2)
    have hmapsC : MapsTo D.chart ({D.center}ᶜ ∩ D.carrier)
        ({D.chart D.center}ᶜ : Set ℂ) := by
      intro x hx hEq
      exact hx.1 (D.chart.injOn (D.carrier_subset_source hx.2)
        (mem_chart_source ℂ D.center) hEq)
    have hrad : ContinuousOn
        (radialPush (D.chart D.center) ρ ∘ D.chart)
        ({D.center}ᶜ ∩ D.carrier) :=
      (continuousOn_radialPush (D.chart D.center) ρ).comp hc hmapsC
    have hmapsRad : MapsTo
        (radialPush (D.chart D.center) ρ ∘ D.chart)
        ({D.center}ᶜ ∩ D.carrier) D.chart.target := by
      intro x hx
      exact radialPush_chart_mem_target D hρ hρR hx.2 (by
        simpa only [mem_compl_iff, mem_singleton_iff] using hx.1)
    exact D.chart.symm.continuousOn.comp hrad hmapsRad
  have hagree : ∀ x ∈ ({D.center}ᶜ : Set X) ∩ frontier D.carrier,
      f x = id x := by
    intro x hx
    change D.chart.symm (radialPush (D.chart D.center) ρ (D.chart x)) = x
    rw [← coordinateRadialPush_of_mem D ρ (by
      rw [← D.isCompact_carrier.isClosed.closure_eq]
      exact frontier_subset_closure hx.2)]
    exact coordinateRadialPush_eq_self_of_mem_frontier D hρR hx.2
  change ContinuousOn (D.carrier.piecewise f id) ({D.center}ᶜ : Set X)
  exact hf.piecewise hagree continuousOn_id

/-- The concentric coordinate disk with half the radius. -/
def halfCoordinateDisk
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) : ComplexCoordinateDisk X where
  center := D.center
  radius := D.radius / 2
  radius_pos := half_pos D.radius_pos
  closedBall_subset_target :=
    (Metric.closedBall_subset_closedBall (by linarith [D.radius_pos])).trans
      D.closedBall_subset_target

@[simp] theorem halfCoordinateDisk_center
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) :
    (halfCoordinateDisk D).center = D.center := rfl

@[simp] theorem halfCoordinateDisk_radius
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) :
    (halfCoordinateDisk D).radius = D.radius / 2 := rfl

theorem halfCoordinateDisk_carrier_subset_interior
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) :
    (halfCoordinateDisk D).carrier ⊆ interior D.carrier := by
  rw [D.interior_carrier_eq]
  apply ComplexCoordinateDisk.carrier_subset_openCarrier_of_center_eq
  · rfl
  · dsimp [halfCoordinateDisk]
    linarith [D.radius_pos]

/-- The relatively compact open annulus left after removing a closed coordinate disk. -/
def coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X) : Set X :=
  interior K.carrier \ D.carrier

/-- Pushing every noncentral interior point to at least three quarters of the outer coordinate
radius lands outside the concentric half disk. -/
theorem coordinateRadialPush_mem_halfDisk_annulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) {x : X}
    (hx : x ∈ interior K.carrier \ {D.center}) :
    coordinateRadialPush D (3 * D.radius / 4) x ∈
      coordinateAnnulus K (halfCoordinateDisk D) := by
  have hρ0 : 0 ≤ 3 * D.radius / 4 := by linarith [D.radius_pos]
  have hρR : 3 * D.radius / 4 ≤ D.radius := by linarith [D.radius_pos]
  have hxa : x ≠ D.center := by
    simpa only [mem_compl_iff, mem_singleton_iff] using hx.2
  by_cases hxD : x ∈ D.carrier
  · rw [coordinateRadialPush_of_mem D _ hxD]
    let z := radialPush (D.chart D.center) (3 * D.radius / 4) (D.chart x)
    have hzt : z ∈ D.chart.target :=
      radialPush_chart_mem_target D hρ0 hρR hxD hxa
    have hcoordNe : D.chart x ≠ D.chart D.center := by
      intro heq
      exact hxa (D.chart.injOn (D.carrier_subset_source hxD)
        (mem_chart_source ℂ D.center) heq)
    have hzdist : dist z (D.chart D.center) =
        max (3 * D.radius / 4) ‖D.chart x - D.chart D.center‖ :=
      dist_radialPush_center hρ0 hcoordNe
    have hzclosed : z ∈ Metric.closedBall (D.chart D.center) D.radius := by
      rw [Metric.mem_closedBall, hzdist]
      apply max_le hρR
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp
        ((D.isImage_carrier.apply_mem_iff (D.carrier_subset_source hxD)).mpr hxD)
    have hyD : D.chart.symm z ∈ D.carrier := ⟨z, hzclosed, rfl⟩
    refine ⟨hDK hyD, ?_⟩
    intro hyHalf
    have hySource : D.chart.symm z ∈ D.chart.source := D.chart.map_target hzt
    have hhalfSource : D.chart.symm z ∈ (halfCoordinateDisk D).chart.source :=
      hySource
    have hzhalf := Metric.mem_closedBall.mp
      (((halfCoordinateDisk D).isImage_carrier.apply_mem_iff hhalfSource).mpr hyHalf)
    have hchart : (halfCoordinateDisk D).chart (D.chart.symm z) = z :=
      D.chart.right_inv hzt
    rw [hchart] at hzhalf
    have hzlower : 3 * D.radius / 4 ≤ dist z (D.chart D.center) := by
      rw [hzdist]
      exact le_max_left _ _
    dsimp [halfCoordinateDisk] at hzhalf
    linarith [D.radius_pos]
  · rw [coordinateRadialPush_of_notMem D _ hxD]
    refine ⟨hx.1, ?_⟩
    intro hxHalf
    exact hxD (interior_subset (halfCoordinateDisk_carrier_subset_interior D hxHalf))

/-- A collar surrounding the concentric half disk, with room left before the outer coordinate
circle. -/
def halfDiskCollar
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) : Set X :=
  D.chart.symm '' {z : ℂ |
    D.radius / 2 < dist z (D.chart D.center) ∧
      dist z (D.chart D.center) < 7 * D.radius / 8}

theorem isPathConnected_halfDiskCollar
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) : IsPathConnected (halfDiskCollar D) := by
  have hhalf0 : 0 ≤ D.radius / 2 := by linarith [D.radius_pos]
  have hhalfseven : D.radius / 2 < 7 * D.radius / 8 := by
    linarith [D.radius_pos]
  have hplanar := isPathConnected_complex_annulus
    (c := D.chart D.center) hhalf0 hhalfseven
  apply hplanar.image'
  apply D.chart.symm.continuousOn.mono
  intro z hz
  apply D.closedBall_subset_target
  rw [Metric.mem_closedBall]
  exact hz.2.le.trans (by linarith [D.radius_pos])

theorem halfDiskCollar_subset_coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) :
    halfDiskCollar D ⊆ coordinateAnnulus K (halfCoordinateDisk D) := by
  rintro y ⟨z, hz, rfl⟩
  have hzt : z ∈ D.chart.target := D.closedBall_subset_target (by
    rw [Metric.mem_closedBall]
    exact hz.2.le.trans (by linarith [D.radius_pos]))
  have hyD : D.chart.symm z ∈ D.carrier := ⟨z, by
    rw [Metric.mem_closedBall]
    exact hz.2.le.trans (by linarith [D.radius_pos]), rfl⟩
  refine ⟨hDK hyD, ?_⟩
  intro hyHalf
  have hySource : D.chart.symm z ∈ (halfCoordinateDisk D).chart.source :=
    D.chart.map_target hzt
  have hzhalf := Metric.mem_closedBall.mp
    (((halfCoordinateDisk D).isImage_carrier.apply_mem_iff hySource).mpr hyHalf)
  have hchart : (halfCoordinateDisk D).chart (D.chart.symm z) = z :=
    D.chart.right_inv hzt
  rw [hchart] at hzhalf
  dsimp [halfCoordinateDisk] at hzhalf
  exact (not_lt_of_ge hzhalf) hz.1

/-- Removing the concentric half coordinate disk from the topological-disk interior leaves a
path-connected annulus. -/
theorem isPathConnected_coordinateAnnulus_halfCoordinateDisk
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) :
    IsPathConnected (coordinateAnnulus K (halfCoordinateDisk D)) := by
  let A : Set X := interior K.carrier \ {D.center}
  let ρ : ℝ := 3 * D.radius / 4
  let f : X → X := coordinateRadialPush D ρ
  let C : Set X := f '' A
  let S : Set X := halfDiskCollar D
  have hcenterU : D.center ∈ interior K.carrier :=
    hDK (D.openCarrier_subset_carrier D.center_mem_openCarrier)
  have hA : IsPathConnected A := by
    simpa only [A] using
      isPathConnected_interior_sdiff_singleton K H D.center hcenterU
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [D.radius_pos]
  have hρR : ρ ≤ D.radius := by dsimp [ρ]; linarith [D.radius_pos]
  have hC : IsPathConnected C := by
    apply hA.image'
    exact (continuousOn_coordinateRadialPush D hρ0 hρR).mono (by
      intro x hx
      exact hx.2)
  have hCsub : C ⊆ coordinateAnnulus K (halfCoordinateDisk D) := by
    rintro _ ⟨x, hx, rfl⟩
    exact coordinateRadialPush_mem_halfDisk_annulus K D hDK hx
  have hS : IsPathConnected S := isPathConnected_halfDiskCollar D
  have hSsub : S ⊆ coordinateAnnulus K (halfCoordinateDisk D) :=
    halfDiskCollar_subset_coordinateAnnulus K D hDK
  have hCS : (C ∩ S).Nonempty := by
    let z : ℂ := D.chart D.center + (ρ : ℂ)
    have hρpos : 0 < ρ := by dsimp [ρ]; linarith [D.radius_pos]
    have hzdist : dist z (D.chart D.center) = ρ := by
      dsimp [z]
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρpos]
    have hzt : z ∈ D.chart.target := D.closedBall_subset_target (by
      rw [Metric.mem_closedBall, hzdist]
      exact hρR)
    let y : X := D.chart.symm z
    have hyD : y ∈ D.carrier := ⟨z, by
      rw [Metric.mem_closedBall, hzdist]
      exact hρR, rfl⟩
    have hchartY : D.chart y = z := D.chart.right_inv hzt
    have hycenter : y ≠ D.center := by
      intro hy
      have hzcenter : z = D.chart D.center := by simpa [hy] using hchartY.symm
      rw [hzcenter, dist_self] at hzdist
      exact hρpos.ne' hzdist.symm
    have hyA : y ∈ A := ⟨hDK hyD, by
      simpa only [mem_compl_iff, mem_singleton_iff] using hycenter⟩
    have hnorm : ‖z - D.chart D.center‖ = ρ := by
      rwa [← dist_eq_norm]
    have hzcenter : z ≠ D.chart D.center := by
      intro hz
      rw [hz, sub_self, norm_zero] at hnorm
      exact hρpos.ne' hnorm.symm
    have hfy : f y = y := by
      dsimp [f]
      rw [coordinateRadialPush_of_mem D ρ hyD, hchartY,
        radialPush_eq_self (by rw [hnorm]) hzcenter]
    refine ⟨y, ⟨⟨y, hyA, hfy⟩, ?_⟩⟩
    refine ⟨z, ⟨?_, ?_⟩, rfl⟩
    · rw [hzdist]
      dsimp [ρ]
      linarith [D.radius_pos]
    · rw [hzdist]
      dsimp [ρ]
      linarith [D.radius_pos]
  have hUnion : IsPathConnected (C ∪ S) := hC.union hS hCS
  have hUnionEq : C ∪ S = coordinateAnnulus K (halfCoordinateDisk D) := by
    apply Set.Subset.antisymm
    · exact union_subset hCsub hSsub
    · intro x hx
      by_cases hxD : x ∈ D.carrier
      · have hxsource : x ∈ D.chart.source := D.carrier_subset_source hxD
        have hxnotHalf : x ∉ (halfCoordinateDisk D).carrier := hx.2
        have hdistLower : D.radius / 2 < dist (D.chart x) (D.chart D.center) := by
          apply lt_of_not_ge
          intro hdist
          apply hxnotHalf
          have hxhalfSource : x ∈ (halfCoordinateDisk D).chart.source := hxsource
          apply ((halfCoordinateDisk D).isImage_carrier.apply_mem_iff hxhalfSource).mp
          dsimp [halfCoordinateDisk]
          rw [Metric.mem_closedBall]
          exact hdist
        by_cases hdistUpper :
            dist (D.chart x) (D.chart D.center) < 7 * D.radius / 8
        · right
          refine ⟨D.chart x, ⟨hdistLower, hdistUpper⟩,
            D.chart.left_inv hxsource⟩
        · left
          have hρnorm : ρ ≤ ‖D.chart x - D.chart D.center‖ := by
            rw [← dist_eq_norm]
            dsimp [ρ]
            linarith
          have hxcenter : x ≠ D.center := by
            intro hxc
            rw [hxc, dist_self] at hdistLower
            linarith [D.radius_pos]
          refine ⟨x, ⟨hx.1, by
            simpa only [mem_compl_iff, mem_singleton_iff] using hxcenter⟩, ?_⟩
          dsimp [f, ρ]
          rw [coordinateRadialPush_of_mem D _ hxD,
            radialPush_eq_self hρnorm (by
              intro hchart
              exact hxcenter (D.chart.injOn hxsource
                (mem_chart_source ℂ D.center) hchart)),
            D.chart.left_inv hxsource]
      · left
        have hxcenter : x ≠ D.center := by
          intro hxc
          exact hxD (hxc ▸ D.openCarrier_subset_carrier D.center_mem_openCarrier)
        refine ⟨x, ⟨hx.1, by
          simpa only [mem_compl_iff, mem_singleton_iff] using hxcenter⟩, ?_⟩
        exact coordinateRadialPush_of_notMem D ρ hxD
  rwa [hUnionEq] at hUnion

theorem boundaryCarrier_nonempty
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) : D.boundaryCarrier.Nonempty := by
  obtain ⟨z, hz⟩ : (sphere (D.chart D.center) D.radius).Nonempty :=
    NormedSpace.sphere_nonempty.mpr D.radius_pos.le
  exact ⟨D.chart.symm z, z, hz, rfl⟩

theorem isOpen_coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X) :
    IsOpen (coordinateAnnulus K D) := by
  exact isOpen_interior.sdiff D.isCompact_carrier.isClosed

theorem closure_coordinateAnnulus_subset_carrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X) :
    closure (coordinateAnnulus K D) ⊆ K.carrier := by
  apply closure_minimal
  · exact sdiff_subset.trans interior_subset
  · exact K.isCompact_carrier.isClosed

theorem isCompact_closure_coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X) :
    IsCompact (closure (coordinateAnnulus K D)) :=
  K.isCompact_carrier.of_isClosed_subset isClosed_closure
    (closure_coordinateAnnulus_subset_carrier K D)

theorem closure_coordinateAnnulus_disjoint_openCarrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X) :
    Disjoint (closure (coordinateAnnulus K D)) D.openCarrier := by
  rw [Set.disjoint_left]
  intro x hxcl hxopen
  have hsub : coordinateAnnulus K D ⊆ D.openCarrierᶜ := by
    intro y hy
    exact fun hyopen ↦ hy.2 (D.openCarrier_subset_carrier hyopen)
  have hxcompl : x ∈ D.openCarrierᶜ :=
    closure_minimal hsub D.isOpen_openCarrier.isClosed_compl hxcl
  exact hxcompl hxopen

/-- The closure of a coordinate annulus consists of the compact bordered carrier with the
open inner coordinate disk removed. -/
theorem closure_coordinateAnnulus_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) :
    closure (coordinateAnnulus K D) = K.carrier \ D.openCarrier := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨closure_coordinateAnnulus_subset_carrier K D hx,
      Set.disjoint_left.mp (closure_coordinateAnnulus_disjoint_openCarrier K D) hx⟩
  · intro x hx
    rw [_root_.mem_closure_iff]
    intro o ho hxo
    by_cases hxD : x ∈ D.carrier
    · have hxBoundary : x ∈ D.boundaryCarrier := by
        rw [D.carrier_eq_openCarrier_union_boundaryCarrier] at hxD
        exact hxD.resolve_left hx.2
      have hxFrontier : x ∈ frontier D.carrier := by
        rwa [D.frontier_carrier_eq]
      have hxClosureCompl : x ∈ closure D.carrierᶜ := by
        rw [closure_compl]
        intro hxInterior
        rw [frontier, D.isCompact_carrier.isClosed.closure_eq] at hxFrontier
        exact hxFrontier.2 hxInterior
      have hxU : x ∈ interior K.carrier := hDK hxD
      have hmeet : (D.carrierᶜ ∩ (o ∩ interior K.carrier)).Nonempty :=
        (closure_inter_open_nonempty_iff (ho.inter isOpen_interior)).mp
          ⟨x, hxClosureCompl, hxo, hxU⟩
      obtain ⟨y, hyD, hyo, hyU⟩ := hmeet
      exact ⟨y, hyo, hyU, hyD⟩
    · have hxClosureU : x ∈ closure (interior K.carrier) := by
        rw [K.closure_interior_carrier]
        exact hx.1
      have hmeet :
          (interior K.carrier ∩ (o ∩ D.carrierᶜ)).Nonempty :=
        (closure_inter_open_nonempty_iff
          (ho.inter D.isCompact_carrier.isClosed.isOpen_compl)).mp
          ⟨x, hxClosureU, hxo, hxD⟩
      obtain ⟨y, hyU, hyo, hyD⟩ := hmeet
      exact ⟨y, hyo, hyU, hyD⟩

/-- The annulus has exactly the old outer frontier and the new inner coordinate circle. -/
theorem frontier_coordinateAnnulus_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) :
    frontier (coordinateAnnulus K D) =
      frontier K.carrier ∪ D.boundaryCarrier := by
  rw [(isOpen_coordinateAnnulus K D).frontier_eq,
    closure_coordinateAnnulus_eq K D hDK]
  ext x
  constructor
  · rintro ⟨⟨hxK, hxOpen⟩, hxNotAnnulus⟩
    by_cases hxU : x ∈ interior K.carrier
    · right
      have hxD : x ∈ D.carrier := by
        by_contra hxD
        exact hxNotAnnulus ⟨hxU, hxD⟩
      rw [D.carrier_eq_openCarrier_union_boundaryCarrier] at hxD
      exact hxD.resolve_left hxOpen
    · left
      rw [← closure_sdiff_interior,
        K.isCompact_carrier.isClosed.closure_eq]
      exact ⟨hxK, hxU⟩
  · rintro (hxOuter | hxInner)
    · rw [← closure_sdiff_interior,
        K.isCompact_carrier.isClosed.closure_eq] at hxOuter
      have hxK : x ∈ K.carrier := hxOuter.1
      have hxNotU : x ∉ interior K.carrier := hxOuter.2
      have hxNotOpen : x ∉ D.openCarrier := fun hx ↦
        hxNotU (hDK (D.openCarrier_subset_carrier hx))
      exact ⟨⟨hxK, hxNotOpen⟩, fun hxs ↦ hxNotU hxs.1⟩
    · have hxD : x ∈ D.carrier := by
        rw [D.carrier_eq_openCarrier_union_boundaryCarrier]
        exact Or.inr hxInner
      have hxK : x ∈ K.carrier := interior_subset (hDK hxD)
      have hxNotOpen : x ∉ D.openCarrier := by
        intro hxOpen
        rw [← D.interior_carrier_eq] at hxOpen
        have hxFrontier : x ∈ frontier D.carrier := by
          rwa [D.frontier_carrier_eq]
        rw [frontier, D.isCompact_carrier.isClosed.closure_eq] at hxFrontier
        exact hxFrontier.2 hxOpen
      exact ⟨⟨hxK, hxNotOpen⟩, fun hxs ↦ hxs.2 hxD⟩

/-- A pole admits a buffered coordinate disk whose concentric half-disk leaves a regular
annulus.  Retaining the larger disk supplies the overlap used by the Green-function caps. -/
theorem exists_buffered_coordinateDisk_with_regular_annulus_data
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (a : X) (ha : a ∈ interior K.carrier) :
    ∃ Dplus : ComplexCoordinateDisk X,
      Dplus.center = a ∧
      Dplus.carrier ⊆ interior K.carrier ∧
      IsPathConnected (coordinateAnnulus K (halfCoordinateDisk Dplus)) ∧
      (coordinateAnnulus K (halfCoordinateDisk Dplus)).Nonempty ∧
      (frontier (coordinateAnnulus K (halfCoordinateDisk Dplus))).Nonempty := by
  obtain ⟨Dplus, hcenter, hDplusK⟩ :=
    exists_complexCoordinateDisk_subset isOpen_interior ha
  let D := halfCoordinateDisk Dplus
  have hDK : D.carrier ⊆ interior K.carrier :=
    (halfCoordinateDisk_carrier_subset_interior Dplus).trans
      (interior_subset.trans hDplusK)
  have hpath : IsPathConnected (coordinateAnnulus K D) := by
    exact isPathConnected_coordinateAnnulus_halfCoordinateDisk K H Dplus hDplusK
  have hne : (coordinateAnnulus K D).Nonempty := hpath.nonempty
  have hfront : (frontier (coordinateAnnulus K D)).Nonempty := by
    rw [frontier_coordinateAnnulus_eq K D hDK]
    exact (boundaryCarrier_nonempty D).mono subset_union_right
  exact ⟨Dplus, hcenter, hDplusK, by simpa [D] using hpath,
    by simpa [D] using hne, by simpa [D] using hfront⟩

/-- A pole in the bordered-disk interior admits a concentric coordinate hole whose complement
has all of the topological hypotheses needed by the two-boundary Perron construction. -/
theorem exists_coordinateDisk_with_regular_annulus_data
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (H : K.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (a : X) (ha : a ∈ interior K.carrier) :
    ∃ D : ComplexCoordinateDisk X,
      D.center = a ∧
      D.carrier ⊆ interior K.carrier ∧
      IsPathConnected (coordinateAnnulus K D) ∧
      (coordinateAnnulus K D).Nonempty ∧
      (frontier (coordinateAnnulus K D)).Nonempty := by
  obtain ⟨Dplus, hcenter, hDplusK, hpath, hne, hfront⟩ :=
    exists_buffered_coordinateDisk_with_regular_annulus_data K H a ha
  refine ⟨halfCoordinateDisk Dplus, ?_, ?_, hpath, hne, hfront⟩
  · simpa using hcenter
  · exact (halfCoordinateDisk_carrier_subset_interior Dplus).trans
      (interior_subset.trans hDplusK)

/-- Every point of the inner coordinate circle has a barrier for the annulus.  The branch cut
is the short radial segment pointing into the deleted coordinate disk. -/
theorem exists_surfaceBarrier_coordinateAnnulus_inner
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (_hDK : D.carrier ⊆ interior K.carrier) {q : X}
    (hq : q ∈ D.boundaryCarrier) :
    Nonempty (SurfaceBarrier (coordinateAnnulus K D) q) := by
  classical
  let c := D.chart
  let z0 := c D.center
  obtain ⟨w, hw, rfl⟩ := hq
  have hwt : w ∈ c.target := D.sphere_subset_target hw
  have hqsource : c.symm w ∈ c.source := c.map_target hwt
  have hcw : c (c.symm w) = w := c.right_inv hwt
  have hdist : dist w z0 = D.radius := by
    simpa [z0, c, dist_comm] using (Metric.mem_sphere.mp hw)
  let v : ℂ := z0 - w
  have hv : v ≠ 0 := by
    intro hv0
    have hwz : w = z0 := sub_eq_zero.mp hv0 |>.symm
    rw [hwz, dist_self] at hdist
    exact D.radius_pos.ne' hdist.symm
  have hray : ∀ t : ℝ, 0 < t → t < 1 →
      let z := c (c.symm w) + (t : ℂ) * v
      z ∈ c.target ∧ c.symm z ∉ D.openCarrierᶜ := by
    intro t ht ht1
    let z : ℂ := c (c.symm w) + (t : ℂ) * v
    have hzone : z = z0 + ((1 - t : ℝ) : ℂ) * (w - z0) := by
      dsimp [z, v]
      rw [hcw]
      push_cast
      ring
    have hone : 0 < 1 - t := sub_pos.mpr ht1
    have hnorm : dist z z0 = (1 - t) * D.radius := by
      rw [hzone, dist_eq_norm, add_sub_cancel_left, norm_mul,
        show ‖(((1 - t : ℝ) : ℂ))‖ = 1 - t by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hone],
        ← dist_eq_norm, hdist]
    have hzball : z ∈ ball z0 D.radius := by
      rw [mem_ball, hnorm]
      nlinarith [D.radius_pos]
    have hzt : z ∈ c.target := D.openBall_subset_target hzball
    refine ⟨hzt, ?_⟩
    simp only [mem_compl_iff, not_not]
    refine ⟨z, hzball, rfl⟩
  have hqnot : c.symm w ∉ coordinateAnnulus K D := by
    intro hqs
    apply hqs.2
    exact ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
  apply exists_surfaceBarrier_of_chart_exterior_coordinate_ray
    (K := D.openCarrierᶜ) (c := c) (q := c.symm w)
    (by simpa [c] using Rado.chartAt_mem_riemannAtlas D.center) hqsource
    (isOpen_coordinateAnnulus K D) (isCompact_closure_coordinateAnnulus K D)
    (fun x hx ↦ (Set.disjoint_left.mp
      (closure_coordinateAnnulus_disjoint_openCarrier K D) hx)) hqnot
    hv (r := 1) zero_lt_one
  simpa only [hcw] using hray

/-- Every point of the annular frontier has a barrier: use the given ambient C¹ model on the
outer frontier and the radial holomorphic construction on the inner circle. -/
theorem exists_surfaceBarrier_coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) {q : X}
    (hq : q ∈ frontier (coordinateAnnulus K D)) :
    Nonempty (SurfaceBarrier (coordinateAnnulus K D) q) := by
  rw [frontier_coordinateAnnulus_eq K D hDK] at hq
  rcases hq with hqOuter | hqInner
  · apply exists_surfaceBarrier_of_mem_frontier_carrier K
      (isOpen_coordinateAnnulus K D) (isCompact_closure_coordinateAnnulus K D)
      (closure_coordinateAnnulus_subset_carrier K D) hqOuter
    intro hqs
    have hqNotInterior : q ∉ interior K.carrier := by
      rw [← closure_sdiff_interior,
        K.isCompact_carrier.isClosed.closure_eq] at hqOuter
      exact hqOuter.2
    exact hqNotInterior hqs.1
  · exact exists_surfaceBarrier_coordinateAnnulus_inner K D hDK hqInner

/-- The old outer frontier is compact. -/
theorem isCompact_frontier_carrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) : IsCompact (frontier K.carrier) :=
  K.isCompact_carrier.of_isClosed_subset isClosed_frontier
    (K.isCompact_carrier.isClosed.frontier_subset)

/-- The outer frontier is relatively open in the frontier of a coordinate annulus, since the
deleted coordinate disk is compactly contained in the old interior. -/
theorem outerFrontier_relative_open_coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier) {q : X}
    (hq : q ∈ frontier K.carrier) :
    ∃ N : Set X, IsOpen N ∧ q ∈ N ∧
      frontier (coordinateAnnulus K D) ∩ N ⊆ frontier K.carrier := by
  refine ⟨D.carrierᶜ, D.isCompact_carrier.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hqD
    have hqU := hDK hqD
    rw [← closure_sdiff_interior,
      K.isCompact_carrier.isClosed.closure_eq] at hq
    exact hq.2 hqU
  · intro x hx
    rw [frontier_coordinateAnnulus_eq K D hDK] at hx
    rcases hx.1 with hxOuter | hxInner
    · exact hxOuter
    · exact False.elim (hx.2 (by
        rw [D.carrier_eq_openCarrier_union_boundaryCarrier]
        exact Or.inr hxInner))

/-- Assemble the normalized two-boundary Perron package once the purely topological
connectedness and nonemptiness facts have been supplied. -/
def regularTwoBoundaryDomain_coordinateAnnulus
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X) (D : ComplexCoordinateDisk X)
    (hDK : D.carrier ⊆ interior K.carrier)
    (hpre : IsPreconnected (coordinateAnnulus K D))
    (hne : (coordinateAnnulus K D).Nonempty)
    (hfront : (frontier (coordinateAnnulus K D)).Nonempty) :
    RegularTwoBoundaryDomain (coordinateAnnulus K D) (frontier K.carrier) where
  isOpen := isOpen_coordinateAnnulus K D
  isPreconnected := hpre
  nonempty := hne
  compact_closure := isCompact_closure_coordinateAnnulus K D
  frontier_nonempty := hfront
  zero_subset_frontier := by
    intro q hq
    rw [frontier_coordinateAnnulus_eq K D hDK]
    exact Or.inl hq
  zero_compact := isCompact_frontier_carrier K
  barrier := fun q hq ↦ Classical.choice
    (exists_surfaceBarrier_coordinateAnnulus K D hDK hq)
  zero_relative_open := fun q hq ↦
    outerFrontier_relative_open_coordinateAnnulus K D hDK hq

end

end Submission.BorderedDiskUniformization
