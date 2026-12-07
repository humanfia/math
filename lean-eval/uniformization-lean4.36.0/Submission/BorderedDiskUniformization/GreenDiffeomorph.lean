import Submission.BorderedDiskUniformization.GreenDegree

set_option linter.style.haveILetI false

/-!
# The Green-map diffeomorphism

The degree-one Green map is locally biholomorphic in adapted charts.  Its
global bijectivity then upgrades it to a diffeomorphism of the two open
submanifolds, and finally to a partial diffeomorphism of the ambient surfaces.
-/

open LeanEval.Geometry Set Topology Metric Filter Complex Function
open scoped ContDiff Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- A simple holomorphic surface germ is represented by an analytic partial
diffeomorphism. -/
theorem exists_partialDiffeomorph_of_multiplicity_eq_one
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold mℂ ω X] [IsManifold mℂ ω Y]
    {F : X → Y} {x : X}
    (hF : ContMDiffAt mℂ mℂ ω F x)
    (hnc : ¬ EventuallyConst F (𝓝 x))
    (h1 : RS.multiplicity F x = 1) :
    ∃ Φ : PartialDiffeomorph mℂ mℂ X Y ω,
      x ∈ Φ.source ∧ EqOn F Φ Φ.source := by
  obtain ⟨A, -⟩ := RS.exists_adaptedChartsAt hF hnc univ_mem
  rw [h1] at A
  let e : OpenPartialHomeomorph X Y := A.e.trans A.e'.symm
  let Φ : PartialDiffeomorph mℂ mℂ X Y ω := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn mℂ mℂ ω (A.e'.symm ∘ A.e) e.source
      exact A.contMDiffOn_e'_symm.comp
        (A.contMDiffOn_e.mono inter_subset_left) inter_subset_right
    contMDiffOn_invFun := by
      change ContMDiffOn mℂ mℂ ω (A.e.symm ∘ A.e') e.target
      exact A.contMDiffOn_e_symm.comp
        (A.contMDiffOn_e'.mono inter_subset_left) inter_subset_right }
  refine ⟨Φ, ?_, ?_⟩
  · change x ∈ (A.e.trans A.e'.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨A.mem_source, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.symm_source, A.map_eq_zero,
      A.target_eq']
    exact mem_ball_self (pow_pos A.radius_pos 1)
  · intro z hz
    change z ∈ (A.e.trans A.e'.symm).source at hz
    change F z = A.e'.symm (A.e z)
    have h := A.eqOn_symm z hz.1
    simpa only [pow_one] using h

/-- The Green map is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_greenDiskMap
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    IsLocalDiffeomorph mℂ mℂ ω (greenDiskMap D) := by
  letI : IsManifold mℂ ω X := isManifold_omega_of_one inferInstance
  letI : ConnectedSpace (interiorOpen K) := by
    apply (interiorHomeomorph K H).connectedSpace_iff.mpr
    apply Subtype.connectedSpace
    exact Metric.isConnected_ball (by norm_num)
  have hF := contMDiff_greenDiskMap D
  have hne := greenDiskMap_not_const D
  have hbij := bijective_greenDiskMap H D
  intro x
  have hnc := RS.not_eventuallyConst hF hne x
  have h1 : RS.multiplicity (greenDiskMap D) x = 1 :=
    (RS.multiplicity_eq_one_iff_injOn (hF x) hnc).2
      ⟨univ, univ_mem, hbij.1.injOn⟩
  obtain ⟨Φ, hx, heq⟩ :=
    exists_partialDiffeomorph_of_multiplicity_eq_one (hF x) hnc h1
  exact ⟨Φ, hx, heq⟩

/-- The Green map as an analytic diffeomorphism between the two open
submanifolds. -/
def greenDiskDiffeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    Diffeomorph mℂ mℂ (interiorOpen K) unitBallOpen ω := by
  letI : IsManifold mℂ ω X := isManifold_omega_of_one inferInstance
  exact (isLocalDiffeomorph_greenDiskMap H D).diffeomorphOfBijective
    (bijective_greenDiskMap H D)

/-- Forget analyticity while retaining arbitrary finite smoothness. -/
def smoothPartialDiffeomorphOfAnalytic
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (Φ : PartialDiffeomorph mℂ mℂ X Y ω) :
    PartialDiffeomorph mℂ mℂ X Y ((⊤ : ℕ∞) : WithTop ℕ∞) where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp)

@[simp] theorem smoothPartialDiffeomorphOfAnalytic_source
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (Φ : PartialDiffeomorph mℂ mℂ X Y ω) :
    (smoothPartialDiffeomorphOfAnalytic Φ).source = Φ.source := rfl

@[simp] theorem smoothPartialDiffeomorphOfAnalytic_target
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (Φ : PartialDiffeomorph mℂ mℂ X Y ω) :
    (smoothPartialDiffeomorphOfAnalytic Φ).target = Φ.target := rfl

/-- Inclusion of an open submanifold into its ambient manifold, as a smooth
partial diffeomorphism. -/
def openSubsetInclusionPartialDiffeomorph
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : TopologicalSpace.Opens X) (hU : Nonempty U) :
    PartialDiffeomorph mℂ mℂ U X ((⊤ : ℕ∞) : WithTop ℕ∞) where
  toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe hU).toPartialEquiv
  open_source := (U.openPartialHomeomorphSubtypeCoe hU).open_source
  open_target := (U.openPartialHomeomorphSubtypeCoe hU).open_target
  contMDiffOn_toFun := by
    change ContMDiffOn mℂ mℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      ((↑) : U → X) univ
    exact (contMDiff_subtype_val (I := mℂ)
      (U := U) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contMDiffOn
  contMDiffOn_invFun := by
    let u := U.openPartialHomeomorphSubtypeCoe hU
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U u.symm u.target x).mp
    apply contMDiffWithinAt_id.congr_of_mem
    · intro y hy
      exact u.right_inv hy
    · exact hx

@[simp] theorem openSubsetInclusionPartialDiffeomorph_source
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : TopologicalSpace.Opens X) (hU : Nonempty U) :
    (openSubsetInclusionPartialDiffeomorph U hU).source = univ := rfl

@[simp] theorem openSubsetInclusionPartialDiffeomorph_target
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (U : TopologicalSpace.Opens X) (hU : Nonempty U) :
    (openSubsetInclusionPartialDiffeomorph U hU).target = U := by
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target U hU

@[simp] theorem smoothGreenDiskPartialDiffeomorph_source
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    (smoothPartialDiffeomorphOfAnalytic
      (greenDiskDiffeomorph H D).toPartialDiffeomorph).source = univ := rfl

@[simp] theorem smoothGreenDiskPartialDiffeomorph_target
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    (smoothPartialDiffeomorphOfAnalytic
      (greenDiskDiffeomorph H D).toPartialDiffeomorph).target = univ := rfl

theorem partialDiffeomorph_trans_source_of_right_eq_univ
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {n : WithTop ℕ∞} (Φ : PartialDiffeomorph mℂ mℂ X Y n)
    (Ψ : PartialDiffeomorph mℂ mℂ Y Z n) (hΨ : Ψ.source = univ) :
    (Φ.trans Ψ).source = Φ.source := by
  change Φ.source ∩ Φ ⁻¹' Ψ.source = Φ.source
  rw [hΨ]
  simp

theorem partialDiffeomorph_trans_target_of_left_eq_univ
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {n : WithTop ℕ∞} (Φ : PartialDiffeomorph mℂ mℂ X Y n)
    (Ψ : PartialDiffeomorph mℂ mℂ Y Z n) (hΦ : Φ.target = univ) :
    (Φ.trans Ψ).target = Ψ.target := by
  change Ψ.target ∩ Ψ.toPartialEquiv.symm ⁻¹' Φ.target = Ψ.target
  rw [hΦ]
  simp

theorem partialDiffeomorph_trans_apply
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {n : WithTop ℕ∞} (Φ : PartialDiffeomorph mℂ mℂ X Y n)
    (Ψ : PartialDiffeomorph mℂ mℂ Y Z n) (x : X) :
    Φ.trans Ψ x = Ψ (Φ x) := rfl

/-- The Green diffeomorphism, viewed in the ambient source and target. -/
def ambientGreenPartialDiffeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    PartialDiffeomorph mℂ mℂ X ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  (openSubsetInclusionPartialDiffeomorph (interiorOpen K) ⟨greenCenter D⟩).symm |>.trans
    (smoothPartialDiffeomorphOfAnalytic
      (greenDiskDiffeomorph H D).toPartialDiffeomorph) |>.trans
    (openSubsetInclusionPartialDiffeomorph unitBallOpen ⟨unitBallZero⟩)

@[simp] theorem ambientGreenPartialDiffeomorph_source
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    (ambientGreenPartialDiffeomorph H D).source = interior K.carrier := by
  let iU := openSubsetInclusionPartialDiffeomorph
    (interiorOpen K) (show Nonempty (interiorOpen K) from ⟨greenCenter D⟩)
  let Φ := smoothPartialDiffeomorphOfAnalytic
    (greenDiskDiffeomorph H D).toPartialDiffeomorph
  let iV := openSubsetInclusionPartialDiffeomorph
    unitBallOpen (show Nonempty unitBallOpen from ⟨unitBallZero⟩)
  change ((iU.symm.trans Φ).trans iV).source = interior K.carrier
  rw [partialDiffeomorph_trans_source_of_right_eq_univ _ _
      (openSubsetInclusionPartialDiffeomorph_source unitBallOpen _),
    partialDiffeomorph_trans_source_of_right_eq_univ _ _
      (smoothGreenDiskPartialDiffeomorph_source H D)]
  change iU.target = interior K.carrier
  calc
    iU.target = (interiorOpen K : Set X) :=
      openSubsetInclusionPartialDiffeomorph_target (interiorOpen K)
        (show Nonempty (interiorOpen K) from ⟨greenCenter D⟩)
    _ = interior K.carrier := rfl

@[simp] theorem ambientGreenPartialDiffeomorph_target
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) :
    (ambientGreenPartialDiffeomorph H D).target = ball (0 : ℂ) 1 := by
  let iU := openSubsetInclusionPartialDiffeomorph
    (interiorOpen K) (show Nonempty (interiorOpen K) from ⟨greenCenter D⟩)
  let Φ := smoothPartialDiffeomorphOfAnalytic
    (greenDiskDiffeomorph H D).toPartialDiffeomorph
  let iV := openSubsetInclusionPartialDiffeomorph
    unitBallOpen (show Nonempty unitBallOpen from ⟨unitBallZero⟩)
  change ((iU.symm.trans Φ).trans iV).target = ball (0 : ℂ) 1
  have hleft : (iU.symm.trans Φ).target = univ := by
    rw [partialDiffeomorph_trans_target_of_left_eq_univ _ _]
    · exact smoothGreenDiskPartialDiffeomorph_target H D
    · change iU.source = univ
      exact openSubsetInclusionPartialDiffeomorph_source (interiorOpen K)
        (show Nonempty (interiorOpen K) from ⟨greenCenter D⟩)
  rw [partialDiffeomorph_trans_target_of_left_eq_univ _ _ hleft]
  calc
    iV.target = (unitBallOpen : Set ℂ) :=
      openSubsetInclusionPartialDiffeomorph_target unitBallOpen
        (show Nonempty unitBallOpen from ⟨unitBallZero⟩)
    _ = ball (0 : ℂ) 1 := rfl

theorem ambientGreenPartialDiffeomorph_apply
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) {x : X} (hx : x ∈ interior K.carrier) :
    ambientGreenPartialDiffeomorph H D x = D.map x := by
  let iU := openSubsetInclusionPartialDiffeomorph (interiorOpen K)
    (show Nonempty (interiorOpen K) from ⟨greenCenter D⟩)
  have hxu : x ∈ iU.target := by
    rw [openSubsetInclusionPartialDiffeomorph_target]
    exact hx
  have hu : iU.symm x = (⟨x, hx⟩ : interiorOpen K) := by
    apply Subtype.ext
    exact iU.right_inv hxu
  let Φ := smoothPartialDiffeomorphOfAnalytic
    (greenDiskDiffeomorph H D).toPartialDiffeomorph
  let iV := openSubsetInclusionPartialDiffeomorph unitBallOpen
    (show Nonempty unitBallOpen from ⟨unitBallZero⟩)
  change (iU.symm.trans Φ).trans iV x = D.map x
  rw [partialDiffeomorph_trans_apply, partialDiffeomorph_trans_apply]
  change ((greenDiskDiffeomorph H D) (iU.symm x) : ℂ) = D.map x
  rw [hu]
  rfl

@[simp] theorem ambientGreenPartialDiffeomorph_center
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (H : K.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (D : GreenMapData K a) : ambientGreenPartialDiffeomorph H D a = 0 := by
  change ambientGreenPartialDiffeomorph H D (greenCenter D : X) = 0
  rw [ambientGreenPartialDiffeomorph_apply H D (greenCenter D).property]
  exact D.map_zero

end

end Submission.BorderedDiskUniformization
