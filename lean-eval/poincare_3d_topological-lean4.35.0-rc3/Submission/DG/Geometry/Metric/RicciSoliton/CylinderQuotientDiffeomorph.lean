-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ProjectiveSpace/PuncturedThreeManifold.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderQuotientDiffeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ProjectiveSpace.PuncturedThree
import Submission.DG.Topology.ProjectiveSpace.Manifold
import Submission.DG.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
import Submission.DG.Geometry.Metric.RicciSoliton.CylinderQuotients
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Geometry.Metric.ProjectiveSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/PuncturedThreeManifold.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open TopologicalSpace

namespace DifferentialGeometry

local instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩
local instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 4)) = 3 + 1) := ⟨by simp⟩

instance puncturedRealProjectiveThreeSpaceChartedSpace :
    ChartedSpace (EuclideanSpace Real (Fin 3)) PuncturedRealProjectiveThreeSpace :=
  inferInstanceAs (ChartedSpace (EuclideanSpace Real (Fin 3))
    (⟨{q : RealProjectiveThreeSpace | q ≠ realProjectiveThreeSpacePuncture},
      isOpen_compl_singleton⟩ : Opens RealProjectiveThreeSpace))

instance puncturedRealProjectiveThreeSpaceIsManifold :
    IsManifold (𝓡 3) ∞ PuncturedRealProjectiveThreeSpace :=
  inferInstanceAs (IsManifold (𝓡 3) ∞
    (⟨{q : RealProjectiveThreeSpace | q ≠ realProjectiveThreeSpacePuncture},
      isOpen_compl_singleton⟩ : Opens RealProjectiveThreeSpace))

instance threeSphereAwayFromRealProjectivePunctureChartedSpace :
    ChartedSpace (EuclideanSpace Real (Fin 3))
      threeSphereAwayFromRealProjectivePuncture :=
  inferInstanceAs (ChartedSpace (EuclideanSpace Real (Fin 3))
    (⟨threeSphereAwayFromRealProjectivePuncture,
      isOpen_threeSphereAwayFromRealProjectivePuncture⟩ :
      Opens (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)))

instance threeSphereAwayFromRealProjectivePunctureIsManifold :
    IsManifold (𝓡 3) ∞ threeSphereAwayFromRealProjectivePuncture :=
  inferInstanceAs (IsManifold (𝓡 3) ∞
    (⟨threeSphereAwayFromRealProjectivePuncture,
      isOpen_threeSphereAwayFromRealProjectivePuncture⟩ :
      Opens (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)))

private theorem twoSphereProdRealToThreeSphere_contMDiff :
    ContMDiff ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 3) ∞
      (fun x => (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x).1) := by
  let split : EuclideanSpace Real (Fin 4) ≃L[Real]
      EuclideanSpace Real (Fin 3) × EuclideanSpace Real (Fin 1) :=
    EuclideanSpace.finAddEquivProd (𝕜 := Real) (n := 3) (m := 1)
  let v : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real →
      EuclideanSpace Real (Fin 4) :=
    fun x => split.symm (x.1.1, WithLp.toLp 2 (fun _ => x.2))
  have hv : ContMDiff ((𝓡 2).prod 𝓘(Real, Real))
      𝓘(Real, EuclideanSpace Real (Fin 4)) ∞ v := by
    apply split.symm.contDiff.contMDiff.comp
    apply ContMDiff.prodMk_space
    · exact contMDiff_coe_sphere.comp contMDiff_fst
    · have hline : ContMDiff ((𝓡 2).prod 𝓘(Real, Real))
          𝓘(Real, EuclideanSpace Real (Fin 1)) ∞
          (fun x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real =>
            x.2 • (WithLp.toLp 2 (fun _ : Fin 1 => (1 : Real)))) :=
        contMDiff_snd.smul contMDiff_const
      apply hline.congr
      intro x
      ext i
      simp
  have hne (x) : v x ≠ 0 := by
    intro h
    have hf := congrArg (fun z => (split z).1) h
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, map_zero] at hf
    exact ne_zero_of_mem_unit_sphere x.1 hf
  have hn : ContMDiff ((𝓡 2).prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun x => ‖v x‖⁻¹) := by
    intro x
    exact ((contDiffAt_norm Real (hne x)).comp_contMDiffAt hv.contMDiffAt).inv₀
      (norm_ne_zero_iff.mpr (hne x))
  have hnrm : ContMDiff ((𝓡 2).prod 𝓘(Real, Real))
      𝓘(Real, EuclideanSpace Real (Fin 4)) ∞ (fun x => ‖v x‖⁻¹ • v x) := hn.smul hv
  have hmem (x) : ‖v x‖⁻¹ • v x ∈ Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]
  have hs := hnrm.codRestrict_sphere (n := 3) hmem
  apply hs.congr
  intro x
  apply Subtype.ext
  change 1 • ‖v x‖⁻¹ • v x = ‖v x‖⁻¹ • v x
  rw [one_smul]

private theorem threeSphereAwayFromRealProjectivePunctureToTwoSphereProdReal_contMDiff :
    ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(Real, Real)) ∞
      twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm := by
  let split : EuclideanSpace Real (Fin 4) ≃L[Real]
      EuclideanSpace Real (Fin 3) × EuclideanSpace Real (Fin 1) :=
    EuclideanSpace.finAddEquivProd (𝕜 := Real) (n := 3) (m := 1)
  let u : threeSphereAwayFromRealProjectivePuncture → EuclideanSpace Real (Fin 3) :=
    fun z => (split z.1.1).1
  let t : threeSphereAwayFromRealProjectivePuncture → Real :=
    fun z => (split z.1.1).2 0
  have hsphere : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : threeSphereAwayFromRealProjectivePuncture →
        Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) :=
    contMDiff_subtype_val (U := ⟨_, isOpen_threeSphereAwayFromRealProjectivePuncture⟩)
  have hsplit := split.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hsphere)
  have hu : ContMDiff (𝓡 3) 𝓘(Real, EuclideanSpace Real (Fin 3)) ∞ u :=
    (ContinuousLinearMap.fst Real (EuclideanSpace Real (Fin 3))
      (EuclideanSpace Real (Fin 1))).contDiff.contMDiff.comp hsplit
  have ht : ContMDiff (𝓡 3) 𝓘(Real, Real) ∞ t :=
    (PiLp.proj 2 (fun _ : Fin 1 => Real) 0).contDiff.contMDiff.comp
      ((ContinuousLinearMap.snd Real (EuclideanSpace Real (Fin 3))
        (EuclideanSpace Real (Fin 1))).contDiff.contMDiff.comp hsplit)
  have hne (z) : u z ≠ 0 := by
    intro h
    have hnorm := norm_eq_of_mem_sphere
      (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm z).1
    change ‖1 • ‖u z‖⁻¹ • u z‖ = 1 at hnorm
    simp [h] at hnorm
  have hn : ContMDiff (𝓡 3) 𝓘(Real, Real) ∞ (fun z => ‖u z‖⁻¹) := by
    intro z
    exact ((contDiffAt_norm Real (hne z)).comp_contMDiffAt hu.contMDiffAt).inv₀
      (norm_ne_zero_iff.mpr (hne z))
  have hmem (z) : ‖u z‖⁻¹ • u z ∈ Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne z))]
  have hy := (hn.smul hu).codRestrict_sphere (n := 2) hmem
  apply (hy.prodMk (ht.smul hn)).congr
  intro z
  apply Prod.ext
  · apply Subtype.ext
    change 1 • ‖u z‖⁻¹ • u z = ‖u z‖⁻¹ • u z
    rw [one_smul]
  · change t z / ‖u z‖ = t z * ‖u z‖⁻¹
    exact div_eq_mul_inv _ _

noncomputable def twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture :
    (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
      (𝓡 2).prod 𝓘(Real, Real), 𝓡 3⟯ threeSphereAwayFromRealProjectivePuncture where
  toEquiv := twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.toEquiv
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff
      (⟨_, isOpen_threeSphereAwayFromRealProjectivePuncture⟩ :
        Opens (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)) _).mp
      twoSphereProdRealToThreeSphere_contMDiff
  contMDiff_invFun := threeSphereAwayFromRealProjectivePunctureToTwoSphereProdReal_contMDiff

@[simp] theorem twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture x =
      twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x := rfl

@[simp] theorem twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture_symm_apply
    (z : threeSphereAwayFromRealProjectivePuncture) :
    twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture.symm z =
      twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm z := rfl

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/PuncturedThreeManifold.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderQuotientDiffeomorph.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Filter Topology

namespace DifferentialGeometry.Geometry

local instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩

noncomputable def cylinderAntipodalQuotientDiffeomorph :
    CylinderAntipodalQuotient ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real),
      (𝓡 2).prod 𝓘(Real, Real)⟯ RealProjectivePlane × Real where
  toEquiv := cylinderAntipodalQuotientHomeomorph.toEquiv
  contMDiff_toFun := by
    apply cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
      cylinderAntipodalQuotientMap_surjective
    change ContMDiff ((𝓡 2).prod 𝓘(Real, Real))
      ((𝓡 2).prod 𝓘(Real, Real)) ∞
      (fun x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real =>
        (realProjectivePlaneQuotientMap x.1, x.2))
    exact ((realProjectiveSpaceQuotientMap_isLocalDiffeomorph
      (E := EuclideanSpace Real (Fin 3)) (n := 2)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := by
    rintro ⟨y, s⟩
    obtain ⟨x, rfl⟩ := realProjectivePlaneQuotientMap_surjective y
    let hlocal := realProjectiveSpaceQuotientMap_isLocalDiffeomorph
      (E := EuclideanSpace Real (Fin 3)) (n := 2) x
    have hinv : ContMDiffAt ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 2) ∞
        (fun z : RealProjectivePlane × Real => hlocal.localInverse z.1)
        (realProjectivePlaneQuotientMap x, s) :=
      hlocal.contMDiffAt_localInverse.comp
        (f := fun z : RealProjectivePlane × Real => z.1)
        (realProjectivePlaneQuotientMap x, s) contMDiffAt_fst
    have hsmooth := cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff.contMDiffAt.comp
      (realProjectivePlaneQuotientMap x, s) (hinv.prodMk contMDiffAt_snd)
    apply hsmooth.congr_of_eventuallyEq
    have hevent := hlocal.localInverse_eventuallyEq_right.comp_tendsto
      (continuous_fst.tendsto (realProjectivePlaneQuotientMap x, s))
    filter_upwards [hevent] with z hz
    change cylinderAntipodalQuotientHomeomorph.symm z =
      cylinderAntipodalQuotientMap (hlocal.localInverse z.1, z.2)
    apply cylinderAntipodalQuotientHomeomorph.injective
    rw [Homeomorph.apply_symm_apply, cylinderAntipodalQuotientHomeomorph_apply]
    exact Prod.ext hz.symm rfl

@[simp] theorem cylinderAntipodalQuotientDiffeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderAntipodalQuotientDiffeomorph (cylinderAntipodalQuotientMap x) =
      (realProjectivePlaneQuotientMap x.1, x.2) := rfl

@[simp] theorem cylinderAntipodalQuotientDiffeomorph_symm_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real) :
    cylinderAntipodalQuotientDiffeomorph.symm (realProjectivePlaneQuotientMap x, s) =
      cylinderAntipodalQuotientMap (x, s) := rfl

noncomputable def cylinderDiagonalQuotientDiffeomorph :
    CylinderDiagonalQuotient ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), 𝓡 3⟯
      PuncturedRealProjectiveThreeSpace where
  toEquiv := cylinderDiagonalQuotientHomeomorph.toEquiv
  contMDiff_toFun := by
    apply cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
      cylinderDiagonalQuotientMap_surjective
    apply (ContMDiff.subtypeVal_comp_iff
      (⟨{q : RealProjectiveThreeSpace | q ≠ realProjectiveThreeSpacePuncture},
        isOpen_compl_singleton⟩ : TopologicalSpace.Opens RealProjectiveThreeSpace) _).mp
    change ContMDiff ((𝓡 2).prod 𝓘(Real, Real)) (𝓡 3) ∞
      (fun x => realProjectiveSpaceQuotientMap
        (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture x).1)
    let _ : Fact (Module.finrank Real (EuclideanSpace Real (Fin 4)) = 3 + 1) := ⟨by simp⟩
    exact (realProjectiveSpaceQuotientMap_isLocalDiffeomorph
      (E := EuclideanSpace Real (Fin 4)) (n := 3)).contMDiff.comp
      ((contMDiff_subtype_val (U := ⟨_, isOpen_threeSphereAwayFromRealProjectivePuncture⟩)).comp
        twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture.contMDiff)
  contMDiff_invFun := by
    intro y
    let _ : Fact (Module.finrank Real (EuclideanSpace Real (Fin 4)) = 3 + 1) := ⟨by simp⟩
    obtain ⟨z, hz⟩ := realProjectiveSpaceQuotientMap_surjective y.1
    let z' : threeSphereAwayFromRealProjectivePuncture := ⟨z, by
      change realProjectiveSpaceQuotientMap z ≠ realProjectiveThreeSpacePuncture
      rw [hz]
      exact y.2⟩
    have hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
        (fun z : threeSphereAwayFromRealProjectivePuncture => realProjectiveSpaceQuotientMap z.1) :=
      isLocalDiffeomorph_restrict_open
        (⟨_, isOpen_threeSphereAwayFromRealProjectivePuncture⟩ :
          TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1))
        (realProjectiveSpaceQuotientMap_isLocalDiffeomorph.isLocalDiffeomorphOn _)
    let hlocal := hp z'
    have hv : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (Subtype.val : PuncturedRealProjectiveThreeSpace → RealProjectiveThreeSpace) y :=
      (contMDiff_subtype_val (U :=
        ⟨{q : RealProjectiveThreeSpace | q ≠ realProjectiveThreeSpacePuncture},
          isOpen_compl_singleton⟩)).contMDiffAt
    have hi : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (fun q : PuncturedRealProjectiveThreeSpace => hlocal.localInverse q.1) y := by
      have hl := hlocal.contMDiffAt_localInverse
      change ContMDiffAt (𝓡 3) (𝓡 3) ∞ hlocal.localInverse
        (realProjectiveSpaceQuotientMap z) at hl
      rw [hz] at hl
      exact hl.comp y hv
    have hsmooth := cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff.contMDiffAt.comp y
      (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture.symm.contMDiff
        |>.contMDiffAt.comp y hi)
    apply hsmooth.congr_of_eventuallyEq
    have hevent := hlocal.localInverse_eventuallyEq_right
    change (fun q => realProjectiveSpaceQuotientMap (hlocal.localInverse q).1) =ᶠ[
      𝓝 (realProjectiveSpaceQuotientMap z)] id at hevent
    rw [hz] at hevent
    have hevent' := hevent.comp_tendsto (continuous_subtype_val.tendsto y)
    filter_upwards [hevent'] with q hq
    change cylinderDiagonalQuotientHomeomorph.symm q =
      cylinderDiagonalQuotientMap
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm
          (hlocal.localInverse q.1))
    rw [← cylinderDiagonalQuotientHomeomorph_symm_apply]
    congr 1
    exact Subtype.ext hq.symm

@[simp] theorem cylinderDiagonalQuotientDiffeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientDiffeomorph (cylinderDiagonalQuotientMap x) =
      ⟨realProjectiveSpaceQuotientMap
          (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture x).1,
        (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture x).2⟩ := rfl

@[simp] theorem cylinderDiagonalQuotientDiffeomorph_symm_apply
    (z : threeSphereAwayFromRealProjectivePuncture) :
    cylinderDiagonalQuotientDiffeomorph.symm
        ⟨realProjectiveSpaceQuotientMap z.1, z.2⟩ =
      cylinderDiagonalQuotientMap
        (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture.symm z) :=
  cylinderDiagonalQuotientHomeomorph_symm_apply z

theorem cylinderAntipodalQuotientDiffeomorph_potential
    (x : RealProjectivePlane × Real) :
    cylinderAntipodalQuotientPotential (cylinderAntipodalQuotientDiffeomorph.symm x) =
      1 + x.2 ^ 2 / 4 := by
  obtain ⟨y, hy⟩ := realProjectivePlaneQuotientMap_surjective x.1
  have heq : x = (realProjectivePlaneQuotientMap y, x.2) := Prod.ext hy.symm rfl
  rw [heq, cylinderAntipodalQuotientDiffeomorph_symm_apply,
    cylinderAntipodalQuotientPotential_apply, roundThreeCylinderShrinkerPotential_apply]

theorem cylinderDiagonalQuotientDiffeomorph_potential
    (z : threeSphereAwayFromRealProjectivePuncture) :
    cylinderDiagonalQuotientPotential
        (cylinderDiagonalQuotientDiffeomorph.symm
          ⟨realProjectiveSpaceQuotientMap z.1, z.2⟩) =
      1 + (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture.symm z).2 ^ 2 /
        4 := by
  rw [cylinderDiagonalQuotientDiffeomorph_symm_apply,
    cylinderDiagonalQuotientPotential_apply, roundThreeCylinderShrinkerPotential_apply]

private theorem roundProjectiveQuotientMap_inner
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) x) :
    (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)).inner
      (realProjectivePlaneQuotientMap x)
      (mfderiv (𝓡 2) (𝓡 2) realProjectivePlaneQuotientMap x v)
      (mfderiv (𝓡 2) (𝓡 2) realProjectivePlaneQuotientMap x w) =
      (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)).inner x v w := by
  have hround := congrArg
    (fun k : SmoothRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) =>
      k.inner x v w)
    (localPullMetric_roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))
  exact hround

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem sphereRealProduct_inner
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace Real (Fin 2)) M]
    [T2Space M]
    [IsManifold (𝓡 2) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 2) M) (h : SmoothRiemannianMetric 𝓘(Real, Real) Real)
    (x : M × Real) (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    (g.prod h).inner x v w = g.inner x.1 v.1 w.1 + h.inner x.2 v.2 w.2 := by
  exact SmoothRiemannianMetric.prod_inner g h x v w

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem cylinderProjectiveQuotientMap_inner
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    ((scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := Real))).inner
      (realProjectivePlaneQuotientMap x.1, x.2)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        (Prod.map realProjectivePlaneQuotientMap id) x v)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        (Prod.map realProjectivePlaneQuotientMap id) x w) =
      roundThreeCylinderShrinkerMetric.inner x v w := by
  change EuclideanSpace Real (Fin 2) × Real at v w
  have hp : MDifferentiable (𝓡 2) (𝓡 2) realProjectivePlaneQuotientMap :=
    (realProjectiveSpaceQuotientMap_isLocalDiffeomorph
      (E := EuclideanSpace Real (Fin 3)) (n := 2)).mdifferentiable (by simp)
  erw [mfderiv_prodMap hp.mdifferentiableAt mdifferentiable_id.mdifferentiableAt,
    sphereRealProduct_inner, roundThreeCylinderShrinkerMetric, sphereRealProduct_inner]
  change (scaleMetric 2 (by norm_num)
      (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).inner
      (realProjectivePlaneQuotientMap x.1)
      (mfderiv (𝓡 2) (𝓡 2) realProjectivePlaneQuotientMap x.1 v.1)
      (mfderiv (𝓡 2) (𝓡 2) realProjectivePlaneQuotientMap x.1 w.1) +
      (euclideanMetric (E := Real)).inner x.2
        (mfderiv 𝓘(Real, Real) 𝓘(Real, Real) id x.2 v.2)
        (mfderiv 𝓘(Real, Real) 𝓘(Real, Real) id x.2 w.2) =
    roundTwoSphereShrinkerMetric.inner x.1 v.1 w.1 +
      (euclideanMetric (E := Real)).inner x.2 v.2 w.2
  erw [scaleMetric_inner]
  erw [roundProjectiveQuotientMap_inner]
  erw [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
    roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2), mfderiv_id]
  norm_num
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem cylinderAntipodalQuotientDiffeomorph_pullbackMetric :
    Diffeomorph.pullbackMetricCross
      ((scaleMetric 2 (by norm_num)
        (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := Real))) cylinderAntipodalQuotientDiffeomorph =
      cylinderAntipodalQuotientMetric := by
  apply localPullMetric_injective_of_surjective cylinderAntipodalQuotientMap
    cylinderAntipodalQuotientMap_isLocalDiffeomorph
    cylinderAntipodalQuotientMap_surjective
  rw [localPullMetric_cylinderAntipodalQuotientMetric]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hchain :
      mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        (Prod.map realProjectivePlaneQuotientMap id) x =
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
        cylinderAntipodalQuotientDiffeomorph (cylinderAntipodalQuotientMap x)).comp
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real))
          cylinderAntipodalQuotientMap x) :=
    mfderiv_comp x
      (cylinderAntipodalQuotientDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  have hv := DFunLike.congr_fun hchain v
  have hw := DFunLike.congr_fun hchain w
  rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
  have h := cylinderProjectiveQuotientMap_inner x v w
  rw [hv, hw] at h
  exact h

end DifferentialGeometry.Geometry

end

section
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient

theorem exists_diffeomorph_puncturedRealProjectiveThreeSpace :
    ∃ e : CylinderDiagonalQuotient ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), 𝓡 3⟯
        PuncturedRealProjectiveThreeSpace,
      ∀ p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real,
        e (proj p) =
          ⟨realProjectiveSpaceQuotientMap
            (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture p).1,
            (twoSphereProdRealDiffeomorphThreeSphereAwayFromRealProjectivePuncture p).2⟩ := by
  exact ⟨DifferentialGeometry.Geometry.cylinderDiagonalQuotientDiffeomorph,
    DifferentialGeometry.Geometry.cylinderDiagonalQuotientDiffeomorph_apply⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/CylinderQuotientDiffeomorph.lean ======
