-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SmoothBoundaryPlane.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryAnnulusEmbedding.lean, DifferentialGeometry/Topology/PiecewiseLinear/RadialAnnulusSqueeze.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusTamingSteps.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Topology.Manifold.PartialChartEmbedding
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Atlas
import Submission.DG.Topology.InvarianceOfDomainManifold
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Geometry.Boundary.Manifold.Basic
import Submission.DG.Geometry.Boundary.Model.EuclideanHalfSpace
import Submission.DG.Topology.PiecewiseLinear.RadialBandPush
import Submission.DG.External.Schoenflies.Plane
import Submission.DG.Topology.PiecewiseLinear.PrismAnnulusChart
import Submission.DG.Topology.Homeomorph.ConjugateFamily

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothBoundaryPlane.lean ======
section


open Set Metric Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isSmoothEmbedding_plane_boundary_subset
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {O : Set M} (hO : IsOpen O) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hxO : x ∈ O) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → M, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧
      range f ⊆ (𝓡∂ 3).boundary M ∧ range f ⊆ O := by
  classical
  set ψ := chartAt (EuclideanHalfSpace 3) x with hψdef
  have hbd : ∀ y ∈ ψ.source, y ∈ (𝓡∂ 3).boundary M ↔ (ψ y).val 0 = 0 := by
    intro y hy
    have h := isBoundaryPoint_iff_any_chart_real (𝓡∂ 3) hy
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.trans ⟨fun h' => h'.symm, fun h' => h'.symm⟩
  have hxs : x ∈ ψ.source := mem_chart_source _ x
  set c : EuclideanSpace ℝ (Fin 3) := (ψ x).val with hcdef
  have hc0 : c 0 = 0 := (hbd x hxs).mp hx
  set c' : EuclideanSpace ℝ (Fin 2) := ((normalFirstEquiv 2).symm c).1 with hc'def
  have hcc : normalFirstEquiv 2 (c', 0) = c := by
    have h2 : ((normalFirstEquiv 2).symm c).2 = 0 := by
      have h := normalFirstEquiv_zero 2 ((normalFirstEquiv 2).symm c)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      rw [← h]
      exact hc0
    have hp : (c', (0 : ℝ)) = (normalFirstEquiv 2).symm c := Prod.ext rfl h2.symm
    rw [hp, ContinuousLinearEquiv.apply_symm_apply]
  let ι : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 3 := fun w =>
    ⟨normalFirstEquiv 2 (w, 0), by rw [normalFirstEquiv_zero]⟩
  have hιc : Continuous ι :=
    ((normalFirstEquiv 2).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hιemb : IsEmbedding ι := by
    refine Function.LeftInverse.isEmbedding (f := fun y : EuclideanHalfSpace 3 =>
      ((normalFirstEquiv 2).symm y.val).1) (fun w => ?_)
      (continuous_fst.comp ((normalFirstEquiv 2).symm.continuous.comp continuous_subtype_val))
      hιc
    change ((normalFirstEquiv 2).symm (normalFirstEquiv 2 (w, 0))).1 = w
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hιx : ι c' = ψ x := Subtype.ext hcc
  let V : Set (EuclideanHalfSpace 3) := ψ.target ∩ ψ.symm ⁻¹' O
  have hV : IsOpen V := ψ.isOpen_inter_preimage_symm hO
  have hxV : ψ x ∈ V := ⟨ψ.map_source hxs, by
    change ψ.symm (ψ x) ∈ O
    rw [ψ.left_inv hxs]
    exact hxO⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp (hV.preimage hιc) c' (by
    change ι c' ∈ V
    rw [hιx]
    exact hxV)
  let A : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c')
  have hAs : ∀ y, A.symm y = r⁻¹ • (-c' + y) := by
    intro y
    rw [Homeomorph.symm_trans_apply, Homeomorph.smulOfNeZero_symm_apply]
    rfl
  let τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univUnitBall.trans A.toOpenPartialHomeomorph
  have hτs : τ.source = univ := by
    simp [τ, OpenPartialHomeomorph.univUnitBall_source]
  have hτapp : ∀ v, τ v = c' + r • OpenPartialHomeomorph.univUnitBall v := fun v => rfl
  have hτt : ∀ y ∈ τ.target, A.symm y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    have h2 : A.symm y ∈ OpenPartialHomeomorph.univUnitBall.target := hy.2
    rwa [OpenPartialHomeomorph.univUnitBall_target] at h2
  have hτball : ∀ v, τ v ∈ ball c' r := by
    intro v
    have hu : OpenPartialHomeomorph.univUnitBall v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      have h := OpenPartialHomeomorph.univUnitBall.map_source
        (x := v) (by rw [OpenPartialHomeomorph.univUnitBall_source]; exact mem_univ v)
      rwa [OpenPartialHomeomorph.univUnitBall_target] at h
    rw [mem_ball_zero_iff] at hu
    rw [hτapp, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [norm_nonneg (OpenPartialHomeomorph.univUnitBall v)]
  have hτc : ContDiffOn ℝ ∞ τ τ.source := by
    change ContDiffOn ℝ ∞ (fun v => c' + r • OpenPartialHomeomorph.univUnitBall v) τ.source
    exact (contDiff_const.add
      (OpenPartialHomeomorph.contDiff_univUnitBall.const_smul r)).contDiffOn
  have hτsc : ContDiffOn ℝ ∞ τ.symm τ.target := by
    have hAc : ContDiff ℝ ∞ (A.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      rw [show (A.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun y => r⁻¹ • (-c' + y) from funext hAs]
      exact (contDiff_const.add contDiff_id).const_smul r⁻¹
    change ContDiffOn ℝ ∞ (fun y => OpenPartialHomeomorph.univUnitBall.symm (A.symm y)) τ.target
    exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp hAc.contDiffOn hτt
  have hτmax : τ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2)) :=
    DifferentialGeometry.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn τ
      (contMDiffOn_iff_contDiffOn.mpr hτc) (contMDiffOn_iff_contDiffOn.mpr hτsc)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 3 := fun v => ι (τ v)
  have hgemb : IsEmbedding g := hιemb.comp (τ.isOpenEmbedding hτs).isEmbedding
  have hgimm : IsImmersion (𝓡 2) (𝓡∂ 3) ∞ g := by
    apply IsImmersionOfComplement.isImmersion (F := ℝ)
    intro v
    apply IsImmersionAtOfComplement.mk_of_charts (normalFirstEquiv 2) τ
      (chartAt (EuclideanHalfSpace 3) (g v)) (by rw [hτs]; exact mem_univ v)
      (mem_chart_source _ _) hτmax (IsManifold.chart_mem_maximalAtlas (g v))
    · intro w _
      rw [mem_preimage, chartAt_self_eq]
      exact mem_univ _
    · intro u hu
      have hu' : u ∈ τ.target := by
        simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
          preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, id_eq] using hu
      change ((ι (τ (τ.symm u))).val : EuclideanSpace ℝ (Fin 3)) = normalFirstEquiv 2 (u, 0)
      rw [τ.right_inv hu']
  have hgV : ∀ v, g v ∈ V := fun v => hrV (hτball v)
  let Ψ : PartialDiffeomorph (𝓡∂ 3) (𝓡∂ 3) (EuclideanHalfSpace 3) M ∞ :=
    { toPartialEquiv := ψ.symm.toPartialEquiv
      open_source := ψ.open_target
      open_target := ψ.open_source
      contMDiffOn_toFun := contMDiffOn_chart_symm (x := x)
      contMDiffOn_invFun := contMDiffOn_chart (x := x) }
  have hf := isSmoothEmbedding_comp_partialDiffeomorph Ψ ⟨hgimm, hgemb⟩ (by
    rintro _ ⟨v, rfl⟩
    exact (hgV v).1)
  refine ⟨Ψ ∘ g, hf, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    have hvt := (hgV v).1
    have hys : ψ.symm (g v) ∈ ψ.source := ψ.map_target hvt
    refine (hbd _ hys).mpr ?_
    rw [ψ.right_inv hvt]
    exact normalFirstEquiv_zero 2 (τ v, 0)
  · rintro _ ⟨v, rfl⟩
    exact (hgV v).2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothBoundaryPlane.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryAnnulusEmbedding.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem inclEuclidean_three_eq_normalFirstEquiv (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanHalfSpaceInstance.inclEuclidean 3 w = normalFirstEquiv 2 (w, 0) := by
  have h := EuclideanHalfSpaceInstance.inclEuclideanCLM_succ_apply 2 w
  exact h

theorem isSmoothEmbedding_coe_of_boundary_openPartialHomeomorph
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) N]
    [IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ N]
    (F : OpenPartialHomeomorph N (BoundaryManifold (𝓡∂ 3) M)) (hFs : F.source = univ)
    (hF : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ F univ)
    (hFi : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      F.symm F.target) :
    IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (fun x => (F x : M)) := by
  classical
  let _ : Nonempty (HasSmoothBoundary.boundaryH (I := 𝓡∂ 3)) :=
    ⟨(0 : EuclideanSpace ℝ (Fin 2))⟩
  let Λ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (normalFirstEquiv 1).symm
  have hI1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ∞
      ((𝓡 1).prod 𝓘(ℝ, ℝ)) := ModelWithCorners.contMDiff _
  have hI2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      ((𝓡 1).prod 𝓘(ℝ, ℝ)).symm := by
    have := ((𝓡 1).prod 𝓘(ℝ, ℝ)).contMDiffOn_symm (n := ∞)
    rwa [ModelWithCorners.range_eq_univ, contMDiffOn_univ] at this
  let Φ₀ : EuclideanSpace ℝ (Fin 2) ≃ₜ ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ :=
    Λ.toHomeomorph.trans ((𝓡 1).prod 𝓘(ℝ, ℝ)).toHomeomorph.symm
  have hΦ₀app : ∀ w, Φ₀ w = ((𝓡 1).prod 𝓘(ℝ, ℝ)).symm (Λ w) := fun w => rfl
  have hΦ₀sapp : ∀ u, Φ₀.symm u = Λ.symm ((𝓡 1).prod 𝓘(ℝ, ℝ) u) := fun u => rfl
  have hΦ₀ : ContMDiff (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Φ₀ :=
    (hI2.comp (Λ.contDiff.contMDiff (n := ∞))).congr fun w => (hΦ₀app w).symm
  have hΦ₀i : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞
      Φ₀.symm :=
    ((Λ.symm.contDiff.contMDiff (n := ∞)).comp hI1).congr fun u => (hΦ₀sapp u).symm
  refine ⟨?_, IsEmbedding.subtypeVal.comp (F.isOpenEmbedding hFs).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro x
  set y := F x with hydef
  let b := chartAt (HasSmoothBoundary.boundaryH (I := 𝓡∂ 3)) y
  have hb : b ∈ IsManifold.maximalAtlas (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞
      (BoundaryManifold (𝓡∂ 3) M) := IsManifold.chart_mem_maximalAtlas y
  have hbeq : b = BoundaryManifold.boundaryChart (I := 𝓡∂ 3) y :=
    BoundaryManifold.defaultBoundaryChart_eq_boundaryChart (I := 𝓡∂ 3) y
  let ψ := chartAt (EuclideanHalfSpace 3) (y : M)
  let α : OpenPartialHomeomorph N (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) :=
    (F.trans b).transHomeomorph Φ₀
  have hαs : α.source = F.source ∩ F ⁻¹' b.source := by
    change (F.trans b).source = _
    rw [OpenPartialHomeomorph.trans_source]
  have hαt : ∀ u, u ∈ α.target ↔ Φ₀.symm u ∈ b.target ∧ b.symm (Φ₀.symm u) ∈ F.target := by
    intro u
    change Φ₀.symm u ∈ (F.trans b).target ↔ _
    rw [OpenPartialHomeomorph.trans_target]
    rfl
  have hxα : x ∈ α.source := by
    rw [hαs]
    exact ⟨hFs ▸ mem_univ x, mem_chart_source _ y⟩
  have hbsm : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas hb
  have hbsi : ContMDiffOn (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3))
      (HasSmoothBoundary.boundaryI (I := 𝓡∂ 3)) ∞ b.symm b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hb
  have hαmax : α ∈ IsManifold.maximalAtlas ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ N := by
    refine DifferentialGeometry.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn α ?_ ?_
    · rw [hαs]
      exact hΦ₀.comp_contMDiffOn (hbsm.comp (hF.mono (subset_univ _)) fun z hz => hz.2)
    · exact hFi.comp (hbsi.comp hΦ₀i.contMDiffOn fun u hu => ((hαt u).mp hu).1)
        fun u hu => ((hαt u).mp hu).2
  have hψmax : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrcM : ∀ p : BoundaryManifold (𝓡∂ 3) M, p ∈ b.source → (p : M) ∈ ψ.source := by
    intro p hp
    rw [hbeq] at hp
    exact hp
  refine IsImmersionAtOfComplement.mk_of_charts
    ((Λ.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (normalFirstEquiv 2)) α ψ hxα
    (hsrcM y (mem_chart_source _ y)) hαmax hψmax (fun z hz => ?_) fun u hu => ?_
  · rw [hαs] at hz
    exact hsrcM _ hz.2
  · have hu' : ((𝓡 1).prod 𝓘(ℝ, ℝ)).symm u ∈ α.target := hu.2
    obtain ⟨hwb, hwF⟩ := (hαt _).mp hu'
    have hIu : (𝓡 1).prod 𝓘(ℝ, ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).symm u) = u :=
      ModelWithCorners.right_inv _ (by rw [ModelWithCorners.range_eq_univ]; exact mem_univ u)
    have hw : Φ₀.symm (((𝓡 1).prod 𝓘(ℝ, ℝ)).symm u) = Λ.symm u := by
      rw [hΦ₀sapp, hIu]
    rw [hw] at hwb hwF
    have hFeq : F (α.symm (((𝓡 1).prod 𝓘(ℝ, ℝ)).symm u)) = b.symm (Λ.symm u) := by
      change F (F.symm (b.symm (Φ₀.symm (((𝓡 1).prod 𝓘(ℝ, ℝ)).symm u)))) = _
      rw [hw, F.right_inv hwF]
    have hmemψ : ((b.symm (Λ.symm u) : BoundaryManifold (𝓡∂ 3) M) : M) ∈ ψ.source :=
      hsrcM _ (b.map_target hwb)
    have hincl := BoundaryManifold.inclH_boundaryChart_apply (I := 𝓡∂ 3) y
      (b.symm (Λ.symm u)) hmemψ
    rw [← hbeq, b.right_inv hwb] at hincl
    change (𝓡∂ 3) (ψ ((F (α.symm (((𝓡 1).prod 𝓘(ℝ, ℝ)).symm u)) : M))) =
      normalFirstEquiv 2 (Λ.symm u, 0)
    rw [hFeq, ← hincl]
    exact inclEuclidean_three_eq_normalFirstEquiv (Λ.symm u)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryAnnulusEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RadialAnnulusSqueeze.lean ======
section


open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem norm_radialBandPush_const_mem {α β p q : ℝ} (hα : 0 < α) (hαp : α < p) (hpβ : p < β)
    (hαq : α < q) (hqβ : q < β) {x : Plane} :
    (α ≤ ‖x‖ → ‖x‖ ≤ p → α ≤ ‖radialBandPush α β (fun _ => p) (fun _ => q) x‖ ∧
      ‖radialBandPush α β (fun _ => p) (fun _ => q) x‖ ≤ q) ∧
    (p ≤ ‖x‖ → ‖x‖ ≤ β → q ≤ ‖radialBandPush α β (fun _ => p) (fun _ => q) x‖ ∧
      ‖radialBandPush α β (fun _ => p) (fun _ => q) x‖ ≤ β) := by
  have hP : ∀ u : Plane, α < (fun _ => p) u ∧ (fun _ => p) u < β := fun _ => ⟨hαp, hpβ⟩
  have hQ : ∀ u : Plane, α < (fun _ => q) u ∧ (fun _ => q) u < β := fun _ => ⟨hαq, hqβ⟩
  constructor
  · intro h1 h2
    rcases le_or_gt ‖x‖ α with hxa | hxa
    · rw [radialBandPush_of_norm_le (fun u => (hP u).1) hxa]
      exact ⟨h1, by linarith⟩
    · rw [norm_radialBandPush hα hP hQ hxa]
      exact ⟨(lt_radialProfile hαp hpβ hαq hqβ hxa).le, radialProfile_le hαp hpβ hαq h2⟩
  · intro h1 h2
    have hxa : α < ‖x‖ := by linarith
    rcases eq_or_lt_of_le h2 with hxb | hxb
    · rw [radialBandPush_of_le_norm (fun u => (hP u).2) hxb.symm.le, hxb]
      exact ⟨hqβ.le, le_rfl⟩
    · rw [norm_radialBandPush hα hP hQ hxa, radialProfile_of_le_of_le_right hαp hpβ h1 h2]
      constructor
      · have : (β - ‖x‖) * (β - q) / (β - p) ≤ β - q := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hqβ.le) (sub_nonneg.mpr h1)]
        linarith
      · have : 0 ≤ (β - ‖x‖) * (β - q) / (β - p) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith

theorem image_radialBandPush_const {α β p q : ℝ} (hα : 0 < α) (hαp : α < p) (hpβ : p < β)
    (hαq : α < q) (hqβ : q < β) :
    radialBandPush α β (fun _ => p) (fun _ => q) '' {x : Plane | α ≤ ‖x‖ ∧ ‖x‖ ≤ p} =
      {x : Plane | α ≤ ‖x‖ ∧ ‖x‖ ≤ q} ∧
    radialBandPush α β (fun _ => p) (fun _ => q) '' {x : Plane | p ≤ ‖x‖ ∧ ‖x‖ ≤ β} =
      {x : Plane | q ≤ ‖x‖ ∧ ‖x‖ ≤ β} := by
  have hP : ∀ u : Plane, α < (fun _ => p) u ∧ (fun _ => p) u < β := fun _ => ⟨hαp, hpβ⟩
  have hQ : ∀ u : Plane, α < (fun _ => q) u ∧ (fun _ => q) u < β := fun _ => ⟨hαq, hqβ⟩
  have hinv : ∀ y : Plane, radialBandPush α β (fun _ => p) (fun _ => q)
      (radialBandPush α β (fun _ => q) (fun _ => p) y) = y :=
    fun y => radialBandPush_radialBandPush hα hQ hP y
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (norm_radialBandPush_const_mem hα hαp hpβ hαq hqβ).1 hx.1 hx.2
    · intro hy
      refine ⟨radialBandPush α β (fun _ => q) (fun _ => p) y, ?_, hinv y⟩
      exact (norm_radialBandPush_const_mem hα hαq hqβ hαp hpβ).1 hy.1 hy.2
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (norm_radialBandPush_const_mem hα hαp hpβ hαq hqβ).2 hx.1 hx.2
    · intro hy
      refine ⟨radialBandPush α β (fun _ => q) (fun _ => p) y, ?_, hinv y⟩
      exact (norm_radialBandPush_const_mem hα hαq hqβ hαp hpβ).2 hy.1 hy.2

theorem exists_radialBandPush_const_family {α β p q : ℝ} (hα : 0 < α) (hαp : α < p)
    (hpβ : p < β) (hαq : α < q) (hqβ : q < β) :
    ∃ σ : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => σ z.1 z.2) ∧
      Continuous (fun z : ℝ × Plane => (σ z.1).symm z.2) ∧ σ 0 = Homeomorph.refl Plane ∧
      (∀ t, EqOn (σ t) id {x : Plane | α < ‖x‖ ∧ ‖x‖ < β}ᶜ) ∧
      ∀ x, σ 1 x = radialBandPush α β (fun _ => p) (fun _ => q) x := by
  let P : ℝ × Plane → ℝ := fun _ => p
  let Q : ℝ × Plane → ℝ := fun z => p + max 0 (min 1 z.1) * (q - p)
  have hQm : ∀ t : ℝ, 0 ≤ max 0 (min 1 t) ∧ max 0 (min 1 t) ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hQ : ∀ z, α < Q z ∧ Q z < β := by
    intro z
    obtain ⟨h0, h1⟩ := hQm z.1
    change α < p + max 0 (min 1 z.1) * (q - p) ∧ p + max 0 (min 1 z.1) * (q - p) < β
    set m := max 0 (min 1 z.1) with hm
    have e : p + m * (q - p) = (1 - m) * p + m * q := by ring
    rw [e]
    rcases eq_or_lt_of_le h0 with hm0 | hm0
    · rw [← hm0]
      constructor <;> linarith
    · constructor
      · nlinarith [mul_pos hm0 (sub_pos.mpr hαq), mul_nonneg (sub_nonneg.mpr h1)
          (sub_pos.mpr hαp).le]
      · nlinarith [mul_pos hm0 (sub_pos.mpr hqβ), mul_nonneg (sub_nonneg.mpr h1)
          (sub_pos.mpr hpβ).le]
  obtain ⟨σ, hσc, hσi, hσeq⟩ := exists_radialBandPush_family hα (P := P) (Q := Q)
    continuous_const (continuous_const.fun_add ((continuous_const.max (continuous_const.min
      continuous_fst)).fun_mul continuous_const)) (fun _ => ⟨hαp, hpβ⟩) hQ
  refine ⟨σ, hσc, hσi, ?_, fun t x hx => ?_, fun x => ?_⟩
  · refine Homeomorph.ext fun x => ?_
    rw [(hσeq 0 x).1]
    apply radialBandPush_of_eq
    change p = p + max 0 (min 1 (0 : ℝ)) * (q - p)
    simp
  · rw [(hσeq t x).1]
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt] at hx
    rcases hx with hx | hx
    · exact radialBandPush_of_norm_le (fun _ => hαp) hx
    · exact radialBandPush_of_le_norm (fun _ => hpβ) hx
  · rw [(hσeq 1 x).1]
    congr 1
    funext u
    change p + max 0 (min 1 (1 : ℝ)) * (q - p) = q
    simp

theorem exists_isotopy_radial_annulus {r₁ r₂ q₁ q₂ : ℝ} (h1 : 1 < r₁) (h12 : r₁ < r₂)
    (h2 : r₂ < 2) (g1 : 1 < q₁) (g12 : q₁ < q₂) (g2 : q₂ < 2) :
    ∃ R : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => R z.1 z.2) ∧
      Continuous (fun z : ℝ × Plane => (R z.1).symm z.2) ∧ R 0 = Homeomorph.refl Plane ∧
      ∃ α β : ℝ, 1 < α ∧ α < β ∧ β < 2 ∧
        (∀ t, EqOn (R t) id {x : Plane | α < ‖x‖ ∧ ‖x‖ < β}ᶜ ∧
          EqOn (R t).symm id {x : Plane | α < ‖x‖ ∧ ‖x‖ < β}ᶜ) ∧
        R 1 '' {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} = {x : Plane | q₁ ≤ ‖x‖ ∧ ‖x‖ ≤ q₂} := by
  obtain ⟨η, hη, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (r₁ - 1) / 2 ∧ η ≤ (q₁ - 1) / 2 ∧
      η ≤ (2 - r₂) / 2 ∧ η ≤ (2 - q₂) / 2 :=
    ⟨min (min ((r₁ - 1) / 2) ((q₁ - 1) / 2)) (min ((2 - r₂) / 2) ((2 - q₂) / 2)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨σ₁, hσ₁c, hσ₁i, hσ₁0, hσ₁fix, hσ₁1⟩ := exists_radialBandPush_const_family
    (α := r₁) (β := 2 - η) (p := r₂) (q := 2 - 2 * η) (by linarith) h12 (by linarith)
    (by linarith) (by linarith)
  obtain ⟨σ₂, hσ₂c, hσ₂i, hσ₂0, hσ₂fix, hσ₂1⟩ := exists_radialBandPush_const_family
    (α := 1 + η) (β := 2 - 2 * η) (p := r₁) (q := q₁) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨σ₃, hσ₃c, hσ₃i, hσ₃0, hσ₃fix, hσ₃1⟩ := exists_radialBandPush_const_family
    (α := q₁) (β := 2 - η) (p := 2 - 2 * η) (q := q₂) (by linarith) (by linarith)
    (by linarith) g12 (by linarith)
  let R : ℝ → Plane ≃ₜ Plane := fun t => (σ₁ t).trans ((σ₂ t).trans (σ₃ t))
  have hfix : ∀ t, EqOn (R t) id {x : Plane | 1 + η < ‖x‖ ∧ ‖x‖ < 2 - η}ᶜ := by
    intro t x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt] at hx
    have h1x : σ₁ t x = x := hσ₁fix t (by
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt]
      rcases hx with hx | hx
      · exact Or.inl (by linarith)
      · exact Or.inr hx)
    have h2x : σ₂ t x = x := hσ₂fix t (by
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt]
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by linarith))
    have h3x : σ₃ t x = x := hσ₃fix t (by
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt]
      rcases hx with hx | hx
      · exact Or.inl (by linarith)
      · exact Or.inr hx)
    change σ₃ t (σ₂ t (σ₁ t x)) = x
    rw [h1x, h2x, h3x]
  refine ⟨R, hσ₃c.comp (continuous_fst.prodMk (hσ₂c.comp (continuous_fst.prodMk hσ₁c))),
    hσ₁i.comp (continuous_fst.prodMk (hσ₂i.comp (continuous_fst.prodMk hσ₃i))), ?_,
    1 + η, 2 - η, by linarith, by linarith, by linarith, fun t => ⟨hfix t, fun y hy => ?_⟩, ?_⟩
  · refine Homeomorph.ext fun x => ?_
    change σ₃ 0 (σ₂ 0 (σ₁ 0 x)) = x
    rw [hσ₁0, hσ₂0, hσ₃0]
    rfl
  · have h : R t y = y := hfix t hy
    change (R t).symm y = y
    conv_lhs => rw [← h]
    exact (R t).symm_apply_apply y
  · have e1 : (σ₁ 1 : Plane → Plane) = radialBandPush r₁ (2 - η) (fun _ => r₂)
        (fun _ => 2 - 2 * η) := funext hσ₁1
    have e2 : (σ₂ 1 : Plane → Plane) = radialBandPush (1 + η) (2 - 2 * η) (fun _ => r₁)
        (fun _ => q₁) := funext hσ₂1
    have e3 : (σ₃ 1 : Plane → Plane) = radialBandPush q₁ (2 - η) (fun _ => 2 - 2 * η)
        (fun _ => q₂) := funext hσ₃1
    have hR : ((R 1 : Plane ≃ₜ Plane) : Plane → Plane) = σ₃ 1 ∘ σ₂ 1 ∘ σ₁ 1 := rfl
    rw [hR, image_comp, image_comp, e1, e2, e3,
      (image_radialBandPush_const (by linarith) h12 (by linarith) (by linarith)
        (by linarith)).1,
      (image_radialBandPush_const (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)).2,
      (image_radialBandPush_const (by linarith) (by linarith) (by linarith) g12
        (by linarith)).1]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RadialAnnulusSqueeze.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusTamingSteps.lean ======
section


open Set Metric Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem exists_halfAnnulus_param_of_isClosedEmbedding
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (ψ : {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
      z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} → M)
    (hψ : IsClosedEmbedding ψ) (hψbd : range ψ ⊆ (𝓡∂ 3).boundary M) :
    ∃ e : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} →
        BoundaryManifold (𝓡∂ 3) M,
      Continuous e ∧ Function.Injective e ∧
        (fun b : BoundaryManifold (𝓡∂ 3) M => (b : M)) '' range e = range ψ := by
  classical
  have hpos : ∀ v : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, 0 < ‖v.val‖ :=
    fun v => by linarith [v.2.1]
  have hun : ∀ v : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
      ‖‖v.val‖⁻¹ • v.val‖ = 1 := fun v => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos v).ne']
  let u : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun v =>
    ⟨‖v.val‖⁻¹ • v.val, mem_closedBall_zero_iff.mpr (hun v).le⟩
  let s : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → Icc (0 : ℝ) 1 := fun v =>
    ⟨2 * ‖v.val‖ - 1, by linarith [v.2.1], by linarith [v.2.2]⟩
  let z : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} →
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) := fun v =>
    prismBallHomeomorph.symm (u v, s v)
  have hzbd : ∀ v, (z v).val.1 ∈ stdSimplexBoundary 2 := by
    intro v
    refine (prismBallHomeomorph_mem_sphere_iff (z v)).mp ?_
    change (prismBallHomeomorph (prismBallHomeomorph.symm (u v, s v))).1.val ∈ _
    rw [Homeomorph.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.mpr (hun v)
  let zz : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} →
      {z : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 |
        z.val ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1} := fun v =>
    ⟨z v, hzbd v, (z v).2.2⟩
  let e : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} →
      BoundaryManifold (𝓡∂ 3) M := fun v => ⟨ψ (zz v), hψbd ⟨zz v, rfl⟩⟩
  have hnc : Continuous fun v : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} =>
      ‖v.val‖ := continuous_norm.comp continuous_subtype_val
  have huc : Continuous u :=
    ((hnc.inv₀ fun v => (hpos v).ne').smul continuous_subtype_val).subtype_mk _
  have hsc : Continuous s :=
    ((continuous_const.mul hnc).sub continuous_const).subtype_mk _
  have hzzc : Continuous zz :=
    (prismBallHomeomorph.symm.continuous.comp (huc.prodMk hsc)).subtype_mk _
  refine ⟨e, (hψ.continuous.comp hzzc).subtype_mk _, fun v w hvw => ?_, ?_⟩
  · have h1 : zz v = zz w := hψ.injective (congrArg Subtype.val hvw)
    have h2 : z v = z w := congrArg Subtype.val h1
    have h3 : (u v, s v) = (u w, s w) := prismBallHomeomorph.symm.injective h2
    have hs : ‖v.val‖ = ‖w.val‖ := by
      have := congrArg (fun p => (p.2 : ℝ)) h3
      change 2 * ‖v.val‖ - 1 = 2 * ‖w.val‖ - 1 at this
      linarith
    have hu : ‖v.val‖⁻¹ • v.val = ‖w.val‖⁻¹ • w.val :=
      congrArg (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1 =>
        (p.1 : EuclideanSpace ℝ (Fin 2))) h3
    rw [hs] at hu
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (hpos w).ne') hu)
  · ext p
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨zz v, rfl⟩
    · rintro ⟨q, rfl⟩
      set wt := prismBallHomeomorph q.val with hwt
      have hw1 : ‖wt.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp
        ((prismBallHomeomorph_mem_sphere_iff q.val).mpr q.2.1)
      have ht := wt.2.2
      set x : EuclideanSpace ℝ (Fin 2) := ((1 + (wt.2 : ℝ)) / 2) • wt.1.val with hx
      have hxn : ‖x‖ = (1 + (wt.2 : ℝ)) / 2 := by
        rw [hx, norm_smul, hw1, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      let v : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
        ⟨x, by rw [hxn]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      refine ⟨e v, ⟨v, rfl⟩, ?_⟩
      have huv : u v = wt.1 := by
        apply Subtype.ext
        change ‖x‖⁻¹ • x = wt.1.val
        rw [hxn, hx, smul_smul, inv_mul_cancel₀ (by linarith [ht.1]), one_smul]
      have hsv : s v = wt.2 := by
        apply Subtype.ext
        change 2 * ‖x‖ - 1 = wt.2
        rw [hxn]
        ring
      have hzv : zz v = q := by
        apply Subtype.ext
        change prismBallHomeomorph.symm (u v, s v) = q.val
        rw [huv, hsv, Prod.mk.eta, hwt, Homeomorph.symm_apply_apply]
      change ψ (zz v) = ψ q
      rw [hzv]

theorem exists_openPartialHomeomorph_of_halfAnnulus_embedding {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (e : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S,
      Φ.source = {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
      ∀ v : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, 1 / 2 < ‖v.val‖ →
        ‖v.val‖ < 1 → Φ ((2 : ℝ) • v.val) = e v := by
  classical
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < ‖x‖ ∧ ‖x‖ < 2} with hUdef
  have hU : IsOpen U := (isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).inter
    (isOpen_lt continuous_norm (continuous_const (y := (2 : ℝ))))
  have hhalf : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hmem : ∀ x ∈ U, 1 / 2 ≤ ‖(1 / 2 : ℝ) • x‖ ∧ ‖(1 / 2 : ℝ) • x‖ ≤ 1 := by
    intro x hx
    rw [hhalf]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let v₀ : {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
    ⟨EuclideanSpace.single 0 1, by norm_num⟩
  let F : EuclideanSpace ℝ (Fin 2) → S := fun x =>
    if h : 1 / 2 ≤ ‖(1 / 2 : ℝ) • x‖ ∧ ‖(1 / 2 : ℝ) • x‖ ≤ 1 then e ⟨(1 / 2 : ℝ) • x, h⟩ else e v₀
  have hFU : ∀ x (hx : x ∈ U), F x = e ⟨(1 / 2 : ℝ) • x, hmem x hx⟩ := fun x hx =>
    dite_eq_left (hmem x hx)
  have hFc : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : U.domRestrict F = e ∘ (fun x : U => (⟨(1 / 2 : ℝ) • x.val, hmem x.val x.2⟩ :
        {x : EuclideanSpace ℝ (Fin 2) // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1})) := by
      funext x
      exact hFU x.val x.2
    rw [h]
    have hc0 : Continuous (fun x : U => (1 / 2 : ℝ) • x.val) :=
      continuous_subtype_val.const_smul (1 / 2 : ℝ)
    exact he.comp (hc0.subtype_mk fun x => hmem x.val x.2)
  have hFinj : InjOn F U := by
    intro x hx y hy hxy
    rw [hFU x hx, hFU y hy] at hxy
    have h := congrArg Subtype.val (hinj hxy)
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  have hopen : IsOpenMap (U.domRestrict F) := by
    intro V hV
    have hV' : IsOpen (Subtype.val '' V) := hU.isOpenMap_subtype_val V hV
    have hVU : Subtype.val '' V ⊆ U := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have himage : U.domRestrict F '' V = F '' (Subtype.val '' V) := by
      rw [← image_comp]
      rfl
    rw [himage]
    exact DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E := EuclideanSpace ℝ (Fin 2)) hV' (hFc.mono hVU) (hFinj.mono hVU)
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hFinj.toPartialEquiv F U) hFc hopen hU,
    rfl, fun v h1 h2 => ?_⟩
  have hx : (2 : ℝ) • v.val ∈ U := by
    change 1 < ‖(2 : ℝ) • v.val‖ ∧ ‖(2 : ℝ) • v.val‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  change F ((2 : ℝ) • v.val) = e v
  rw [hFU _ hx]
  congr 1
  apply Subtype.ext
  change (1 / 2 : ℝ) • (2 : ℝ) • v.val = v.val
  rw [smul_smul]
  norm_num

theorem exists_isotopy_radial_of_annulus_chart {S : Type*} [TopologicalSpace S] [T2Space S]
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (hΦ : {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ Φ.source)
    {r₁ r₂ q₁ q₂ : ℝ} (h1 : 1 < r₁) (h12 : r₁ < r₂) (h2 : r₂ < 2) (g1 : 1 < q₁)
    (g12 : q₁ < q₂) (g2 : q₂ < 2) :
    ∃ J : ℝ → S ≃ₜ S, Continuous (fun p : ℝ × S => J p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (J p.1).symm p.2) ∧ J 0 = Homeomorph.refl S ∧
      J 1 '' (Φ '' {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}) = Φ '' {x | q₁ ≤ ‖x‖ ∧ ‖x‖ ≤ q₂} := by
  obtain ⟨R, hRc, hRi, hR0, α, β, hα, hαβ, hβ, hRfix, hR1⟩ :=
    exists_isotopy_radial_annulus h1 h12 h2 g1 g12 g2
  set C : Set (EuclideanSpace ℝ (Fin 2)) := {x | α ≤ ‖x‖ ∧ ‖x‖ ≤ β} with hCdef
  have hCc : IsCompact C :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) β).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have hCs : C ⊆ Φ.symm.target := by
    rw [OpenPartialHomeomorph.symm_target]
    intro x hx
    exact hΦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | α < ‖x‖ ∧ ‖x‖ < β} ⊆ C :=
    fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hfix : ∀ t, EqOn (R t) id Cᶜ ∧ EqOn (R t).symm id Cᶜ := fun t =>
    ⟨(hRfix t).1.mono (compl_subset_compl.mpr hsub),
      (hRfix t).2.mono (compl_subset_compl.mpr hsub)⟩
  obtain ⟨J, hJc, hJi, hJe, -⟩ := Φ.symm.exists_conjugate_homeomorph_family R hRc hRi hCc hCs hfix
  have hJ0 : J 0 = Homeomorph.refl S := by
    refine Homeomorph.ext fun y => ?_
    rw [(hJe 0 y).1, hR0]
    by_cases hy : y ∈ Φ.target
    · rw [Φ.symm.conjugateMap_of_mem _ hy]
      exact Φ.right_inv hy
    · exact Φ.symm.conjugateMap_of_notMem _ hy
  have hJΦ : ∀ x ∈ Φ.source, J 1 (Φ x) = Φ (R 1 x) := by
    intro x hx
    rw [(hJe 1 (Φ x)).1, Φ.symm.conjugateMap_of_mem _ (Φ.map_source hx)]
    change Φ (R 1 (Φ.symm (Φ x))) = Φ (R 1 x)
    rw [Φ.left_inv hx]
  refine ⟨J, hJc, hJi, hJ0, ?_⟩
  rw [← hR1, ← image_comp, ← image_comp]
  refine image_congr fun x hx => ?_
  exact hJΦ x (hΦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusTamingSteps.lean ======
