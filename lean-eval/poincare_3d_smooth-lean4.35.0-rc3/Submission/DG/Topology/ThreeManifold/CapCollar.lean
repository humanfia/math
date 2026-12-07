-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ClosedBall/Collar.lean, DifferentialGeometry/Topology/ThreeManifold/CapShell.lean, DifferentialGeometry/Topology/ThreeManifold/CapCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.ClosedBall
import Submission.DG.Topology.Manifold.HalfCollarExtension
import Submission.DG.Topology.Manifold.SpherePolarCoordinates
import Submission.DG.Topology.ThreeManifold.CapBallChart
import Submission.DG.Topology.Manifold.InjectiveLocalDiffeomorph
import Submission.DG.Topology.Manifold.CollarReparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ClosedBall/Collar.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {m : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin (m + 1))
local notation "Sphere" => Metric.sphere (0 : EuN) 1
local notation "Half" => Ico (0 : ℝ) (1 / 2)
local notation "CI" => ModelWithCorners.prod (𝓡 m) (𝓡∂ 1)
local notation "PI" => ModelWithCorners.prod (𝓡 m) 𝓘(ℝ, ℝ)

private local instance closedCellCharts : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m
private local instance closedCellSmooth : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  Handle.closedCellIsManifold m
private local instance sphereDimension : Fact (Module.finrank ℝ EuN = m + 1) := ⟨by simp⟩
private local instance halfCharts : ChartedSpace (EuclideanHalfSpace 1) Half :=
  halfClosedIntervalChartedSpace (by norm_num : (0 : ℝ) < 1 / 2)
private local instance halfSmooth : IsManifold (𝓡∂ 1) ∞ Half :=
  halfClosedInterval_isManifold (by norm_num : (0 : ℝ) < 1 / 2)

private theorem norm_radial_le (z : Sphere) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(1 - t) • z.val‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'), norm_eq_of_mem_sphere, mul_one]
  linarith

private def radialHalfCell (p : Sphere × Half) : ClosedCell (m + 1) :=
  ⟨(1 - p.2.val) • p.1.val, norm_radial_le p.1 p.2.property.1 (by linarith [p.2.property.2])⟩

private theorem radialHalfCell_contMDiff : ContMDiff CI (𝓡∂ (m + 1)) ∞ (radialHalfCell (m := m)) := by
  have hi : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Half → ℝ) :=
    (isSmoothEmbedding_halfClosedInterval_inclusion (by norm_num : (0 : ℝ) < 1 / 2)).contMDiff
  have hrad : ContMDiff CI (𝓡 (m + 1)) ∞
      (fun p : Sphere × Half => (1 - p.2.val) • p.1.val) :=
    (contMDiff_const.sub (hi.comp contMDiff_snd)).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  apply (ContMDiff.iff_comp_isImmersion (isSmoothEmbedding_closedCell_inclusion (m := m)).isImmersion).mpr
  exact ⟨hrad.continuous.subtype_mk _, hrad⟩

private def reverseRadius : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := 1 - t
  invFun t := 1 - t
  left_inv t := by dsimp; ring
  right_inv t := by dsimp; ring
  contMDiff_toFun := contMDiff_const.sub contMDiff_id
  contMDiff_invFun := contMDiff_const.sub contMDiff_id

private theorem radialHalfCell_mfderiv_bijective (p : Sphere × Half) :
    Function.Bijective (mfderiv CI (𝓡∂ (m + 1)) radialHalfCell p) := by
  let e : Sphere × Half → Sphere × ℝ := Prod.map id Subtype.val
  have hs : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Half → ℝ) :=
    isSmoothEmbedding_halfClosedInterval_inclusion (by norm_num : (0 : ℝ) < 1 / 2)
  have he : ContMDiff CI PI ∞ e := contMDiff_id.prodMap hs.contMDiff
  have hBe : Function.Bijective (mfderiv CI PI e p) := by
    have hBs : Function.Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Half → ℝ) p.2) :=
      bijective_mfderiv_of_isImmersionAt (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.2
        (hs.isImmersion.isImmersionAt p.2) (by simp)
    rw [mfderiv_prodMap mdifferentiableAt_id (hs.contMDiff.mdifferentiable (by simp) _), mfderiv_id]
    exact Function.bijective_id.prodMap hBs
  let R : Diffeomorph PI PI (Sphere × ℝ) (Sphere × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 m) Sphere ∞).prodCongr reverseRadius
  let g : Sphere × ℝ → EuN := fun q => (R q).2 • ((R q).1 : EuN)
  have hpos : 0 < (R (e p)).2 := by
    change 0 < 1 - p.2.val
    linarith [p.2.property.2]
  have hg : IsLocalDiffeomorphAt PI (𝓡 (m + 1)) ∞ g (e p) :=
    (R.isLocalDiffeomorph (e p)).comp (𝓡 (m + 1)) EuN
      (isLocalDiffeomorphAt_sphere_smul (R (e p)) hpos)
  have hBg : Function.Bijective (mfderiv PI (𝓡 (m + 1)) g (e p)) :=
    (hg.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcomp : mfderiv CI (𝓡 (m + 1))
      ((Subtype.val : ClosedCell (m + 1) → EuN) ∘ radialHalfCell) p =
      (mfderiv PI (𝓡 (m + 1)) g (e p)).comp (mfderiv CI PI e p) :=
    mfderiv_comp p (hg.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have hB : Function.Bijective (mfderiv CI (𝓡 (m + 1))
      ((Subtype.val : ClosedCell (m + 1) → EuN) ∘ radialHalfCell) p) := by
    rw [hcomp]
    exact hBg.comp hBe
  have hchain := mfderiv_comp p
    ((isSmoothEmbedding_closedCell_inclusion (m := m)).contMDiff.mdifferentiableAt (by simp))
    ((radialHalfCell_contMDiff (m := m)).mdifferentiableAt (by simp))
  rw [hchain] at hB
  change Function.Bijective
    ((mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
      (Subtype.val : ClosedCell (m + 1) → EuN) (radialHalfCell p)) ∘
      (mfderiv CI (𝓡∂ (m + 1)) radialHalfCell p)) at hB
  exact Function.Bijective.of_comp_left hB
    (((isSmoothEmbedding_closedCell_inclusion (m := m)).isImmersion.isImmersionAt _).mfderiv_injective
      (by simp))

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N]

theorem exists_smoothTwoSidedCollar_of_closedCell_embedding
    (f : ClosedCell (m + 1) → N)
    (hf : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) :
    ∃ d : SmoothTwoSidedCollar (𝓡 m) (𝓡 (m + 1))
        (fun z : Sphere => f ⟨z.val, (norm_eq_of_mem_sphere z).le⟩),
      ∃ hwidth : d.radius ≤ 1 / 2,
      ∀ (p : Sphere × symmetricOpenInterval d.radius) (hp : 0 ≤ p.2.val),
        d.toFun p = f ⟨(1 - p.2.val) • p.1.val, by
          apply norm_radial_le p.1 hp
          linarith [p.2.property.2]⟩ := by
  let c : Sphere × Half → N := f ∘ radialHalfCell
  have hc : ContMDiff CI (𝓡 (m + 1)) ∞ c := hf.contMDiff.comp radialHalfCell_contMDiff
  have hinj : Function.Injective (fun z : Sphere => c (z, (⟨0, by constructor <;> norm_num⟩ : Half))) := by
    intro z w h
    have h' := congrArg Subtype.val (hf.isEmbedding.injective h)
    apply Subtype.ext
    simpa only [radialHalfCell, sub_zero, one_smul] using h'
  have hderiv : ∀ z : Sphere, Function.Bijective (mfderiv CI (𝓡 (m + 1)) c
      (z, (⟨0, by constructor <;> norm_num⟩ : Half))) := by
    intro z
    rw [show c = f ∘ radialHalfCell from rfl, mfderiv_comp _
      (hf.contMDiff.mdifferentiableAt (by simp))
      ((radialHalfCell_contMDiff (m := m)).mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_of_isImmersionAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) f _
      (hf.isImmersion.isImmersionAt _) rfl).comp (radialHalfCell_mfderiv_bijective _)
  have hzero : (fun z : Sphere => c (z, (⟨0, by constructor <;> norm_num⟩ : Half))) =
      fun z : Sphere => f ⟨z.val, (norm_eq_of_mem_sphere z).le⟩ := by
    funext z
    change f ⟨(1 - 0) • z.val, _⟩ = _
    congr 1
    exact Subtype.ext (by simp)
  obtain ⟨d, hwidth, hd⟩ := exists_smoothTwoSidedCollar_of_halfClosedInterval
    (J := 𝓡 m) (I := 𝓡 (m + 1)) (by norm_num : (0 : ℝ) < 1 / 2) c hc hinj hderiv
  let d' : SmoothTwoSidedCollar (𝓡 m) (𝓡 (m + 1))
      (fun z : Sphere => f ⟨z.val, (norm_eq_of_mem_sphere z).le⟩) :=
    { radius := d.radius
      radius_pos := d.radius_pos
      neighborhood := d.neighborhood
      toDiffeomorph := d.toDiffeomorph
      zero_eq := fun z => (d.zero_eq z).trans (congrFun hzero z) }
  exact ⟨d', hwidth, hd⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ClosedBall/Collar.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapShell.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def capShellMap (b : T.Boundary) (q : S2 × ℝ) : N.Carrier :=
  (C.capBallChart b).chart (q.2 • (q.1 : E3))

private theorem norm_radial (q : S2 × ℝ) (hq : 0 < q.2) :
    ‖q.2 • (q.1 : E3)‖ = q.2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq, norm_eq_of_mem_sphere, mul_one]

private theorem radial_mem_capBallChart_source (b : T.Boundary) (q : S2 × ℝ)
    (hq : q.2 ∈ Ioo (0 : ℝ) 4) : q.2 • (q.1 : E3) ∈ (C.capBallChart b).chart.source := by
  rw [C.capBallChart_source, mem_ball_zero_iff, norm_radial q hq.1]
  exact hq.2

theorem isLocalDiffeomorphAt_capShellMap (b : T.Boundary) (q : S2 × ℝ)
    (hq : q.2 ∈ Ioo (0 : ℝ) 4) :
    IsLocalDiffeomorphAt CI (𝓡 3) ∞ (C.capShellMap b) q :=
  Manifold.isLocalDiffeomorphAt_chart_sphere_smul (C.capBallChart b).chart q hq.1
    (C.radial_mem_capBallChart_source b q hq)

theorem capShellMap_injOn (b : T.Boundary) :
    InjOn (C.capShellMap b) (univ ×ˢ Ioo (0 : ℝ) 4) := by
  intro p hp q hq h
  have heq := (C.capBallChart b).chart.injOn
    (C.radial_mem_capBallChart_source b p hp.2) (C.radial_mem_capBallChart_source b q hq.2) h
  have hrad : p.2 = q.2 := by
    have hn := congrArg norm heq
    rwa [norm_radial p hp.2.1, norm_radial q hq.2.1] at hn
  apply Prod.ext
  · apply Subtype.ext
    apply (smul_right_injective E3 (ne_of_gt hp.2.1))
    rwa [← hrad] at heq
  · exact hrad

private theorem norm_cap_radial_lt_one (b : T.Boundary) (q : S2 × ℝ)
    (hq : q.2 ∈ Ioo (0 : ℝ) 4) :
    ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • (q.2 • (q.1 : E3))‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, norm_radial q hq.1]
  have h : |if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by cases b.2 <;> norm_num
  rw [h]
  linarith [hq.2]

theorem capShellMap_eq_cap (b : T.Boundary) (q : S2 × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 4) :
    C.capShellMap b q = C.cap b
      ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • (q.2 • (q.1 : E3)),
        (norm_cap_radial_lt_one b q hq).le⟩ :=
  C.capBallChart_apply b _ (norm_cap_radial_lt_one b q hq)

@[simp] theorem capShellMap_one (b : T.Boundary) (z : S2) :
    C.capShellMap b (z, 1) = ((C.capBallChart b).toBallChart.boundaryMap z).val := by
  simp only [capShellMap, one_smul]
  rfl

theorem exists_capShell_partialDiffeomorph (b : T.Boundary) :
    ∃ e : PartialDiffeomorph CI (𝓡 3) (S2 × ℝ) N.Carrier ∞,
      e.source = univ ×ˢ Ioo (0 : ℝ) 4 ∧
      e.target = C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) ∧
      (e : S2 × ℝ → N.Carrier) = C.capShellMap b := by
  let _ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact Manifold.exists_partialDiffeomorph_of_injOn (isOpen_univ.prod isOpen_Ioo)
    (fun q => C.isLocalDiffeomorphAt_capShellMap b q.val q.property.2) (C.capShellMap_injOn b)

theorem capShellMap_image_subset_cap_interior (b : T.Boundary) :
    C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) ⊆
      C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} := by
  rintro y ⟨q, hq, rfl⟩
  rw [← C.capBallChart_target]
  exact (C.capBallChart b).chart.map_source (C.radial_mem_capBallChart_source b q hq.2)

theorem disjoint_capShellMap_image_core (b : T.Boundary) :
    Disjoint (C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4)) (range C.coreInclusion) := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  apply Set.disjoint_left.mpr
  intro y hy hcore
  obtain ⟨p, hp, rfl⟩ := C.capShellMap_image_subset_cap_interior b hy
  have hboth : C.cap b p ∈ range C.coreInclusion ∩ range (C.cap b) := ⟨hcore, ⟨p, rfl⟩⟩
  rw [C.core_cap_intersection b] at hboth
  obtain ⟨z, hz⟩ := hboth
  have hcap : C.cap b (sphereToClosedCell ((C.attaching b).symm z)) = C.cap b p := by
    rw [C.boundary_eq b ((C.attaching b).symm z), Diffeomorph.apply_symm_apply]
    exact hz
  have heq := congrArg (fun q : ClosedCell 3 => ‖q.val‖) ((C.cap_embedding b).isEmbedding.injective hcap)
  have hz1 : ‖(sphereToClosedCell ((C.attaching b).symm z)).val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((C.attaching b).symm z).property
  rw [hz1] at heq
  exact (ne_of_lt hp) heq.symm

theorem exists_capShell_reparametrization (b : T.Boundary) (r₀ r₁ : ℝ)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 4) (hr₁ : r₁ ∈ Ioo (0 : ℝ) 4) :
    ∃ (φ : ℝ ≃ₘ[ℝ] ℝ) (F : N.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier),
      φ r₀ = r₁ ∧ (∀ r, 0 < deriv φ r) ∧
      (∀ z r, r ∈ Ioo (0 : ℝ) 4 → F (C.capShellMap b (z, r)) = C.capShellMap b (z, φ r)) ∧
      (∀ z r, r ∈ Ioo (0 : ℝ) 4 → F.symm (C.capShellMap b (z, r)) =
        C.capShellMap b (z, φ.symm r)) ∧
      (∀ x : T.core, F (C.coreInclusion x) = C.coreInclusion x ∧
        F.symm (C.coreInclusion x) = C.coreInclusion x) ∧
      (∀ b' : T.Boundary, b' ≠ b → ∀ x : ClosedCell 3,
        F (C.cap b' x) = C.cap b' x ∧ F.symm (C.cap b' x) = C.cap b' x) ∧
      ∃ K : Set N.Carrier, IsCompact K ∧ K ⊆ C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) ∧
        ∀ x, x ∉ K → F x = x ∧ F.symm x = x := by
  obtain ⟨e, hs, ht, he⟩ := C.exists_capShell_partialDiffeomorph b
  obtain ⟨φ, _, _, _, hmove, hpos, _, F, _, _, _, hF, hFi, K, hK, hKe, hfix⟩ :=
    e.exists_collar_reparametrization_isotopy hr₀ hr₁ (by rw [hs])
  have hKsub : K ⊆ C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) := by
    simpa only [he] using hKe
  have hfix' (x : N.Carrier) (hx : x ∉ K) : F 1 x = x ∧ (F 1).symm x = x :=
    ⟨(hfix 1).1 hx, (hfix 1).2 hx⟩
  refine ⟨φ 1, F 1, ?_, hpos 1, ?_, ?_, ?_, ?_, K, hK, hKsub, hfix'⟩
  · have h := hmove 1 ⟨zero_le_one, le_rfl⟩
    simpa using h
  · intro z r hr
    have h := hF 1 (z, r) (hs ▸ ⟨mem_univ _, hr⟩)
    simpa only [he] using h
  · intro z r hr
    have h := hFi 1 (z, r) (hs ▸ ⟨mem_univ _, hr⟩)
    simpa only [he] using h
  · intro x
    apply hfix'
    intro hx
    exact Set.disjoint_left.mp (C.disjoint_capShellMap_image_core b) (hKsub hx) ⟨x, rfl⟩
  · intro b' hne x
    apply hfix'
    intro hx
    obtain ⟨y, _, hy⟩ := C.capShellMap_image_subset_cap_interior b (hKsub hx)
    exact Set.disjoint_left.mp (C.cap_disjoint hne.symm) ⟨y, hy⟩ ⟨x, rfl⟩

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapShell.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapCollar.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

private local instance capClosedCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
private local instance capClosedCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem exists_capCollar (b : T.Boundary) :
    ∃ d : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) ((C.cap b) ∘ sphereToClosedCell),
      ∃ hwidth : d.radius ≤ 1 / 2,
        (∀ p : S2 × symmetricOpenInterval d.radius, ∀ hp : 0 ≤ p.2.val,
          d.toFun p = C.cap b ⟨(1 - p.2.val) • p.1.val, by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [p.2.property.2] : 0 < 1 - p.2.val),
              norm_eq_of_mem_sphere, mul_one]
            linarith⟩) ∧
        (∀ z, d.toFun (z, ⟨0, neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩) =
          C.coreInclusion (T.coreBoundarySphere b (C.attaching b z))) ∧
        (∀ p : S2 × symmetricOpenInterval d.radius, 0 < p.2.val →
          d.toFun p = C.capShellMap b
            ((if b.2 then p.1 else -p.1), 4 * (1 - p.2.val))) ∧
        ∀ (x : T.core) (hx : C.coreInclusion x ∈ d.neighborhood),
          ((d.toDiffeomorph.symm ⟨C.coreInclusion x, hx⟩).2 : ℝ) ≤ 0 := by
  obtain ⟨d, hwidth, hd⟩ :=
    Manifold.exists_smoothTwoSidedCollar_of_closedCell_embedding (C.cap b) (C.cap_embedding b)
  refine ⟨d, hwidth, hd, ?_, ?_, ?_⟩
  · intro z
    exact (d.toFun_zero z).trans (C.boundary_eq b z)
  · intro p hp
    have hr : 4 * (1 - p.2.val) ∈ Ioo (0 : ℝ) 4 := by
      constructor <;> nlinarith [p.2.property.2]
    erw [hd p hp.le, C.capShellMap_eq_cap b _ hr]
    apply congrArg (C.cap b)
    apply Subtype.ext
    dsimp only
    cases b.2 with
    | true =>
      change (1 - p.2.val) • p.1.val = (1 / 4 : ℝ) • ((4 * (1 - p.2.val)) • p.1.val)
      rw [smul_smul]
      congr 1
      ring
    | false =>
      change (1 - p.2.val) • p.1.val = (-(1 / 4 : ℝ)) • ((4 * (1 - p.2.val)) • (-p.1.val))
      simp only [smul_neg, neg_smul, neg_neg]
      rw [smul_smul]
      congr 1
      ring
  · intro x hx
    let q := d.toDiffeomorph.symm ⟨C.coreInclusion x, hx⟩
    have hq : d.toFun q = C.coreInclusion x :=
      congrArg Subtype.val (d.toDiffeomorph.apply_symm_apply ⟨C.coreInclusion x, hx⟩)
    by_contra hnot
    have hpos : 0 < q.2.val := lt_of_not_ge hnot
    have heq := (hd q hpos.le).symm.trans hq
    let y : ClosedCell 3 := ⟨(1 - q.2.val) • q.1.val, by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [q.2.property.2] : 0 < 1 - q.2.val),
        norm_eq_of_mem_sphere, mul_one]
      linarith⟩
    have hy : ‖y.val‖ < 1 := by
      change ‖(1 - q.2.val) • q.1.val‖ < 1
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [q.2.property.2] : 0 < 1 - q.2.val),
        norm_eq_of_mem_sphere, mul_one]
      linarith
    have hboth : C.cap b y ∈ range C.coreInclusion ∩ range (C.cap b) :=
      ⟨⟨x, heq.symm⟩, ⟨y, rfl⟩⟩
    rw [C.core_cap_intersection b] at hboth
    obtain ⟨z, hz⟩ := hboth
    have hcap : C.cap b (sphereToClosedCell ((C.attaching b).symm z)) = C.cap b y := by
      rw [C.boundary_eq b ((C.attaching b).symm z), Diffeomorph.apply_symm_apply]
      exact hz
    have hn := congrArg (fun y : ClosedCell 3 => ‖y.val‖)
      ((C.cap_embedding b).isEmbedding.injective hcap)
    have hz1 : ‖(sphereToClosedCell ((C.attaching b).symm z)).val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((C.attaching b).symm z).property
    rw [hz1] at hn
    exact (ne_of_lt hy) hn.symm

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapCollar.lean ======
