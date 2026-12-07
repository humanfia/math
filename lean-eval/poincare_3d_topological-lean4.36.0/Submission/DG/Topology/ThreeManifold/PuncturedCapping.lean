-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/CoreCapOppositeSides.lean, DifferentialGeometry/Topology/ThreeManifold/CapAnnulus.lean, DifferentialGeometry/Topology/ThreeManifold/PuncturedCapping.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.CutCap
import Submission.DG.Topology.ThreeManifold.CapBallChart
import Submission.DG.Topology.Manifold.SphereDirection
import Submission.DG.Topology.Attachment.Union

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CoreCapOppositeSides.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

local instance coreCapOppositeSidesCharted : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance coreCapOppositeSidesIsManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

private theorem sphereToClosedCell_norm
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖(sphereToClosedCell z).1‖ = 1 := by
  have h : dist z.1 (0 : EuclideanSpace ℝ (Fin 3)) = 1 := z.2
  rw [dist_eq_norm, sub_zero] at h
  exact h

theorem image_inter_disjoint_of_core_cap_intersection
    {N A Z S : Type*} (coreInclusion : A → N) (cap : Z → N) (center : S → A)
    (boundary : S → Z) (cellInterior : Set Z)
    (hinter : Set.range coreInclusion ∩ Set.range cap = Set.range (coreInclusion ∘ center))
    (hcap : Function.Injective cap)
    (hboundary : ∀ s, cap (boundary s) = coreInclusion (center s))
    (hsphere : ∀ s, boundary s ∉ cellInterior) :
    cap '' cellInterior ∩ Set.range coreInclusion = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨⟨z, hz, rfl⟩, x, hx⟩
  have hmem : cap z ∈ Set.range coreInclusion ∩ Set.range cap :=
    ⟨⟨x, hx⟩, ⟨z, rfl⟩⟩
  rw [hinter] at hmem
  obtain ⟨s, hs⟩ := hmem
  have h1 : cap (boundary s) = cap z := by rw [hboundary s]; exact hs
  exact hsphere s (hcap h1 ▸ hz)

theorem SphericalCapping.cap_interiorImage_disjoint_coreImage
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) (b : T.Boundary) :
    (K.cap b) '' {z : ClosedCell 3 | ‖z.1‖ < 1} ∩ Set.range K.coreInclusion = ∅ :=
  image_inter_disjoint_of_core_cap_intersection
    (fun x => K.coreInclusion x) (fun z => K.cap b z)
    (fun y => T.coreBoundarySphere b y)
    (fun z => sphereToClosedCell ((K.attaching b).symm z))
    {z : ClosedCell 3 | ‖z.1‖ < 1}
    (K.core_cap_intersection b) (K.cap_embedding b).isEmbedding.injective
    (fun z => by rw [K.boundary_eq b ((K.attaching b).symm z), Diffeomorph.apply_symm_apply])
    (fun z => by
      simp only [Set.mem_ofPred_eq]
      rw [sphereToClosedCell_norm]
      norm_num)

theorem SphericalCapping.eq_sphereToClosedCell_of_cap_mem_coreImage
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) (b : T.Boundary) {z : ClosedCell 3}
    (hz : K.cap b z ∈ Set.range K.coreInclusion) :
    ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphereToClosedCell w = z := by
  obtain ⟨x, hx⟩ := hz
  have hmem : K.cap b z ∈ Set.range K.coreInclusion ∩ Set.range (K.cap b) :=
    ⟨⟨x, hx⟩, ⟨z, rfl⟩⟩
  rw [K.core_cap_intersection b] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨(K.attaching b).symm y, ?_⟩
  have hb := K.boundary_eq b ((K.attaching b).symm y)
  rw [Diffeomorph.apply_symm_apply] at hb
  exact (K.cap_embedding b).isEmbedding.injective (hb.trans hy)

theorem SphericalCapping.cap_sphereImage_eq_coreBoundarySphere
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) (b : T.Boundary) :
    (K.cap b) '' Set.range sphereToClosedCell =
      Set.range (K.coreInclusion.comp (T.coreBoundarySphere b)) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    exact ⟨K.attaching b w, (K.boundary_eq b w).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨sphereToClosedCell ((K.attaching b).symm y), ⟨_, rfl⟩, ?_⟩
    rw [K.boundary_eq b ((K.attaching b).symm y), Diffeomorph.apply_symm_apply]
    rfl

theorem SphericalCapping.compl_coreImage_subset_iUnion_capInteriorImage
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) :
    (Set.range K.coreInclusion)ᶜ ⊆
      ⋃ b, (K.cap b) '' {z : ClosedCell 3 | ‖z.1‖ < 1} := by
  intro y hy
  have hmem : y ∈ Set.range K.coreInclusion ∪ ⋃ b, Set.range (K.cap b) := by
    rw [K.exhaustive]
    trivial
  rcases hmem with h | h
  · exact absurd h hy
  · obtain ⟨b, z, rfl⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨b, ⟨z, ?_, rfl⟩⟩
    by_contra hz
    refine hy ?_
    have hw : sphereToClosedCell
        (⟨z.1, Metric.mem_sphere.mpr
          (by rw [dist_eq_norm, sub_zero]; exact le_antisymm z.2 (not_lt.mp hz))⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = z := Subtype.ext rfl
    have hsphere : K.cap b z ∈ Set.range (K.coreInclusion.comp (T.coreBoundarySphere b)) := by
      rw [← K.cap_sphereImage_eq_coreBoundarySphere b]
      exact ⟨z, ⟨_, hw⟩, rfl⟩
    obtain ⟨x, hx⟩ := hsphere
    exact ⟨(T.coreBoundarySphere b) x, hx⟩

def SphericalCapping.corePositiveAtBoundary {M N : ClosedOrientedManifold.{u} 3}
    {T : SphericalTubeSystem M} (K : SphericalCapping M N T) : Prop :=
  letI := K.coreCharts
  letI := K.coreSmooth
  ∀ x : T.core, (𝓡∂ 3).IsBoundaryPoint x →
    ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : T.core → M.Carrier) x),
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) K.coreInclusion x),
      Orientation.map (Fin 3)
        ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
          (Subtype.val : T.core → M.Carrier) x).toLinearMap hi).symm.trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) K.coreInclusion x).toLinearMap hj))
        (M.orientation.orientation x.1) = N.orientation.orientation (K.coreInclusion x)

def SphericalTubeSystem.outwardNormalFirstIsStandardSphereOrientation
    {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M) : Prop :=
  ∀ (b : T.Boundary) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) z),
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (T.boundarySphere b z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let d := mfderiv (𝓡 2) (𝓡 3) (⇑(T.boundarySphere b)) z
    let e := mfderiv (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) z
    (0 < ((M.orientation.orientation (T.boundarySphere b z)).someBasis (by
      change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)).det
      (Fin.cons (T.outwardVector b z) (Fin.cons (d v) (Fin.cons (d w) ![])))) ↔
      (if b.2 then (1 : ℝ) else -1) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (Fin.cons z.1 (Fin.cons (e v) (Fin.cons (e w) ![]))) < 0

theorem image_inter_disjoint_of_core_cap_intersection_witness :
    (id : ℝ → ℝ) '' {z : ℝ | z ≠ 0} ∩ Set.range (fun _ : ℝ => (0 : ℝ)) = ∅ :=
  image_inter_disjoint_of_core_cap_intersection
    (fun _ : ℝ => (0 : ℝ)) id id (fun _ : ℝ => (0 : ℝ))
    {z : ℝ | z ≠ 0}
    (by rw [Set.range_id, Set.inter_univ, Function.comp_id])
    Function.injective_id (fun _ => rfl) (fun _ hs => hs rfl)

theorem exists_core_cap_intersection_not_disjoint :
    ∃ (coreInclusion cap center boundary : ℝ → ℝ) (cellInterior : Set ℝ),
      Set.range coreInclusion ∩ Set.range cap = Set.range (coreInclusion ∘ center) ∧
        Function.Injective cap ∧
        (∀ s, cap (boundary s) = coreInclusion (center s)) ∧
        cap '' cellInterior ∩ Set.range coreInclusion ≠ ∅ :=
  ⟨fun _ : ℝ => (0 : ℝ), id, id, fun _ : ℝ => (0 : ℝ), Set.univ,
    by rw [Set.range_id, Set.inter_univ, Function.comp_id],
    Function.injective_id, (fun _ => rfl), by
      intro h
      have h0 : (0 : ℝ) ∈ id '' Set.univ ∩ Set.range (fun _ : ℝ => (0 : ℝ)) :=
        ⟨⟨0, trivial, rfl⟩, ⟨0, rfl⟩⟩
      rw [h] at h0
      exact h0⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CoreCapOppositeSides.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapAnnulus.lean ======
section


noncomputable section

open Set Metric Manifold Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "A" => S2 × Icc (1 / 4 : ℝ) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
local instance : Fact ((1 / 4 : ℝ) < 1) := ⟨by norm_num⟩
local instance : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
local instance : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

private def capAnnulusPoint (q : A) : ClosedCell 3 :=
  ⟨q.2.val • q.1.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
      mem_sphere_zero_iff_norm.mp q.1.property, mul_one]
    exact q.2.property.2⟩

private theorem capAnnulusPoint_norm (q : A) : ‖(capAnnulusPoint q).val‖ = q.2.val := by
  change ‖q.2.val • q.1.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
    mem_sphere_zero_iff_norm.mp q.1.property, mul_one]

private theorem capAnnulusPoint_contMDiff : ContMDiff CI (𝓡∂ 3) ∞ capAnnulusPoint := by
  have hinc : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ClosedCell 3 → E3) :=
    Manifold.isSmoothEmbedding_closedCell_inclusion 2
  apply (ContMDiff.iff_comp_isImmersion hinc.isImmersion).mpr
  have hc : ContMDiff CI (𝓡 3) ∞ (fun q : A => q.2.val • q.1.val) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)
  exact ⟨hc.continuous.subtype_mk _, hc⟩

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def capAnnulusMap (b : T.Boundary) : C(A, N.Carrier) :=
  ⟨fun q => C.cap b (capAnnulusPoint q),
    (C.cap b).continuous.comp capAnnulusPoint_contMDiff.continuous⟩

theorem contMDiff_capAnnulusMap (b : T.Boundary) :
    ContMDiff CI (𝓡 3) ∞ (C.capAnnulusMap b) :=
  (C.cap_embedding b).contMDiff.comp capAnnulusPoint_contMDiff

theorem capAnnulusMap_injective (b : T.Boundary) : Injective (C.capAnnulusMap b) := by
  intro p q h
  have hpq := (C.cap_embedding b).isEmbedding.injective h
  have hr : p.2 = q.2 := by
    apply Subtype.ext
    have hn := congrArg (fun x : ClosedCell 3 => ‖x.val‖) hpq
    rwa [capAnnulusPoint_norm, capAnnulusPoint_norm] at hn
  apply Prod.ext
  · apply Subtype.ext
    have heq := congrArg Subtype.val hpq
    change p.2.val • p.1.val = q.2.val • q.1.val at heq
    rw [← hr] at heq
    exact smul_right_injective E3 (by linarith [p.2.property.1] : p.2.val ≠ 0) heq
  · exact hr

theorem range_capAnnulusMap (b : T.Boundary) :
    range (C.capAnnulusMap b) = C.cap b '' {x : ClosedCell 3 | 1 / 4 ≤ ‖x.val‖} := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨capAnnulusPoint q, by change 1 / 4 ≤ ‖(capAnnulusPoint q).val‖; rw [capAnnulusPoint_norm]; exact q.2.property.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    change 1 / 4 ≤ ‖x.val‖ at hx
    have hxn : x.val ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith : 0 < ‖x.val‖))
    let z : S2 := ⟨‖x.val‖⁻¹ • x.val, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hxn)⟩
    refine ⟨(z, ⟨‖x.val‖, hx, x.property⟩), ?_⟩
    change C.cap b (capAnnulusPoint _) = C.cap b x
    apply congrArg (C.cap b)
    apply Subtype.ext
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxn), one_smul]

def capAnnulusHomeomorphRange (b : T.Boundary) : A ≃ₜ range (C.capAnnulusMap b) :=
  ((C.capAnnulusMap b).continuous.isClosedEmbedding
    (C.capAnnulusMap_injective b)).isEmbedding.toHomeomorph

@[simp] theorem capAnnulusHomeomorphRange_apply (b : T.Boundary) (q : A) :
    (C.capAnnulusHomeomorphRange b q).val = C.capAnnulusMap b q := rfl

private theorem quarter_norm (z : S2) : ‖(1 / 4 : ℝ) • z.val‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
  norm_num


theorem capAnnulusMap_inner (b : T.Boundary) (z : S2) :
    C.capAnnulusMap b (z, ⟨1 / 4, by norm_num⟩) =
      ((C.capBallChart b).toBallChart.boundaryMap (if b.2 then z else -z)).val := by
  cases hb : b.2 with
  | true =>
    simp only [ite_true]
    change C.cap b (capAnnulusPoint _) = (C.capBallChart b).chart z.val
    rw [C.capBallChart_apply b z.val (by simpa only [hb, ite_true] using quarter_norm z)]
    apply congrArg (C.cap b)
    apply Subtype.ext
    simp [capAnnulusPoint, hb]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    change C.cap b (capAnnulusPoint _) = (C.capBallChart b).chart (-z.val)
    rw [C.capBallChart_apply b (-z.val) (by
      simp only [hb, Bool.false_eq_true, ite_false, smul_neg, neg_smul, neg_neg]
      exact quarter_norm z)]
    apply congrArg (C.cap b)
    apply Subtype.ext
    change (1 / 4 : ℝ) • z.val = (if b.2 then (1 / 4 : ℝ) else -(1 / 4)) • (-z.val)
    simp [hb]

@[simp] theorem capAnnulusMap_outer (b : T.Boundary) (z : S2) :
    C.capAnnulusMap b (z, ⟨1, by norm_num⟩) =
      C.coreInclusion (T.coreBoundarySphere b (C.attaching b z)) := by
  change C.cap b (capAnnulusPoint _) = _
  have heq : capAnnulusPoint (z, ⟨1, by norm_num⟩) = sphereToClosedCell z := by
    apply Subtype.ext
    exact one_smul ℝ z.val
  rw [heq, C.boundary_eq]

private theorem norm_capAnnulusPoint_le_quarter (z : S2) :
    ‖(capAnnulusPoint (z, ⟨1 / 4, by norm_num⟩)).val‖ ≤ 1 / 4 := by
  rw [capAnnulusPoint_norm]

private theorem capAnnulusPoint_outer (z : S2) :
    capAnnulusPoint (z, ⟨1, by norm_num⟩) = sphereToClosedCell z := by
  apply Subtype.ext
  exact one_smul ℝ z.val

private theorem norm_ge_quarter_of_fixes_small
    (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (x : ClosedCell 3) (hx : 1 / 4 ≤ ‖x.val‖) : 1 / 4 ≤ ‖(B x).val‖ := by
  by_contra! h
  have hfix := hsmall (B x) h.le
  have heq : B x = x := B.injective hfix
  rw [heq] at h
  exact not_lt_of_ge hx h

private theorem symm_fixes_small
    (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (x : ClosedCell 3) (hx : ‖x.val‖ ≤ 1 / 4) : B.symm x = x := by
  have h := B.symm_apply_apply x
  rw [hsmall x hx] at h
  exact h

private def capAnnulusMapHomeomorph (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (q : A) : A :=
  (C.capAnnulusHomeomorphRange b).symm
    ⟨C.cap b (B (capAnnulusPoint q)), by
      rw [C.range_capAnnulusMap]
      exact ⟨B (capAnnulusPoint q), norm_ge_quarter_of_fixes_small B hsmall _
        (by rw [capAnnulusPoint_norm]; exact q.2.property.1), rfl⟩⟩

private theorem capAnnulusMapHomeomorph_equation (b : T.Boundary)
    (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (q : A) :
    C.capAnnulusMap b (C.capAnnulusMapHomeomorph b B hsmall q) =
      C.cap b (B (capAnnulusPoint q)) := by
  exact congrArg Subtype.val ((C.capAnnulusHomeomorphRange b).apply_symm_apply _)

private theorem capAnnulusMapHomeomorph_point (b : T.Boundary)
    (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (q : A) :
    capAnnulusPoint (C.capAnnulusMapHomeomorph b B hsmall q) = B (capAnnulusPoint q) :=
  (C.cap_embedding b).isEmbedding.injective (C.capAnnulusMapHomeomorph_equation b B hsmall q)

private theorem capAnnulusMapHomeomorph_continuous (b : T.Boundary)
    (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) :
    Continuous (C.capAnnulusMapHomeomorph b B hsmall) :=
  (C.capAnnulusHomeomorphRange b).symm.continuous.comp
    (((C.cap b).continuous.comp (B.continuous.comp capAnnulusPoint_contMDiff.continuous)).subtype_mk _)

def capAnnulusHomeomorph (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) : A ≃ₜ A where
  toFun := C.capAnnulusMapHomeomorph b B hsmall
  invFun := C.capAnnulusMapHomeomorph b B.symm (symm_fixes_small B hsmall)
  left_inv q := by
    apply C.capAnnulusMap_injective b
    rw [C.capAnnulusMapHomeomorph_equation, C.capAnnulusMapHomeomorph_point,
      B.symm_apply_apply]
    rfl
  right_inv q := by
    apply C.capAnnulusMap_injective b
    rw [C.capAnnulusMapHomeomorph_equation, C.capAnnulusMapHomeomorph_point,
      B.apply_symm_apply]
    rfl
  continuous_toFun := C.capAnnulusMapHomeomorph_continuous b B hsmall
  continuous_invFun := C.capAnnulusMapHomeomorph_continuous b B.symm (symm_fixes_small B hsmall)

theorem capAnnulusHomeomorph_apply (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (q : A) :
    C.capAnnulusMap b (C.capAnnulusHomeomorph b B hsmall q) =
      C.cap b (B ⟨q.2.val • q.1.val, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
          norm_eq_of_mem_sphere, mul_one]
        exact q.2.property.2⟩) :=
  C.capAnnulusMapHomeomorph_equation b B hsmall q

theorem capAnnulusHomeomorph_symm_apply (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (q : A) :
    C.capAnnulusMap b ((C.capAnnulusHomeomorph b B hsmall).symm q) =
      C.cap b (B.symm ⟨q.2.val • q.1.val, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
          norm_eq_of_mem_sphere, mul_one]
        exact q.2.property.2⟩) :=
  C.capAnnulusMapHomeomorph_equation b B.symm (symm_fixes_small B hsmall) q

theorem capAnnulusHomeomorph_inner (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (z : S2) :
    C.capAnnulusHomeomorph b B hsmall (z, ⟨1 / 4, by norm_num⟩) = (z, ⟨1 / 4, by norm_num⟩) := by
  apply C.capAnnulusMap_injective b
  rw [show C.capAnnulusHomeomorph b B hsmall (z, ⟨1 / 4, by norm_num⟩) =
    C.capAnnulusMapHomeomorph b B hsmall (z, ⟨1 / 4, by norm_num⟩) from rfl,
    C.capAnnulusMapHomeomorph_equation, hsmall _ (norm_capAnnulusPoint_le_quarter z)]
  rfl

@[simp] theorem capAnnulusHomeomorph_outer (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (hboundary : ∀ z : S2, B (sphereToClosedCell z) = sphereToClosedCell z) (z : S2) :
    C.capAnnulusHomeomorph b B hsmall (z, ⟨1, by norm_num⟩) = (z, ⟨1, by norm_num⟩) := by
  apply C.capAnnulusMap_injective b
  rw [show C.capAnnulusHomeomorph b B hsmall (z, ⟨1, by norm_num⟩) =
    C.capAnnulusMapHomeomorph b B hsmall (z, ⟨1, by norm_num⟩) from rfl,
    C.capAnnulusMapHomeomorph_equation, capAnnulusPoint_outer, hboundary]
  change C.cap b (sphereToClosedCell z) = C.cap b (capAnnulusPoint (z, ⟨1, by norm_num⟩))
  rw [capAnnulusPoint_outer]

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PuncturedCapping.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Metric Manifold Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Annulus" => Sphere × Icc (1 / 4 : ℝ) 1
private local instance cellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance cellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def capAnnuliBoundaryInclusion : (Σ _b : T.Boundary, Sphere) → (Σ _b : T.Boundary, Annulus) :=
  fun q => ⟨q.1, q.2, ⟨1, by norm_num⟩⟩

def capAnnuliMap (q : Σ _b : T.Boundary, Annulus) : N.Carrier := C.capAnnulusMap q.1 q.2

def capAnnuliAttachingMap (q : Σ _b : T.Boundary, Sphere) : range C.coreInclusion :=
  ⟨C.coreInclusion (T.coreBoundarySphere q.1 (C.attaching q.1 q.2)), ⟨_, rfl⟩⟩

theorem capAnnuliAttachingMap_val (q : Σ _b : T.Boundary, Sphere) :
    (C.capAnnuliAttachingMap q).val = C.capAnnuliMap (capAnnuliBoundaryInclusion q) :=
  (C.capAnnulusMap_outer q.1 q.2).symm

theorem capAnnuliMap_continuous : Continuous C.capAnnuliMap :=
  continuous_sigma fun b => (C.capAnnulusMap b).continuous

theorem capAnnuliMap_injective : Injective C.capAnnuliMap := by
  rintro ⟨b, p⟩ ⟨b', q⟩ h
  have hbb : b = b' := by
    by_contra hne
    have hp : C.capAnnulusMap b p ∈ range (C.cap b) := by
      have h := mem_range_self p (f := C.capAnnulusMap b)
      rw [C.range_capAnnulusMap b] at h
      exact ⟨h.choose, h.choose_spec.2⟩
    have hq : C.capAnnulusMap b' q ∈ range (C.cap b') := by
      have h := mem_range_self q (f := C.capAnnulusMap b')
      rw [C.range_capAnnulusMap b'] at h
      exact ⟨h.choose, h.choose_spec.2⟩
    have heq : C.capAnnulusMap b p = C.capAnnulusMap b' q := h
    exact Set.disjoint_left.mp (C.cap_disjoint hne) hp (heq.symm ▸ hq)
  subst b'
  have hpq : p = q := C.capAnnulusMap_injective b h
  subst q
  rfl

theorem range_capAnnuliMap : range C.capAnnuliMap = ⋃ b, range (C.capAnnulusMap b) := by
  ext y
  simp only [mem_range, mem_iUnion]
  exact ⟨fun ⟨⟨b, q⟩, h⟩ => ⟨b, q, h⟩, fun ⟨b, q, h⟩ => ⟨⟨b, q⟩, h⟩⟩

private theorem capAnnulusMap_mem_core_iff (b : T.Boundary) (q : Annulus) :
    C.capAnnulusMap b q ∈ range C.coreInclusion ↔ q.2.val = 1 := by
  constructor
  · intro h
    let x : ClosedCell 3 := ⟨q.2.val • q.1.val, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [q.2.property.1]),
        norm_eq_of_mem_sphere, mul_one]
      exact q.2.property.2⟩
    have hx : C.cap b x ∈ range C.coreInclusion := h
    obtain ⟨z, hz⟩ := C.eq_sphereToClosedCell_of_cap_mem_coreImage b hx
    have hn := congrArg (fun w : ClosedCell 3 => ‖w.val‖) hz
    change ‖z.val‖ = ‖q.2.val • q.1.val‖ at hn
    rw [norm_eq_of_mem_sphere, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [q.2.property.1]), norm_eq_of_mem_sphere, mul_one] at hn
    exact hn.symm
  · intro h
    have ht : q.2 = (⟨1, by norm_num⟩ : Icc (1 / 4 : ℝ) 1) := Subtype.ext h
    have hq : q = (q.1, ⟨1, by norm_num⟩) := Prod.ext rfl ht
    rw [hq, C.capAnnulusMap_outer]
    exact mem_range_self _

private theorem capAnnuliMap_mem_core_boundary (q : Σ _b : T.Boundary, Annulus)
    (hq : C.capAnnuliMap q ∈ range C.coreInclusion) : q ∈ range (capAnnuliBoundaryInclusion (T := T)) := by
  have ht := (C.capAnnulusMap_mem_core_iff q.1 q.2).mp hq
  refine ⟨⟨q.1, q.2.1⟩, ?_⟩
  cases q with
  | mk b p =>
    have he : (p.1, (⟨1, by norm_num⟩ : Icc (1 / 4 : ℝ) 1)) = p :=
      Prod.ext rfl (Subtype.ext ht.symm)
    exact congrArg (fun r : Annulus => (⟨b, r⟩ : Σ _b : T.Boundary, Annulus)) he

private theorem isClosed_coreImage : IsClosed (range C.coreInclusion) := by
  have hi : IsCompact (range C.coreInclusion) := by
    let _ : CompactSpace T.core := isCompact_iff_compactSpace.mp C.core_compact
    exact isCompact_range C.coreInclusion.continuous
  exact hi.isClosed

abbrev PuncturedCapping :=
  AdjunctionSpace (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap

def capAnnuliHomeomorph : C.PuncturedCapping ≃ₜ
    (range C.coreInclusion ∪ ⋃ b, range (C.capAnnulusMap b) : Set N.Carrier) :=
  (adjunctionHomeomorphUnionImage (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
    C.capAnnuliMap C.capAnnuliAttachingMap_val C.capAnnuliMap_injective C.capAnnuliMap_continuous
    C.capAnnuliMap_mem_core_boundary C.isClosed_coreImage).trans
      (Homeomorph.setCongr (by rw [C.range_capAnnuliMap]))

@[simp] theorem capAnnuliHomeomorph_core (x : range C.coreInclusion) :
    (C.capAnnuliHomeomorph (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
      C.capAnnuliAttachingMap x)).val = x.val := rfl

@[simp] theorem capAnnuliHomeomorph_annulus (b : T.Boundary) (q : Annulus) :
    (C.capAnnuliHomeomorph (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
      C.capAnnuliAttachingMap ⟨b, q⟩)).val = C.capAnnulusMap b q := rfl

theorem capBallChart_image_ball (b : T.Boundary) :
    (C.capBallChart b).chart '' Metric.ball (0 : E3) 1 =
      C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1 / 4} := by
  let r : ℝ := if b.2 then 1 / 4 else -(1 / 4)
  have habs : |r| = 1 / 4 := by dsimp only [r]; cases b.2 <;> norm_num
  have hnorm (x : E3) : ‖r • x‖ = (1 / 4 : ℝ) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, habs]
  have hr : r ≠ 0 := by intro h; rw [h, abs_zero] at habs; norm_num at habs
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsmall : ‖r • x‖ < 1 / 4 := by
      rw [hnorm]
      have h := mem_ball_zero_iff.mp hx
      linarith
    refine ⟨⟨r • x, by linarith⟩, hsmall, ?_⟩
    exact (C.capBallChart_apply b x (by change ‖r • x‖ < 1; linarith)).symm
  · rintro ⟨x, hx, rfl⟩
    change ‖x.val‖ < 1 / 4 at hx
    let v : E3 := r⁻¹ • x.val
    have hv : r • v = x.val := by simp [v, smul_smul, hr]
    have hvnorm : ‖v‖ < 1 := by
      have h := hnorm v
      rw [hv] at h
      change ‖x.val‖ < 1 / 4 at hx
      linarith
    refine ⟨v, mem_ball_zero_iff.mpr hvnorm, ?_⟩
    rw [C.capBallChart_apply b v (by change ‖r • v‖ < 1; rw [hv]; linarith)]
    apply congrArg (C.cap b)
    exact Subtype.ext hv

theorem core_union_capAnnuli_eq_compl_capBallChart :
    range C.coreInclusion ∪ ⋃ b, range (C.capAnnulusMap b) =
      (⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ := by
  simp_rw [C.capBallChart_image_ball]
  ext y
  constructor
  · intro hy hsmall
    obtain ⟨b, x, hx, hxy⟩ := Set.mem_iUnion.mp hsmall
    rcases hy with hcore | hann
    · have hcore' : C.cap b x ∈ range C.coreInclusion := hxy.symm ▸ hcore
      obtain ⟨z, hz⟩ := C.eq_sphereToClosedCell_of_cap_mem_coreImage b hcore'
      have hn := congrArg (fun w : ClosedCell 3 => ‖w.val‖) hz
      change ‖z.val‖ = ‖x.val‖ at hn
      rw [norm_eq_of_mem_sphere] at hn
      change ‖x.val‖ < 1 / 4 at hx
      linarith
    · obtain ⟨b', hb'⟩ := mem_iUnion.mp hann
      rw [C.range_capAnnulusMap] at hb'
      obtain ⟨x', hx', hx'y⟩ := hb'
      by_cases hbb : b = b'
      · subst b'
        have heq := (C.cap_embedding b).isEmbedding.injective (hxy.trans hx'y.symm)
        rw [heq] at hx
        exact not_lt_of_ge (show 1 / 4 ≤ ‖x'.val‖ from hx') (show ‖x'.val‖ < 1 / 4 from hx)
      · exact Set.disjoint_left.mp (C.cap_disjoint hbb) ⟨x, hxy⟩ ⟨x', hx'y⟩
  · intro hy
    have hex : y ∈ range C.coreInclusion ∪ ⋃ b, range (C.cap b) := by rw [C.exhaustive]; trivial
    rcases hex with h | h
    · exact Or.inl h
    · obtain ⟨b, x, hx⟩ := mem_iUnion.mp h
      refine Or.inr (mem_iUnion.mpr ⟨b, ?_⟩)
      rw [C.range_capAnnulusMap]
      refine ⟨x, ?_, hx⟩
      change 1 / 4 ≤ ‖x.val‖
      apply le_of_not_gt
      intro hsmall
      exact hy (mem_iUnion.mpr ⟨b, x, hsmall, hx⟩)

def puncturedCappingHomeomorph : C.PuncturedCapping ≃ₜ
    ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier) :=
  C.capAnnuliHomeomorph.trans (Homeomorph.setCongr C.core_union_capAnnuli_eq_compl_capBallChart)

@[simp] theorem puncturedCappingHomeomorph_core (x : range C.coreInclusion) :
    (C.puncturedCappingHomeomorph (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
      C.capAnnuliAttachingMap x)).val = x.val := rfl

@[simp] theorem puncturedCappingHomeomorph_annulus (b : T.Boundary) (q : Annulus) :
    (C.puncturedCappingHomeomorph (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
      C.capAnnuliAttachingMap ⟨b, q⟩)).val = C.capAnnulusMap b q := rfl

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PuncturedCapping.lean ======
