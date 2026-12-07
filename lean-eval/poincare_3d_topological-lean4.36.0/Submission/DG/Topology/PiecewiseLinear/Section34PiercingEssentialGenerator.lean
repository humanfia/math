-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/JordanAnnulus.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusGenerators.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusGeneratorBridge.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingEssentialGenerator.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homeomorph.CircleIsotopy
import Submission.DG.Topology.Homeomorph.JordanDiskMove
import Submission.DG.Topology.ClosedBall.AnnulusHomeomorph
import Submission.DG.Topology.PlanarJordan.AmbientExtension
import Submission.DG.Topology.PlanarJordan.CompactRegion
import Mathlib.Topology.Order.ProjIcc
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.AnnulusOnPolyhedralCylinder
import Submission.DG.Topology.PiecewiseLinear.CellTraceFirstHomology
import Submission.DG.Topology.PiecewiseLinear.NestedJordanCurves
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialTrace
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusCircleDichotomy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/JordanAnnulus.lean ======
section


open Set Metric Schoenflies
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PlanarJordan

namespace Homeomorph

theorem exists_image_nested_jordan_pair {C D C' D' : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hC' : IsJordanCurve C') (hD' : IsJordanCurve D')
    (hnest : closure (inside C) ⊆ inside D)
    (hnest' : closure (inside C') ⊆ inside D') :
    ∃ e : Plane ≃ₜ Plane, e '' C = C' ∧ e '' D = D' := by
  obtain ⟨f, hf, _⟩ := exists_image_closed_region_eqOn_compl hD hD'
    isOpen_univ isPreconnected_univ (subset_univ _) (subset_univ _)
  have hfD : f '' D = D' := by
    rw [← frontier_closure_inside hD, f.image_frontier, hf, frontier_closure_inside hD']
  have hfI : f '' inside D = inside D' := by rw [image_inside, hfD]
  have hfCU : closure (inside (f '' C)) ⊆ inside D' := by
    rw [← image_inside, ← f.image_closure]
    exact (image_mono hnest).trans hfI.subset
  obtain ⟨g, hg, hgfix⟩ := exists_image_closed_region_eqOn_compl
    (isJordanCurve_image f hC) hC' (jordan_curve_theorem hD').isOpen_inside
    (jordan_curve_theorem hD').isConnected_inside.isPreconnected hfCU hnest'
  have hgC : g '' (f '' C) = C' := by
    rw [← frontier_closure_inside (isJordanCurve_image f hC), g.image_frontier, hg,
      frontier_closure_inside hC']
  have hgD : g '' D' = D' := by
    have hsub : D' ⊆ (inside D')ᶜ := fun _ hx hi => hi.1 hx
    exact (hgfix.mono hsub).image_eq.trans (image_id _)
  refine ⟨f.trans g, ?_, ?_⟩
  · exact (image_comp g f C).trans hgC
  · exact (image_comp g f D).trans (hfD ▸ hgD)

theorem exists_homeomorph_jordan_annulus {C D : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hnest : closure (inside C) ⊆ inside D) :
    ∃ P : (unitInterval × loopCircle) ≃ₜ ↥(closure (inside D) \ inside C),
      range (fun θ => (P (0, θ) : Plane)) = C ∧
      range (fun θ => (P (1, θ) : Plane)) = D := by
  have hJ : IsJordanCurve (sphere (0 : Plane) 1) := by
    simpa only [Subtype.range_coe] using isJordanCurve_range_of_isEmbedding_circle
      (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : sphere (0 : Plane) 1 → Plane))
  let s : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have hs : s '' sphere (0 : Plane) 1 = sphere 0 2 := by
    change ((2 : ℝ) • ·) '' sphere (0 : Plane) 1 = sphere 0 2
    rw [image_smul, smul_sphere' (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hJ2 : IsJordanCurve (sphere (0 : Plane) 2) := hs ▸ isJordanCurve_image s hJ
  have hreg (r : ℝ) (hr : 0 < r) (h : IsJordanCurve (sphere (0 : Plane) r)) :
      closure (inside (sphere (0 : Plane) r)) = closedBall 0 r := by
    have hfr := frontier_closedBall (0 : Plane) hr.ne'
    have hi : (interior (closedBall (0 : Plane) r)).Nonempty := by
      rw [interior_closedBall (0 : Plane) hr.ne']
      exact nonempty_ball.mpr hr
    simpa only [hfr] using closure_inside_frontier_eq_of_isCompact
      (isCompact_closedBall (0 : Plane) r) (hfr.symm ▸ h) hi
  have hint (r : ℝ) (hr : 0 < r) (h : IsJordanCurve (sphere (0 : Plane) r)) :
      inside (sphere (0 : Plane) r) = ball 0 r := by
    have hfr := frontier_closedBall (0 : Plane) hr.ne'
    have hi : (interior (closedBall (0 : Plane) r)).Nonempty := by
      rw [interior_closedBall (0 : Plane) hr.ne']
      exact nonempty_ball.mpr hr
    have hh := interior_eq_inside_frontier_of_isCompact
      (isCompact_closedBall (0 : Plane) r) (hfr.symm ▸ h) hi
    simpa only [hfr, interior_closedBall (0 : Plane) hr.ne'] using hh.symm
  obtain ⟨f, hfC, hfD⟩ := exists_image_nested_jordan_pair hC hD hJ hJ2 hnest (by
    rw [hreg 1 zero_lt_one hJ, hint 2 (by norm_num) hJ2]
    exact closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  let A := closure (inside D) \ inside C
  let B : Set Plane := {x | ‖x‖ ∈ Icc (1 : ℝ) 2}
  have hfA : f '' A = B := by
    dsimp [A, B]
    rw [image_sdiff f.injective, f.image_closure, image_inside, hfD,
      hreg 2 (by norm_num) hJ2, image_inside, hfC, hint 1 zero_lt_one hJ]
    ext x
    simp only [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, mem_ofPred_eq,
      mem_Icc, not_lt]
    exact and_comm
  let c : loopCircle ≃ₜ sphere (0 : Plane) 1 :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
        change z ∈ sphere (0 : ℂ) 1 ↔ Complex.orthonormalBasisOneI.repr z ∈ sphere 0 1
        rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
          Complex.orthonormalBasisOneI.repr.norm_map])
  let e : (unitInterval × loopCircle) ≃ₜ B :=
    (Homeomorph.prodComm _ _).trans ((c.prodCongr
      (iccHomeoI (1 : ℝ) 2 (by norm_num)).symm).trans
        (sphereProdIccHomeomorphAnnulus 1 2 zero_lt_one))
  have he (t : unitInterval) (θ : loopCircle) :
      (e (t, θ) : Plane) = ((t : ℝ) + 1) • (c θ : Plane) := by
    change ((iccHomeoI (1 : ℝ) 2 (by norm_num)).symm t : ℝ) • (c θ : Plane) = _
    rw [iccHomeoI_symm_apply_coe]
    congr 1
    ring
  have hc : range (fun θ => (c θ : Plane)) = sphere 0 1 := by
    change range (Subtype.val ∘ c) = _
    rw [range_comp, c.surjective.range_eq, image_univ, Subtype.range_coe]
  have he0 : range (fun θ => (e (0, θ) : Plane)) = sphere 0 1 := by
    simpa only [he, Set.Icc.coe_zero, zero_add, one_smul] using hc
  have he1 : range (fun θ => (e (1, θ) : Plane)) = sphere 0 2 := by
    have hi : range (fun θ => (e (1, θ) : Plane)) =
        ((2 : ℝ) • ·) '' range (fun θ => (c θ : Plane)) := by
      rw [← range_comp]
      congr 1
      funext θ
      rw [he]
      change ((1 : ℝ) + 1) • (c θ : Plane) = (2 : ℝ) • (c θ : Plane)
      norm_num
    rw [hi, hc]
    exact hs
  let q : A ≃ₜ B := (f.image A).trans (Homeomorph.setCongr hfA)
  let P := e.trans q.symm
  have hP (t : unitInterval) (θ : loopCircle) :
      (P (t, θ) : Plane) = f.symm (e (t, θ)) := by
    apply f.injective
    rw [f.apply_symm_apply]
    exact congrArg Subtype.val (q.apply_symm_apply (e (t, θ)))
  refine ⟨P, ?_, ?_⟩
  · simp_rw [hP]
    change range (f.symm ∘ (fun θ => (e (0, θ) : Plane))) = C
    rw [range_comp, he0, ← hfC]
    exact f.symm_image_image C
  · simp_rw [hP]
    change range (f.symm ∘ (fun θ => (e (1, θ) : Plane))) = D
    rw [range_comp, he1, ← hfD]
    exact f.symm_image_image D

theorem exists_jordan_annulus_boundary_extension {C D C' D' : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hC' : IsJordanCurve C') (hD' : IsJordanCurve D')
    (hnest : closure (inside C) ⊆ inside D)
    (hnest' : closure (inside C') ⊆ inside D') :
    ∃ P : (unitInterval × loopCircle) ≃ₜ ↥(closure (inside D) \ inside C),
      ∃ Q : (unitInterval × loopCircle) ≃ₜ ↥(closure (inside D') \ inside C'),
        range (fun θ => (P (0, θ) : Plane)) = C ∧
        range (fun θ => (P (1, θ) : Plane)) = D ∧
        range (fun θ => (Q (0, θ) : Plane)) = C' ∧
        range (fun θ => (Q (1, θ) : Plane)) = D' ∧
        ∀ φ ψ : loopCircle ≃ₜ loopCircle,
          (HasIncreasingCircleLift φ ↔ HasIncreasingCircleLift ψ) →
          ∃ e : ↥(closure (inside D) \ inside C) ≃ₜ ↥(closure (inside D') \ inside C'),
            (∀ θ, e (P (0, θ)) = Q (0, φ θ)) ∧
            ∀ θ, e (P (1, θ)) = Q (1, ψ θ) := by
  obtain ⟨P, hP0, hP1⟩ := exists_homeomorph_jordan_annulus hC hD hnest
  obtain ⟨Q, hQ0, hQ1⟩ := exists_homeomorph_jordan_annulus hC' hD' hnest'
  refine ⟨P, Q, hP0, hP1, hQ0, hQ1, fun φ ψ hor => ?_⟩
  obtain ⟨E, _, hE0, hE1⟩ := exists_homeomorph_cylinder_of_same_orientation φ ψ hor
  refine ⟨(P.symm.trans E).trans Q, ?_, ?_⟩
  · intro θ
    change Q (E (P.symm (P (0, θ)))) = Q (0, φ θ)
    rw [P.symm_apply_apply, hE0]
  · intro θ
    change Q (E (P.symm (P (1, θ)))) = Q (1, ψ θ)
    rw [P.symm_apply_apply, hE1]

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/JordanAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusGenerators.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsAnnulusOn.carriesFundamentalGroupOnto_first_of_second {M : Type*}
    [TopologicalSpace M] [T2Space M] {A A₀ A₁ T : Set M}
    (hA : IsAnnulusOn A A₀ A₁) (hAT : A ⊆ T)
    (hcarry : CarriesFundamentalGroupOnto A₁ T) : CarriesFundamentalGroupOnto A₀ T := by
  obtain ⟨φ, h₀, h₁⟩ := hA
  let f (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) : M :=
    φ (p.1, projIcc 0 1 zero_le_one p.2)
  have hf : Continuous f := continuous_subtype_val.comp
    (φ.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  have hlevel (t : Set.Icc (0 : ℝ) 1) :
      (fun x => f (x, (t : ℝ))) '' univ =
        Subtype.val '' (φ '' {p | (p.2 : ℝ) = (t : ℝ)}) := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      refine ⟨φ (x, t), ⟨(x, t), rfl, rfl⟩, ?_⟩
      simp only [f, projIcc_of_mem zero_le_one t.2]
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      have heq : p.2 = t := Subtype.ext hp
      refine ⟨p.1, mem_univ _, ?_⟩
      simp only [f, projIcc_of_mem zero_le_one t.2]
      exact congrArg (fun q => (φ q : M)) (Prod.ext rfl heq.symm)
  have hzero : (fun x => f (x, (0 : ℝ))) '' univ = A₀ := (hlevel 0).trans h₀.symm
  have hone : (fun x => f (x, (1 : ℝ))) '' univ = A₁ := (hlevel 1).trans h₁.symm
  rw [← hzero]
  apply carriesFundamentalGroupOnto_image_zero_of_image_one isCompact_univ hf.continuousOn
    (fun p _ => hAT (φ (p.1, projIcc 0 1 zero_le_one p.2)).2)
  · intro x _ y _ hxy
    exact congrArg Prod.fst (φ.injective (Subtype.ext hxy))
  · rwa [hone]

theorem IsAnnulusOn.carriesFundamentalGroupOnto_ends_iff {M : Type*}
    [TopologicalSpace M] [T2Space M] {A A₀ A₁ T : Set M}
    (hA : IsAnnulusOn A A₀ A₁) (hAT : A ⊆ T) :
    CarriesFundamentalGroupOnto A₀ T ↔ CarriesFundamentalGroupOnto A₁ T :=
  ⟨hA.symm.carriesFundamentalGroupOnto_first_of_second hAT,
    hA.carriesFundamentalGroupOnto_first_of_second hAT⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusGenerators.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusGeneratorBridge.lean ======
section


open Set Metric Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_closedBall_homeomorph {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D J : Set M}
    (hD : IsPLCellOn 2 D J) :
    ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D,
      ∀ x, (e x : M) ∈ J ↔ (x : EuclideanSpace ℝ (Fin 2)) ∈ sphere 0 1 := by
  obtain ⟨φ, hφ⟩ := hD.exists_homeomorph
  let τ := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
  refine ⟨τ.symm.trans φ, fun x => ?_⟩
  rw [Homeomorph.trans_apply, hφ]
  have ht := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (τ.symm x)
  change (τ (τ.symm x) : EuclideanSpace ℝ (Fin 2)) ∈ sphere 0 1 ↔ _ at ht
  rw [τ.apply_symm_apply] at ht
  exact ⟨fun h => ht.mpr h.2, fun h => ⟨(τ.symm x).property, ht.mp h⟩⟩

theorem IsAnnulusOn.exists_circle_embedding_first {M : Type*} [TopologicalSpace M]
    {A A₀ A₁ : Set M} (hA : IsAnnulusOn A A₀ A₁) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
      Continuous f ∧ Function.Injective f ∧ range f = A₀ := by
  obtain ⟨φ, h₀, -⟩ := hA
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M := fun θ => φ (θ, 0)
  refine ⟨f, continuous_subtype_val.comp
    (φ.continuous.comp (continuous_id.prodMk continuous_const)), ?_, ?_⟩
  · intro x y hxy
    exact congrArg Prod.fst (φ.injective (Subtype.ext hxy))
  · rw [h₀]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨φ (x, 0), ⟨(x, 0), rfl, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      have hzero : p.2 = 0 := Subtype.ext hp
      exact ⟨p.1, congrArg (fun q => (φ q : M)) (Prod.ext rfl hzero.symm)⟩

theorem IsPLCellOn.exists_annulus_embedding_to_inner_circle {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {D J K : Set M} (hD : IsPLCellOn 2 D J)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (hf : Continuous f) (hinj : Function.Injective f) (hrange : range f = K)
    (hKD : K ⊆ D) (hKJ : Disjoint K J) :
    ∃ F : unitInterval × DifferentialGeometry.Topology.loopCircle → M,
      Continuous F ∧ Function.Injective F ∧ range F ⊆ D ∧
      range (fun θ => F (0, θ)) = K ∧ range (fun θ => F (1, θ)) = J := by
  obtain ⟨e, he⟩ := hD.exists_closedBall_homeomorph
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → D :=
    fun θ => ⟨f θ, hKD (hrange ▸ mem_range_self θ)⟩
  let k : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Schoenflies.Plane :=
    fun θ => e.symm (g θ)
  have hkc : Continuous k :=
    continuous_subtype_val.comp (e.symm.continuous.comp (hf.subtype_mk _))
  have hki : Function.Injective k := by
    intro x y hxy
    exact hinj (congrArg Subtype.val (e.symm.injective (Subtype.ext hxy)))
  have hK : Schoenflies.IsJordanCurve (range k) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_circle
      (hkc.isClosedEmbedding hki).isEmbedding
  have hkball : range k ⊆ ball (0 : Schoenflies.Plane) 1 := by
    rintro _ ⟨θ, rfl⟩
    have hle := mem_closedBall_zero_iff.mp (e.symm (g θ)).property
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne hle ?_)
    intro hnorm
    have hj := (he (e.symm (g θ))).mpr (mem_sphere_zero_iff_norm.mpr hnorm)
    rw [e.apply_symm_apply] at hj
    exact disjoint_left.mp hKJ (hrange ▸ mem_range_self θ) hj
  have hs : Schoenflies.IsJordanCurve (sphere (0 : Schoenflies.Plane) 1) := by
    simpa only [Subtype.range_coe] using
      DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_circle
        (Topology.IsEmbedding.subtypeVal :
          Topology.IsEmbedding (Subtype.val : sphere (0 : Schoenflies.Plane) 1 → _))
  have hfr := frontier_closedBall (0 : Schoenflies.Plane) one_ne_zero
  have hi : (interior (closedBall (0 : Schoenflies.Plane) 1)).Nonempty := by
    rw [interior_closedBall (0 : Schoenflies.Plane) one_ne_zero]
    exact nonempty_ball.mpr one_pos
  have hinside : Schoenflies.inside (sphere (0 : Schoenflies.Plane) 1) = ball 0 1 := by
    simpa only [hfr, interior_closedBall (0 : Schoenflies.Plane) one_ne_zero] using
      (DifferentialGeometry.Topology.PlanarJordan.interior_eq_inside_frontier_of_isCompact
        (isCompact_closedBall (0 : Schoenflies.Plane) 1) (hfr.symm ▸ hs) hi).symm
  have hclosure : closure (Schoenflies.inside (sphere (0 : Schoenflies.Plane) 1)) =
      closedBall 0 1 := by
    simpa only [hfr] using
      DifferentialGeometry.Topology.PlanarJordan.closure_inside_frontier_eq_of_isCompact
        (isCompact_closedBall (0 : Schoenflies.Plane) 1) (hfr.symm ▸ hs) hi
  obtain ⟨P, hP0, hP1⟩ := Homeomorph.exists_homeomorph_jordan_annulus hK hs
    (hinside ▸ closure_inside_subset_ball hK hkball)
  let p : unitInterval × DifferentialGeometry.Topology.loopCircle →
      closedBall (0 : Schoenflies.Plane) 1 := fun x => ⟨P x, hclosure ▸ (P x).property.1⟩
  have hp : Continuous p := (continuous_subtype_val.comp P.continuous).subtype_mk _
  let F : unitInterval × DifferentialGeometry.Topology.loopCircle → M := fun x => e (p x)
  refine ⟨F, continuous_subtype_val.comp (e.continuous.comp hp), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply P.injective
    apply Subtype.ext
    exact congrArg (fun z : closedBall (0 : Schoenflies.Plane) 1 => z.val)
      (e.injective (Subtype.ext hxy))
  · rintro _ ⟨x, rfl⟩
    exact (e (p x)).property
  · ext y
    constructor
    · rintro ⟨θ, rfl⟩
      obtain ⟨z, hz⟩ := hP0.subset (mem_range_self θ)
      have heq : p (0, θ) = e.symm (g z) := Subtype.ext hz.symm
      change (e (p (0, θ)) : M) ∈ K
      rw [heq, e.apply_symm_apply]
      exact hrange ▸ mem_range_self z
    · intro hy
      obtain ⟨z, rfl⟩ := hrange.symm ▸ hy
      obtain ⟨θ, hθ⟩ := hP0.symm.subset (mem_range_self z)
      refine ⟨θ, ?_⟩
      have heq : p (0, θ) = e.symm (g z) := Subtype.ext hθ
      change (e (p (0, θ)) : M) = f z
      rw [heq, e.apply_symm_apply]
  · ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact (he (p (1, θ))).mpr (hP1.subset (mem_range_self θ))
    · intro hy
      let z : D := ⟨y, hD.boundary_subset hy⟩
      have hz : (e.symm z : Schoenflies.Plane) ∈ sphere 0 1 :=
        (he (e.symm z)).mp (by simpa using hy)
      obtain ⟨θ, hθ⟩ := hP1.symm.subset hz
      refine ⟨θ, ?_⟩
      have heq : p (1, θ) = e.symm z := Subtype.ext hθ
      change (e (p (1, θ)) : M) = y
      rw [heq, e.apply_symm_apply]

theorem IsPLCellOn.annular_homotopy_subset_of_boundary_avoidance {M L : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace L] {S B A A₀ A₁ D J : Set M} (hS : IsPLCellOn 3 S B)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B) (hDB : D ⊆ B) (hJA : J ⊆ A)
    (hDA₁ : Disjoint D A₁) {F : unitInterval × L → M}
    (hF : Continuous F) (hinj : Function.Injective F) (hFD : range F ⊆ D)
    (hzero : range (fun θ => F (0, θ)) = A₀)
    (hone : range (fun θ => F (1, θ)) = J) : range F ⊆ A := by
  rintro _ ⟨⟨t, θ⟩, rfl⟩
  by_cases ht : t = 0
  · subst t
    exact hA.first_subset (hzero ▸ mem_range_self θ)
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun h => ht (Subtype.ext h.symm)
  let γ : ℝ → M := fun s => F (projIcc 0 1 zero_le_one s, θ)
  have hγ : Continuous γ :=
    hF.comp (continuous_projIcc.prodMk continuous_const)
  have hγone : γ 1 = F (1, θ) := by simp [γ]
  have hγt : γ t = F (t, θ) := by simp [γ]
  have hRD : γ '' Icc (t : ℝ) 1 ⊆ D := image_subset_iff.mpr fun s _ =>
    hFD (mem_range_self (projIcc 0 1 zero_le_one s, θ))
  have hdis : Disjoint (γ '' Icc (t : ℝ) 1) (A₀ ∪ A₁) := by
    refine disjoint_left.mpr ?_
    rintro x ⟨s, hs, rfl⟩ (hx | hx)
    · obtain ⟨η, hη⟩ := hzero.symm ▸ hx
      have heq := congrArg (fun p : unitInterval × L => (p.1 : ℝ)) (hinj hη)
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨t.property.1.trans hs.1, hs.2⟩
      change 0 = (projIcc 0 1 zero_le_one s : ℝ) at heq
      rw [projIcc_of_mem zero_le_one hs01] at heq
      change 0 = s at heq
      linarith [hs.1]
    · exact disjoint_left.mp hDA₁ (hRD ⟨s, hs, rfl⟩) hx
  have hsub := hS.subset_annulus_of_isPreconnected_of_disjoint_boundary hA hAB
    (hRD.trans hDB) (isPreconnected_Icc.image γ hγ.continuousOn)
    ⟨γ 1, ⟨1, ⟨t.property.2, le_rfl⟩, rfl⟩,
      hγone ▸ hJA (hone ▸ mem_range_self θ)⟩ hdis
  exact hγt ▸ hsub ⟨t, ⟨le_rfl, t.property.2⟩, rfl⟩

theorem IsPLCellOn.carriesFundamentalGroupOnto_boundary_of_annulus_end {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ D J T : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B) (hDB : D ⊆ B)
    (hJA : J ⊆ A) (h₀D : A₀ ⊆ D) (h₀J : Disjoint A₀ J) (hD₁ : Disjoint D A₁)
    (hAT : A ⊆ T) (hcarry : CarriesFundamentalGroupOnto A₀ T) :
    CarriesFundamentalGroupOnto J T := by
  obtain ⟨f, hf, hfi, hfr⟩ := hA.exists_circle_embedding_first
  obtain ⟨F, hF, hFi, hFD, hF0, hF1⟩ :=
    hD.exists_annulus_embedding_to_inner_circle hf hfi hfr h₀D h₀J
  have hFA := hS.annular_homotopy_subset_of_boundary_avoidance hA hAB hDB hJA hD₁
    hF hFi hFD hF0 hF1
  let g (p : DifferentialGeometry.Topology.loopCircle × ℝ) : M :=
    F (projIcc 0 1 zero_le_one (1 - p.2), p.1)
  have hg : Continuous g := hF.comp
    ((continuous_projIcc.comp (continuous_const.sub continuous_snd)).prodMk continuous_fst)
  have hg0 : (fun θ => g (θ, 0)) '' univ = J := by
    simpa [g] using hF1
  have hg1 : (fun θ => g (θ, 1)) '' univ = A₀ := by
    simpa [g] using hF0
  rw [← hg0]
  apply carriesFundamentalGroupOnto_image_zero_of_image_one isCompact_univ hg.continuousOn
    (fun p _ => hAT (hFA (mem_range_self _)))
  · intro x _ y _ hxy
    have heq := hFi hxy
    exact congrArg Prod.snd heq
  · rwa [hg1]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusGeneratorBridge.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingEssentialGenerator.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_piercing_generators_of_essential_first
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    (hess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).1 '' Aa e) :
    CarriesFundamentalGroupOnto (Pg e i) (Sp e) ∧
      CarriesFundamentalGroupOnto (Pg e i) (Tp e) ∧
      ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e := by
  have hann := (section34_piercing_annuli hprep hpack e).1
  have hgen := section34_piercing_generators hprep hpack e
  have htor := (section34_tubes_are_topological_solid_tori hprep hpack e).1
  have hTS := (section34_inner_tube_subset_interior_outer hprep hpack e).trans interior_subset
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, hEq, -, -, -, -, hBbSp, -, hG, -, -, -, -, -, -, hPg, -⟩ := hpack
  have hAS : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hACp := ((hAa e).1 ▸ inter_subset_left).trans (hCp (ends e).1).boundary_subset
  have hAT : G (ends e).1 '' Aa e ⊆ Tp e := by
    rw [(hEq e).2]
    exact image_mono ((hAa e).1 ▸ inter_subset_right)
  have hJA : Pg e i ⊆ G (ends e).1 '' Aa e := fun x hx =>
    image_mono sdiff_subset ((hPg e i hi).2 hx).1
  have hends : Disjoint (Pg e i)
      (G (ends e).1 '' Ab₀ e ∪ G (ends e).1 '' Ab₁ e) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e i hi).2 hy).1
    have hzCp := hACp ((union_subset (hAa e).2.first_subset (hAa e).2.second_subset) hz)
    have heq := (hG (ends e).1).injOn (hACp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  have hcell := (hCp (ends e).1).image (hG (ends e).1)
  have hdich := hcell.exists_disk_in_annulus_or_separating_ends
    hann hAS (hPg e i hi).1 hJA hends
  obtain ⟨D₀, D₁, hcover, hmeet, hD₀, -, h₀, h₁⟩ := hdich.resolve_left hess
  have hD₀S : D₀ ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    hcover ▸ subset_union_left
  have h₀J : Disjoint (G (ends e).1 '' Ab₀ e) (Pg e i) :=
    (hends.mono_right subset_union_left).symm
  have hD₁ : Disjoint D₀ (G (ends e).1 '' Ab₁ e) := by
    refine disjoint_left.mpr fun x hxD hx₁ => ?_
    exact disjoint_left.mp hends (hmeet ▸ And.intro hxD (h₁ hx₁)) (Or.inr hx₁)
  have hSp := hcell.carriesFundamentalGroupOnto_boundary_of_annulus_end hD₀ hann hAS
    hD₀S hJA h₀ h₀J hD₁ (hAT.trans hTS) hgen.2.2
  have hTp := hcell.carriesFundamentalGroupOnto_boundary_of_annulus_end hD₀ hann hAS
    hD₀S hJA h₀ h₀J hD₁ hAT hgen.1
  have hne : (Pg e i).Nonempty := by
    obtain ⟨P, hP⟩ := (hPg e i hi).1
    obtain ⟨x, hx⟩ := hP.nonempty
    exact ⟨P.piece.map x, P.piece.bijOn.mapsTo hx⟩
  refine ⟨hSp, hTp, ?_⟩
  rintro ⟨D, hD, hDB⟩
  exact htor.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
    (hDB.trans ((hBbSp e).1.trans interior_subset)) hne hD.boundary_subset hSp

theorem section34_piercing_disk_in_first_of_disk_in_second
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    (hD : ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) :
    ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).1 '' Aa e := by
  by_contra hess
  exact (section34_piercing_generators_of_essential_first hprep hpack e hi hess).2.2 hD

theorem exists_section34_piercing_circle_carrying_generators
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ i < cnt e, CarriesFundamentalGroupOnto (Pg e i) (Sp e) ∧
      CarriesFundamentalGroupOnto (Pg e i) (Tp e) ∧
      ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e := by
  obtain ⟨i, hi, -, hess⟩ :=
    exists_section34_piercing_circle_essential_in_first_annulus hprep hpack e
  exact ⟨i, hi, section34_piercing_generators_of_essential_first hprep hpack e hi hess⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingEssentialGenerator.lean ======
