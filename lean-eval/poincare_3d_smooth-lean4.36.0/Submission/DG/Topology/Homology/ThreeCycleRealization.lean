-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/SphereFilling.lean, DifferentialGeometry/Topology/Homology/SimplexFilling.lean, DifferentialGeometry/Topology/Homology/ThreeCycleRealization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Submission.DG.Topology.Simplex.BoundaryGluing
import Submission.DG.Topology.Homotopy.SphereNaturality
import Submission.DG.External.CanonicalTopology.Topology.Homology.SimplexMaps
import Submission.DG.Topology.Homology.TwoCycleRealization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/SphereFilling.lean ======
section


noncomputable section

open ContinuousMap Metric
open scoped unitInterval

namespace DifferentialGeometry.Topology

variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]

private def sphereDirection (a : sphere (0 : E) 1) (z : E) : sphere (0 : E) 1 := by
  classical
  exact if hz : z = 0 then a else
    ⟨‖z‖⁻¹ • z, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private theorem sphereDirection_continuousOn (a : sphere (0 : E) 1) :
    ContinuousOn (sphereDirection a) {z | z ≠ 0} := by
  rw [_root_.Topology.IsInducing.subtypeVal.continuousOn_iff]
  apply ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.mpr hz).smul
    continuousOn_id).congr
  intro z hz
  change z ≠ 0 at hz
  simp [sphereDirection, hz]

private def radialTime (z : E) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 * ‖z‖ - 1)

omit [NormedSpace ℝ E] in
private theorem radialTime_continuous : Continuous (radialTime (E := E)) := by
  unfold radialTime
  fun_prop

private theorem exists_continuous_closedBall_of_nullhomotopic_unit
    {X : Type*} [TopologicalSpace X] {f : C(sphere (0 : E) 1, X)} (hf : f.Nullhomotopic) :
    ∃ u : C(closedBall (0 : E) 1, X), u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = f := by
  classical
  obtain ⟨x, ⟨H⟩⟩ := hf
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hE | hE
  · let := hE
    refine ⟨ContinuousMap.const _ x, ?_⟩
    ext z
    exact isEmptyElim z
  let a : sphere (0 : E) 1 := Classical.choice hE
  let F := H.symm
  let g : E → X := fun z =>
    if ‖z‖ ≤ 1 / 2 then x else F (radialTime z, sphereDirection a z)
  have hg : Continuous g := by
    apply continuous_if_le continuous_norm continuous_const continuousOn_const
    · apply F.continuous.comp_continuousOn
      apply radialTime_continuous.continuousOn.prodMk
      apply sphereDirection_continuousOn a |>.mono
      intro z hz
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) hz))
    · intro z hz
      have ht : radialTime z = 0 := by
        change Set.projIcc 0 1 zero_le_one (2 * ‖z‖ - 1) = 0
        apply (Set.projIcc_eq_left (by norm_num : (0 : ℝ) < 1)).mpr
        linarith
      simp only [ht, F.apply_zero, const_apply]
  let u : C(closedBall (0 : E) 1, X) := ⟨fun z => g z, hg.comp continuous_subtype_val⟩
  refine ⟨u, ?_⟩
  ext z
  have hz : ‖(z : E)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hzne : (z : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have ht : radialTime (z : E) = 1 := by
    change Set.projIcc 0 1 zero_le_one (2 * ‖(z : E)‖ - 1) = 1
    apply (Set.projIcc_eq_right (by norm_num : (0 : ℝ) < 1)).mpr
    rw [hz]
    norm_num
  have hd : sphereDirection a (z : E) = z := by
    apply Subtype.ext
    simp [sphereDirection, hzne, hz]
  change g (z : E) = f z
  dsimp [g]
  rw [hz, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), ht, hd]
  exact F.apply_one z

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

variable {E : Type*} [normE : NormedAddCommGroup E]
variable [spaceE : NormedSpace ℝ E]
variable {P : Type*} [metricP : MetricSpace P] [torsorEP : NormedAddTorsor E P]

private def sphereDilation (c : P) {r : ℝ} (hr : 0 < r) :
    sphere (0 : E) 1 ≃ₜ sphere c r :=
  (DilationEquiv.smulTorsor c (k := r) hr.ne').toHomeomorph.sets (by
    ext x
    simp only [mem_sphere, dist_zero_right, DilationEquiv.coe_toHomeomorph,
      Set.mem_preimage, DilationEquiv.smulTorsor_apply, dist_vadd_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_eq_left₀ hr.ne').symm)

private def closedBallDilation (c : P) {r : ℝ} (hr : 0 < r) :
    closedBall (0 : E) 1 ≃ₜ closedBall c r :=
  (DilationEquiv.smulTorsor c (k := r) hr.ne').toHomeomorph.sets (by
    ext x
    simp only [mem_closedBall, dist_zero_right, DilationEquiv.coe_toHomeomorph,
      Set.mem_preimage, DilationEquiv.smulTorsor_apply, dist_vadd_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_iff_le_one_right hr).symm)

include E spaceE torsorEP

private theorem exists_continuous_closedBall_of_nullhomotopic_pos
    {c : P} {r : ℝ} (hr : 0 < r) {X : Type*} [TopologicalSpace X]
    {f : C(sphere c r, X)} (hf : f.Nullhomotopic) :
    ∃ u : C(closedBall c r, X), u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = f := by
  let es := sphereDilation c hr
  let eb := closedBallDilation c hr
  obtain ⟨u, hu⟩ := exists_continuous_closedBall_of_nullhomotopic_unit
    (hf.comp_left (es : C(sphere (0 : E) 1, sphere c r)))
  refine ⟨u.comp (eb.symm : C(closedBall c r, closedBall (0 : E) 1)), ?_⟩
  ext z
  have hz := congrArg (fun g : C(sphere (0 : E) 1, X) => g (es.symm z)) hu
  change u (eb.symm ((ContinuousMap.inclusion sphere_subset_closedBall) z)) = f z
  change u ((ContinuousMap.inclusion sphere_subset_closedBall) (es.symm z)) =
    f (es (es.symm z)) at hz
  rw [es.apply_symm_apply] at hz
  exact hz

private theorem exists_continuous_closedBall_of_nullhomotopic_nonneg
    {c : P} {r : ℝ} (hr : 0 ≤ r) {X : Type*} [TopologicalSpace X]
    {f : C(sphere c r, X)} (hf : f.Nullhomotopic) :
    ∃ u : C(closedBall c r, X), u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = f := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    have hs : closedBall c 0 ⊆ sphere c 0 := by simp
    exact ⟨f.comp (ContinuousMap.inclusion hs), by ext; rfl⟩
  · exact exists_continuous_closedBall_of_nullhomotopic_pos hr hf

theorem exists_continuous_closedBall_of_nullhomotopic
    {c : P} {r : ℝ} {X : Type*} [TopologicalSpace X]
    {f : C(sphere c r, X)} (hf : f.Nullhomotopic) :
    ∃ u : C(closedBall c r, X), u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = f := by
  by_cases hr : 0 ≤ r
  · exact exists_continuous_closedBall_of_nullhomotopic_nonneg hr hf
  · obtain ⟨x, _⟩ := hf
    refine ⟨ContinuousMap.const _ x, ?_⟩
    ext z
    have hz : (z : P) ∈ (∅ : Set P) := by
      simpa only [sphere_eq_empty_of_neg (lt_of_not_ge hr)] using z.property
    exact hz.elim

theorem nullhomotopic_of_exists_continuous_closedBall
    {c : P} {r : ℝ} (hr : 0 ≤ r) {X : Type*} [TopologicalSpace X]
    {f : C(sphere c r, X)}
    (hf : ∃ u : C(closedBall c r, X),
      u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = f) : f.Nullhomotopic := by
  have hcontract : ContractibleSpace (closedBall c r) := by
    rcases eq_or_lt_of_le hr with hr | hr
    · subst r
      rw [closedBall_zero]
      infer_instance
    · let : ContractibleSpace (closedBall (0 : E) 1) := contractibleSpace_closedBall (by norm_num)
      exact (closedBallDilation c hr).symm.contractibleSpace
  let := hcontract
  obtain ⟨u, hu⟩ := hf
  rw [← hu]
  exact ((id_nullhomotopic (closedBall c r)).comp_left
    (ContinuousMap.inclusion sphere_subset_closedBall)).comp_right u

theorem nullhomotopic_iff_exists_continuous_closedBall
    {c : P} {r : ℝ} (hr : 0 ≤ r) {X : Type*} [TopologicalSpace X]
    (f : C(sphere c r, X)) :
    f.Nullhomotopic ↔ ∃ u : C(closedBall c r, X),
      u.comp (ContinuousMap.inclusion sphere_subset_closedBall) = f :=
  ⟨exists_continuous_closedBall_of_nullhomotopic,
    nullhomotopic_of_exists_continuous_closedBall hr⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SphereFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SimplexFilling.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial Topology

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

theorem sphereMap_nullhomotopic_of_subsingleton_homotopyGroup (n : ℕ) (x : X)
    [Subsingleton (HomotopyGroup (Fin (n + 1)) X x)]
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X)) :
    f.Nullhomotopic := by
  obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective n x (ZerothHomotopy.mk f)
  rw [Subsingleton.elim a 1, homotopyGroupToFreeSphere_one] at ha
  exact ⟨x, (homotopic_iff_joined _ _).mpr (Quotient.exact ha.symm)⟩

theorem exists_simplex_extension_of_subsingleton_homotopyGroup (n : ℕ) (x : X)
    [Subsingleton (HomotopyGroup (Fin (n + 1)) X x)]
    (f : C(Simplex.boundary (Fin (n + 3)), X)) :
    ∃ F : C(Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3)), X),
      ∀ z : Simplex.boundary (Fin (n + 3)),
      F z.val = f z := by
  let e := Simplex.stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let b := Simplex.stdSimplexNormedBallHomeomorph
    (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
    f.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨G, hG⟩ := exists_continuous_closedBall_of_nullhomotopic
    (sphereMap_nullhomotopic_of_subsingleton_homotopyGroup n x g)
  refine ⟨G.comp ⟨b, b.continuous⟩, ?_⟩
  intro z
  have h := congrArg (fun k => k (e z)) hG
  change G ⟨(e z).val, _⟩ = f (e.symm (e z)) at h
  rw [e.symm_apply_apply] at h
  exact h

theorem exists_integralSingularSimplex_of_compatible_faces (n : ℕ) (x : X)
    [Subsingleton (HomotopyGroup (Fin (n + 1)) X x)]
    (f : Fin (n + 3) → integralSingularSimplex (n + 1) X)
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
      (TopCat.toSSet.obj (TopCat.of X)).δ j (f i) =
        (TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i) (f (i.succAbove j))) :
    ∃ σ : integralSingularSimplex (n + 2) X,
      ∀ i : Fin (n + 3), (TopCat.toSSet.obj (TopCat.of X)).δ i σ = f i := by
  let F : Fin (n + 3) → C(Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)), X) :=
    fun i => ⟨fun p => integralSingularSimplexEquiv (n + 1) X (f i)
      ((Convexity.StdSimplex.coordinateEquiv ℝ _).symm p),
      (integralSingularSimplexEquiv (n + 1) X (f i)).continuous.comp
        (Convexity.StdSimplex.coordinateHomeomorph ℝ _).symm.continuous⟩
  have hF : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))),
      F i (Convexity.StdSimplex.coordinateMap j.succAbove p) =
        F (i.succAbove j) (Convexity.StdSimplex.coordinateMap (j.predAbove i).succAbove p) := by
    intro i j p
    obtain ⟨p, rfl⟩ := (Convexity.StdSimplex.coordinateEquiv ℝ _).surjective p
    have he := congrArg (fun s => integralSingularSimplexEquiv n X s p) (h i j)
    change (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ j (f i)) p =
      (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i) (f (i.succAbove j))) p at he
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at he
    simpa only [F, ContinuousMap.coe_mk, ← Convexity.StdSimplex.coordinateEquiv_map,
      Equiv.symm_apply_apply, integralSingularSimplexEquiv] using he
  obtain ⟨G, hG⟩ := exists_simplex_extension_of_subsingleton_homotopyGroup n x
    (Simplex.boundaryDesc F hF)
  let G' := G.comp ⟨Convexity.StdSimplex.coordinateEquiv ℝ _,
    (Convexity.StdSimplex.coordinateHomeomorph ℝ _).continuous⟩
  refine ⟨(integralSingularSimplexEquiv (n + 2) X).symm G', ?_⟩
  intro i
  apply (integralSingularSimplexEquiv (n + 1) X).injective
  ext p
  change (TopCat.of X).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of X)).δ i ((integralSingularSimplexEquiv (n + 2) X).symm G')) p = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  change G (Convexity.StdSimplex.coordinateEquiv ℝ _
    (Convexity.StdSimplex.map i.succAbove p)) = _
  rw [Convexity.StdSimplex.coordinateEquiv_map]
  have hface := (hG ⟨Convexity.StdSimplex.coordinateMap i.succAbove
      (Convexity.StdSimplex.coordinateEquiv ℝ _ p),
    ⟨i, Simplex.map_succAbove_apply_pivot i _⟩⟩).trans
      (Simplex.boundaryDesc_face F hF i (Convexity.StdSimplex.coordinateEquiv ℝ _ p))
  simpa only [F, ContinuousMap.coe_mk, Equiv.symm_apply_apply] using hface

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SimplexFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ThreeCycleRealization.lean ======
section

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Module
open Convexity.StdSimplex (coordinateSet coordinateEquiv coordinateHomeomorph coordinateMap)
open scoped Simplicial Topology

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
variable (x : X) [hpi : Subsingleton (HomotopyGroup (Fin 2) X x)]

def integralSingularConeTetrahedron (σ : integralSingularSimplex 2 X) :
    integralSingularSimplex 3 X :=
  (exists_integralSingularSimplex_of_compatible_faces 1 x (integralSingularConeFaces x σ)
    (integralSingularConeFaces_compatible x σ)).choose

theorem integralSingularConeTetrahedron_face (σ : integralSingularSimplex 2 X)
    (i : Fin 4) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (integralSingularConeTetrahedron x σ) =
      integralSingularConeFaces x σ i :=
  (exists_integralSingularSimplex_of_compatible_faces 1 x (integralSingularConeFaces x σ)
    (integralSingularConeFaces_compatible x σ)).choose_spec i

def integralSingularConeTwo :
    (integralSingularChains X).X 2 →ₗ[ℤ] (integralSingularChains X).X 3 :=
  (integralSingularChainBasis 2 X).constr (M' := (integralSingularChains X).X 3) ℕ
    (fun σ => integralSimplexChain 3 (integralSingularConeTetrahedron x σ))

theorem integralSingularConeTwo_simplex (σ : integralSingularSimplex 2 X) :
    integralSingularConeTwo x (integralSimplexChain 2 σ) =
      integralSimplexChain 3 (integralSingularConeTetrahedron x σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 2 X).constr_basis ℕ _ σ

theorem integralSingularConeTetrahedron_boundary (σ : integralSingularSimplex 2 X) :
    (integralSingularChains X).d 3 2
      (integralSimplexChain 3 (integralSingularConeTetrahedron x σ)) =
      integralSimplexChain 2 σ - integralSingularConeOne x
        ((integralSingularChains X).d 2 1 (integralSimplexChain 2 σ)) := by
  rw [integralSimplexChain_boundary]
  simp only [integralSingularConeTetrahedron_face]
  change (∑ i : Fin 4, (-1 : ℤ) ^ i.val • integralSimplexChain 2
    (integralSingularConeFaces x σ i)) = _
  rw [Fin.sum_univ_four, integralSimplexChain_boundary_two, map_add, map_sub,
    integralSingularConeOne_simplex, integralSingularConeOne_simplex,
    integralSingularConeOne_simplex]
  norm_num
  dsimp [integralSingularConeFaces, Fin.cons]
  abel

theorem integralSingularConeTwo_equation :
    ((integralSingularChains X).d 3 2).hom.comp (integralSingularConeTwo x) =
      LinearMap.id - (integralSingularConeOne x).comp ((integralSingularChains X).d 2 1).hom := by
  apply (integralSingularChainBasis 2 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, LinearMap.comp_apply,
    integralSingularConeTwo_simplex, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply]
  exact integralSingularConeTetrahedron_boundary x σ

theorem integralSingularConeTwo_bounds (z : (integralSingularChains X).X 2)
    (hz : (integralSingularChains X).d 2 1 z = 0) :
    (integralSingularChains X).d 3 2 (integralSingularConeTwo x z) = z := by
  have h := LinearMap.congr_fun (integralSingularConeTwo_equation x) z
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hz, map_zero, sub_zero] using h

def integralSingularThreeCycleProjection :
    (integralSingularChains X).X 3 →ₗ[ℤ] integralSingularCycles 2 X :=
  (LinearMap.id - (integralSingularConeTwo x).comp
    ((integralSingularChains X).d 3 2).hom).codRestrict (integralSingularCycles 2 X) fun z => by
      change (integralSingularChains X).d 3 2
        (z - integralSingularConeTwo x ((integralSingularChains X).d 3 2 z)) = 0
      rw [map_sub, integralSingularConeTwo_bounds, sub_self]
      exact congrArg (fun f => f z) ((integralSingularChains X).d_comp_d 3 2 1)

theorem integralSingularThreeCycleProjection_val (z : (integralSingularChains X).X 3) :
    (integralSingularThreeCycleProjection x z).val =
      z - integralSingularConeTwo x ((integralSingularChains X).d 3 2 z) := rfl

@[simp] theorem integralSingularThreeCycleProjection_cycle (z : integralSingularCycles 2 X) :
    integralSingularThreeCycleProjection x z.val = z := by
  apply Subtype.ext
  rw [integralSingularThreeCycleProjection_val]
  have hz : (integralSingularChains X).d 3 2 z.val = 0 := z.property
  rw [hz, map_zero, sub_zero]

def integralSingularConeThreeFaces (σ : integralSingularSimplex 3 X) :
    Fin 5 → integralSingularSimplex 3 X :=
  Fin.cons σ fun i => integralSingularConeTetrahedron x
    ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)

theorem integralSingularConeThreeFaces_compatible (σ : integralSingularSimplex 3 X)
    (i : Fin 5) (j : Fin 4) :
    (TopCat.toSSet.obj (TopCat.of X)).δ j (integralSingularConeThreeFaces x σ i) =
      (TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
        (integralSingularConeThreeFaces x σ (i.succAbove j)) := by
  have h00 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 0
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ
      (show (0 : Fin 3) ≤ 0 by decide))
  have h01 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 1
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ
      (show (0 : Fin 3) ≤ 1 by decide))
  have h02 : (TopCat.toSSet.obj (TopCat.of X)).δ 0
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 2
        ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ
      (show (0 : Fin 3) ≤ 2 by decide))
  have h11 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 1
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ
      (show (1 : Fin 3) ≤ 1 by decide))
  have h12 : (TopCat.toSSet.obj (TopCat.of X)).δ 1
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 2
        ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ
      (show (1 : Fin 3) ≤ 2 by decide))
  have h22 : (TopCat.toSSet.obj (TopCat.of X)).δ 2
      ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ) =
      (TopCat.toSSet.obj (TopCat.of X)).δ 2
        ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) :=
    congrArg (fun f => f σ) ((TopCat.toSSet.obj (TopCat.of X)).δ_comp_δ
      (show (2 : Fin 3) ≤ 2 by decide))
  fin_cases i <;> fin_cases j
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 3 σ = (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    rw [h00]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    rw [h01]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    rw [h02]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 σ
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    rw [h00]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    rw [h11]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    rw [h12]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 σ
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    rw [h01]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    rw [h11]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ))
    rw [h22]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 3 σ
    simp only [integralSingularConeTetrahedron_face]
    rfl
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 1 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))
    rw [h02]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 2 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))
    rw [h12]
  · change (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = (TopCat.toSSet.obj (TopCat.of X)).δ 3 (integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    simp only [integralSingularConeTetrahedron_face]
    change integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 3 σ)) = integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))
    rw [h22]

private def integralSingularConeThreeBoundaryMap (σ : integralSingularSimplex 3 X) :
    C(DifferentialGeometry.Simplex.boundary (Fin 5), X) :=
  DifferentialGeometry.Simplex.boundaryDesc
    (fun i => (integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i)).comp
      ⟨(coordinateEquiv ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩) fun i j p => by
      obtain ⟨p, rfl⟩ := (coordinateEquiv ℝ _).surjective p
      have h := congrArg (fun s => integralSingularSimplexEquiv 2 X s p)
        (integralSingularConeThreeFaces_compatible x σ i j)
      change (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ j
          (integralSingularConeThreeFaces x σ i)) p =
        (TopCat.of X).toSSetObjEquiv _
          ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
            (integralSingularConeThreeFaces x σ (i.succAbove j))) p at h
      rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at h
      change integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i)
          ((coordinateEquiv ℝ _).symm (coordinateMap j.succAbove (coordinateEquiv ℝ _ p))) =
        integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ (i.succAbove j))
          ((coordinateEquiv ℝ _).symm
            (coordinateMap (j.predAbove i).succAbove (coordinateEquiv ℝ _ p)))
      rw [← Convexity.StdSimplex.coordinateEquiv_map, Equiv.symm_apply_apply,
        ← Convexity.StdSimplex.coordinateEquiv_map, Equiv.symm_apply_apply]
      exact h

def integralSingularConeThreeSphereMap (σ : integralSingularSimplex 3 X) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X) :=
  (integralSingularConeThreeBoundaryMap x σ).comp
    ⟨(DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 4) ℝ).symm).symm,
      (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 4) ℝ).symm).symm.continuous⟩

theorem integralSingularConeThreeSphereMap_simplexBoundarySphereChain
    (σ : integralSingularSimplex 3 X) :
    (integralSingularChainMap
      ((integralSingularConeThreeSphereMap x σ).comp ⟨ULift.down, continuous_uliftDown⟩)).f 3
      (simplexBoundarySphereChain.{u} 2) =
        (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)).val := by
  let F : Fin 5 → C(coordinateSet ℝ (Fin 4), X) :=
    fun i => (integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i)).comp
      ⟨(coordinateEquiv ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩
  have hF : ∀ (i : Fin 5) (j : Fin 4) (p : coordinateSet ℝ (Fin 3)),
      F i (coordinateMap j.succAbove p) =
        F (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
    intro i j p
    obtain ⟨p, rfl⟩ := (coordinateEquiv ℝ _).surjective p
    have he := congrArg (fun s => integralSingularSimplexEquiv 2 X s p)
      (integralSingularConeThreeFaces_compatible x σ i j)
    change (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ j
        (integralSingularConeThreeFaces x σ i)) p =
      (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
          (integralSingularConeThreeFaces x σ (i.succAbove j))) p at he
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at he
    change integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i)
        ((coordinateEquiv ℝ _).symm (coordinateMap j.succAbove (coordinateEquiv ℝ _ p))) =
      integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ (i.succAbove j))
        ((coordinateEquiv ℝ _).symm
          (coordinateMap (j.predAbove i).succAbove (coordinateEquiv ℝ _ p)))
    rw [← Convexity.StdSimplex.coordinateEquiv_map, Equiv.symm_apply_apply,
      ← Convexity.StdSimplex.coordinateEquiv_map, Equiv.symm_apply_apply]
    exact he
  have h := integralSingularChainMap_boundarySphereDesc_simplexBoundarySphereChain 2 F hF
  change (integralSingularChainMap
      ((integralSingularConeThreeSphereMap x σ).comp ⟨ULift.down, continuous_uliftDown⟩)).f 3
      (simplexBoundarySphereChain 2) = _ at h
  have hF_comp (i : Fin 5) :
      (F i).comp ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩ =
        integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i) := by
    apply ContinuousMap.ext
    intro p
    exact congrArg (integralSingularSimplexEquiv 3 X (integralSingularConeThreeFaces x σ i))
      ((coordinateEquiv ℝ _).symm_apply_apply p)
  rw [h]
  simp only [hF_comp, Equiv.symm_apply_apply]
  change (∑ i : Fin 5, (-1 : ℤ) ^ i.val • integralSimplexChain 3
    (integralSingularConeThreeFaces x σ i)) = _
  rw [integralSingularThreeCycleProjection_val, integralSimplexChain_boundary,
    map_sum]
  simp only [map_zsmul, integralSingularConeTwo_simplex]
  change (∑ i : Fin 5, (-1 : ℤ) ^ i.val • integralSimplexChain 3
      (integralSingularConeThreeFaces x σ i)) =
    integralSimplexChain 3 σ - ∑ i : Fin 4, (-1 : ℤ) ^ i.val •
      integralSimplexChain 3 (integralSingularConeTetrahedron x
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))
  have hz : integralSingularConeThreeFaces x σ 0 = σ := rfl
  have hs (i : Fin 4) : integralSingularConeThreeFaces x σ i.succ =
      integralSingularConeTetrahedron x ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := rfl
  rw [Fin.sum_univ_succ, hz]
  simp only [hs, Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
  exact (sub_eq_add_neg _ _).symm

theorem span_integralSingularThreeCycleProjection :
    Submodule.span ℤ (Set.range (fun σ : integralSingularSimplex 3 X =>
      integralSingularCycleClass 2 X
        (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)))) = ⊤ := by
  let f := (integralSingularCycleClassLinearMap 2 X).comp (integralSingularThreeCycleProjection x)
  have hspan : Submodule.span ℤ (Set.range (integralSingularChainBasis 3 X)) ≤
      Submodule.comap f (Submodule.span ℤ (Set.range (fun σ : integralSingularSimplex 3 X =>
        integralSingularCycleClass 2 X
          (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ))))) := by
    rw [Submodule.span_le]
    rintro z ⟨σ, rfl⟩
    exact Submodule.subset_span ⟨σ, by
      simp only [f, LinearMap.comp_apply, integralSingularChainBasis_apply,
        integralSingularCycleClassLinearMap_apply]⟩
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ := integralSingularCycleClass_surjective 2 X y
  have hz : f z.val ∈ Submodule.span ℤ (Set.range (fun σ : integralSingularSimplex 3 X =>
      integralSingularCycleClass 2 X
        (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)))) := by
    apply hspan
    rw [Basis.span_eq]
    exact Submodule.mem_top
  simpa only [f, LinearMap.comp_apply, integralSingularThreeCycleProjection_cycle,
    integralSingularCycleClassLinearMap_apply] using hz

theorem integralSingularConeThreeSphereMap_simplexBoundarySphereClass
    (σ : integralSingularSimplex 3 X) :
    freeSphereHomologyImage 2 (simplexBoundarySphereClass.{u} 2)
      (ZerothHomotopy.mk (integralSingularConeThreeSphereMap x σ)) =
        integralSingularCycleClass 2 X
          (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)) := by
  rw [freeSphereHomologyImage_mk, simplexBoundarySphereClass,
    integralSingularCycleClass_map]
  congr 1
  apply Subtype.ext
  rw [integralSingularCycleMap_val]
  exact integralSingularConeThreeSphereMap_simplexBoundarySphereChain x σ

include hpi in
theorem span_range_freeSphereHomologyImage_three
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Submodule.span ℤ (Set.range (freeSphereHomologyImage (X := X) 2 c)) = ⊤ := by
  obtain ⟨k, hk⟩ := (isSphereHomologyGenerator_iff_forall_exists_zsmul 2 c).mp hc
    (simplexBoundarySphereClass.{u} 2)
  apply top_unique
  rw [← span_integralSingularThreeCycleProjection x]
  apply Submodule.span_le.mpr
  rintro y ⟨σ, rfl⟩
  change integralSingularCycleClass 2 X
      (integralSingularThreeCycleProjection x (integralSimplexChain 3 σ)) ∈ _
  rw [← integralSingularConeThreeSphereMap_simplexBoundarySphereClass, hk,
    freeSphereHomologyImage_zsmul]
  have hm : freeSphereHomologyImage (X := X) 2 c
      (ZerothHomotopy.mk (integralSingularConeThreeSphereMap x σ)) ∈
      Submodule.span ℤ (Set.range (freeSphereHomologyImage (X := X) 2 c)) :=
    Submodule.subset_span ⟨ZerothHomotopy.mk (integralSingularConeThreeSphereMap x σ), rfl⟩
  exact zsmul_mem hm k

include hpi in
theorem span_range_sphereHurewicz_three
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Submodule.span ℤ (Set.range (sphereHurewicz 2 x c)) = ⊤ := by
  rw [sphereHurewicz,
    (homotopyGroupToFreeSphere_surjective 2 x).range_comp (freeSphereHomologyImage 2 c)]
  exact span_range_freeSphereHomologyImage_three x c hc

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem integralSingularHomology_three_subsingleton_of_subsingleton_homotopyGroup
    (x : X) [hpi : Subsingleton (HomotopyGroup (Fin 2) X x)]
    [Subsingleton (HomotopyGroup (Fin 3) X x)] :
    Subsingleton (integralSingularHomology 3 X) := by
  have hspan := span_range_sphereHurewicz_three x
    (integralLiftedSphereGenerator.{u} 2)
    (integralLiftedSphereGenerator_isGenerator 2)
  have hzero : Submodule.span ℤ
      (Set.range (sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro y ⟨a, rfl⟩
    rw [Subsingleton.elim a 1, sphereHurewicz_one]
  have ht : (⊤ : Submodule ℤ (integralSingularHomology 3 X)) = ⊥ := hspan.symm.trans hzero
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := by
    have h : a ∈ (⊤ : Submodule ℤ (integralSingularHomology 3 X)) := Submodule.mem_top
    rwa [ht, Submodule.mem_bot] at h
  have hb : b = 0 := by
    have h : b ∈ (⊤ : Submodule ℤ (integralSingularHomology 3 X)) := Submodule.mem_top
    rwa [ht, Submodule.mem_bot] at h
  exact ha.trans hb.symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ThreeCycleRealization.lean ======
