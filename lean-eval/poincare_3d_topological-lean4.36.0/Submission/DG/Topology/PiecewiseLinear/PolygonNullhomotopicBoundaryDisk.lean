-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/FreeModuleCancellation.lean, DifferentialGeometry/Topology/Homology/Algebra/PrimitiveSummand.lean, DifferentialGeometry/Topology/Homology/ComplementHomeomorphHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCollarInward.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonComplementHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLDiskComplementHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusBoundaryDeletionHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/NullMeridianComplementHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonNullhomotopicBoundaryDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Mathlib.Topology.Homotopy.Equiv
import Submission.DG.Topology.VanKampen.BoundaryCollarInjection
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonHomologySummand
import Submission.DG.Topology.PiecewiseLinear.SolidTorusComplementHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import Submission.DG.Topology.PiecewiseLinear.CircleSolidTorus
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRayEmbedding
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.SolidTorusInteriorHomology
import Submission.DG.Topology.Homology.CompactChainSupport
import Submission.DG.Topology.Homology.ConvexComplementFirstHomology
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.PLSchoenflies
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitEndpointDisk
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.PiecewiseLinear.CollaredHomologyGeneration
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonCarrier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/FreeModuleCancellation.lean ======
section


namespace DifferentialGeometry

theorem nonempty_linearEquiv_of_prod_equiv_of_pid
    {R M N P : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    [Module.Free R M] [Module.Finite R M] [Module.Free R P] [Module.Finite R P]
    (e : (M × N) ≃ₗ[R] (M × P)) : Nonempty (N ≃ₗ[R] P) := by
  let _ : Module.Free R (M × N) := Module.Free.of_equiv e.symm
  let _ : Module.Finite R (M × N) := Module.Finite.equiv e.symm
  let _ : Module.Finite R N := Module.Finite.of_surjective (LinearMap.snd R M N)
    (fun n => ⟨(0, n), rfl⟩)
  let _ : Module.IsTorsionFree R N :=
    Function.Injective.moduleIsTorsionFree (fun n : N => ((0 : M), n))
      (fun _ _ h => congrArg Prod.snd h) (fun r n => by simp)
  let _ : Module.Free R N := inferInstance
  exact ⟨LinearEquiv.ofFinrankEq N P (by simpa using e.finrank_eq)⟩

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/FreeModuleCancellation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/PrimitiveSummand.lean ======
section


namespace DifferentialGeometry

theorem surjective_snd_of_equiv_prod_fst_eq_zero
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : (A × ℤ) ≃+ (ℤ × B)) (he : ∀ a : A, (e (a, 0)).1 = 0) :
    Function.Surjective (fun a : A => (e (a, 0)).2) := by
  have hfst (a : A) (n : ℤ) : (e (a, n)).1 = n * (e (0, 1)).1 := by
    have hsplit : (a, n) = (a, 0) + n • ((0 : A), (1 : ℤ)) := by simp
    rw [hsplit, map_add, map_zsmul]
    change (e (a, 0)).1 + n • (e (0, 1)).1 = _
    simp only [he, zero_add, zsmul_eq_mul, Int.cast_id]
  have hnz : (e (0, 1)).1 ≠ 0 := by
    obtain ⟨⟨a, n⟩, h⟩ := e.surjective (1, 0)
    intro hz
    have hfirst := congrArg Prod.fst h
    rw [hfst, hz, mul_zero] at hfirst
    exact zero_ne_one hfirst
  intro b
  obtain ⟨⟨a, n⟩, h⟩ := e.surjective (0, b)
  have hn : n = 0 := by
    have hfirst := congrArg Prod.fst h
    rw [hfst] at hfirst
    exact (mul_eq_zero.mp hfirst).resolve_right hnz
  subst n
  exact ⟨a, congrArg Prod.snd h⟩

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/PrimitiveSummand.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ComplementHomeomorphHomology.lean ======
section


open Set

namespace DifferentialGeometry.Topology

universe u

noncomputable def complementHomeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) : (Aᶜ : Set X) ≃ₜ ((e '' A)ᶜ : Set Y) :=
  e.subtype (fun x => by
    constructor
    · intro hx hy
      obtain ⟨a, ha, hea⟩ := hy
      exact hx (e.injective hea ▸ ha)
    · intro hx hAx
      exact hx ⟨x, hAx, rfl⟩)

noncomputable def integralComplementHomologyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₜ Y) (A : Set X) :
    integralSingularHomology n (Aᶜ : Set X) ≃ₗ[ℤ]
      integralSingularHomology n ((e '' A)ᶜ : Set Y) :=
  integralSingularHomologyHomotopyEquiv n (complementHomeomorph e A).toHomotopyEquiv

theorem subsingleton_integralComplementHomology_iff
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₜ Y) (A : Set X) :
    Subsingleton (integralSingularHomology n (Aᶜ : Set X)) ↔
      Subsingleton (integralSingularHomology n ((e '' A)ᶜ : Set Y)) := by
  constructor
  · intro h
    let _ := h
    exact (integralComplementHomologyEquiv n e A).symm.toEquiv.subsingleton
  · intro h
    let _ := h
    exact (integralComplementHomologyEquiv n e A).toEquiv.subsingleton

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/ComplementHomeomorphHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCollarInward.lean ======
section


open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

private noncomputable def inwardValue (K : Set X) (q : unitInterval × K) : X := by
  classical
  exact if hx : q.2.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    c.toFun (p.1, p.2 - q.1.val * max 0 (1 + p.2))
  else q.2.val

private theorem inwardValue_eq_of_outside_strip {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (q : unitInterval × K)
    (hq : q.2.val ∉ c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 0)) :
    c.inwardValue K q = q.2.val := by
  classical
  unfold inwardValue
  split_ifs with hx
  · let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    have hp : c.toFun p = q.2.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨q.2.val, hx⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ q.2.property)
    have hlow : p.2 < -1 := by
      by_contra hn
      exact hq ⟨p, ⟨mem_univ _, le_of_not_gt hn, ht⟩, hp⟩
    change c.toFun (p.1, p.2 - q.1.val * max 0 (1 + p.2)) = q.2.val
    rw [max_eq_left (by linarith), mul_zero, sub_zero]
    exact hp
  · rfl

private theorem continuous_inwardValue [CompactSpace B] [T2Space X] {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Continuous (c.inwardValue K) := by
  let D := c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 0)
  have hDc : IsClosed D :=
    ((isCompact_univ.prod isCompact_Icc).image c.isOpenEmbedding_toFun.continuous).isClosed
  let A : Set (unitInterval × K) := (fun q => q.2.val) ⁻¹' Dᶜ
  let C : Set (unitInterval × K) := (fun q => q.2.val) ⁻¹' c.range
  have hv : Continuous (fun q : unitInterval × K => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hA : IsOpen A := hDc.isOpen_compl.preimage hv
  have hC : IsOpen C := c.isOpen_range.preimage hv
  have hcover : A ∪ C = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases hq : q.2.val ∈ D
    · exact Or.inr (image_subset_range _ _ hq)
    · exact Or.inl hq
  rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hA hC]
  constructor
  · exact hv.continuousOn.congr (fun q hq => c.inwardValue_eq_of_outside_strip hside q hq)
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : C → c.range := fun q => ⟨q.val.2.val, q.property⟩
    have hj : Continuous j := (hv.comp continuous_subtype_val).subtype_mk _
    have hp := c.homeomorphRange.symm.continuous.comp hj
    have ht : Continuous (fun q : C => q.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hg : Continuous (fun q : C => c.toFun ((c.homeomorphRange.symm (j q)).1,
        (c.homeomorphRange.symm (j q)).2 -
          q.val.1.val * max 0 (1 + (c.homeomorphRange.symm (j q)).2))) :=
      c.isOpenEmbedding_toFun.continuous.comp ((continuous_fst.comp hp).prodMk
        ((continuous_snd.comp hp).sub
          (ht.mul (continuous_const.max (continuous_const.add (continuous_snd.comp hp))))))
    exact hg.congr fun q => by
      classical
      change _ = c.inwardValue K q.val
      unfold inwardValue
      rw [dite_eq_left (show q.val.2.val ∈ c.range from q.property)]

private theorem toFun_mem_interior_of_neg {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (p : B × ℝ) (hp : p.2 < 0) : c.toFun p ∈ interior K := by
  by_contra hi
  obtain ⟨b, hb⟩ := hfront ⟨subset_closure ((hside p).mpr hp.le), hi⟩
  have h := c.isOpenEmbedding_toFun.injective ((c.zero_eq b).trans hb)
  exact (ne_of_lt hp) (congrArg Prod.snd h).symm

private theorem inwardValue_mem_interior_or_eq {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) (q : unitInterval × K) :
    c.inwardValue K q ∈ interior K ∨ c.inwardValue K q = q.2.val := by
  classical
  unfold inwardValue
  split_ifs with hx
  · let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    have hp : c.toFun p = q.2.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨q.2.val, hx⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ q.2.property)
    have hm : 0 ≤ q.1.val * max 0 (1 + p.2) :=
      mul_nonneg q.1.property.1 (le_max_left _ _)
    by_cases hn : p.2 - q.1.val * max 0 (1 + p.2) < 0
    · exact Or.inl (c.toFun_mem_interior_of_neg hfront hside _ hn)
    · right
      have heq : p.2 - q.1.val * max 0 (1 + p.2) = p.2 := by linarith
      change c.toFun (p.1, p.2 - q.1.val * max 0 (1 + p.2)) = q.2.val
      rw [heq]
      exact hp
  · exact Or.inr rfl

private theorem inwardValue_one_mem_interior {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) (x : K) :
    c.inwardValue K (1, x) ∈ interior K := by
  classical
  unfold inwardValue
  split_ifs with hx
  · apply c.toFun_mem_interior_of_neg hfront hside
    change (c.homeomorphRange.symm ⟨x.val, hx⟩).2 -
      (1 : ℝ) * max 0 (1 + (c.homeomorphRange.symm ⟨x.val, hx⟩).2) < 0
    have := le_max_right (0 : ℝ) (1 + (c.homeomorphRange.symm ⟨x.val, hx⟩).2)
    linarith
  · by_contra hi
    obtain ⟨b, hb⟩ := hfront ⟨subset_closure x.property, hi⟩
    exact hx ⟨(b, 0), (c.zero_eq b).trans hb⟩

private theorem inwardValue_zero (K : Set X) (x : K) :
    c.inwardValue K (0, x) = x.val := by
  classical
  unfold inwardValue
  split_ifs with hx
  · change c.toFun ((c.homeomorphRange.symm ⟨x.val, hx⟩).1,
      (c.homeomorphRange.symm ⟨x.val, hx⟩).2 -
        (0 : ℝ) * max 0 (1 + (c.homeomorphRange.symm ⟨x.val, hx⟩).2)) = x.val
    simp only [zero_mul, sub_zero]
    exact congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hx⟩)
  · rfl

noncomputable def intermediateDomainHomotopyEquiv [CompactSpace B] [T2Space X]
    {K A : Set X} (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hAi : interior K ⊆ A) (hAK : A ⊆ K) : A ≃ₕ K := by
  let i : C(A, K) := ⟨Set.inclusion hAK, continuous_inclusion hAK⟩
  let g : C(K, A) := ⟨fun x => ⟨c.inwardValue K (1, x),
      hAi (c.inwardValue_one_mem_interior hfront hside x)⟩,
    ((c.continuous_inwardValue hside).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hmA (q : unitInterval × A) : c.inwardValue K (q.1, i q.2) ∈ A := by
    rcases c.inwardValue_mem_interior_or_eq hfront hside (q.1, i q.2) with hi | he
    · exact hAi hi
    · exact he ▸ q.2.property
  have hmK (q : unitInterval × K) : c.inwardValue K q ∈ K := by
    rcases c.inwardValue_mem_interior_or_eq hfront hside q with hi | he
    · exact interior_subset hi
    · exact he ▸ q.2.property
  have hA : (ContinuousMap.id A).Homotopic (g.comp i) := by
    refine ⟨{
      toFun := fun q => ⟨c.inwardValue K (q.1, i q.2), hmA q⟩
      continuous_toFun := ((c.continuous_inwardValue hside).comp
        (continuous_fst.prodMk (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      exact Subtype.ext (c.inwardValue_zero K (Set.inclusion hAK x))
    · intro x
      rfl
  have hK : (ContinuousMap.id K).Homotopic (i.comp g) := by
    refine ⟨{
      toFun := fun q => ⟨c.inwardValue K q, hmK q⟩
      continuous_toFun := (c.continuous_inwardValue hside).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      exact Subtype.ext (c.inwardValue_zero K x)
    · intro x
      rfl
  exact ⟨i, g, hA.symm, hK.symm⟩

theorem intermediateDomainHomotopyEquiv_apply [CompactSpace B] [T2Space X]
    {K A : Set X} (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hAi : interior K ⊆ A) (hAK : A ⊆ K) (x : A) :
    (c.intermediateDomainHomotopyEquiv hfront hside hAi hAK x : X) = x.val := rfl

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCollarInward.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonComplementHomology.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "C2" => Metric.sphere (0 : E2) 1

private theorem exists_circle_subcomplex_in_ball {G : Set E3} (hG : IsPLSphere 1 G) :
    ∃ R C : Geometry.SimplicialComplex ℝ E3, R.faces.Finite ∧ C.faces.Finite ∧
      IsPLBall 3 R.space ∧ C.faces ⊆ R.faces ∧ C.space = G ∧ C.space ⊆ interior R.space := by
  classical
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  obtain ⟨L, hLfin, hLsp⟩ := hG.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hT, hTcard, hGT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    hG.isPolyhedron.isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKsp : K.space = convexHull ℝ (T : Set E3) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKsp.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hGK : G ⊆ interior K.space := by
    rw [hKsp, interior_convexHull_eq_openSimplex hT (by omega)]
    exact hGT
  have hLK : L.space ⊆ K.space := hLsp.subset.trans (hGK.trans interior_subset)
  obtain ⟨R, hRfin, hRsp, -, hRL⟩ := exists_simplicialComplex_space_union K L
  let _ : Finite R.faces := hRfin.to_subtype
  have hRspace : R.space = K.space := hRsp.trans (union_eq_self_of_subset_right hLK)
  have hRball : IsPLBall 3 R.space := hRspace.symm ▸ hKball
  let C := restrict R L.space
  let _ : Finite C.faces := (restrict_faces_finite R L.space).to_subtype
  have hCsp : C.space = G := hRL.space_eq.trans hLsp
  refine ⟨R, C, hRfin, restrict_faces_finite R L.space, hRball,
    restrict_faces_subset R L.space, hCsp, ?_⟩
  rw [hCsp, hRspace]
  exact hGK

private theorem exists_circle_neighborhood_product {G : Set E3} (hG : IsPLSphere 1 G) :
    ∃ N : Set E3, IsTopologicalSolidTorus N ∧ IsClosed N ∧ G ⊆ interior N ∧
      Nonempty ((frontier N × Ioo (0 : ℝ) 1) ≃ₜ ↥(interior N \ G)) := by
  classical
  let _ : DecidableEq E3 := Classical.decEq E3
  obtain ⟨R, C, hRfin, hCfin, hRball, hCR, hCsp, hCint⟩ :=
    exists_circle_subcomplex_in_ball hG
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite C.faces := hCfin.to_subtype
  have hC : IsPLSphere 1 C.space := hCsp.symm ▸ hG
  obtain ⟨f, hf, hends⟩ := exists_cylindricalDiagram_derivedNeighborhood_circle_eq_ends
    R C hRball.isCombinatorialManifoldWithBoundary hCR
    hC.isCombinatorialManifold hC.isConnected (isOrientable_of_isPLBall hRball)
  let N := derivedNeighborhood R C
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite R C).to_subtype
  have hNR : N.space ⊆ interior R.space := derivedNeighborhood_space_subset_interior
    (by simp) hRball.isCombinatorialManifoldWithBoundary hCR hCint
  refine ⟨N.space, hf.isTopologicalSolidTorus_of_eq_ends (isPLBall_stdSimplex 2) hends,
    (isPolyhedron_space N).isClosed, ?_, ?_⟩
  · intro x hx
    have hRx : R.space ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hCint (hCsp.symm.subset hx))
    have hNx := derivedNeighborhood_mem_nhdsWithin hCR (hCsp.symm.subset hx)
    rw [nhdsWithin_eq_nhds.mpr hRx] at hNx
    exact mem_interior_iff_mem_nhds.mpr hNx
  · have he := nonempty_homeomorph_derivedNeighborhood_interior_sdiff_of_subset_interior
      R C hCR hNR
    rwa [hCsp] at he

private theorem nonempty_firstHomology_interior_equiv_int {S : Set E3}
    (hS : IsTopologicalSolidTorus S) :
    Nonempty (integralSingularHomology 1 (interior S) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨φ⟩ := hS
  let D := Metric.closedBall (0 : E2) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : S ≃ₕ C2 := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D C2).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex C2 (convex_closedBall _ _) p))
  let i : C(interior S, S) := ⟨inclusion interior_subset, continuous_inclusion interior_subset⟩
  let q : C(interior S, C2) := e.toFun.comp i
  let j : C(C2, interior S) :=
    ⟨fun θ => ⟨φ.symm (p, θ),
      mem_interior_of_homeomorph_closedBall_prod_sphere φ p θ (by simp [p])⟩,
      (continuous_subtype_val.comp (φ.symm.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hqi : Function.Injective (integralSingularHomologyMap 1 q) := by
    intro a b hab
    apply IsTopologicalSolidTorus.integralSingularHomologyMap_interior_injective ⟨φ⟩
    apply (integralSingularHomologyHomotopyEquiv 1 e).injective
    change integralSingularHomologyMap 1 e.toFun (integralSingularHomologyMap 1 i a) =
      integralSingularHomologyMap 1 e.toFun (integralSingularHomologyMap 1 i b)
    simpa only [q, integralSingularHomologyMap_comp, LinearMap.comp_apply] using hab
  have hqj : q.comp j = ContinuousMap.id C2 := by
    apply ContinuousMap.ext
    intro θ
    change (φ (φ.symm (p, θ))).2 = θ
    rw [φ.apply_symm_apply]
  have hqs : Function.Surjective (integralSingularHomologyMap 1 q) := by
    intro a
    refine ⟨integralSingularHomologyMap 1 j a, ?_⟩
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hqj,
      integralSingularHomologyMap_id, LinearMap.id_apply]
  exact ⟨(LinearEquiv.ofBijective (integralSingularHomologyMap 1 q) ⟨hqi, hqs⟩).trans
    (integralSphereTopHomologyEquiv 0 E2 (by simp))⟩

private theorem nonempty_firstHomology_frontier_equiv_int_prod {S : Set E3}
    (hS : IsTopologicalSolidTorus S) (hSc : IsClosed S) :
    Nonempty (integralSingularHomology 1 (frontier S) ≃ₗ[ℤ] (ℤ × ℤ)) := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_frontier hSc
  let _ : PathConnectedSpace C2 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  let q := integralSphereTopHomologyEquiv 0 E2 (by simp)
  exact ⟨(((integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).toAddEquiv.trans
    integralSingularHomologyOneProdEquiv.toAddEquiv).trans
      (q.toAddEquiv.prodCongr q.toAddEquiv)).toIntLinearEquiv⟩

namespace TorusLinking

theorem nonempty_firstHomology_complement_addEquiv_int
    {G : Set (EuclideanSpace ℝ (Fin 3))} (hG : IsPLSphere 1 G) :
    Nonempty (integralSingularHomology 1 (Gᶜ : Set (EuclideanSpace ℝ (Fin 3))) ≃+ ℤ) := by
  obtain ⟨N, hN, hNc, hGN, ⟨e⟩⟩ := exists_circle_neighborhood_product hG
  obtain ⟨eI⟩ := nonempty_firstHomology_interior_equiv_int hN
  obtain ⟨eT⟩ := nonempty_firstHomology_frontier_equiv_int_prod hN hNc
  let p : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let q : (interior N ∩ Gᶜ : Set E3) ≃ₕ frontier N := e.symm.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex (frontier N) (convex_Ioo 0 1) p)
  let eQ : integralSingularHomology 1 (interior N ∩ Gᶜ : Set E3) ≃ₗ[ℤ] (ℤ × ℤ) :=
    (integralSingularHomologyHomotopyEquiv 1 q).trans eT
  have hcover : interior N ∪ Gᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ G
    · exact Or.inl (hGN hx)
    · exact Or.inr hx
  have hbij := bijective_integralSingularHomologyMap_intersection isOpen_interior
    hG.isPolyhedron.isClosed.isOpen_compl hcover 1
    (integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero E3)
    (integralSingularHomology_subsingleton_of_contractible 2 (by omega) E3)
  let f : integralSingularHomology 1 (interior N ∩ Gᶜ : Set E3) →+
      integralSingularHomology 1 (interior N) × integralSingularHomology 1 (Gᶜ : Set E3) :=
    (integralSingularHomologyMap 1
      (⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
        C((interior N ∩ Gᶜ : Set E3), interior N))).toAddMonoidHom.prod
      (integralSingularHomologyMap 1
        (⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C((interior N ∩ Gᶜ : Set E3), (Gᶜ : Set E3)))).toAddMonoidHom
  let eMV := AddEquiv.ofBijective f hbij
  let eProd : (ℤ × integralSingularHomology 1 (Gᶜ : Set E3)) ≃ₗ[ℤ] (ℤ × ℤ) :=
    (((eI.toAddEquiv.symm.prodCongr (AddEquiv.refl _)).trans eMV.symm).trans
      eQ.toAddEquiv).toIntLinearEquiv
  obtain ⟨eH⟩ := DifferentialGeometry.nonempty_linearEquiv_of_prod_equiv_of_pid
    (R := ℤ) (M := ℤ) (P := ℤ) eProd.toAddEquiv.toIntLinearEquiv
  exact ⟨eH.toAddEquiv⟩

end TorusLinking

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonComplementHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLDiskComplementHomology.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_ball_neighborhood_of_disk
    {D U : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsPLBall 2 D)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 3)), IsPLBall 3 N ∧ D ⊆ N ∧ N ⊆ U := by
  classical
  obtain ⟨T, hT, hTcard, hDT⟩ := exists_affineIndependent_openSimplex_superset 3 (by simp)
    hD.isPolyhedron.isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKsp : K.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKsp.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hDK : D ⊆ K.space := by
    rw [hKsp]
    exact hDT.trans (openSimplex_subset_convexHull T)
  obtain ⟨K', M, -, hK'fin, hMK', hM, hMU, hMnhds⟩ :=
    hKball.isCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood
      hD.isPolyhedron.isCompact hDK hU hDU
  let _ : Finite M.faces := (hK'fin.subset hMK').to_subtype
  have hDM : D ⊆ M.space := fun x hx => mem_of_mem_nhdsWithin (hDK hx) (hMnhds x hx)
  obtain ⟨R, A, -, -, -, -, -, hN, hDN, hNM, -⟩ :=
    hM.exists_isPLBall_derivedNeighborhood_disk hD hDM
  exact ⟨_, hN, hDN, hNM.trans hMU⟩

theorem IsPLBall.subsingleton_integralFirstHomology_complement
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsPLBall 3 B) :
    Subsingleton (integralSingularHomology 1 (Bᶜ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨T, e, hT, hcard, -, he, -⟩ :=
    hB.isPLSphere_frontier.isSimplyEmbedded.2 univ convex_univ isOpen_univ (subset_univ _)
  have hP := (hasPushProperty_convexHull_simplex T hT hcard).1
  have hfront : frontier (e '' B) =
      frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [← e.image_frontier, he]
  have hint : (interior (e '' B)).Nonempty := by
    rw [← e.image_interior]
    exact hB.interior_nonempty.image e
  have heq := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hB.isPolyhedron.isCompact.image e.continuous) hint (convex_convexHull ℝ _)
    hP.isPolyhedron.isCompact.isClosed hfront
  apply (subsingleton_integralComplementHomology_iff 1 e B).mpr
  rw [heq]
  obtain ⟨p, hp⟩ := hP.nonempty
  exact subsingleton_integralFirstHomology_complement_of_bounded_starConvex hp
    ((convex_convexHull ℝ _).starConvex hp) hP.isPolyhedron.isCompact.isBounded

namespace TorusLinking

theorem subsingleton_firstHomology_complement_of_isPLDisk
    {Δ : Set (EuclideanSpace ℝ (Fin 3))} (hΔ : IsPLBall 2 Δ) :
    Subsingleton (integralSingularHomology 1 (Δᶜ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  apply subsingleton_integralSingularHomology_of_compact_carriers 0
  intro K hK hKD
  obtain ⟨N, hN, hDN, hNK⟩ := exists_ball_neighborhood_of_disk hΔ hK.isClosed.isOpen_compl
    (fun x hx hKx => hKD hKx hx)
  exact ⟨Nᶜ, fun x hx hNx => hNK hNx hx, compl_subset_compl.mpr hDN,
    hN.subsingleton_integralFirstHomology_complement⟩

end TorusLinking

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLDiskComplementHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusBoundaryDeletionHomology.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialSolidTorus.bijective_integralSingularHomologyMap_of_interior_subset
    {S A : Set E3} (hS : IsCombinatorialSolidTorus S) (n : ℕ)
    (hAi : interior S ⊆ A) (hAS : A ⊆ S) :
    Function.Bijective (integralSingularHomologyMap n
      (⟨inclusion hAS, continuous_inclusion hAS⟩ : C(A, S))) := by
  let _ : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp
    (hS.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hS.isPolyhedron.isClosed.frontier_subset)
  obtain ⟨c, _, _, _, _, hside, _⟩ := hS.exists_collared_exterior_cover
  have hfront : frontier S ⊆ Set.range (Subtype.val : frontier S → E3) := by
    rw [Subtype.range_coe]
  exact (integralSingularHomologyHomotopyEquiv n
    (c.intermediateDomainHomotopyEquiv hfront hside hAi hAS)).bijective

theorem IsCombinatorialSolidTorus.bijective_integralSingularHomologyMap_of_exterior_subset
    {S A : Set E3} (hS : IsCombinatorialSolidTorus S) (n : ℕ)
    (hAi : Sᶜ ⊆ A) (hAS : A ⊆ (interior S)ᶜ) :
    Function.Bijective (integralSingularHomologyMap n
      (⟨inclusion hAS, continuous_inclusion hAS⟩ : C(A, ((interior S)ᶜ : Set E3)))) := by
  let _ : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp
    (hS.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hS.isPolyhedron.isClosed.frontier_subset)
  obtain ⟨c, hcover, hmeet, hScl, hEcl, _, hside⟩ := hS.exists_collared_exterior_cover
  have hcover' := (union_comm (interior S)ᶜ S).trans hcover
  have hfront : frontier (interior S)ᶜ ⊆ Set.range (Subtype.val : frontier S → E3) := by
    rw [Subtype.range_coe]
    exact ((frontier_eq_inter_of_closure_sdiff_eq hcover' hEcl hScl).trans
      ((inter_comm _ _).trans hmeet)).subset
  have hint : interior (interior S)ᶜ = Sᶜ :=
    interior_eq_compl_of_closure_sdiff_eq hcover' hScl
  exact (integralSingularHomologyHomotopyEquiv n
    (c.reverse.intermediateDomainHomotopyEquiv hfront hside (hint ▸ hAi) hAS)).bijective

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusBoundaryDeletionHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/NullMeridianComplementHomology.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear.TorusLinking

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def complementPreimageHomeomorph (P G : Set E3) :
    (((↑) : (Gᶜ : Set E3) → E3) ⁻¹' P) ≃ₜ ↥(P \ G) where
  toFun x := ⟨x.1.1, x.2, x.1.2⟩
  invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem pathConnectedSpace_frontier_complement {T G : Set E3}
    (hT : IsPLTorus T) (hG : IsPLSphere 1 G) (hGT : G ⊆ T)
    (hnonsep : IsPreconnected (T \ G)) :
    PathConnectedSpace (((↑) : T → E3) ⁻¹' Gᶜ) := by
  obtain ⟨e⟩ := hT.2
  let _ : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let _ : LocallyPathConnectedSpace T := e.isOpenEmbedding.locallyPathConnectedSpace
  have ho : IsOpen (((↑) : T → E3) ⁻¹' Gᶜ) :=
    hG.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  let _ := ho.locallyPathConnectedSpace
  have hp : IsPreconnected (((↑) : T → E3) ⁻¹' Gᶜ) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe]
    exact hnonsep
  have hn : (((↑) : T → E3) ⁻¹' Gᶜ).Nonempty := by
    obtain ⟨j, _⟩ := hT.exists_homotopic_inclusion_in_complement hG hGT hnonsep
    obtain ⟨x, hx⟩ := hG.isPathConnected_one.nonempty
    exact ⟨⟨j ⟨x, hx⟩, (j ⟨x, hx⟩).2.1⟩, (j ⟨x, hx⟩).2.2⟩
  let _ : ConnectedSpace (((↑) : T → E3) ⁻¹' Gᶜ) :=
    isConnected_iff_connectedSpace.mp ⟨hn, hp⟩
  exact PathConnectedSpace.of_locallyPathConnectedSpace

private noncomputable def firstHomologyInclusion {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 B :=
  integralSingularHomologyMap 1 ⟨inclusion hAB, continuous_inclusion hAB⟩

private theorem firstHomologyInclusion_comp {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (a : integralSingularHomology 1 A) :
    firstHomologyInclusion hBC (firstHomologyInclusion hAB a) =
      firstHomologyInclusion (hAB.trans hBC) a := by
  change (integralSingularHomologyMap 1
    (⟨inclusion hBC, continuous_inclusion hBC⟩ : C(B, C))).comp
      (integralSingularHomologyMap 1
        (⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B))) a = _
  rw [← integralSingularHomologyMap_comp]
  rfl

private theorem nonempty_solidTorus_homology_equiv_int {S : Set E3}
    (hS : IsTopologicalSolidTorus S) : Nonempty (integralSingularHomology 1 S ≃+ ℤ) := by
  obtain ⟨φ⟩ := hS
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let C := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : S ≃ₕ C := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D C).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex C (convex_closedBall _ _) p))
  exact ⟨((integralSingularHomologyHomotopyEquiv 1 e).trans
    (integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp))).toAddEquiv⟩

private theorem firstHomologyInclusion_eq_zero_of_null_piOne {S G : Set E3}
    (hG : IsPLSphere 1 G) (hGS : G ⊆ S)
    (htriv : ∀ (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨inclusion hGS, continuous_inclusion hGS⟩ : C(G, S)) x g = 1)
    (a : integralSingularHomology 1 G) : firstHomologyInclusion hGS a = 0 := by
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG.isPathConnected_one
  obtain ⟨x⟩ : Nonempty G := inferInstance
  obtain ⟨g, hg⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  have ha : (hurewiczOne x g).toAdd = a := congrArg Multiplicative.toAdd hg
  rw [← ha]
  change integralSingularHomologyMap 1
    (⟨inclusion hGS, continuous_inclusion hGS⟩ : C(G, S)) (hurewiczOne x g).toAdd = 0
  rw [← hurewiczOne_map, htriv, map_one]
  rfl

private theorem surjective_meridian_of_homology_data {S G E : Set E3}
    (hS : IsCombinatorialSolidTorus S) (hG : IsPLSphere 1 G)
    (hGT : G ⊆ frontier S) (hTS : frontier S ⊆ S) (hTE : frontier S ⊆ E)
    (hIG : interior S ⊆ Gᶜ) (hnonsep : IsPreconnected (frontier S \ G))
    (htriv : ∀ (hsub : G ⊆ S) (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨inclusion hsub, continuous_inclusion hsub⟩ : C(G, S)) x g = 1)
    (hambient : Function.Bijective (fun a : integralSingularHomology 1 (frontier S) =>
      (firstHomologyInclusion hTS a, firstHomologyInclusion hTE a)))
    (hdelS : Function.Bijective
      (firstHomologyInclusion (sdiff_subset : S \ G ⊆ S)))
    (hdelE : Function.Bijective
      (firstHomologyInclusion (sdiff_subset : E \ G ⊆ E)))
    (hjoint : ∀ a : integralSingularHomology 1 (Gᶜ : Set E3),
      ∃ p : integralSingularHomology 1 (S \ G : Set E3),
      ∃ q : integralSingularHomology 1 (E \ G : Set E3),
        firstHomologyInclusion (A := S \ G) (B := Gᶜ) (fun _ hx => hx.2) p +
          firstHomologyInclusion (A := E \ G) (B := Gᶜ) (fun _ hx => hx.2) q = a)
    (hInt : Function.Surjective
      (firstHomologyInclusion (interior_subset : interior S ⊆ S))) :
    Function.Surjective (firstHomologyInclusion hIG) := by
  obtain ⟨eP, heP⟩ := hS.isPLTorus_frontier.exists_firstHomology_equiv_prod_of_nonseparating
    hG hGT hnonsep
  obtain ⟨eS⟩ := nonempty_solidTorus_homology_equiv_int hS.1
  let m := (firstHomologyInclusion hTS).prod (firstHomologyInclusion hTE)
  let eM := AddEquiv.ofBijective m.toAddMonoidHom hambient
  let e := (eP.symm.toAddEquiv.trans eM).trans
    (eS.prodCongr (AddEquiv.refl (integralSingularHomology 1 E)))
  have he (a : integralSingularHomology 1 G) :
      e (a, 0) = (0, firstHomologyInclusion (hGT.trans hTE) a) := by
    have hpinv : eP.symm (a, 0) = firstHomologyInclusion hGT a := by
      apply eP.injective
      rw [eP.apply_symm_apply]
      exact (heP a).symm
    change (eS (firstHomologyInclusion hTS (eP.symm (a, 0))),
      firstHomologyInclusion hTE (eP.symm (a, 0))) = _
    rw [hpinv, firstHomologyInclusion_comp, firstHomologyInclusion_comp,
      firstHomologyInclusion_eq_zero_of_null_piOne hG _ (htriv _), map_zero]
  have hGE : Function.Surjective (firstHomologyInclusion (hGT.trans hTE)) := by
    intro b
    obtain ⟨a, ha⟩ := DifferentialGeometry.surjective_snd_of_equiv_prod_fst_eq_zero
      e (fun a => congrArg Prod.fst (he a)) b
    exact ⟨a, (congrArg Prod.snd (he a)).symm.trans ha⟩
  obtain ⟨j, hj⟩ := hS.isPLTorus_frontier.exists_homotopic_inclusion_in_complement hG hGT hnonsep
  have hTGS : frontier S \ G ⊆ S \ G := fun _ hx => ⟨hTS hx.1, hx.2⟩
  have hTGE : frontier S \ G ⊆ E \ G := fun _ hx => ⟨hTE hx.1, hx.2⟩
  let jS : C(G, ↥(S \ G)) :=
    (⟨inclusion hTGS, continuous_inclusion hTGS⟩ : C(↥(frontier S \ G), ↥(S \ G))).comp j
  let jE : C(G, ↥(E \ G)) :=
    (⟨inclusion hTGE, continuous_inclusion hTGE⟩ : C(↥(frontier S \ G), ↥(E \ G))).comp j
  have hjS (a : integralSingularHomology 1 G) :
      firstHomologyInclusion sdiff_subset (integralSingularHomologyMap 1 jS a) = 0 := by
    have h := integralSingularHomologyMap_homotopic 1
      ((ContinuousMap.Homotopic.refl
        (⟨inclusion hTS, continuous_inclusion hTS⟩ : C(frontier S, S))).comp hj)
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 jS a) = 0
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact (LinearMap.congr_fun h a).trans
      (firstHomologyInclusion_eq_zero_of_null_piOne hG (hGT.trans hTS)
        (htriv (hGT.trans hTS)) a)
  have hjE (a : integralSingularHomology 1 G) :
      firstHomologyInclusion sdiff_subset (integralSingularHomologyMap 1 jE a) =
        firstHomologyInclusion (hGT.trans hTE) a := by
    have h := integralSingularHomologyMap_homotopic 1
      ((ContinuousMap.Homotopic.refl
        (⟨inclusion hTE, continuous_inclusion hTE⟩ : C(frontier S, E))).comp hj)
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 jE a) = _
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact LinearMap.congr_fun h a
  have hzero (q : integralSingularHomology 1 (E \ G : Set E3)) :
      firstHomologyInclusion (show E \ G ⊆ Gᶜ from fun _ hx => hx.2) q = 0 := by
    obtain ⟨a, ha⟩ := hGE (firstHomologyInclusion sdiff_subset q)
    have hqa : integralSingularHomologyMap 1 jE a = q := hdelE.1 ((hjE a).trans ha)
    have hsa : integralSingularHomologyMap 1 jS a = 0 :=
      hdelS.1 ((hjS a).trans (map_zero _).symm)
    rw [← hqa]
    have hmaps :
        (⟨inclusion (show E \ G ⊆ Gᶜ from fun _ hx => hx.2),
          continuous_inclusion _⟩ : C(↥(E \ G), ↥(Gᶜ))).comp jE =
        (⟨inclusion (show S \ G ⊆ Gᶜ from fun _ hx => hx.2),
          continuous_inclusion _⟩ : C(↥(S \ G), ↥(Gᶜ))).comp jS := by ext x; rfl
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 jE a) = 0
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hmaps,
      integralSingularHomologyMap_comp, LinearMap.comp_apply, hsa, map_zero]
  intro a
  obtain ⟨p, q, hpq⟩ := hjoint a
  rw [hzero, add_zero] at hpq
  obtain ⟨i, hi⟩ := hInt (firstHomologyInclusion sdiff_subset p)
  have hIP : interior S ⊆ S \ G := fun x hx => ⟨interior_subset hx, hIG hx⟩
  have hip : firstHomologyInclusion hIP i = p := by
    apply hdelS.1
    rw [firstHomologyInclusion_comp]
    exact hi
  refine ⟨i, ?_⟩
  calc
    firstHomologyInclusion hIG i =
        firstHomologyInclusion (show S \ G ⊆ Gᶜ from fun _ hx => hx.2)
          (firstHomologyInclusion hIP i) := (firstHomologyInclusion_comp _ _ _).symm
    _ = a := by rw [hip]; exact hpq

theorem surjective_firstHomologyInclusion_of_nullhomotopic_meridian
    {S G : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCombinatorialSolidTorus S) (hG : IsPLSphere 1 G)
    (hGS : G ⊆ frontier S) (hIG : interior S ⊆ Gᶜ)
    (hnonsep : IsPreconnected (frontier S \ G))
    (htriv : ∀ (hsub : G ⊆ S) (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S)) x g = 1) :
    Function.Surjective (firstHomologyInclusion hIG) := by
  have hTS : frontier S ⊆ S := hS.isPolyhedron.isClosed.frontier_subset
  have hTE : frontier S ⊆ (interior S)ᶜ := fun _ hx => hx.2
  apply surjective_meridian_of_homology_data hS hG hGS hTS hTE hIG hnonsep htriv
  · exact hS.bijective_integralSingularHomologyMap_frontier_pair
  · exact hS.bijective_integralSingularHomologyMap_of_interior_subset (A := S \ G) 1
      (fun _ hx => ⟨interior_subset hx, hIG hx⟩) sdiff_subset
  · exact hS.bijective_integralSingularHomologyMap_of_exterior_subset
      (A := (interior S)ᶜ \ G) 1
      (fun _ hx => ⟨fun hi => hx (interior_subset hi), fun hg => hx (hTS (hGS hg))⟩)
      sdiff_subset
  · intro a
    obtain ⟨c, hcover, hmeet, hScl, hEcl, _, _⟩ := hS.exists_collared_exterior_cover
    let _ := pathConnectedSpace_frontier_complement hS.isPLTorus_frontier hG hGS hnonsep
    have hGr : G ⊆ Set.range (Subtype.val : frontier S → E3) := by
      simpa only [Subtype.range_coe] using hGS
    have hmeet' : S ∩ (interior S)ᶜ = Set.range (Subtype.val : frontier S → E3) := by
      simpa only [Subtype.range_coe] using hmeet
    obtain ⟨p, q, hpq⟩ := c.exists_integralFirstHomology_sum_of_deleted_collared_cover
      hG.isPolyhedron.isClosed hGr hcover hmeet' hScl hEcl a
    let eP := complementPreimageHomeomorph S G
    let eQ := complementPreimageHomeomorph (interior S)ᶜ G
    refine ⟨integralSingularHomologyMap 1 (eP : C(_, _)) p,
      integralSingularHomologyMap 1 (eQ : C(_, _)) q, ?_⟩
    change integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 _ p) +
      integralSingularHomologyMap 1 _ (integralSingularHomologyMap 1 _ q) = a
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    exact hpq
  · exact (hS.bijective_integralSingularHomologyMap_of_interior_subset 1
      subset_rfl interior_subset).2

end DifferentialGeometry.Topology.PiecewiseLinear.TorusLinking
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/NullMeridianComplementHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonNullhomotopicBoundaryDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def diskExclusionInclusion {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 B :=
  integralSingularHomologyMap 1 ⟨inclusion hAB, continuous_inclusion hAB⟩

private theorem diskExclusionInclusion_comp {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (a : integralSingularHomology 1 A) :
    diskExclusionInclusion hBC (diskExclusionInclusion hAB a) =
      diskExclusionInclusion (hAB.trans hBC) a := by
  change (integralSingularHomologyMap 1
    (⟨inclusion hBC, continuous_inclusion hBC⟩ : C(B, C))).comp
      (integralSingularHomologyMap 1
        (⟨inclusion hAB, continuous_inclusion hAB⟩ : C(A, B))) a = _
  rw [← integralSingularHomologyMap_comp]
  rfl

private theorem not_isPreconnected_of_disjoint_disk_firstHomology_carrier
    {S G Δ Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCombinatorialSolidTorus S) (hG : IsPLSphere 1 G)
    (hGS : G ⊆ frontier S) (hΔ : IsPLBall 2 Δ) (hGΔ : G ⊆ Δ)
    (hΔZ : Disjoint Δ Z) (hZ : Z.Nonempty) (hZS : Z ⊆ interior S)
    (hZgen : CarriesFundamentalGroupOnto Z S)
    (htriv : ∀ (hsub : G ⊆ S) (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S)) x g = 1) :
    ¬ IsPreconnected (frontier S \ G) := by
  intro hnonsep
  have hIG : interior S ⊆ Gᶜ := fun x hx hGx =>
    Set.disjoint_left.mp disjoint_interior_frontier hx (hGS hGx)
  have hZD : Z ⊆ Δᶜ := fun x hx hDx => Set.disjoint_left.mp hΔZ hDx hx
  have hDG : Δᶜ ⊆ Gᶜ := fun x hx hGx => hx (hGΔ hGx)
  have hcarry := hZgen.carriesFirstHomologyOnto hZ hS.1.isPathConnected
  have hZI : Function.Surjective (diskExclusionInclusion hZS) := by
    intro a
    obtain ⟨z, hz⟩ := hcarry.2 (hZS.trans interior_subset)
      (diskExclusionInclusion (interior_subset : interior S ⊆ S) a)
    refine ⟨z, hS.1.integralSingularHomologyMap_interior_injective ?_⟩
    change diskExclusionInclusion interior_subset (diskExclusionInclusion hZS z) = _
    rw [diskExclusionInclusion_comp]
    exact hz
  have hIC : Function.Surjective (diskExclusionInclusion hIG) :=
    TorusLinking.surjective_firstHomologyInclusion_of_nullhomotopic_meridian
      hS hG hGS hIG hnonsep htriv
  obtain ⟨ℓ⟩ := TorusLinking.nonempty_firstHomology_complement_addEquiv_int hG
  obtain ⟨a, ha⟩ := hIC (ℓ.symm 1)
  obtain ⟨z, hz⟩ := hZI a
  have hzero : diskExclusionInclusion (hZS.trans hIG) z = 0 := by
    change diskExclusionInclusion (hZD.trans hDG) z = 0
    rw [← diskExclusionInclusion_comp hZD hDG]
    have hD : diskExclusionInclusion hZD z = 0 :=
      (TorusLinking.subsingleton_firstHomology_complement_of_isPLDisk hΔ).elim _ _
    rw [hD, map_zero]
  have hvalue : diskExclusionInclusion (hZS.trans hIG) z = ℓ.symm 1 := by
    rw [← diskExclusionInclusion_comp hZS hIG, hz, ha]
  have hone : (1 : ℤ) = 0 := by
    have h := congrArg ℓ (hvalue.symm.trans hzero)
    simp at h
  exact one_ne_zero hone

theorem exists_isPLCell_frontier_of_polygon_nullhomotopic
    {S G Δ Z : Set (EuclideanSpace ℝ (Fin 3))} {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsCombinatorialSolidTorus S) (hGS : G ⊆ frontier S)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ) (hGΔ : G = r '' stdSimplexBoundary 2)
    (hΔZ : Disjoint Δ Z) (hZ : Z.Nonempty) (hZS : Z ⊆ interior S)
    (hZgen : CarriesFundamentalGroupOnto Z S)
    (htriv : ∀ (hsub : G ⊆ S) (x : G) (g : FundamentalGroup G x),
      FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S)) x g = 1) :
    ∃ (Δ' : Set (EuclideanSpace ℝ (Fin 3))) (r' : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ' ∧ Δ' ⊆ frontier S ∧
        G = r' '' stdSimplexBoundary 2 := by
  have hG : IsPLSphere 1 G := hGΔ.symm ▸ hr.isPLSphere_image_stdSimplexBoundary
  have hGsub : G ⊆ Δ := by
    rw [hGΔ]
    exact (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hsep := not_isPreconnected_of_disjoint_disk_firstHomology_carrier hS hG hGS ⟨r, hr⟩
    hGsub hΔZ hZ hZS hZgen htriv
  exact hS.isPLTorus_frontier.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hG hGS hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonNullhomotopicBoundaryDisk.lean ======
