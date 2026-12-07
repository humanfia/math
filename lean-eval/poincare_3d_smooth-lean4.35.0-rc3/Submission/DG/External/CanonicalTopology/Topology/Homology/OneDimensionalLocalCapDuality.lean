-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapCohomologyConnecting.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoPointCapDuality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RadialCohomology.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OneDimensionalLocalCapDuality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsoluteHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import Submission.DG.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
import Submission.DG.External.CanonicalTopology.Topology.Homology.ZeroAugmentation
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainCones
import Submission.DG.External.CanonicalTopology.Topology.Homology.PathCones
import Submission.DG.External.CanonicalTopology.Topology.Homology.SpherePuncture
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeComparison
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereRank

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapCohomologyConnecting.lean ======
section


noncomputable section

open CategoryTheory

universe u v

namespace DifferentialGeometry.Topology

private theorem moduleHomologyClass_transport
    {R : Type u} [Ring R] {ι : Type*} {shape : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) shape) {i j : ι} (h : i = j)
    (c : LinearMap.ker (K.sc i).g.hom) :
    (eqToHom (congrArg (fun n => K.homology n) h)) (moduleHomologyClass (K.sc i) c) =
      moduleHomologyClass (K.sc j)
        ⟨(K.XIsoOfEq h).hom c.val, by subst j; exact c.property⟩ := by
  subst j
  rfl

variable {X : Type u} [TopologicalSpace X]

private local instance connectingCycle_module (S : ShortComplex (ModuleCat.{u} ℤ)) :
    Module ℤ (LinearMap.ker S.g.hom) := (LinearMap.ker S.g.hom).module

private theorem connecting_absolute_cocycle_closed {Y : Type u} [TopologicalSpace Y] (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains Y).sc k).g.hom) :
    integralSingularCoboundary Y k (k + 1) φ.val = 0 := by
  have h := φ.property
  change integralSingularCoboundary Y k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem cohomology_cap_connecting_class (A : Set X) (k m : ℕ)
    (α : LinearMap.ker ((integralSingularCochains A).sc k).g.hom)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc (k + 1)).g.hom)
    (ψ : integralSingularCochain k X)
    (hψ : integralSingularCochainPullback k (singularSubspaceInclusion A) ψ = α.val)
    (hdψ : (integralRelativeCochainInclusion A).f (k + 1) φ.val =
      integralSingularCoboundary X k (k + 1) ψ)
    (c : LinearMap.ker ((integralRelativeChains A).sc ((k + 1) + m)).g.hom)
    (a : LinearMap.ker ((integralSingularChains A).sc (k + m)).g.hom)
    (b : (integralSingularChains X).X (k + m + 1))
    (hb : (integralRelativeChainSequence A).g.f ((k + 1) + m)
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom b) = c.val)
    (ha : (integralSingularChainMap (singularSubspaceInclusion A)).f (k + m) a.val =
      (integralSingularChains X).d (k + m + 1) (k + m) b) :
    moduleHomologyClass ((integralSingularChains X).sc m)
        (integralRelativeCapToAbsoluteCycleMap A (k + 1) m φ c) =
      integralSingularHomologyMap m (singularSubspaceInclusion A)
        (moduleHomologyClass ((integralSingularChains A).sc m)
          (integralSingularCapCycleMap k m α.val (connecting_absolute_cocycle_closed k α) a)) := by
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map
    (integralSingularChainMap (singularSubspaceInclusion A))
  let ac := integralSingularCapCycleMap k m α.val (connecting_absolute_cocycle_closed k α) a
  have hout : integralSingularHomologyMap m (singularSubspaceInclusion A)
      (moduleHomologyClass ((integralSingularChains A).sc m) ac) =
      moduleHomologyClass ((integralSingularChains X).sc m) (moduleCycleMap P ac) :=
    moduleHomologyClass_map P ac
  rw [hout]
  apply (moduleHomologyClass_eq_iff ((integralSingularChains X).sc m) _ _).2
  let q := integralSingularCapProduct k (m + 1) ψ b
  let n : ℤ := (-1) ^ k
  let v := -(n • q)
  let ι := (integralSingularChains X).xPrevIso (i := m + 1) (j := m) rfl
  refine ⟨ι.inv v, ?_⟩
  change (integralSingularChains X).dTo m _ = _
  rw [(integralSingularChains X).dTo_eq (i := m + 1) rfl]
  change (integralSingularChains X).d (m + 1) m (ι.hom (ι.inv v)) = _
  have hι : ι.hom (ι.inv v) = v := by
    change (ι.inv ≫ ι.hom) v = v
    rw [Iso.inv_hom_id]
    rfl
  rw [hι]
  have hc : (integralRelativeCapToAbsoluteCycleMap A (k + 1) m φ c).val =
      integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) ψ)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom b) := by
    rw [integralRelativeCapToAbsoluteCycleMap_apply, ← hb]
    erw [integralRelativeCapProductToAbsolute_π, hdψ]
  have ha' : (moduleCycleMap P ac).val = integralSingularCapProduct k m ψ
      ((integralSingularChains X).d (k + m + 1) (k + m) b) := by
    have h := LinearMap.congr_fun
      (integralSingularCapProduct_natural k m (singularSubspaceInclusion A) ψ) a.val
    change (integralSingularChainMap (singularSubspaceInclusion A)).f m
      (integralSingularCapProduct k m (integralSingularCochainPullback k
        (singularSubspaceInclusion A) ψ) a.val) =
      integralSingularCapProduct k m ψ
        ((integralSingularChainMap (singularSubspaceInclusion A)).f (k + m) a.val) at h
    erw [hψ, ha] at h
    exact h
  have h := LinearMap.congr_fun (integralSingularCapProduct_boundary k m ψ) b
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (integralSingularChains X).X m) b)
    ((-1 : ℤ) ^ k) (((integralSingularChains X).d (m + 1) m).hom.comp
      (integralSingularCapProduct k (m + 1) ψ))
  have hboundary : integralSingularCapProduct k m ψ
      ((integralSingularChains X).d (k + m + 1) (k + m) b) =
      integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) ψ)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom b) +
        n • (integralSingularChains X).d (m + 1) m q :=
    h.trans (congrArg (fun z => integralSingularCapProduct (k + 1) m
      (integralSingularCoboundary X k (k + 1) ψ)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom b) + z) heval)
  dsimp only [v]
  rw [map_neg, map_zsmul]
  erw [hc, ha', hboundary]
  abel


theorem integralRelativeCohomologyCapToAbsolute_connecting (A : Set X) (k m : ℕ)
    (α : integralSingularCohomology k A) (c : integralRelativeHomology (k + m + 1) A) :
    integralRelativeCohomologyCapToAbsolute A (k + 1) m
        (integralRelativeCohomologyConnecting k A α)
        ((eqToHom (congrArg (fun n => integralRelativeHomology n A)
          (show k + m + 1 = (k + 1) + m by omega))) c) =
      integralSingularHomologyMap m (singularSubspaceInclusion A)
        (integralSingularCohomologyCapProduct k m α (integralRelativeConnecting (k + m) A c)) := by
  obtain ⟨α, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains A).sc k) α
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m + 1)) c
  obtain ⟨ψ, φ, hψ, hdψ⟩ := exists_moduleCycle_connecting_lifts
    (integralRelativeCochainSequence_shortExact A) k (k + 1) (by simp) α
  obtain ⟨b, a, hb, ha⟩ := exists_moduleCycle_connecting_lifts
    (integralRelativeChainSequence_shortExact A) (k + m + 1) (k + m) (by simp) c
  have hφα : integralRelativeCohomologyConnecting k A
      (moduleHomologyClass ((integralSingularCochains A).sc k) α) =
      moduleHomologyClass ((integralRelativeCochains A).sc (k + 1)) φ :=
    moduleHomologyClass_connecting (integralRelativeCochainSequence_shortExact A)
      k (k + 1) (by simp) α ψ hψ φ hdψ
  have hca : integralRelativeConnecting (k + m) A
      (moduleHomologyClass ((integralRelativeChains A).sc (k + m + 1)) c) =
      moduleHomologyClass ((integralSingularChains A).sc (k + m)) a :=
    moduleHomologyClass_connecting (integralRelativeChainSequence_shortExact A)
      (k + m + 1) (k + m) (by simp) c b hb a ha
  let h : k + m + 1 = (k + 1) + m := by omega
  let c' : LinearMap.ker ((integralRelativeChains A).sc ((k + 1) + m)).g.hom :=
    ⟨((integralRelativeChains A).XIsoOfEq h).hom c.val, by
      have hmem : ∀ {i j : ℕ} (e : i = j)
          (z : LinearMap.ker ((integralRelativeChains A).sc i).g.hom),
          ((integralRelativeChains A).XIsoOfEq e).hom z.val ∈
            LinearMap.ker ((integralRelativeChains A).sc j).g.hom := by
        intro i j e z
        subst j
        exact z.property
      exact hmem h c⟩
  have hc' : (eqToHom (congrArg (fun n => integralRelativeHomology n A) h))
      (moduleHomologyClass ((integralRelativeChains A).sc (k + m + 1)) c) =
      moduleHomologyClass ((integralRelativeChains A).sc ((k + 1) + m)) c' :=
    moduleHomologyClass_transport (integralRelativeChains A) h c
  have hb' : (integralRelativeChainSequence A).g.f ((k + 1) + m)
      (((integralSingularChains X).XIsoOfEq h).hom b) = c'.val := by
    have hn := congrArg (fun f : (integralSingularChains X).X (k + m + 1) ⟶
      (integralRelativeChains A).X ((k + 1) + m) => f b)
      (HomologicalComplex.XIsoOfEq_hom_naturality (integralRelativeChainSequence A).g h)
    exact hn.symm.trans (congrArg ((integralRelativeChains A).XIsoOfEq h).hom hb)
  rw [hφα, hca, hc']
  erw [integralRelativeCohomologyCapToAbsolute_class, integralSingularCohomologyCapProduct_class]
  exact cohomology_cap_connecting_class A k m α φ ψ hψ hdψ c' a b hb' ha


end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapCohomologyConnecting.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoPointCapDuality.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology

universe u

namespace DifferentialGeometry.Topology

section

private theorem cap_zero_vertex {X : Type u} [TopologicalSpace X]
    (φ : LinearMap.ker ((integralSingularCochains X).sc 0).g.hom) (x : X) :
    integralSingularCohomologyCapProduct 0 0
        (moduleHomologyClass ((integralSingularCochains X).sc 0) φ)
        (integralZeroChainClass (integralVertexChain x)) =
      ((show integralSingularCochain 0 X from φ.val) (integralVertexChain x)).down •
        integralZeroChainClass (integralVertexChain x) := by
  change integralSingularCohomologyCapProduct 0 0 _
    (moduleHomologyClass ((integralSingularChains X).sc 0)
      (integralZeroCycleInclusion (integralVertexChain x))) = _
  erw [integralSingularCohomologyCapProduct_class]
  change moduleHomologyClass ((integralSingularChains X).sc 0) _ =
    ((show integralSingularCochain 0 X from φ.val) (integralVertexChain x)).down •
      moduleHomologyClass ((integralSingularChains X).sc 0)
        (integralZeroCycleInclusion (integralVertexChain x))
  rw [← map_zsmul]
  congr 1
  apply Subtype.ext
  change integralSingularCapProduct 0 0 φ.val (integralVertexChain x) =
    ((show integralSingularCochain 0 X from φ.val) (integralVertexChain x)).down • integralVertexChain x
  unfold integralVertexChain
  erw [integralSingularCapProduct_simplex]
  have hid : SimplexCategory.subinterval 0 0 (show 0 + 0 ≤ 0 by omega) = 𝟙 _ := by
    ext j
    rfl
  simp only [hid, op_id]
  rfl

private local instance dualityCycle_module (S : ShortComplex (ModuleCat.{u} ℤ)) :
    Module ℤ (LinearMap.ker S.g.hom) := (LinearMap.ker S.g.hom).module

private theorem zero_cocycle_class_eq_smul_unit_of_vertex_values
    {X : Type u} [TopologicalSpace X]
    (φ : LinearMap.ker ((integralSingularCochains X).sc 0).g.hom) (n : ℤ)
    (hv : ∀ x : X, (show integralSingularCochain 0 X from φ.val)
      (integralVertexChain x) = ULift.up n) :
    moduleHomologyClass ((integralSingularCochains X).sc 0) φ =
      n • integralSingularCohomologyUnit X := by
  symm
  unfold integralSingularCohomologyUnit
  erw [← map_zsmul]
  congr 1
  apply Subtype.ext
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change n • ULift.up (integralSingularAugmentation (integralSimplexChain 0 σ)) =
    (show integralSingularCochain 0 X from φ.val) (integralSimplexChain 0 σ)
  rw [integralSingularAugmentation_simplex, integralSimplexChain_zero_vertex, hv]
  apply ULift.down_injective
  simp

private theorem cap_connecting_vertex_difference
    {X : Type u} [TopologicalSpace X] (A : Set X) (x y : A)
    (φ : LinearMap.ker ((integralSingularCochains A).sc 0).g.hom)
    (c : integralRelativeHomology 1 A)
    (hc : integralRelativeConnecting 0 A c =
      integralZeroChainClass (integralVertexChain y) - integralZeroChainClass (integralVertexChain x)) :
    integralRelativeCohomologyCapToAbsolute A 1 0
        (integralRelativeCohomologyConnecting 0 A
          (moduleHomologyClass ((integralSingularCochains A).sc 0) φ)) c =
      ((show integralSingularCochain 0 A from φ.val) (integralVertexChain y)).down •
          integralZeroChainClass (integralVertexChain y.val) -
        ((show integralSingularCochain 0 A from φ.val) (integralVertexChain x)).down •
          integralZeroChainClass (integralVertexChain x.val) := by
  have h := integralRelativeCohomologyCapToAbsolute_connecting A 0 0
    (moduleHomologyClass ((integralSingularCochains A).sc 0) φ) c
  change integralRelativeCohomologyCapToAbsolute A 1 0
    (integralRelativeCohomologyConnecting 0 A
      (moduleHomologyClass ((integralSingularCochains A).sc 0) φ)) c = _ at h
  rw [hc, map_sub, cap_zero_vertex, cap_zero_vertex, map_sub,
    map_zsmul, map_zsmul, integralZeroChainClass_map, integralZeroChainClass_map,
    integralVertexChain_map, integralVertexChain_map] at h
  exact h

private theorem relative_cohomology_connecting_zero_surjective
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (A : Set X) :
    Function.Surjective (integralRelativeCohomologyConnecting 0 A) := by
  let _ := integralSingularCohomology_one_subsingleton (X := X)
  intro α
  exact (integralRelativeCohomology_exact_relative 0 A α).mp (Subsingleton.elim _ _)

end

section

private theorem two_point_relative_cap_eq_zero
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (A : Set X) (x y : A) (hA : ∀ z : A, z = x ∨ z = y)
    (c : integralRelativeHomology 1 A)
    (hc : integralRelativeConnecting 0 A c =
      integralZeroChainClass (integralVertexChain y) - integralZeroChainClass (integralVertexChain x))
    (α : integralRelativeCohomology 1 A)
    (hα : integralRelativeCohomologyCapToAbsolute A 1 0 α c = 0) : α = 0 := by
  obtain ⟨ψ, rfl⟩ := relative_cohomology_connecting_zero_surjective A α
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains A).sc 0) ψ
  let f : integralSingularCochain 0 A := φ.val
  have hcap := cap_connecting_vertex_difference A x y φ c hc
  rw [hα] at hcap
  have heval := congrArg integralZeroAugmentation hcap
  rw [map_zero, map_sub, map_zsmul, map_zsmul,
    integralZeroAugmentation_vertex, integralZeroAugmentation_vertex] at heval
  have hxy : (f (integralVertexChain x)).down = (f (integralVertexChain y)).down := by
    change 0 = (f (integralVertexChain y)).down • (1 : ℤ) -
      (f (integralVertexChain x)).down • (1 : ℤ) at heval
    simp only [zsmul_eq_mul, mul_one, Int.cast_id] at heval
    exact (sub_eq_zero.mp heval.symm).symm
  have hv : ∀ z : A, f (integralVertexChain z) = ULift.up (f (integralVertexChain x)).down := by
    intro z
    apply ULift.down_injective
    rcases hA z with rfl | rfl
    · rfl
    · exact hxy.symm
  have hclass := zero_cocycle_class_eq_smul_unit_of_vertex_values φ
    (f (integralVertexChain x)).down hv
  rw [hclass, map_zsmul]
  have hu : integralRelativeCohomologyConnecting 0 A (integralSingularCohomologyUnit A) = 0 :=
    (integralRelativeCohomology_exact_subspace 0 A _).mpr
      ⟨integralSingularCohomologyUnit X, integralSingularCohomologyMap_unit
        (singularSubspaceInclusion A)⟩
  rw [hu, zsmul_zero]

private theorem two_point_relative_cap_injective
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (A : Set X) (x y : A) (hA : ∀ z : A, z = x ∨ z = y)
    (c : integralRelativeHomology 1 A)
    (hc : integralRelativeConnecting 0 A c =
      integralZeroChainClass (integralVertexChain y) - integralZeroChainClass (integralVertexChain x)) :
    Function.Injective (fun α : integralRelativeCohomology 1 A =>
      integralRelativeCohomologyCapToAbsolute A 1 0 α c) := by
  intro α β h
  apply sub_eq_zero.mp
  apply two_point_relative_cap_eq_zero A x y hA c hc (α - β)
  erw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr h

end

section

private theorem exists_zero_cocycle_vertex_indicator
    {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X] (y : X) :
    ∃ φ : LinearMap.ker ((integralSingularCochains X).sc 0).g.hom,
      (show integralSingularCochain 0 X from φ.val) (integralVertexChain y) = ULift.up 1 ∧
        ∀ z : X, z ≠ y → (show integralSingularCochain 0 X from φ.val)
          (integralVertexChain z) = ULift.up 0 := by
  classical
  let ψ : integralSingularCochain 0 X :=
    (integralSingularChainBasis 0 X).constr ℤ
      (fun σ => ULift.up (if TopCat.toSSetObj₀Equiv σ = y then (1 : ℤ) else 0))
  have hv (z : X) : ψ (integralVertexChain z) = ULift.up (if z = y then (1 : ℤ) else 0) := by
    unfold integralVertexChain
    rw [← integralSingularChainBasis_apply]
    change (integralSingularChainBasis 0 X).constr ℤ _
      ((integralSingularChainBasis 0 X) (TopCat.toSSetObj₀Equiv.symm z)) = _
    rw [Module.Basis.constr_basis, Equiv.apply_symm_apply]
  have hψ : integralSingularCoboundary X 0 1 ψ = 0 := by
    apply LinearMap.ext
    intro b
    change ψ ((integralSingularChains X).d 1 0 b) = 0
    have hb := LinearMap.congr_fun
      (integralBoundary_one_eq_zero_of_totallyDisconnected (X := X)) b
    change (integralSingularChains X).d 1 0 b = 0 at hb
    rw [hb, map_zero]
  have hcycle : ψ ∈ LinearMap.ker ((integralSingularCochains X).sc 0).g.hom := by
    change integralSingularCoboundary X 0 ((ComplexShape.up ℕ).next 0) ψ = 0
    have hn : (ComplexShape.up ℕ).next 0 = 1 := CochainComplex.next ℕ 0
    rwa [hn]
  refine ⟨⟨ψ, hcycle⟩, ?_, ?_⟩
  · simpa only [ite_true] using hv y
  · intro z hz
    simpa only [hz, ite_false] using hv z

private theorem relative_cap_surjective_of_vertex_boundary
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (A : Set X) [TotallyDisconnectedSpace A] (x y : A) (hxy : x ≠ y)
    (c : integralRelativeHomology 1 A)
    (hc : integralRelativeConnecting 0 A c =
      integralZeroChainClass (integralVertexChain y) - integralZeroChainClass (integralVertexChain x)) :
    Function.Surjective (fun α : integralRelativeCohomology 1 A =>
      integralRelativeCohomologyCapToAbsolute A 1 0 α c) := by
  classical
  obtain ⟨φ, hv⟩ := exists_zero_cocycle_vertex_indicator y
  let α := integralRelativeCohomologyConnecting 0 A
    (moduleHomologyClass ((integralSingularCochains A).sc 0) φ)
  have hcap : integralRelativeCohomologyCapToAbsolute A 1 0 α c =
      integralZeroChainClass (integralVertexChain y.val) := by
    have h := cap_connecting_vertex_difference A x y φ c hc
    rw [hv.1, hv.2 x hxy] at h
    simpa only [one_zsmul, zero_zsmul, sub_zero] using h
  intro z
  let n : ℤ := integralZeroAugmentation z
  refine ⟨n • α, ?_⟩
  change integralRelativeCohomologyCapToAbsolute A 1 0 (n • α) c = z
  erw [map_zsmul]
  change n • integralRelativeCohomologyCapToAbsolute A 1 0 α c = z
  rw [hcap]
  apply (integralConnectedZeroAugmentationEquiv (X := X)).injective
  change integralZeroAugmentation (n • integralZeroChainClass (integralVertexChain y.val)) =
    integralZeroAugmentation z
  rw [map_zsmul, integralZeroAugmentation_vertex]
  simp only [zsmul_eq_mul, mul_one, Int.cast_id, n]

end

section

private theorem exists_two_point_relative_cap_bijective
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (A : Set X) [TotallyDisconnectedSpace A] (x y : A) (hxy : x ≠ y)
    (hA : ∀ z : A, z = x ∨ z = y) :
    ∃ c : integralRelativeHomology 1 A,
      integralRelativeConnecting 0 A c =
        integralZeroChainClass (integralVertexChain y) - integralZeroChainClass (integralVertexChain x) ∧
      Function.Bijective (fun α : integralRelativeCohomology 1 A =>
        integralRelativeCohomologyCapToAbsolute A 1 0 α c) := by
  let a := integralZeroChainClass (integralVertexChain y) - integralZeroChainClass (integralVertexChain x)
  have hi : integralSingularHomologyMap 0 (singularSubspaceInclusion A) a = 0 := by
    dsimp only [a]
    rw [map_sub, integralZeroChainClass_map, integralZeroChainClass_map,
      integralVertexChain_map, integralVertexChain_map]
    exact sub_eq_zero.mpr (integralZeroVertexClass_eq_of_joined
      ⟨PathConnectedSpace.somePath x.val y.val⟩).symm
  obtain ⟨c, hc⟩ := (integralRelative_exact_subspace 0 A a).mp hi
  exact ⟨c, hc, two_point_relative_cap_injective A x y hA c hc,
    relative_cap_surjective_of_vertex_boundary A x y hxy c hc⟩

private theorem exists_pair_relative_cap_bijective
    {X : Type u} [TopologicalSpace X] [T1Space X] [SimplyConnectedSpace X]
    (x y : X) (hxy : x ≠ y) :
    ∃ c : integralRelativeHomology 1 ({x, y} : Set X),
      integralRelativeConnecting 0 ({x, y} : Set X) c =
        integralZeroChainClass (integralVertexChain (⟨y, by simp⟩ : ({x, y} : Set X))) -
          integralZeroChainClass (integralVertexChain (⟨x, by simp⟩ : ({x, y} : Set X))) ∧
      Function.Bijective (fun α : integralRelativeCohomology 1 ({x, y} : Set X) =>
        integralRelativeCohomologyCapToAbsolute ({x, y} : Set X) 1 0 α c) := by
  let A : Set X := {x, y}
  let a : A := ⟨x, by simp [A]⟩
  let b : A := ⟨y, by simp [A]⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  have hA : ∀ z : A, z = a ∨ z = b := by
    intro z
    rcases z.property with hx | hy
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hy)
  exact exists_two_point_relative_cap_bijective A a b hab hA


end

section

private theorem relative_connecting_zero_injective_of_simplyConnected
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (A : Set X) :
    Function.Injective (integralRelativeConnecting 0 A) := by
  let _ := integralSingularHomology_one_subsingleton (X := X)
  intro c d h
  apply sub_eq_zero.mp
  have hz : integralRelativeConnecting 0 A (c - d) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨a, ha⟩ := (integralRelative_exact_relative 0 A (c - d)).mp hz
  have ha0 : a = 0 := Subsingleton.elim _ _
  rw [ha0, map_zero] at ha
  exact ha.symm

theorem exists_unique_relative_pair_cap_bijective
    {X : Type u} [TopologicalSpace X] [T1Space X] [SimplyConnectedSpace X]
    (x y : X) (hxy : x ≠ y) :
    ∃! c : integralRelativeHomology 1 ({x, y} : Set X),
      integralRelativeConnecting 0 ({x, y} : Set X) c =
        integralZeroChainClass (integralVertexChain (⟨y, by simp⟩ : ({x, y} : Set X))) -
          integralZeroChainClass (integralVertexChain (⟨x, by simp⟩ : ({x, y} : Set X))) ∧
      Function.Bijective (fun α : integralRelativeCohomology 1 ({x, y} : Set X) =>
        integralRelativeCohomologyCapToAbsolute ({x, y} : Set X) 1 0 α c) := by
  obtain ⟨c, hc, hcap⟩ := exists_pair_relative_cap_bijective x y hxy
  refine ⟨c, ⟨hc, hcap⟩, ?_⟩
  intro d hd
  exact relative_connecting_zero_injective_of_simplyConnected ({x, y} : Set X) (hd.1.trans hc.symm)


end

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoPointCapDuality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RadialCohomology.lean ======
section


universe v

namespace DifferentialGeometry.Topology

open Set Metric

theorem exists_integralRelativeCohomologyMap_sphere_puncture_bijective
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ∃ h : MapsTo (ContinuousMap.id E) (sphere (0 : E) 1) ({0}ᶜ : Set E),
      Function.Bijective (integralRelativeCohomologyMap n (ContinuousMap.id E) h) := by
  have hf : MapsTo (ContinuousMap.id E) (sphere (0 : E) 1) ({0}ᶜ : Set E) := by
    intro x hx
    change x ∉ ({0} : Set E)
    intro h
    have he : x = 0 := mem_singleton_iff.mp h
    subst x
    simp at hx
  let e := (puncturedSpaceSphereHomotopyEquiv E).symm
  have he : singularPairRestriction (ContinuousMap.id E) hf = e.toFun := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact (puncturedSpaceSphereHomotopyEquiv_inv_apply E x).symm
  refine ⟨hf, ?_⟩
  · apply integralRelativeCohomologyMap_bijective_of_absolute_and_subspace
    · intro k
      rw [integralSingularCohomologyMap_id]
      exact Function.bijective_id
    · intro k
      rw [he]
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv e k

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RadialCohomology.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OneDimensionalLocalCapDuality.lean ======
section


universe u

namespace DifferentialGeometry.Topology

open Set Metric

theorem exists_integralLocalHomology_cap_bijective_of_finrank_one
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : Module.finrank ℝ E = 1) :
    ∃ c : integralRelativeHomology 1 ({0}ᶜ : Set E),
      Function.Bijective (fun α : integralRelativeCohomology 1 ({0}ᶜ : Set E) =>
        integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) 1 0 α c) := by
  let v := unitSpherePointOfFinrankPos (E := E) (by omega)
  have hS : sphere (0 : E) 1 = ({-(v : E), (v : E)} : Set E) := by
    ext x
    constructor
    · intro hx
      rcases oneDimUnitSphere_eq_or_antipode hd v ⟨x, hx⟩ with h | h
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (congrArg Subtype.val h))
      · exact mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h))
    · intro hx
      rcases mem_insert_iff.mp hx with h | h
      · rw [h, mem_sphere_zero_iff_norm, norm_neg]
        exact norm_eq_of_mem_sphere v
      · rw [mem_singleton_iff.mp h]
        exact v.property
  have hcomparison := exists_integralRelativeCohomologyMap_sphere_puncture_bijective E 1
  rw [hS] at hcomparison
  obtain ⟨h, hcoh⟩ := hcomparison
  obtain ⟨c, ⟨_, hcap⟩, _⟩ := exists_unique_relative_pair_cap_bijective
    (-(v : E)) (v : E) (fun h => unitSphere_ne_antipode v (Subtype.ext h.symm))
  refine ⟨integralRelativeHomologyMap 1 (ContinuousMap.id E) h c, ?_⟩
  exact integralRelativeCohomologyCapToAbsolute_bijective_map 1 0 (ContinuousMap.id E) h
    (by rw [integralSingularHomologyMap_id]; exact Function.bijective_id) hcoh c hcap

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OneDimensionalLocalCapDuality.lean ======
