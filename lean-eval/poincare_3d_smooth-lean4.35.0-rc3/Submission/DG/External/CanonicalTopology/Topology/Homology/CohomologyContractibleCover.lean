-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ConnectedZeroCohomology.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCohomologyVanishing.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CohomologyContractibleCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.CapHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.PathChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.ZeroAugmentation
import Submission.DG.External.CanonicalTopology.Topology.Homology.CohomologyVanishing
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeCochains
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainExcision

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ConnectedZeroCohomology.lean ======
section


noncomputable section

open CategoryTheory AlgebraicTopology

universe u

namespace DifferentialGeometry.Topology

private theorem integralSingularCocycle_zero_eq_smul_augmentation
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (a : X)
    (φ : integralSingularCochain 0 X) (hφ : integralSingularCoboundary X 0 1 φ = 0) :
    φ = (φ (integralVertexChain a)).down •
      ((ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
        integralSingularAugmentation) := by
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  have h := LinearMap.congr_fun hφ
    (integralPathChain (PathConnectedSpace.somePath a (TopCat.toSSetObj₀Equiv σ)))
  change φ ((integralSingularChains X).d 1 0
    (integralPathChain (PathConnectedSpace.somePath a (TopCat.toSSetObj₀Equiv σ)))) = 0 at h
  rw [integralPathChain_boundary, map_sub, sub_eq_zero] at h
  have hv : φ (integralSimplexChain 0 σ) = φ (integralVertexChain a) := by
    simpa only [integralVertexChain, Equiv.symm_apply_apply] using h
  change φ (integralSimplexChain 0 σ) =
    (φ (integralVertexChain a)).down • ULift.up
      (integralSingularAugmentation (integralSimplexChain 0 σ))
  rw [integralSingularAugmentation_simplex, hv]
  apply ULift.down_injective
  simp

private theorem integralSingularCohomologyClass_zero_eq_smul_unit
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (a : X)
    (φ : LinearMap.ker ((integralSingularCochains X).sc 0).g.hom) :
    moduleHomologyClass ((integralSingularCochains X).sc 0) φ =
      ((show integralSingularCochain 0 X from φ.val) (integralVertexChain a)).down •
        integralSingularCohomologyUnit X := by
  let ψ : integralSingularCochain 0 X := φ.val
  symm
  unfold integralSingularCohomologyUnit
  dsimp only
  erw [← map_zsmul]
  congr 1
  apply Subtype.ext
  change (ψ (integralVertexChain a)).down •
    ((ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
      integralSingularAugmentation) = φ.val
  apply (integralSingularCocycle_zero_eq_smul_augmentation a φ.val ?_).symm
  have h := φ.property
  change integralSingularCoboundary X 0 ((ComplexShape.up ℕ).next 0) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem integralSingularCohomologyUnit_smul_surjective
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] :
    Function.Surjective (fun z : ℤ => z • integralSingularCohomologyUnit X) := by
  intro α
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 0) α
  let a : X := Classical.choice inferInstance
  let ψ : integralSingularCochain 0 X := φ.val
  exact ⟨(ψ (integralVertexChain a)).down,
    (integralSingularCohomologyClass_zero_eq_smul_unit a φ).symm⟩

private theorem integralSingularCohomologyUnit_smul_injective
    {X : Type u} [TopologicalSpace X] [Nonempty X] :
    Function.Injective (fun z : ℤ => z • integralSingularCohomologyUnit X) := by
  intro z w h
  let a : X := Classical.choice inferInstance
  let c := integralZeroChainClass (integralVertexChain a)
  have heq := congrArg (fun α => integralSingularCohomologyCapProduct 0 0 α c) h
  erw [map_zsmul, map_zsmul] at heq
  change z • integralSingularCohomologyCapProduct 0 0 (integralSingularCohomologyUnit X) c =
    w • integralSingularCohomologyCapProduct 0 0 (integralSingularCohomologyUnit X) c at heq
  rw [integralSingularCohomologyCapProduct_unit] at heq
  have ha := congrArg integralZeroAugmentation heq
  change integralZeroAugmentation (z • c) = integralZeroAugmentation (w • c) at ha
  rw [map_zsmul, map_zsmul] at ha
  change z • integralZeroAugmentation (integralZeroChainClass (integralVertexChain a)) =
    w • integralZeroAugmentation (integralZeroChainClass (integralVertexChain a)) at ha
  simpa only [integralZeroAugmentation_vertex, smul_eq_mul, mul_one] using ha

private theorem integralSingularCohomologyUnit_span_apply
    (X : Type u) [TopologicalSpace X] (z : ℤ) :
    LinearMap.toSpanSingleton ℤ (integralSingularCohomology 0 X)
      (integralSingularCohomologyUnit X) z = z • integralSingularCohomologyUnit X := by
  change (ModuleCat.isModule (integralSingularCohomology 0 X)).smul z
    (integralSingularCohomologyUnit X) = _
  exact int_smul_eq_zsmul _ z _

def integralSingularCohomologyZeroEquiv
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    integralSingularCohomology 0 X ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℤ (integralSingularCohomology 0 X)
      (integralSingularCohomologyUnit X))
    ⟨by
      intro z w h
      rw [integralSingularCohomologyUnit_span_apply,
        integralSingularCohomologyUnit_span_apply] at h
      exact integralSingularCohomologyUnit_smul_injective h, by
      intro α
      obtain ⟨z, hz⟩ := integralSingularCohomologyUnit_smul_surjective α
      exact ⟨z, (integralSingularCohomologyUnit_span_apply X z).trans hz⟩⟩).symm

theorem integralSingularCohomologyZeroEquiv_symm_apply
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (z : ℤ) :
    (integralSingularCohomologyZeroEquiv X).symm z = z • integralSingularCohomologyUnit X := by
  change LinearMap.toSpanSingleton ℤ (integralSingularCohomology 0 X)
    (integralSingularCohomologyUnit X) z = _
  exact integralSingularCohomologyUnit_span_apply X z

theorem integralSingularCohomologyZeroEquiv_unit
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    integralSingularCohomologyZeroEquiv X (integralSingularCohomologyUnit X) = 1 := by
  apply (integralSingularCohomologyZeroEquiv X).symm.injective
  rw [LinearEquiv.symm_apply_apply, integralSingularCohomologyZeroEquiv_symm_apply, one_smul]

theorem integralSingularCohomologyZeroEquiv_class
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (a : X)
    (φ : LinearMap.ker ((integralSingularCochains X).sc 0).g.hom) :
    integralSingularCohomologyZeroEquiv X
        (moduleHomologyClass ((integralSingularCochains X).sc 0) φ) =
      ((show integralSingularCochain 0 X from φ.val) (integralVertexChain a)).down := by
  rw [integralSingularCohomologyClass_zero_eq_smul_unit a φ, map_zsmul,
    integralSingularCohomologyZeroEquiv_unit]
  simp only [zsmul_eq_mul, mul_one, Int.cast_id]

theorem integralSingularCohomologyZeroEquiv_natural
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : ContinuousMap X Y)
    (α : integralSingularCohomology 0 Y) :
    integralSingularCohomologyZeroEquiv X (integralSingularCohomologyMap 0 f α) =
      integralSingularCohomologyZeroEquiv Y α := by
  obtain ⟨z, rfl⟩ := integralSingularCohomologyUnit_smul_surjective α
  rw [map_zsmul, integralSingularCohomologyMap_unit, map_zsmul, map_zsmul,
    integralSingularCohomologyZeroEquiv_unit, integralSingularCohomologyZeroEquiv_unit]

theorem integralSingularCohomologyCapProduct_zero
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (m : ℕ)
    (α : integralSingularCohomology 0 X) (c : integralSingularHomology (0 + m) X) :
    integralSingularCohomologyCapProduct 0 m α c =
      integralSingularCohomologyZeroEquiv X α •
        (eqToHom (congrArg (fun n => integralSingularHomology n X) (Nat.zero_add m))) c := by
  obtain ⟨z, rfl⟩ := integralSingularCohomologyUnit_smul_surjective α
  erw [map_zsmul]
  change z • integralSingularCohomologyCapProduct 0 m (integralSingularCohomologyUnit X) c = _
  rw [integralSingularCohomologyCapProduct_unit, map_zsmul,
    integralSingularCohomologyZeroEquiv_unit]
  simp only [zsmul_eq_mul, mul_one, Int.cast_id]

theorem integralSingularCohomologyCapProduct_zero_bijective_iff
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (m : ℕ)
    (c : integralSingularHomology (0 + m) X) :
    Function.Bijective (fun α : integralSingularCohomology 0 X =>
      integralSingularCohomologyCapProduct 0 m α c) ↔
      Function.Bijective (fun z : ℤ => z •
        (eqToHom (congrArg (fun n => integralSingularHomology n X) (Nat.zero_add m))) c) := by
  have hu : Function.Bijective (fun z : ℤ => z • integralSingularCohomologyUnit X) :=
    ⟨integralSingularCohomologyUnit_smul_injective, integralSingularCohomologyUnit_smul_surjective⟩
  rw [← Function.Bijective.of_comp_iff
    (fun α : integralSingularCohomology 0 X => integralSingularCohomologyCapProduct 0 m α c) hu]
  have heq : (fun α : integralSingularCohomology 0 X => integralSingularCohomologyCapProduct 0 m α c) ∘
      (fun z : ℤ => z • integralSingularCohomologyUnit X) =
      (fun z : ℤ => z •
        (eqToHom (congrArg (fun n => integralSingularHomology n X) (Nat.zero_add m))) c) := by
    funext z
    dsimp only [Function.comp_apply]
    rw [integralSingularCohomologyCapProduct_zero, map_zsmul,
      integralSingularCohomologyZeroEquiv_unit]
    simp only [zsmul_eq_mul, mul_one, Int.cast_id]
  rw [heq]

theorem integralSingularCohomologyMap_zero_injective_of_pathConnectedSpace
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [Nonempty Y] (f : ContinuousMap Y X) :
    Function.Injective (integralSingularCohomologyMap 0 f) := by
  let g : ContinuousMap X Y := ContinuousMap.const X (Classical.choice inferInstance)
  have hcomp : (integralSingularCohomologyMap 0 g).comp
      (integralSingularCohomologyMap 0 f) = LinearMap.id := by
    rw [← integralSingularCohomologyMap_comp]
    ext α
    apply (integralSingularCohomologyZeroEquiv X).injective
    exact integralSingularCohomologyZeroEquiv_natural (f.comp g) α
  intro α β h
  have hh := congrArg (integralSingularCohomologyMap 0 g) h
  change ((integralSingularCohomologyMap 0 g).comp
    (integralSingularCohomologyMap 0 f)) α =
      ((integralSingularCohomologyMap 0 g).comp (integralSingularCohomologyMap 0 f)) β at hh
  simpa only [hcomp, LinearMap.id_apply] using hh

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ConnectedZeroCohomology.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCohomologyVanishing.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeCohomologyConnecting_bijective
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularCohomology n X)]
    [Subsingleton (integralSingularCohomology (n + 1) X)] :
    Function.Bijective (integralRelativeCohomologyConnecting n A) := by
  have hi := integralRelativeCohomology_exact_subspace n A
  have hs := integralRelativeCohomology_exact_relative n A
  have hleft : integralSingularCohomologyMap n (singularSubspaceInclusion A) = 0 := by
    ext α
    rw [Subsingleton.elim α 0, map_zero]
    rfl
  have hright : integralRelativeToAbsoluteCohomology (n + 1) A = 0 := by
    ext α
    exact Subsingleton.elim _ _
  rw [hleft, LinearMap.exact_zero_iff_injective] at hi
  rw [hright, LinearMap.exact_zero_iff_surjective] at hs
  exact ⟨hi, hs⟩

theorem integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) (A : Set X) :
    Function.Bijective (integralRelativeCohomologyConnecting n A) := by
  let _ := integralSingularCohomology_subsingleton_of_contractibleSpace X n hn
  let _ := integralSingularCohomology_subsingleton_of_contractibleSpace X (n + 1)
    (Nat.succ_ne_zero n)
  exact integralRelativeCohomologyConnecting_bijective n A

theorem integralRelativeCohomology_subsingleton_of_contractibleSpace_of_totallyDisconnectedSpace
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X]
    (A : Set X) [TotallyDisconnectedSpace A] (n : ℕ) (hn : 1 < n) :
    Subsingleton (integralRelativeCohomology n A) := by
  have hdegree : n - 1 + 1 = n := by omega
  rw [← hdegree]
  let _ := integralSingularCohomology_subsingleton_of_totallyDisconnectedSpace A (n - 1)
    (by omega)
  have hs := (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
    (n - 1) (by omega) A).surjective
  have hz (α : integralRelativeCohomology (n - 1 + 1) A) : α = 0 := by
    obtain ⟨β, rfl⟩ := hs α
    rw [Subsingleton.elim β 0, map_zero]
  exact ⟨fun α β => (hz α).trans (hz β).symm⟩

open CategoryTheory CategoryTheory.Limits in
theorem integralRelativeToAbsoluteCohomology_zero_injective
    {X : Type u} [TopologicalSpace X] (A : Set X) :
    Function.Injective (integralRelativeToAbsoluteCohomology 0 A) := by
  let _ : Mono ((integralRelativeCochainInclusion A).f 0) := by
    change Mono ((HomologicalComplex.eval (ModuleCat.{u} ℤ) (.up ℕ) 0).map
      (kernel.ι (integralSingularCochainMap (singularSubspaceInclusion A))))
    infer_instance
  have h := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
    (integralRelativeCochainInclusion A) 0 (by intro i; simp)
  exact (ModuleCat.mono_iff_injective _).mp h

theorem integralRelativeCohomology_zero_subsingleton_of_pathConnectedSpace
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (A : Set X) (hA : A.Nonempty) : Subsingleton (integralRelativeCohomology 0 A) := by
  let _ : Nonempty A := hA.to_subtype
  have hi := integralRelativeToAbsoluteCohomology_zero_injective A
  have hj := integralSingularCohomologyMap_zero_injective_of_pathConnectedSpace
    (singularSubspaceInclusion A)
  have hz (α : integralRelativeCohomology 0 A) : α = 0 := by
    apply hi
    apply hj
    rw [map_zero, map_zero]
    exact (integralRelativeCohomology_exact_absolute 0 A
      (integralRelativeToAbsoluteCohomology 0 A α)).mpr ⟨α, rfl⟩
  exact ⟨fun α β => (hz α).trans (hz β).symm⟩

theorem integralRelativeToAbsoluteCohomology_bijective
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularCohomology n A)]
    [Subsingleton (integralSingularCohomology (n + 1) A)] :
    Function.Bijective (integralRelativeToAbsoluteCohomology (n + 1) A) := by
  have hi := integralRelativeCohomology_exact_relative n A
  have hs := integralRelativeCohomology_exact_absolute (n + 1) A
  have hleft : integralRelativeCohomologyConnecting n A = 0 := by
    ext α
    rw [Subsingleton.elim α 0, map_zero]
    rfl
  have hright : integralSingularCohomologyMap (n + 1) (singularSubspaceInclusion A) = 0 := by
    ext α
    exact Subsingleton.elim _ _
  rw [hleft, LinearMap.exact_zero_iff_injective] at hi
  rw [hright, LinearMap.exact_zero_iff_surjective] at hs
  exact ⟨hi, hs⟩

theorem integralRelativeToAbsoluteCohomology_bijective_of_contractibleSpace
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X) [ContractibleSpace A] :
    Function.Bijective (integralRelativeToAbsoluteCohomology (n + 1) A) := by
  cases n with
  | zero =>
    let _ := integralSingularCohomology_subsingleton_of_contractibleSpace A 1 (by decide)
    have hi := integralRelativeCohomology_exact_relative 0 A
    have hs := integralRelativeCohomology_exact_absolute 1 A
    have hleft : integralRelativeCohomologyConnecting 0 A = 0 := by
      ext α
      let z := integralSingularCohomologyZeroEquiv A α
      have hpre : integralSingularCohomologyMap 0 (singularSubspaceInclusion A)
          (z • integralSingularCohomologyUnit X) = α := by
        rw [map_zsmul, integralSingularCohomologyMap_unit,
          ← integralSingularCohomologyZeroEquiv_symm_apply]
        exact (integralSingularCohomologyZeroEquiv A).symm_apply_apply α
      exact (integralRelativeCohomology_exact_subspace 0 A α).mpr ⟨_, hpre⟩
    have hright : integralSingularCohomologyMap 1 (singularSubspaceInclusion A) = 0 := by
      ext α
      exact Subsingleton.elim _ _
    rw [hleft, LinearMap.exact_zero_iff_injective] at hi
    rw [hright, LinearMap.exact_zero_iff_surjective] at hs
    exact ⟨hi, hs⟩
  | succ n =>
    let _ := integralSingularCohomology_subsingleton_of_contractibleSpace A (n + 1)
      (Nat.succ_ne_zero n)
    let _ := integralSingularCohomology_subsingleton_of_contractibleSpace A (n + 2)
      (by omega)
    exact integralRelativeToAbsoluteCohomology_bijective (n + 1) A

theorem integralRelativeCohomology_one_subsingleton_of_contractibleSpace_of_pathConnectedSpace
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X]
    (A : Set X) [PathConnectedSpace A] : Subsingleton (integralRelativeCohomology 1 A) := by
  let _ := integralSingularCohomology_subsingleton_of_contractibleSpace X 1 (by decide)
  have hs := integralRelativeCohomology_exact_relative 0 A
  have hright : integralRelativeToAbsoluteCohomology 1 A = 0 := by
    ext α
    exact Subsingleton.elim _ _
  rw [hright, LinearMap.exact_zero_iff_surjective] at hs
  have hz (α : integralRelativeCohomology 1 A) : α = 0 := by
    obtain ⟨β, rfl⟩ := hs α
    let z := integralSingularCohomologyZeroEquiv A β
    have hpre : integralSingularCohomologyMap 0 (singularSubspaceInclusion A)
        (z • integralSingularCohomologyUnit X) = β := by
      rw [map_zsmul, integralSingularCohomologyMap_unit,
        ← integralSingularCohomologyZeroEquiv_symm_apply]
      exact (integralSingularCohomologyZeroEquiv A).symm_apply_apply β
    exact (integralRelativeCohomology_exact_subspace 0 A β).mpr ⟨_, hpre⟩
  exact ⟨fun α β => (hz α).trans (hz β).symm⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCohomologyVanishing.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CohomologyContractibleCover.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

def integralCohomologyContractibleCoverEquiv
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    integralSingularCohomology (n + 2) X ≃ₗ[ℤ]
      integralSingularCohomology (n + 1) (subspaceIntersection A B) :=
  ((LinearEquiv.ofBijective (integralRelativeToAbsoluteCohomology (n + 2) A)
    (integralRelativeToAbsoluteCohomology_bijective_of_contractibleSpace (n + 1) A)).symm.trans
      (LinearEquiv.ofBijective
        (integralRelativeCohomologyMap (n + 2) (singularSubspaceInclusion B)
          (subspaceIntersection_mapsTo A B))
        (integralRelativeCohomologyMap_openExcision (n + 2) A B hA hB hcover))).trans
          (LinearEquiv.ofBijective
            (integralRelativeCohomologyConnecting (n + 1) (subspaceIntersection A B))
            (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
              (n + 1) (Nat.succ_ne_zero n) (subspaceIntersection A B))).symm

theorem integralCohomologyContractibleCoverEquiv_connecting
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (α : integralRelativeCohomology (n + 2) A) :
    integralRelativeCohomologyConnecting (n + 1) (subspaceIntersection A B)
      (integralCohomologyContractibleCoverEquiv n A B hA hB hcover
        (integralRelativeToAbsoluteCohomology (n + 2) A α)) =
      integralRelativeCohomologyMap (n + 2) (singularSubspaceInclusion B)
        (subspaceIntersection_mapsTo A B) α := by
  let eA := LinearEquiv.ofBijective (integralRelativeToAbsoluteCohomology (n + 2) A)
    (integralRelativeToAbsoluteCohomology_bijective_of_contractibleSpace (n + 1) A)
  let eδ := LinearEquiv.ofBijective
    (integralRelativeCohomologyConnecting (n + 1) (subspaceIntersection A B))
    (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
      (n + 1) (Nat.succ_ne_zero n) (subspaceIntersection A B))
  change eδ (eδ.symm
    (integralRelativeCohomologyMap (n + 2) (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B) (eA.symm (eA α)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

theorem integralCohomologyContractibleCoverEquiv_symm_apply
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (β : integralSingularCohomology (n + 1) (subspaceIntersection A B)) :
    (integralCohomologyContractibleCoverEquiv n A B hA hB hcover).symm β =
      integralRelativeToAbsoluteCohomology (n + 2) A
        ((LinearEquiv.ofBijective
          (integralRelativeCohomologyMap (n + 2) (singularSubspaceInclusion B)
            (subspaceIntersection_mapsTo A B))
          (integralRelativeCohomologyMap_openExcision (n + 2) A B hA hB hcover)).symm
            (integralRelativeCohomologyConnecting (n + 1) (subspaceIntersection A B) β)) := by
  rfl

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CohomologyContractibleCover.lean ======
