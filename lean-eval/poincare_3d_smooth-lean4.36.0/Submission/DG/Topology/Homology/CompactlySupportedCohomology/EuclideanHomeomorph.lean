-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Algebra/Module/Pairing.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CapContractibleCover.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanLocalCohomologyVanishing.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereCapDuality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanLocalCapDuality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/NormedLocalCapDuality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanCompactHomology.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactlySupportedCohomology/Euclidean.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/EuclideanHomeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Conv
import Submission.DG.External.CanonicalTopology.Topology.Homology.CohomologyContractibleCover
import Submission.DG.External.CanonicalTopology.Topology.Homology.ContractiblePair
import Submission.DG.External.CanonicalTopology.Topology.Homology.OneDimensionalLocalCapDuality
import Submission.DG.External.CanonicalTopology.Topology.Homology.ZeroAugmentation
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereCohomologyVanishing
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalStarConvex
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereRank
import Submission.DG.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sets.Compacts
import Submission.DG.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.CapNaturality
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.Homeomorph
import Submission.DG.Topology.Homology.CompactHomologyOpenEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Algebra/Module/Pairing.lean ======
section


universe v w

namespace DifferentialGeometry

theorem additive_pairing_bijective_at_generator
    {A : Type v} {C : Type w} [AddCommGroup C] (B : A → C →+ ℤ)
    (e : C ≃+ ℤ) (c : C) (hc : Function.Bijective (fun α => B α c)) :
    Function.Bijective (fun α => B α (e.symm 1)) := by
  have hec : c = e c • e.symm 1 := by
    apply e.injective
    rw [map_zsmul, e.apply_symm_apply]
    simp only [zsmul_eq_mul, mul_one, Int.cast_id]
  have hpair (α : A) : B α c = e c * B α (e.symm 1) := by
    conv_lhs => rw [hec]
    rw [map_zsmul]
    rfl
  obtain ⟨α, hα⟩ := hc.surjective 1
  have hu : IsUnit (e c) := IsUnit.of_mul_eq_one (B α (e.symm 1))
    ((hpair α).symm.trans hα)
  have hm := IsUnit.isUnit_iff_mulLeft_bijective.mp hu
  apply (Function.Bijective.of_comp_iff' hm (fun β => B β (e.symm 1))).mp
  have hfun : (e c * ·) ∘ (fun β => B β (e.symm 1)) = (fun β => B β c) := by
    funext β
    exact (hpair β).symm
  rw [hfun]
  exact hc

theorem additive_pairing_bijective_iff_isUnit
    {A : Type v} {C : Type w} [AddCommGroup C] (B : A → C →+ ℤ)
    (e : C ≃+ ℤ) (h : Function.Bijective (fun α => B α (e.symm 1))) (c : C) :
    Function.Bijective (fun α => B α c) ↔ IsUnit (e c) := by
  have hec : c = e c • e.symm 1 := by
    apply e.injective
    rw [map_zsmul, e.apply_symm_apply]
    simp only [zsmul_eq_mul, mul_one, Int.cast_id]
  have hfun : (fun α => B α c) = (e c * ·) ∘ (fun α => B α (e.symm 1)) := by
    funext α
    conv_lhs => rw [hec]
    rw [map_zsmul]
    rfl
  rw [hfun]
  exact (Function.Bijective.of_comp_iff (e c * ·) h).trans
    IsUnit.isUnit_iff_mulLeft_bijective.symm

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Algebra/Module/Pairing.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CapContractibleCover.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

theorem integralSingularCohomologyCapProduct_zero_contractibleCover
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (α : integralSingularCohomology (n + 2) X)
    (c : integralSingularHomology (n + 2) X) :
    integralSingularCohomologyCapProduct (n + 2) 0 α c =
      integralSingularHomologyMap 0 (singularSubspaceInclusion B)
        (integralSingularHomologyMap 0 (singularSubspaceInclusion (subspaceIntersection A B))
          (integralSingularCohomologyCapProduct (n + 1) 0
            (integralCohomologyContractibleCoverEquiv n A B hA hB hcover α)
            (integralHomologyContractibleCoverEquiv n A B hA hB hcover c))) := by
  let eA := LinearEquiv.ofBijective (integralRelativeToAbsoluteCohomology (n + 2) A)
    (integralRelativeToAbsoluteCohomology_bijective_of_contractibleSpace (n + 1) A)
  let eB := (integralRelativeOpenExcisionIso (n + 2) A B hA hB hcover).toLinearEquiv
  let a := eA.symm α
  let b := eB.symm (integralAbsoluteToRelative (n + 2) A c)
  have ha : integralRelativeToAbsoluteCohomology (n + 2) A a = α :=
    eA.apply_symm_apply α
  have hb : integralRelativeHomologyMap (n + 2) (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B) b = integralAbsoluteToRelative (n + 2) A c :=
    eB.apply_symm_apply _
  have he : integralRelativeCohomologyMap (n + 2) (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B) a =
      integralRelativeCohomologyConnecting (n + 1) (subspaceIntersection A B)
        (integralCohomologyContractibleCoverEquiv n A B hA hB hcover α) := by
    rw [← ha]
    exact (integralCohomologyContractibleCoverEquiv_connecting n A B hA hB hcover a).symm
  have hc : integralHomologyContractibleCoverEquiv n A B hA hB hcover c =
      integralRelativeConnecting (n + 1) (subspaceIntersection A B) b := rfl
  calc
    integralSingularCohomologyCapProduct (n + 2) 0 α c =
        integralRelativeCohomologyCapToAbsolute A (n + 2) 0 a
          (integralAbsoluteToRelative (n + 2) A c) := by
      rw [integralRelativeCohomologyCapToAbsolute_absoluteToRelative, ha]
    _ = integralSingularHomologyMap 0 (singularSubspaceInclusion B)
        (integralRelativeCohomologyCapToAbsolute (subspaceIntersection A B) (n + 2) 0
          (integralRelativeCohomologyMap (n + 2) (singularSubspaceInclusion B)
            (subspaceIntersection_mapsTo A B) a) b) := by
      rw [integralRelativeCohomologyCapToAbsolute_natural, hb]
    _ = _ := by
      rw [he, hc]
      congr 1
      have h := integralRelativeCohomologyCapToAbsolute_connecting (subspaceIntersection A B)
        (n + 1) 0 (integralCohomologyContractibleCoverEquiv n A B hA hB hcover α) b
      exact h


theorem integralZeroAugmentation_cap_contractibleCover
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (α : integralSingularCohomology (n + 2) X)
    (c : integralSingularHomology (n + 2) X) :
    integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 2) 0 α c) =
      integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0
        (integralCohomologyContractibleCoverEquiv n A B hA hB hcover α)
        (integralHomologyContractibleCoverEquiv n A B hA hB hcover c)) := by
  rw [integralSingularCohomologyCapProduct_zero_contractibleCover n A B hA hB hcover]
  calc
    _ = integralZeroAugmentation
        (integralSingularHomologyMap 0 (singularSubspaceInclusion (subspaceIntersection A B))
          (integralSingularCohomologyCapProduct (n + 1) 0
            (integralCohomologyContractibleCoverEquiv n A B hA hB hcover α)
            (integralHomologyContractibleCoverEquiv n A B hA hB hcover c))) :=
      LinearMap.congr_fun (integralZeroAugmentation_natural (singularSubspaceInclusion B)) _
    _ = _ := LinearMap.congr_fun
      (integralZeroAugmentation_natural (singularSubspaceInclusion (subspaceIntersection A B))) _

theorem integralZeroAugmentation_cap_bijective_contractibleCover_iff
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (c : integralSingularHomology (n + 2) X) :
    Function.Bijective (fun α : integralSingularCohomology (n + 2) X =>
      integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 2) 0 α c)) ↔
      Function.Bijective (fun β : integralSingularCohomology (n + 1) (subspaceIntersection A B) =>
        integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0 β
          (integralHomologyContractibleCoverEquiv n A B hA hB hcover c))) := by
  let e := integralCohomologyContractibleCoverEquiv n A B hA hB hcover
  let f := fun β : integralSingularCohomology (n + 1) (subspaceIntersection A B) =>
    integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0 β
      (integralHomologyContractibleCoverEquiv n A B hA hB hcover c))
  have heq : (fun α : integralSingularCohomology (n + 2) X =>
      integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 2) 0 α c)) = f ∘ e :=
    funext fun α => integralZeroAugmentation_cap_contractibleCover n A B hA hB hcover α c
  rw [heq]
  exact Function.Bijective.of_comp_iff f e.bijective


end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CapContractibleCover.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanLocalCohomologyVanishing.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

open CategoryTheory Metric Module Set

theorem integralEuclideanRelativeCohomology_subsingleton
    (n k : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 2) (hk : k ≠ n + 2) :
    Subsingleton (integralRelativeCohomology k ({0}ᶜ : Set E)) := by
  let _ := puncturedSpace_pathConnected_of_finrank E (by omega)
  cases k with
  | zero =>
      exact integralRelativeCohomology_zero_subsingleton_of_pathConnectedSpace
        ({0}ᶜ : Set E) (nonempty_coe_sort.mp inferInstance)
  | succ k =>
      cases k with
      | zero =>
          exact integralRelativeCohomology_one_subsingleton_of_contractibleSpace_of_pathConnectedSpace
            ({0}ᶜ : Set E)
      | succ k =>
          let _ := integralSphereCohomology_subsingleton (n + 1) (k + 1) E hd (by omega) (by omega)
          let e := puncturedSpaceSphereHomotopyEquiv E
          have hs :=
            (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
              (k + 1) (by omega) ({0}ᶜ : Set E)).surjective.comp
                (integralSingularCohomologyMap_bijective_of_homotopyEquiv e (k + 1)).surjective
          have hz (α : integralRelativeCohomology (k + 2) ({0}ᶜ : Set E)) : α = 0 := by
            obtain ⟨β, rfl⟩ := hs α
            change integralRelativeCohomologyConnecting (k + 1) ({0}ᶜ : Set E)
              (integralSingularCohomologyMap (k + 1) e.toFun β) = 0
            rw [Subsingleton.elim β 0, map_zero, map_zero]
          exact ⟨fun α β => (hz α).trans (hz β).symm⟩

theorem integralBoundedStarConvexRelativeCohomology_subsingleton
    (n k : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 2) (hk : k ≠ n + 2)
    {K : Set E} (h0 : (0 : E) ∈ K) (hs : StarConvex ℝ 0 K) (hK : Bornology.IsBounded K) :
    Subsingleton (integralRelativeCohomology k Kᶜ) := by
  let _ := integralEuclideanRelativeCohomology_subsingleton n k E hd hk
  let hf : MapsTo (ContinuousMap.id E) Kᶜ ({0}ᶜ : Set E) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr h0)
  have hcoh : Function.Bijective (integralRelativeCohomologyMap k (ContinuousMap.id E) hf) :=
    integralRelativeCohomologyMap_boundedStarConvex_bijective k h0 hs hK
  have hz (α : integralRelativeCohomology k Kᶜ) : α = 0 := by
    obtain ⟨β, rfl⟩ := hcoh.surjective α
    rw [Subsingleton.elim β 0, map_zero]
  exact ⟨fun α β => (hz α).trans (hz β).symm⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanLocalCohomologyVanishing.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereCapDuality.lean ======
section


universe u v w

noncomputable section

namespace DifferentialGeometry.Topology

open Set Metric

private theorem exists_local_cap_bijective_of_homeomorph_finrank_one
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : Module.finrank ℝ E = 1)
    {Y : Type u} [TopologicalSpace Y] (e : E ≃ₜ Y) :
    ∃ c : integralRelativeHomology 1 ({e 0}ᶜ : Set Y),
      Function.Bijective (fun α : integralRelativeCohomology 1 ({e 0}ᶜ : Set Y) =>
        integralRelativeCohomologyCapToAbsolute ({e 0}ᶜ : Set Y) 1 0 α c) := by
  let _ := e.symm.contractibleSpace
  let f : ContinuousMap E Y := ⟨e, e.continuous⟩
  have hf : MapsTo f ({0}ᶜ : Set E) ({e 0}ᶜ : Set Y) :=
    fun _ hx => e.injective.ne hx
  let h := e.subtype (p := fun x : E => x ∈ ({0}ᶜ : Set E))
    (q := fun y : Y => y ∈ ({e 0}ᶜ : Set Y))
    (fun x => e.injective.ne_iff.symm)
  have hcoh : Function.Bijective (integralRelativeCohomologyMap 1 f hf) := by
    apply integralRelativeCohomologyMap_bijective_of_absolute_and_subspace
    · intro n
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv e.toHomotopyEquiv n
    · intro n
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv h.toHomotopyEquiv n
  obtain ⟨c, hc⟩ := exists_integralLocalHomology_cap_bijective_of_finrank_one E hd
  refine ⟨integralRelativeHomologyMap 1 f hf c, ?_⟩
  exact integralRelativeCohomologyCapToAbsolute_bijective_map 1 0 f hf
    (integralSingularHomologyZeroMapEquiv f).bijective hcoh c hc

end DifferentialGeometry.Topology

end

noncomputable section

namespace DifferentialGeometry.Topology

open Set Metric

private theorem exists_circle_cap_bijective
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 2) :
    ∃ c : integralSingularHomology 1 (sphere (0 : E) 1),
      Function.Bijective (fun α : integralSingularCohomology 1 (sphere (0 : E) 1) =>
        integralSingularCohomologyCapProduct 1 0 α c) := by
  let v := unitSpherePointOfFinrankPos (E := E) (by omega)
  let _ := unitSphere_pathConnected_of_finrank (E := E) (by omega)
  let _ := spherePuncture_contractible v
  let _ := spherePuncture_contractible (-v)
  let A : Set (sphere (0 : E) 1) := {v}ᶜ
  let B : Set (sphere (0 : E) 1) := {-v}ᶜ
  let I := subspaceIntersection A B
  let V := (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ
  let e : V ≃ₜ B := (spherePunctureHomeomorph (-v)).symm
  have he0 : e 0 = (⟨v, unitSphere_ne_antipode v⟩ : B) := by
    apply (spherePunctureHomeomorph (-v)).injective
    change spherePunctureHomeomorph (-v)
      ((spherePunctureHomeomorph (-v)).symm 0) = _
    rw [(spherePunctureHomeomorph (-v)).apply_symm_apply]
    exact (stereographic_neg_apply v).symm
  have heI : ({e 0}ᶜ : Set B) = I := by
    ext y
    change (y ≠ e 0) ↔ (y.val ≠ v)
    rw [he0]
    exact not_congr Subtype.ext_iff
  have hex := exists_local_cap_bijective_of_homeomorph_finrank_one
    (unitSpherePoleHyperplane_finrank 1 hd (-v)) e
  rw [heI] at hex
  obtain ⟨d, hdCap⟩ := hex
  let dA := integralRelativeHomologyMap 1 (singularSubspaceInclusion B)
    (subspaceIntersection_mapsTo A B) d
  have hdA : Function.Bijective (fun α : integralRelativeCohomology 1 A =>
      integralRelativeCohomologyCapToAbsolute A 1 0 α dA) :=
    integralRelativeCohomologyCapToAbsolute_bijective_map 1 0
      (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)
      (integralSingularHomologyZeroMapEquiv (singularSubspaceInclusion B)).bijective
      (integralRelativeCohomologyMap_openExcision 1 A B
        isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)) d hdCap
  let eH := (integralAbsoluteToRelativeOneIsoOfContractible A).toLinearEquiv
  let c := eH.symm dA
  have hc : integralAbsoluteToRelative 1 A c = dA := eH.apply_symm_apply dA
  let g := fun α : integralSingularCohomology 1 (sphere (0 : E) 1) =>
    integralSingularCohomologyCapProduct 1 0 α c
  have heq : (fun α : integralRelativeCohomology 1 A =>
      integralRelativeCohomologyCapToAbsolute A 1 0 α dA) =
      g ∘ integralRelativeToAbsoluteCohomology 1 A := by
    funext α
    rw [← hc, integralRelativeCohomologyCapToAbsolute_absoluteToRelative]
    rfl
  rw [heq] at hdA
  exact ⟨c, (Function.Bijective.of_comp_iff g
    (integralRelativeToAbsoluteCohomology_bijective_of_contractibleSpace 0 A)).mp hdA⟩

end DifferentialGeometry.Topology

end

noncomputable section

namespace DifferentialGeometry.Topology

open Set Metric

private theorem integralZeroAugmentation_cap_bijective_homotopyEquiv_symm
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) (c : integralSingularHomology n Y)
    (hc : Function.Bijective (fun α : integralSingularCohomology n Y =>
      integralZeroAugmentation (integralSingularCohomologyCapProduct n 0 α c))) :
    Function.Bijective (fun α : integralSingularCohomology n X =>
      integralZeroAugmentation (integralSingularCohomologyCapProduct n 0 α
        ((integralSingularHomologyHomotopyEquiv n e).symm c))) := by
  let x := (integralSingularHomologyHomotopyEquiv n e).symm c
  have hx : integralSingularHomologyMap n e.toFun x = c :=
    (integralSingularHomologyHomotopyEquiv n e).apply_symm_apply c
  let f := fun α : integralSingularCohomology n X =>
    integralZeroAugmentation (integralSingularCohomologyCapProduct n 0 α x)
  have heq : f ∘ integralSingularCohomologyMap n e.toFun =
      fun β : integralSingularCohomology n Y =>
        integralZeroAugmentation (integralSingularCohomologyCapProduct n 0 β c) := by
    funext β
    change integralZeroAugmentation (integralSingularCohomologyCapProduct n 0
      (integralSingularCohomologyMap n e.toFun β) x) = _
    calc
      _ = integralZeroAugmentation (integralSingularHomologyMap 0 e.toFun
          (integralSingularCohomologyCapProduct n 0
            (integralSingularCohomologyMap n e.toFun β) x)) :=
        (LinearMap.congr_fun (integralZeroAugmentation_natural e.toFun) _).symm
      _ = _ := by
        rw [integralSingularCohomologyCapProduct_natural]
        change integralZeroAugmentation (integralSingularCohomologyCapProduct n 0 β
          (integralSingularHomologyMap n e.toFun x)) = _
        rw [hx]
  apply (Function.Bijective.of_comp_iff f
    (integralSingularCohomologyMap_bijective_of_homotopyEquiv e n)).mp
  change Function.Bijective (f ∘ integralSingularCohomologyMap n e.toFun)
  rw [heq]
  exact hc

private theorem exists_sphere_cap_pairing_bijective
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2) :
    ∃ c : integralSingularHomology (n + 1) (sphere (0 : E) 1),
      Function.Bijective (fun α : integralSingularCohomology (n + 1) (sphere (0 : E) 1) =>
        integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0 α c)) := by
  induction n generalizing E with
  | zero =>
      let _ := unitSphere_pathConnected_of_finrank (E := E) (by omega)
      obtain ⟨c, hc⟩ := exists_circle_cap_bijective E hd
      exact ⟨c, integralConnectedZeroAugmentationEquiv.bijective.comp hc⟩
  | succ n ih =>
      let v := unitSpherePointOfFinrankPos (E := E) (by omega)
      let _ := spherePuncture_contractible v
      let _ := spherePuncture_contractible (-v)
      let V := (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ
      obtain ⟨d, hdCap⟩ := ih V (unitSpherePoleHyperplane_finrank (n + 2) (by omega) (-v))
      let e := spherePoleIntersectionHomotopyEquiv v
      let x := (integralSingularHomologyHomotopyEquiv (n + 1) e).symm d
      have hx := integralZeroAugmentation_cap_bijective_homotopyEquiv_symm (n + 1) e d hdCap
      let h := integralHomologyContractibleCoverEquiv n {v}ᶜ {-v}ᶜ
        isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)
      let c := h.symm x
      refine ⟨c, (integralZeroAugmentation_cap_bijective_contractibleCover_iff n {v}ᶜ {-v}ᶜ
        isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v) c).mpr ?_⟩
      change Function.Bijective (fun β => integralZeroAugmentation
        (integralSingularCohomologyCapProduct (n + 1) 0 β (h c)))
      have hc : h c = x := h.apply_symm_apply x
      rw [hc]
      exact hx

end DifferentialGeometry.Topology

end

noncomputable section

namespace DifferentialGeometry.Topology

private theorem cap_bijective_at_sphere_generator
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2) :
    Function.Bijective (fun α : integralSingularCohomology (n + 1) (Metric.sphere (0 : E) 1) =>
      integralSingularCohomologyCapProduct (n + 1) 0 α
        ((integralSphereTopHomologyEquiv n E hd).symm 1)) := by
  let _ := unitSphere_pathConnected_of_finrank (E := E) (by omega)
  obtain ⟨c, hc⟩ := exists_sphere_cap_pairing_bijective n E hd
  let B := fun α : integralSingularCohomology (n + 1) (Metric.sphere (0 : E) 1) =>
    integralZeroAugmentation.toAddMonoidHom.comp
      ((integralSingularCohomologyCapProduct (n + 1) 0 α).toAddMonoidHom)
  have h := additive_pairing_bijective_at_generator B
    (integralSphereTopHomologyEquiv n E hd).toAddEquiv c hc
  exact (Function.Bijective.of_comp_iff' integralConnectedZeroAugmentationEquiv.bijective _).mp h

end DifferentialGeometry.Topology

end

noncomputable section

namespace DifferentialGeometry.Topology

theorem integralSingularCohomologyCapProduct_sphere_bijective_iff
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2)
    (c : integralSingularHomology (n + 1) (Metric.sphere (0 : E) 1)) :
    Function.Bijective (fun α : integralSingularCohomology (n + 1) (Metric.sphere (0 : E) 1) =>
      integralSingularCohomologyCapProduct (n + 1) 0 α c) ↔
        integralSphereTopHomologyEquiv n E hd c = 1 ∨
          integralSphereTopHomologyEquiv n E hd c = -1 := by
  let _ := unitSphere_pathConnected_of_finrank (E := E) (by omega)
  let B := fun α : integralSingularCohomology (n + 1) (Metric.sphere (0 : E) 1) =>
    integralZeroAugmentation.toAddMonoidHom.comp
      ((integralSingularCohomologyCapProduct (n + 1) 0 α).toAddMonoidHom)
  have hb : Function.Bijective (fun α => B α ((integralSphereTopHomologyEquiv n E hd).symm 1)) :=
    integralConnectedZeroAugmentationEquiv.bijective.comp
      (cap_bijective_at_sphere_generator n E hd)
  have h := additive_pairing_bijective_iff_isUnit B
    (integralSphereTopHomologyEquiv n E hd).toAddEquiv hb c
  exact (Function.Bijective.of_comp_iff' integralConnectedZeroAugmentationEquiv.bijective
    (fun α => integralSingularCohomologyCapProduct (n + 1) 0 α c)).symm.trans
      (h.trans Int.isUnit_iff)

end DifferentialGeometry.Topology

end

namespace DifferentialGeometry.Topology

theorem integralSphereTopHomologyEquiv_cap_bijective
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2) :
    Function.Bijective (fun α : integralSingularCohomology (n + 1) (Metric.sphere (0 : E) 1) =>
      integralSingularCohomologyCapProduct (n + 1) 0 α
        ((integralSphereTopHomologyEquiv n E hd).symm 1)) :=
  (integralSingularCohomologyCapProduct_sphere_bijective_iff n E hd _).mpr
    (Or.inl ((integralSphereTopHomologyEquiv n E hd).apply_symm_apply 1))

end DifferentialGeometry.Topology

noncomputable section

namespace DifferentialGeometry.Topology

open CategoryTheory Metric Module

theorem integralSphereTopHomologyEquiv_cap_bijective_of_add_eq
    (n k m : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 2) (hkm : k + m = n + 1) :
    Function.Bijective (fun α : integralSingularCohomology k (sphere (0 : E) 1) =>
      integralSingularCohomologyCapProduct k m α
        ((eqToHom (congrArg (fun j => integralSingularHomology j (sphere (0 : E) 1)) hkm.symm))
          ((integralSphereTopHomologyEquiv n E hd).symm 1))) := by
  by_cases hk : k = 0
  · subst k
    have hm : m = n + 1 := by omega
    subst m
    let _ := unitSphere_pathConnected_of_finrank (E := E) (by omega)
    apply (integralSingularCohomologyCapProduct_zero_bijective_iff _ _).mpr
    rw [← ModuleCat.comp_apply, eqToHom_trans]
    let e := integralSphereTopHomologyEquiv n E hd
    change Function.Bijective (fun z : ℤ => z • e.symm 1)
    have heq : (fun z : ℤ => z • e.symm 1) = e.symm := by
      funext z
      apply e.injective
      rw [map_zsmul, e.apply_symm_apply, e.apply_symm_apply]
      simp only [zsmul_eq_mul, mul_one, Int.cast_id]
    rw [heq]
    exact e.symm.bijective
  by_cases hm : m = 0
  · subst m
    have hk : k = n + 1 := by omega
    subst k
    exact integralSphereTopHomologyEquiv_cap_bijective n E hd
  let _ := integralSphereCohomology_subsingleton (n + 1) k E hd hk (by omega)
  let _ := integralSphereHomology_subsingleton (n + 1) m E hd hm (by omega)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun β => ⟨0, Subsingleton.elim _ β⟩⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereCapDuality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanLocalCapDuality.lean ======
section


noncomputable section

universe u

namespace DifferentialGeometry.Topology

section

open Set Metric

private theorem integralEuclideanLocalTopZeroEquiv_cap_top_bijective
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2) :
    Function.Bijective (fun α : integralRelativeCohomology (n + 2) ({0}ᶜ : Set E) =>
      integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (n + 2) 0 α
        ((integralEuclideanLocalTopZeroEquiv E n hd).symm 1)) := by
  let _ := unitSphere_pathConnected_of_finrank (E := E) (by omega)
  let A : Set E := {0}ᶜ
  let e := puncturedSpaceSphereHomotopyEquiv E
  let c := (integralEuclideanLocalTopZeroEquiv E n hd).symm 1
  let s := (integralSphereTopHomologyEquiv n E hd).symm 1
  have hc : integralSingularHomologyMap (n + 1) e.toFun
      (integralRelativeConnecting (n + 1) A c) = s := by
    apply (integralSphereTopHomologyEquiv n E hd).injective
    change integralEuclideanLocalTopZeroEquiv E n hd c =
      integralSphereTopHomologyEquiv n E hd s
    rw [(integralEuclideanLocalTopZeroEquiv E n hd).apply_symm_apply,
      (integralSphereTopHomologyEquiv n E hd).apply_symm_apply]
  let f := fun α : integralRelativeCohomology (n + 2) A =>
    integralRelativeCohomologyCapToAbsolute A (n + 2) 0 α c
  let h := integralRelativeCohomologyConnecting (n + 1) A ∘
    integralSingularCohomologyMap (n + 1) e.toFun
  have hh : Function.Bijective h :=
    (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
      (n + 1) (by omega) A).comp
      (integralSingularCohomologyMap_bijective_of_homotopyEquiv e (n + 1))
  have heq : (fun α => integralZeroAugmentation (f α)) ∘ h =
      fun β : integralSingularCohomology (n + 1) (sphere (0 : E) 1) =>
        integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0 β s) := by
    funext β
    have hcap := integralRelativeCohomologyCapToAbsolute_connecting A (n + 1) 0
      (integralSingularCohomologyMap (n + 1) e.toFun β) c
    change f (h β) = integralSingularHomologyMap 0 (singularSubspaceInclusion A)
      (integralSingularCohomologyCapProduct (n + 1) 0
        (integralSingularCohomologyMap (n + 1) e.toFun β)
        (integralRelativeConnecting (n + 1) A c)) at hcap
    change integralZeroAugmentation (f (h β)) = _
    rw [hcap]
    calc
      _ = integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0
          (integralSingularCohomologyMap (n + 1) e.toFun β)
          (integralRelativeConnecting (n + 1) A c)) :=
        LinearMap.congr_fun (integralZeroAugmentation_natural (singularSubspaceInclusion A)) _
      _ = integralZeroAugmentation (integralSingularHomologyMap 0 e.toFun
          (integralSingularCohomologyCapProduct (n + 1) 0
            (integralSingularCohomologyMap (n + 1) e.toFun β)
            (integralRelativeConnecting (n + 1) A c))) :=
        (LinearMap.congr_fun (integralZeroAugmentation_natural e.toFun) _).symm
      _ = _ := by
        rw [integralSingularCohomologyCapProduct_natural]
        change integralZeroAugmentation (integralSingularCohomologyCapProduct (n + 1) 0 β
          (integralSingularHomologyMap (n + 1) e.toFun
            (integralRelativeConnecting (n + 1) A c))) = _
        rw [hc]
  have hb : Function.Bijective ((fun α => integralZeroAugmentation (f α)) ∘ h) := by
    rw [heq]
    exact integralConnectedZeroAugmentationEquiv.bijective.comp
      (integralSphereTopHomologyEquiv_cap_bijective n E hd)
  have hf := (Function.Bijective.of_comp_iff (fun α => integralZeroAugmentation (f α)) hh).mp hb
  exact (Function.Bijective.of_comp_iff' integralConnectedZeroAugmentationEquiv.bijective f).mp hf

end

section

open Set

private theorem integralBoundedStarConvexLocalHomologyIso_cap_top_bijective
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2)
    {K : Set E} (h0 : (0 : E) ∈ K) (hs : StarConvex ℝ 0 K) (hK : Bornology.IsBounded K) :
    Function.Bijective (fun α : integralRelativeCohomology (n + 2) Kᶜ =>
      integralRelativeCohomologyCapToAbsolute Kᶜ (n + 2) 0 α
        ((integralBoundedStarConvexLocalHomologyIso (n + 2) h0 hs hK).toLinearEquiv.symm
          ((integralEuclideanLocalTopZeroEquiv E n hd).symm 1))) := by
  let hf : MapsTo (ContinuousMap.id E) Kᶜ ({0}ᶜ : Set E) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr h0)
  have hcoh : Function.Bijective
      (integralRelativeCohomologyMap (n + 2) (ContinuousMap.id E) hf) :=
    integralRelativeCohomologyMap_boundedStarConvex_bijective (n + 2) h0 hs hK
  let i := (integralBoundedStarConvexLocalHomologyIso (n + 2) h0 hs hK).toLinearEquiv
  let c0 := (integralEuclideanLocalTopZeroEquiv E n hd).symm 1
  let c := i.symm c0
  have hc : integralRelativeHomologyMap (n + 2) (ContinuousMap.id E) hf c = c0 := by
    change i c = c0
    exact i.apply_symm_apply c0
  let f := fun α : integralRelativeCohomology (n + 2) Kᶜ =>
    integralRelativeCohomologyCapToAbsolute Kᶜ (n + 2) 0 α c
  have hcap : f ∘ integralRelativeCohomologyMap (n + 2) (ContinuousMap.id E) hf =
      fun β : integralRelativeCohomology (n + 2) ({0}ᶜ : Set E) =>
        integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (n + 2) 0 β c0 := by
    funext β
    have hn := integralRelativeCohomologyCapToAbsolute_natural (n + 2) 0
      (ContinuousMap.id E) hf β c
    rw [integralSingularHomologyMap_id] at hn
    change f (integralRelativeCohomologyMap (n + 2) (ContinuousMap.id E) hf β) =
      integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (n + 2) 0 β
        (integralRelativeHomologyMap (n + 2) (ContinuousMap.id E) hf c) at hn
    rw [hc] at hn
    exact hn
  apply (Function.Bijective.of_comp_iff f hcoh).mp
  rw [hcap]
  exact integralEuclideanLocalTopZeroEquiv_cap_top_bijective n E hd

end

section

open CategoryTheory Metric Module Set

theorem integralEuclideanLocalTopZeroEquiv_cap_bijective_of_add_eq
    (n k m : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 2) (hkm : k + m = n + 2) :
    Function.Bijective (fun α : integralRelativeCohomology k ({0}ᶜ : Set E) =>
      integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) k m α
        ((eqToHom (congrArg (fun j => integralRelativeHomology j ({0}ᶜ : Set E)) hkm.symm))
          ((integralEuclideanLocalTopZeroEquiv E n hd).symm 1))) := by
  by_cases hm : m = 0
  · subst m
    have hk : k = n + 2 := by omega
    subst k
    exact integralEuclideanLocalTopZeroEquiv_cap_top_bijective n E hd
  let _ := integralEuclideanRelativeCohomology_subsingleton n k E hd (by omega)
  let _ := integralSingularHomology_subsingleton_of_contractible m hm E
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun β => ⟨0, Subsingleton.elim _ β⟩⟩

theorem integralBoundedStarConvexLocalHomologyIso_cap_bijective_of_add_eq
    (n k m : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 2) (hkm : k + m = n + 2)
    {K : Set E} (h0 : (0 : E) ∈ K) (hs : StarConvex ℝ 0 K) (hK : Bornology.IsBounded K) :
    Function.Bijective (fun α : integralRelativeCohomology k Kᶜ =>
      integralRelativeCohomologyCapToAbsolute Kᶜ k m α
        ((eqToHom (congrArg (fun j => integralRelativeHomology j Kᶜ) hkm.symm))
          ((integralBoundedStarConvexLocalHomologyIso (n + 2) h0 hs hK).toLinearEquiv.symm
            ((integralEuclideanLocalTopZeroEquiv E n hd).symm 1)))) := by
  by_cases hm : m = 0
  · subst m
    have hk : k = n + 2 := by omega
    subst k
    exact integralBoundedStarConvexLocalHomologyIso_cap_top_bijective n E hd h0 hs hK
  let _ := integralBoundedStarConvexRelativeCohomology_subsingleton n k E hd (by omega) h0 hs hK
  let _ := integralSingularHomology_subsingleton_of_contractible m hm E
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun β => ⟨0, Subsingleton.elim _ β⟩⟩

end

theorem integralEuclideanLocalTopZeroEquiv_cap_bijective
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2) :
    Function.Bijective (fun α : integralRelativeCohomology (n + 2) ({0}ᶜ : Set E) =>
      integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (n + 2) 0 α
        ((integralEuclideanLocalTopZeroEquiv E n hd).symm 1)) :=
  integralEuclideanLocalTopZeroEquiv_cap_bijective_of_add_eq n (n + 2) 0 E hd rfl

theorem integralBoundedStarConvexLocalHomologyIso_cap_bijective
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n + 2)
    {K : Set E} (h0 : (0 : E) ∈ K) (hs : StarConvex ℝ 0 K) (hK : Bornology.IsBounded K) :
    Function.Bijective (fun α : integralRelativeCohomology (n + 2) Kᶜ =>
      integralRelativeCohomologyCapToAbsolute Kᶜ (n + 2) 0 α
        ((integralBoundedStarConvexLocalHomologyIso (n + 2) h0 hs hK).toLinearEquiv.symm
          ((integralEuclideanLocalTopZeroEquiv E n hd).symm 1))) :=
  integralBoundedStarConvexLocalHomologyIso_cap_bijective_of_add_eq n (n + 2) 0 E hd rfl h0 hs hK

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanLocalCapDuality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/NormedLocalCapDuality.lean ======
section

noncomputable section

open CategoryTheory Metric Module Set

universe u

namespace DifferentialGeometry.Topology

private theorem exists_innerProduct_local_top_cap_bijective
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ c : integralLocalHomology (finrank ℝ E) (0 : E),
      Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
          ({0}ᶜ : Set E) =>
        integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (finrank ℝ E) 0 α c) := by
  by_cases hlarge : 2 ≤ finrank ℝ E
  · have hd : finrank ℝ E = (finrank ℝ E - 2) + 2 := by omega
    rw [hd]
    exact ⟨(integralEuclideanLocalTopZeroEquiv E (finrank ℝ E - 2) hd).symm 1,
      integralEuclideanLocalTopZeroEquiv_cap_bijective (finrank ℝ E - 2) E hd⟩
  by_cases hzero : finrank ℝ E = 0
  · have hempty : ({0}ᶜ : Set E) = ∅ := by
      ext x
      constructor
      · intro hx
        exact (hx (finrank_zero_iff_forall_zero.mp hzero x)).elim
      · intro hx
        exact hx.elim
    change ∃ c : integralRelativeHomology (finrank ℝ E) ({0}ᶜ : Set E),
      Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
          ({0}ᶜ : Set E) =>
        integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (finrank ℝ E) 0 α c)
    rw [hzero, hempty]
    let e := integralSingularHomologyZeroEquiv (X := E)
    let c := e.symm 1
    have hc : Function.Bijective (fun z : ℤ => z • c) := by
      have hfun : (fun z : ℤ => z • c) = e.symm := by
        funext z
        change z • e.symm 1 = e.symm z
        rw [← map_zsmul]
        congr 1
        exact mul_one z
      rw [hfun]
      exact e.symm.bijective
    have hcap : Function.Bijective (fun α : integralSingularCohomology 0 E =>
        integralSingularCohomologyCapProduct 0 0 α c) :=
      (integralSingularCohomologyCapProduct_zero_bijective_iff 0 c).mpr hc
    refine ⟨integralAbsoluteToRelative 0 (∅ : Set E) c, ?_⟩
    have hfun : (fun α : integralRelativeCohomology 0 (∅ : Set E) =>
        integralRelativeCohomologyCapToAbsolute (∅ : Set E) 0 0 α
          (integralAbsoluteToRelative 0 (∅ : Set E) c)) =
        (fun α : integralSingularCohomology 0 E =>
          integralSingularCohomologyCapProduct 0 0 α c) ∘
            integralRelativeToAbsoluteCohomology 0 (∅ : Set E) := by
      funext α
      exact integralRelativeCohomologyCapToAbsolute_absoluteToRelative (∅ : Set E) 0 0 α c
    rw [hfun]
    exact hcap.comp (integralRelativeToAbsoluteCohomologyEmptyEquiv 0 E).bijective
  have hone : finrank ℝ E = 1 := by omega
  change ∃ c : integralRelativeHomology (finrank ℝ E) ({0}ᶜ : Set E),
    Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
        ({0}ᶜ : Set E) =>
      integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set E) (finrank ℝ E) 0 α c)
  rw [hone]
  exact exists_integralLocalHomology_cap_bijective_of_finrank_one E hone

private theorem exists_normed_local_top_cap_bijective
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : E) :
    ∃ c : integralLocalHomology (finrank ℝ E) p,
      Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
          ({p}ᶜ : Set E) =>
        integralRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) (finrank ℝ E) 0 α c) := by
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b : Basis ι ℝ E := Module.Free.chooseBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ ι :=
    b.equivFunL.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let h := e.symm.toHomeomorph.trans (Homeomorph.addRight p)
  have hp : h 0 = p := by
    change e.symm 0 + p = p
    rw [map_zero, zero_add]
  have hex : ∃ c : integralLocalHomology (finrank ℝ E) (0 : EuclideanSpace ℝ ι),
      Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
          ({0}ᶜ : Set (EuclideanSpace ℝ ι)) =>
        integralRelativeCohomologyCapToAbsolute ({0}ᶜ : Set (EuclideanSpace ℝ ι))
          (finrank ℝ E) 0 α c) := by
    rw [e.toLinearEquiv.finrank_eq]
    exact exists_innerProduct_local_top_cap_bijective (EuclideanSpace ℝ ι)
  let f : ContinuousMap (EuclideanSpace ℝ ι) E := ⟨h, h.continuous⟩
  have hf : MapsTo f ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ({h 0}ᶜ : Set E) :=
    fun _ hx => h.injective.ne hx
  let g := h.subtype (p := fun x : EuclideanSpace ℝ ι => x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ ι)))
    (q := fun y : E => y ∈ ({h 0}ᶜ : Set E)) (fun x => h.injective.ne_iff.symm)
  have hcoh : Function.Bijective (integralRelativeCohomologyMap (finrank ℝ E) f hf) := by
    apply integralRelativeCohomologyMap_bijective_of_absolute_and_subspace
    · intro n
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv h.toHomotopyEquiv n
    · intro n
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv g.toHomotopyEquiv n
  obtain ⟨c, hc⟩ := hex
  have hcap := integralRelativeCohomologyCapToAbsolute_bijective_map (finrank ℝ E) 0 f hf
    (integralSingularHomologyZeroMapEquiv f).bijective hcoh c hc
  have hout : ∃ d : integralLocalHomology (finrank ℝ E) (h 0),
      Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
          ({h 0}ᶜ : Set E) =>
        integralRelativeCohomologyCapToAbsolute ({h 0}ᶜ : Set E) (finrank ℝ E) 0 α d) :=
    ⟨integralRelativeHomologyMap (finrank ℝ E) f hf c, hcap⟩
  rwa [hp] at hout

theorem integralLocalHomology_cap_bijective_of_generator
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : E) (c : integralLocalHomology (finrank ℝ E) p)
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E) ({p}ᶜ : Set E) =>
      integralRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) (finrank ℝ E) 0 α c) := by
  let f : ℤ →+ integralLocalHomology (finrank ℝ E) p :=
    { toFun := fun z => z • c
      map_zero' := zero_zsmul c
      map_add' := fun z w => add_zsmul c z w }
  let e := (AddEquiv.ofBijective f hc).symm
  have he : e.symm 1 = c := one_zsmul c
  obtain ⟨d, hd⟩ := exists_normed_local_top_cap_bijective p
  let B := fun α : integralRelativeCohomology (finrank ℝ E) ({p}ᶜ : Set E) =>
    integralZeroAugmentation.toAddMonoidHom.comp
      ((integralRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) (finrank ℝ E) 0 α).toAddMonoidHom)
  have hdB : Function.Bijective (fun α => B α d) :=
    integralConnectedZeroAugmentationEquiv.bijective.comp hd
  have h := additive_pairing_bijective_at_generator B e d hdB
  rw [he] at h
  exact (Function.Bijective.of_comp_iff' integralConnectedZeroAugmentationEquiv.bijective _).mp h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/NormedLocalCapDuality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanCompactHomology.lean ======
section

noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem bounded_star_convex_local_class_restrict
    (n : ℕ) {p : E} {K L : Set E}
    (hpK : p ∈ K) (hsK : StarConvex ℝ p K) (hbK : Bornology.IsBounded K)
    (hpL : p ∈ L) (hsL : StarConvex ℝ p L) (hbL : Bornology.IsBounded L)
    (hKL : K ⊆ L) (a : integralLocalHomology n p) :
    integralRelativeHomologyMap n (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) Lᶜ Kᶜ from compl_subset_compl.mpr hKL)
        ((integralBoundedStarConvexLocalHomologyIso n hpL hsL hbL).toLinearEquiv.symm a) =
      (integralBoundedStarConvexLocalHomologyIso n hpK hsK hbK).toLinearEquiv.symm a := by
  let eK := (integralBoundedStarConvexLocalHomologyIso n hpK hsK hbK).toLinearEquiv
  let eL := (integralBoundedStarConvexLocalHomologyIso n hpL hsL hbL).toLinearEquiv
  apply eK.injective
  have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id E) (ContinuousMap.id E)
    (show MapsTo (ContinuousMap.id E) Lᶜ Kᶜ from compl_subset_compl.mpr hKL)
    (show MapsTo (ContinuousMap.id E) Kᶜ ({p}ᶜ : Set E) from
      compl_subset_compl.mpr (singleton_subset_iff.mpr hpK))) (eL.symm a)
  exact hcomp.symm.trans ((eL.apply_symm_apply a).trans (eK.apply_symm_apply a).symm)

private theorem bounded_star_convex_local_class_independent
    (n : ℕ) {p : E} {S K L : Set E}
    (hpK : p ∈ K) (hsK : StarConvex ℝ p K) (hbK : Bornology.IsBounded K)
    (hpL : p ∈ L) (hsL : StarConvex ℝ p L) (hbL : Bornology.IsBounded L)
    (hSK : S ⊆ K) (hSL : S ⊆ L) (a : integralLocalHomology n p) :
    integralRelativeHomologyMap n (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) Kᶜ Sᶜ from compl_subset_compl.mpr hSK)
        ((integralBoundedStarConvexLocalHomologyIso n hpK hsK hbK).toLinearEquiv.symm a) =
      integralRelativeHomologyMap n (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) Lᶜ Sᶜ from compl_subset_compl.mpr hSL)
        ((integralBoundedStarConvexLocalHomologyIso n hpL hsL hbL).toLinearEquiv.symm a) := by
  let b := (integralBoundedStarConvexLocalHomologyIso n (K := K ∪ L) (c := p)
    (Or.inl hpK : p ∈ K ∪ L)
    (hsK.union hsL) (hbK.union hbL)).toLinearEquiv.symm a
  have hK := bounded_star_convex_local_class_restrict n hpK hsK hbK
    (Or.inl hpK : p ∈ K ∪ L) (hsK.union hsL) (hbK.union hbL) subset_union_left a
  have hL := bounded_star_convex_local_class_restrict n hpL hsL hbL
    (Or.inl hpK : p ∈ K ∪ L) (hsK.union hsL) (hbK.union hbL) subset_union_right a
  have hcompK := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id E) (ContinuousMap.id E)
    (show MapsTo (ContinuousMap.id E) (K ∪ L)ᶜ Kᶜ from
      compl_subset_compl.mpr subset_union_left)
    (show MapsTo (ContinuousMap.id E) Kᶜ Sᶜ from compl_subset_compl.mpr hSK)) b
  have hcompL := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id E) (ContinuousMap.id E)
    (show MapsTo (ContinuousMap.id E) (K ∪ L)ᶜ Lᶜ from
      compl_subset_compl.mpr subset_union_right)
    (show MapsTo (ContinuousMap.id E) Lᶜ Sᶜ from compl_subset_compl.mpr hSL)) b
  simp only [LinearMap.comp_apply] at hcompK hcompL
  rw [hK] at hcompK
  rw [hL] at hcompL
  exact hcompK.symm.trans hcompL

end DifferentialGeometry.Topology

end

noncomputable section

open TopologicalSpace Set Metric

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_compact_star_convex_superset (p : E) (K : Compacts E) :
    ∃ L : Compacts E, K ≤ L ∧ p ∈ (L : Set E) ∧ StarConvex ℝ p (L : Set E) := by
  obtain ⟨r, hr, hKr⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 p
  have hp : p ∈ closedBall p r := mem_closedBall_self hr.le
  exact ⟨⟨closedBall p r, isCompact_closedBall p r⟩, hKr, hp,
    (convex_closedBall p r).starConvex hp⟩

theorem exists_unique_compact_homology_family_of_local_class
    (n : ℕ) (p : E) (a : integralLocalHomology n p) :
    ∃! c : ∀ K : Compacts E, integralRelativeHomology n (K : Set E)ᶜ,
      (∀ (K L : Compacts E) (h : K ≤ L),
        integralRelativeHomologyMap n (ContinuousMap.id E)
          (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
            compl_subset_compl.mpr h) (c L) = c K) ∧ c {p} = a := by
  choose L hKL hpL hsL using exists_compact_star_convex_superset p
  let e (K : Compacts E) := (integralBoundedStarConvexLocalHomologyIso n
    (hpL K) (hsL K) (L K).isCompact.isBounded).toLinearEquiv
  let c (K : Compacts E) : integralRelativeHomology n (K : Set E)ᶜ :=
    integralRelativeHomologyMap n (ContinuousMap.id E)
      (show MapsTo (ContinuousMap.id E) (L K : Set E)ᶜ (K : Set E)ᶜ from
        compl_subset_compl.mpr (hKL K)) ((e K).symm a)
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · intro K J hKJ
    have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
      (ContinuousMap.id E) (ContinuousMap.id E)
      (show MapsTo (ContinuousMap.id E) (L J : Set E)ᶜ (J : Set E)ᶜ from
        compl_subset_compl.mpr (hKL J))
      (show MapsTo (ContinuousMap.id E) (J : Set E)ᶜ (K : Set E)ᶜ from
        compl_subset_compl.mpr hKJ)) ((e J).symm a)
    have hind := bounded_star_convex_local_class_independent n
      (hpL J) (hsL J) (L J).isCompact.isBounded
      (hpL K) (hsL K) (L K).isCompact.isBounded
      (hKJ.trans (hKL J)) (hKL K) a
    exact hcomp.symm.trans hind
  · exact (e {p}).apply_symm_apply a
  · intro d hd
    funext K
    have hdp : (e K) (d (L K)) = a :=
      (hd.1 {p} (L K) (singleton_subset_iff.mpr (hpL K))).trans hd.2
    have hdL : d (L K) = (e K).symm a :=
      (e K).injective (hdp.trans ((e K).apply_symm_apply a).symm)
    exact (hd.1 K (L K) (hKL K)).symm.trans
      (congrArg (integralRelativeHomologyMap n (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) (L K : Set E)ᶜ (K : Set E)ᶜ from
          compl_subset_compl.mpr (hKL K))) hdL)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/EuclideanCompactHomology.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactlySupportedCohomology/Euclidean.lean ======
section

noncomputable section

open TopologicalSpace Set Metric

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_compact_superset_with_bijective_point_map
    (n : ℕ) (p : E) (K : Compacts E) :
    ∃ L : Compacts E, K ≤ L ∧ ∃ hpL : ({p} : Compacts E) ≤ L,
      Function.Bijective (integralRelativeCohomologyMap n (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ ({p}ᶜ : Set E) from
          compl_subset_compl.mpr hpL)) := by
  obtain ⟨r, hr, hKr⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 p
  let L : Compacts E := ⟨closedBall p r, isCompact_closedBall p r⟩
  have hp : p ∈ closedBall p r := mem_closedBall_self hr.le
  refine ⟨L, hKr, singleton_subset_iff.mpr hp, ?_⟩
  exact integralRelativeCohomologyMap_boundedStarConvex_bijective n hp
    ((convex_closedBall p r).starConvex hp) isBounded_closedBall

theorem integralRelativeToCompactlySupportedCohomology_singleton_bijective
    (n : ℕ) (p : E) :
    Function.Bijective (integralRelativeToCompactlySupportedCohomology n
      ({p} : Compacts E)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro α hα
    obtain ⟨K, hpK, hK⟩ :=
      (integralRelativeToCompactlySupportedCohomology_eq_zero_iff n {p} α).mp hα
    obtain ⟨L, hKL, hpL, hL⟩ := exists_compact_superset_with_bijective_point_map n p K
    apply hL.injective
    have hcomp := LinearMap.congr_fun (integralRelativeCohomologyMap_comp n
      (ContinuousMap.id E) (ContinuousMap.id E)
      (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
        compl_subset_compl.mpr hKL)
      (show MapsTo (ContinuousMap.id E) (K : Set E)ᶜ ({p}ᶜ : Set E) from
        compl_subset_compl.mpr hpK)) α
    simp only [LinearMap.comp_apply] at hcomp
    rw [hK, map_zero] at hcomp
    exact hcomp.trans (map_zero _).symm
  · intro α
    obtain ⟨K, β, rfl⟩ := integralCompactlySupportedCohomology_exists_representative n α
    obtain ⟨L, hKL, hpL, hL⟩ := exists_compact_superset_with_bijective_point_map n p K
    obtain ⟨γ, hγ⟩ := hL.surjective (integralRelativeCohomologyMap n
      (ContinuousMap.id E)
      (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
        compl_subset_compl.mpr hKL) β)
    refine ⟨γ, ?_⟩
    rw [← integralRelativeToCompactlySupportedCohomology_map n {p} L hpL γ, hγ]
    exact integralRelativeToCompactlySupportedCohomology_map n K L hKL β

end DifferentialGeometry.Topology

end

noncomputable section

open Metric Module Set

universe u

namespace DifferentialGeometry.Topology

private theorem integralInnerProductRelativeCohomology_subsingleton
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : n ≠ finrank ℝ E) :
    Subsingleton (integralRelativeCohomology n ({0}ᶜ : Set E)) := by
  by_cases hlarge : 2 ≤ finrank ℝ E
  · have hd : finrank ℝ E = (finrank ℝ E - 2) + 2 := by omega
    exact integralEuclideanRelativeCohomology_subsingleton (finrank ℝ E - 2) n E hd (by omega)
  by_cases hzero : finrank ℝ E = 0
  · have hempty : ({0}ᶜ : Set E) = ∅ := by
      ext x
      constructor
      · intro hx
        exact (hx (finrank_zero_iff_forall_zero.mp hzero x)).elim
      · intro hx
        exact hx.elim
    rw [hempty]
    let _ := integralSingularCohomology_subsingleton_of_contractibleSpace E n (by omega)
    exact ⟨fun α β => (integralRelativeToAbsoluteCohomologyEmptyEquiv n E).injective
      (Subsingleton.elim _ _)⟩
  have hone : finrank ℝ E = 1 := by omega
  cases n with
  | zero =>
      let v := unitSpherePointOfFinrankPos (E := E) (by omega)
      exact integralRelativeCohomology_zero_subsingleton_of_pathConnectedSpace
        ({0}ᶜ : Set E) ⟨(v : E), ne_zero_of_mem_unit_sphere v⟩
  | succ n =>
      cases n with
      | zero => exact (hn hone.symm).elim
      | succ n =>
          let _ := integralSphereCohomology_subsingleton 0 (n + 1) E hone (by omega) (by omega)
          let e := puncturedSpaceSphereHomotopyEquiv E
          have hs :=
            (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
              (n + 1) (by omega) ({0}ᶜ : Set E)).surjective.comp
                (integralSingularCohomologyMap_bijective_of_homotopyEquiv e (n + 1)).surjective
          have hz (α : integralRelativeCohomology (n + 2) ({0}ᶜ : Set E)) : α = 0 := by
            obtain ⟨β, rfl⟩ := hs α
            change integralRelativeCohomologyConnecting (n + 1) ({0}ᶜ : Set E)
              (integralSingularCohomologyMap (n + 1) e.toFun β) = 0
            rw [Subsingleton.elim β 0, map_zero, map_zero]
          exact ⟨fun α β => (hz α).trans (hz β).symm⟩

private theorem integralRelativeCohomology_point_compl_subsingleton
    (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : E) (hn : n ≠ finrank ℝ E) :
    Subsingleton (integralRelativeCohomology n ({p}ᶜ : Set E)) := by
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b : Basis ι ℝ E := Module.Free.chooseBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ ι :=
    b.equivFunL.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let h := e.symm.toHomeomorph.trans (Homeomorph.addRight p)
  have hp : h 0 = p := by
    change e.symm 0 + p = p
    rw [map_zero, zero_add]
  have hd : n ≠ finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact hn
  let _ := integralInnerProductRelativeCohomology_subsingleton n (EuclideanSpace ℝ ι) hd
  let f : ContinuousMap (EuclideanSpace ℝ ι) E := ⟨h, h.continuous⟩
  have hf : MapsTo f ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ({h 0}ᶜ : Set E) :=
    fun _ hx => h.injective.ne hx
  let g := h.subtype (p := fun x : EuclideanSpace ℝ ι => x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ ι)))
    (q := fun y : E => y ∈ ({h 0}ᶜ : Set E)) (fun x => h.injective.ne_iff.symm)
  have hcoh : Function.Bijective (integralRelativeCohomologyMap n f hf) := by
    apply integralRelativeCohomologyMap_bijective_of_absolute_and_subspace
    · intro k
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv h.toHomotopyEquiv k
    · intro k
      exact integralSingularCohomologyMap_bijective_of_homotopyEquiv g.toHomotopyEquiv k
  have hout : Subsingleton (integralRelativeCohomology n ({h 0}ᶜ : Set E)) :=
    ⟨fun α β => hcoh.injective (Subsingleton.elim _ _)⟩
  rwa [hp] at hout

theorem integralCompactlySupportedCohomology_subsingleton_of_ne_finrank
    (n : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : n ≠ finrank ℝ E) :
    Subsingleton (integralCompactlySupportedCohomology n E) := by
  let _ := integralRelativeCohomology_point_compl_subsingleton n (0 : E) hn
  have hs := (integralRelativeToCompactlySupportedCohomology_singleton_bijective n (0 : E)).surjective
  have hz (α : integralCompactlySupportedCohomology n E) : α = 0 := by
    obtain ⟨β, rfl⟩ := hs α
    rw [Subsingleton.elim β 0, map_zero]
  exact ⟨fun α β => (hz α).trans (hz β).symm⟩

end DifferentialGeometry.Topology

end

noncomputable section

open TopologicalSpace Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_local_generator
    (p : E) (c : ∀ K : Compacts E, integralRelativeHomology (finrank ℝ E) (K : Set E)ᶜ)
    (hc : ∀ (K L : Compacts E) (h : K ≤ L),
      integralRelativeHomologyMap (finrank ℝ E) (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
          compl_subset_compl.mpr h) (c L) = c K)
    (hp : Function.Bijective (fun z : ℤ => z • c {p})) :
    ∃! D : integralCompactlySupportedCohomology (finrank ℝ E) E →ₗ[ℤ]
        integralSingularHomology 0 E,
      (∀ (K : Compacts E) (α : integralRelativeCohomology (finrank ℝ E) (K : Set E)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology (finrank ℝ E) K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set E)ᶜ (finrank ℝ E) 0 α (c K)) ∧
      Function.Bijective D := by
  obtain ⟨D, hD, huniq⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap (finrank ℝ E) 0 c hc
  have hcomp : Function.Bijective (fun α : integralRelativeCohomology (finrank ℝ E)
      ({p}ᶜ : Set E) =>
        D (integralRelativeToCompactlySupportedCohomology (finrank ℝ E) {p} α)) := by
    have heq : (fun α : integralRelativeCohomology (finrank ℝ E) ({p}ᶜ : Set E) =>
        D (integralRelativeToCompactlySupportedCohomology (finrank ℝ E) {p} α)) =
        fun α => integralRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E)
          (finrank ℝ E) 0 α (c {p}) := funext (hD {p})
    rw [heq]
    exact integralLocalHomology_cap_bijective_of_generator p (c {p}) hp
  have hbij : Function.Bijective D :=
    (Function.Bijective.of_comp_iff D
      (integralRelativeToCompactlySupportedCohomology_singleton_bijective
        (finrank ℝ E) p)).mp hcomp
  exact ⟨D, ⟨hD, hbij⟩, fun D' hD' => huniq D' hD'.1⟩

end DifferentialGeometry.Topology

end

noncomputable section

open TopologicalSpace Set Module

universe u

namespace DifferentialGeometry.Topology

theorem exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_local_generator_of_add_eq
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) (hkm : k + m = finrank ℝ E) (p : E)
    (c : ∀ K : Compacts E, integralRelativeHomology (k + m) (K : Set E)ᶜ)
    (hc : ∀ (K L : Compacts E) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id E)
        (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
          compl_subset_compl.mpr h) (c L) = c K)
    (hp : Function.Bijective (fun z : ℤ => z • c {p})) :
    ∃! D : integralCompactlySupportedCohomology k E →ₗ[ℤ] integralSingularHomology m E,
      (∀ (K : Compacts E) (α : integralRelativeCohomology k (K : Set E)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set E)ᶜ k m α (c K)) ∧
      Function.Bijective D := by
  by_cases hm : m = 0
  · subst m
    have hk : k = finrank ℝ E := by simpa only [Nat.add_zero] using hkm
    subst k
    exact exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_local_generator
      p c hc hp
  obtain ⟨D, hD, huniq⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m c hc
  let _ := integralCompactlySupportedCohomology_subsingleton_of_ne_finrank k E (by omega)
  let _ := integralSingularHomology_subsingleton_of_contractible m hm E
  have hbij : Function.Bijective D :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun β => ⟨0, Subsingleton.elim _ β⟩⟩
  exact ⟨D, ⟨hD, hbij⟩, fun D' hD' => huniq D' hD'.1⟩

end DifferentialGeometry.Topology

end

noncomputable section

open TopologicalSpace Set Module

universe u

namespace DifferentialGeometry.Topology

theorem exists_integralCompactlySupportedCohomology_cap_bijective
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) (hkm : k + m = finrank ℝ E) :
    ∃ c : ∀ K : Compacts E, integralRelativeHomology (k + m) (K : Set E)ᶜ,
      (∀ (K L : Compacts E) (h : K ≤ L),
        integralRelativeHomologyMap (k + m) (ContinuousMap.id E)
          (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
            compl_subset_compl.mpr h) (c L) = c K) ∧
      Function.Bijective (fun z : ℤ => z • c {0}) ∧
      ∃! D : integralCompactlySupportedCohomology k E →ₗ[ℤ] integralSingularHomology m E,
        (∀ (K : Compacts E) (α : integralRelativeCohomology k (K : Set E)ᶜ),
          D (integralRelativeToCompactlySupportedCohomology k K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set E)ᶜ k m α (c K)) ∧
        Function.Bijective D := by
  have hpoint := exists_integralLocalHomology_generator (0 : E)
  rw [← hkm] at hpoint
  obtain ⟨a, ha⟩ := hpoint
  obtain ⟨c, ⟨hc, hc0⟩, _⟩ :=
    exists_unique_compact_homology_family_of_local_class (k + m) (0 : E) a
  have hgen : Function.Bijective (fun z : ℤ => z • c {0}) := by
    rw [hc0]
    exact ha
  exact ⟨c, hc, hgen,
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_local_generator_of_add_eq
      k m hkm (0 : E) c hc hgen⟩

end DifferentialGeometry.Topology

end

noncomputable section

open TopologicalSpace Set Module

universe u

namespace DifferentialGeometry.Topology

theorem exists_integralCompactlySupportedCohomology_top_cap_bijective
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ c : ∀ K : Compacts E, integralRelativeHomology (finrank ℝ E) (K : Set E)ᶜ,
      (∀ (K L : Compacts E) (h : K ≤ L),
        integralRelativeHomologyMap (finrank ℝ E) (ContinuousMap.id E)
          (show MapsTo (ContinuousMap.id E) (L : Set E)ᶜ (K : Set E)ᶜ from
            compl_subset_compl.mpr h) (c L) = c K) ∧
      Function.Bijective (fun z : ℤ => z • c {0}) ∧
      ∃! D : integralCompactlySupportedCohomology (finrank ℝ E) E →ₗ[ℤ]
          integralSingularHomology 0 E,
        (∀ (K : Compacts E) (α : integralRelativeCohomology (finrank ℝ E) (K : Set E)ᶜ),
          D (integralRelativeToCompactlySupportedCohomology (finrank ℝ E) K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set E)ᶜ (finrank ℝ E) 0 α (c K)) ∧
        Function.Bijective D := by
  exact exists_integralCompactlySupportedCohomology_cap_bijective E (finrank ℝ E) 0
    (Nat.add_zero (finrank ℝ E))

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactlySupportedCohomology/Euclidean.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/EuclideanHomeomorph.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

theorem exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_homeomorph_of_local_generator
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type u} [TopologicalSpace Y] (e : E ≃ₜ Y)
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E) (p : E)
    (cY : ∀ K : Compacts Y, integralRelativeHomology (k + m) (K : Set Y)ᶜ)
    (hY : ∀ (K L : Compacts Y) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id Y)
        (show MapsTo (ContinuousMap.id Y) (L : Set Y)ᶜ (K : Set Y)ᶜ from
          compl_subset_compl.mpr h) (cY L) = cY K)
    (hp : Function.Bijective (fun z : ℤ => z • cY {e p})) :
    ∃! D : integralCompactlySupportedCohomology k Y →ₗ[ℤ] integralSingularHomology m Y,
      (∀ (K : Compacts Y) (α : integralRelativeCohomology k (K : Set Y)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set Y)ᶜ k m α (cY K)) ∧
      Function.Bijective D := by
  let : T2Space Y := e.t2Space
  let f : C(E, Y) := ⟨e, e.continuous⟩
  obtain ⟨cE, ⟨hE, htransport⟩, _⟩ :=
    exists_unique_compact_homology_family_of_isOpenEmbedding (k + m) f e.isOpenEmbedding cY hY
  have hpE : Function.Bijective (fun z : ℤ => z • cE {p}) := by
    have hrel := integralRelativeHomologyMap_bijective_of_isOpenEmbedding
      (k + m) f e.isOpenEmbedding {p}
    apply (hrel.of_comp_iff' (fun z : ℤ => z • cE {p})).mp
    have heq : integralRelativeHomologyMap (k + m) f
        (mapsTo_iff_image_subset.mpr (image_compl_subset e.injective)) ∘
          (fun z : ℤ => z • cE {p}) =
        (fun z : ℤ => z • cY (({p} : Compacts E).map f f.continuous)) := by
      funext z
      rw [Function.comp_apply, map_zsmul, htransport]
      rfl
    rw [heq]
    have hpMap (L : Compacts Y) (hL : L = {e p}) :
        Function.Bijective (fun z : ℤ => z • cY L) := by
      subst L
      exact hp
    exact hpMap _ (Compacts.map_singleton f.continuous p)
  obtain ⟨DE, ⟨hDE, hbijE⟩, _⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_local_generator_of_add_eq
      k m hkm p cE hE hpE
  obtain ⟨DX, DY, hDX, hDY, hnat⟩ :=
    exists_integralCompactlySupportedCohomology_cap_natural
      k m f e.isOpenEmbedding cE cY hE hY htransport
  have hDXeq : DX = DE := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hDX K α).trans (hDE K α).symm)
  subst DX
  have hhom : Function.Bijective (integralSingularHomologyMap m f) := by
    exact ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) m).obj
      integralSingularCoefficients).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of E) (Y := TopCat.of Y) e)).toLinearEquiv).bijective
  have hbijY : Function.Bijective DY := by
    apply (Function.Bijective.of_comp_iff DY
      (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective k e)).mp
    have hbij := hhom.comp hbijE
    change Function.Bijective ((integralSingularHomologyMap m f).comp DE) at hbij
    rw [hnat] at hbij
    exact hbij
  refine ⟨DY, ⟨hDY, hbijY⟩, ?_⟩
  intro D hD
  exact integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hD.1 K α).trans (hDY K α).symm)

end DifferentialGeometry.Topology

end

universe u

namespace DifferentialGeometry.Topology

theorem integralCompactlySupportedCohomology_subsingleton_of_homeomorph_of_ne_finrank
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type u} [TopologicalSpace Y] (e : E ≃ₜ Y) (n : ℕ)
    (hn : n ≠ Module.finrank ℝ E) :
    Subsingleton (integralCompactlySupportedCohomology n Y) := by
  let _ := integralCompactlySupportedCohomology_subsingleton_of_ne_finrank n E hn
  exact (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective
    n e.symm).injective.subsingleton

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/EuclideanHomeomorph.lean ======
