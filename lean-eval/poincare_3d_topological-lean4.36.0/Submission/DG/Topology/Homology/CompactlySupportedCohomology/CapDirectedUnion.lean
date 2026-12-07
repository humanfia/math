-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/CompactHomologyLocalGenerators.lean, DifferentialGeometry/Topology/Homology/DirectedUnion.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapDirectedUnion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.RelativeOpenEmbedding
import Submission.DG.Topology.Homology.ChainSupportCompact
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.CapNaturality
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.Vanishing
import Submission.DG.Topology.Homology.CompactHomologyFamilyNaturality
import Submission.DG.Topology.Homology.CompactHomologyOpenEmbedding
import Submission.DG.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/CompactHomologyLocalGenerators.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (p : X)
    (a : integralRelativeHomology n ({p}ᶜ : Set X))
    (b : integralRelativeHomology n ({f p}ᶜ : Set Y))
    (hab : integralRelativeHomologyMap n f
      (show MapsTo f ({p}ᶜ : Set X) ({f p}ᶜ : Set Y) from
        fun _ hx h => hx (hf.injective h)) a = b) :
    Function.Bijective (fun z : ℤ => z • a) ↔ Function.Bijective (fun z : ℤ => z • b) := by
  have hmap := integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
    n f hf {p} (by rw [Set.image_singleton]; exact isClosed_singleton)
  have hmap' (B : Set Y) (hB : B = f '' ({p} : Set X))
      (hAB : MapsTo f ({p}ᶜ : Set X) Bᶜ) :
      Function.Bijective (integralRelativeHomologyMap n f hAB) := by
    subst B
    exact hmap
  have hlocal := hmap' {f p} Set.image_singleton.symm
    (fun _ hx h => hx (hf.injective h))
  have hcomp : integralRelativeHomologyMap n f
      (show MapsTo f ({p}ᶜ : Set X) ({f p}ᶜ : Set Y) from
        fun _ hx h => hx (hf.injective h)) ∘
      (fun z : ℤ => z • a) = fun z : ℤ => z • b := by
    funext z
    rw [Function.comp_apply, map_zsmul, hab]
  rw [← hcomp]
  exact (hlocal.of_comp_iff' (fun z : ℤ => z • a)).symm


theorem compact_homology_family_local_generator_iff_of_isOpenEmbedding
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    (n : ℕ) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (p : X)
    (cX : ∀ K : Compacts X, integralRelativeHomology n (K : Set X)ᶜ)
    (cY : ∀ L : Compacts Y, integralRelativeHomology n (L : Set Y)ᶜ)
    (htransport : integralRelativeHomologyMap n f
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) (cX {p}) =
        cY (({p} : Compacts X).map f f.continuous)) :
    Function.Bijective (fun z : ℤ => z • cX {p}) ↔
      Function.Bijective (fun z : ℤ => z • cY {f p}) := by
  have hpoint : integralRelativeHomologyMap n f
      (show MapsTo f ({p}ᶜ : Set X) ({f p}ᶜ : Set Y) from
        fun _ hx h => hx (hf.injective h)) (cX {p}) = cY {f p} := by
    have h (K : Compacts Y) (hK : K = ({p} : Compacts X).map f f.continuous)
        (hAB : MapsTo f ({p}ᶜ : Set X) (K : Set Y)ᶜ) :
        integralRelativeHomologyMap n f hAB (cX {p}) = cY K := by
      subst K
      exact htransport
    exact h {f p} (Compacts.map_singleton f.continuous p).symm _
  exact integralRelativeHomology_generator_bijective_iff_of_isOpenEmbedding
    n f hf p (cX {p}) (cY {f p}) hpoint

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactHomologyLocalGenerators.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/DirectedUnion.lean ======
section


noncomputable section

open Set

namespace DifferentialGeometry.Topology

universe u v

variable {X : Type u} [TopologicalSpace X] {ι : Type v} [Nonempty ι]

theorem exists_integralSingularHomologyMap_eq_of_directed_open_cover
    (n : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (α : integralSingularHomology n X) :
    ∃ i, ∃ β : integralSingularHomology n (U i),
      integralSingularHomologyMap n (singularSubspaceInclusion (U i)) β = α := by
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc n) α
  obtain ⟨K, hK, hcK⟩ := exists_isCompact_integralSingularChainsIn n c.val
  obtain ⟨i, hKi⟩ := hK.elim_directed_cover U hU (by rw [hcover]; exact subset_univ K) hdir
  have hci : c.val ∈ integralSingularChainsIn n (U i) :=
    (integralSingularChainsIn_mono n hKi) hcK
  rw [integralSingularChainsIn_eq_range] at hci
  obtain ⟨c', hc'⟩ := hci
  have hdc' : (integralSingularChains (U i)).d n ((ComplexShape.down ℕ).next n) c' = 0 := by
    apply integralSingularChainInclusion_injective ((ComplexShape.down ℕ).next n) (U i)
    have h := congrArg (fun f => f c')
      ((integralSingularChainMap (singularSubspaceInclusion (U i))).comm n
        ((ComplexShape.down ℕ).next n))
    change (integralSingularChains X).d n ((ComplexShape.down ℕ).next n)
      ((integralSingularChainMap (singularSubspaceInclusion (U i))).f n c') =
      (integralSingularChainMap (singularSubspaceInclusion (U i))).f
        ((ComplexShape.down ℕ).next n)
        ((integralSingularChains (U i)).d n ((ComplexShape.down ℕ).next n) c') at h
    rw [← h, hc']
    exact c.property.trans (map_zero _).symm
  refine ⟨i, moduleHomologyClass ((integralSingularChains (U i)).sc n) ⟨c', hdc'⟩, ?_⟩
  exact (moduleHomologyClass_map
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ)
        n).map (integralSingularChainMap (singularSubspaceInclusion (U i))))
      ⟨c', hdc'⟩).trans
    ((congrArg (moduleHomologyClass ((integralSingularChains X).sc n))
      (Subtype.ext hc')).trans hc)

omit [Nonempty ι] in
theorem exists_integralSingularHomologyMap_inclusion_eq_zero_of_directed_open_cover
    (n : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (i : ι) (α : integralSingularHomology n (U i))
    (hα : integralSingularHomologyMap n (singularSubspaceInclusion (U i)) α = 0) :
    ∃ j, ∃ hij : U i ⊆ U j,
      integralSingularHomologyMap n (ContinuousMap.inclusion hij) α = 0 := by
  let _ : Nonempty ι := ⟨i⟩
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
    (ComplexShape.down ℕ) n).map
      (integralSingularChainMap (singularSubspaceInclusion (U i)))
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((integralSingularChains (U i)).sc n) α
  have hc0 : moduleHomologyClass ((integralSingularChains X).sc n)
      (moduleCycleMap φ c) = 0 := by
    rw [← moduleHomologyClass_map]
    change integralSingularHomologyMap n (singularSubspaceInclusion (U i))
      (moduleHomologyClass ((integralSingularChains (U i)).sc n) c) = 0
    rw [hc]
    exact hα
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_zero_iff _ _).mp hc0
  let p := (ComplexShape.down ℕ).prev n
  change (integralSingularChains X).d p n b =
    (integralSingularChainMap (singularSubspaceInclusion (U i))).f n c.val at hb
  obtain ⟨K, hK, hbK⟩ := exists_isCompact_integralSingularChainsIn p b
  obtain ⟨k, hKk⟩ := hK.elim_directed_cover U hU
    (by rw [hcover]; exact subset_univ K) hdir
  obtain ⟨j, hij, hkj⟩ := hdir i k
  have hbj : b ∈ integralSingularChainsIn p (U j) :=
    integralSingularChainsIn_mono p (hKk.trans hkj) hbK
  rw [integralSingularChainsIn_eq_range] at hbj
  obtain ⟨b', hb'⟩ := hbj
  let f := ContinuousMap.inclusion hij
  let ψ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
    (ComplexShape.down ℕ) n).map (integralSingularChainMap f)
  refine ⟨j, hij, ?_⟩
  rw [← hc]
  change CategoryTheory.ShortComplex.homologyMap ψ
    (moduleHomologyClass ((integralSingularChains (U i)).sc n) c) = 0
  rw [moduleHomologyClass_map, moduleHomologyClass_eq_zero_iff]
  refine ⟨b', ?_⟩
  change (integralSingularChains (U j)).d p n b' =
    (integralSingularChainMap f).f n c.val
  apply integralSingularChainInclusion_injective n (U j)
  have hcomm := congrArg (fun g => g b')
    ((integralSingularChainMap (singularSubspaceInclusion (U j))).comm p n)
  change (integralSingularChains X).d p n
      ((integralSingularChainMap (singularSubspaceInclusion (U j))).f p b') =
    (integralSingularChainMap (singularSubspaceInclusion (U j))).f n
      ((integralSingularChains (U j)).d p n b') at hcomm
  rw [← hcomm, hb', hb]
  have hcomp : (singularSubspaceInclusion (U j)).comp f =
      singularSubspaceInclusion (U i) := rfl
  rw [← hcomp, integralSingularChainMap_comp]
  rfl


end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/DirectedUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapDirectedUnion.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u v

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

private theorem compact_support_cap_natural_of_representatives
    (k m : ℕ) (f : ContinuousMap X Y) (hf : _root_.Topology.IsOpenEmbedding f)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ)
    (cY : ∀ L : Compacts Y, integralRelativeHomology (k + m) (L : Set Y)ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from
          compl_subset_compl.mpr h) (cX L) = cX K)
    (hY : ∀ (K L : Compacts Y) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id Y)
        (show MapsTo (ContinuousMap.id Y) (L : Set Y)ᶜ (K : Set Y)ᶜ from
          compl_subset_compl.mpr h) (cY L) = cY K)
    (hc : ∀ K : Compacts X,
      integralRelativeHomologyMap (k + m) f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) (cX K) =
          cY (K.map f f.continuous))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (DY : integralCompactlySupportedCohomology k Y →ₗ[ℤ] integralSingularHomology m Y)
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K))
    (hDY : ∀ (L : Compacts Y) (β : integralRelativeCohomology k (L : Set Y)ᶜ),
      DY (integralRelativeToCompactlySupportedCohomology k L β) =
        integralRelativeCohomologyCapToAbsolute (L : Set Y)ᶜ k m β (cY L)) :
    (integralSingularHomologyMap m f).comp DX =
      DY.comp (integralCompactlySupportedCohomologyPushforward k f hf) := by
  obtain ⟨A, B, hA, hB, hAB⟩ :=
    exists_integralCompactlySupportedCohomology_cap_natural k m f hf cX cY hX hY hc
  have hAD : A = DX := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hA K α).trans (hDX K α).symm)
  have hBD : B = DY := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hB K α).trans (hDY K α).symm)
  rwa [hAD, hBD] at hAB

private theorem compact_support_cap_bijective_of_directed_natural
    [T2Space X] {ι : Type v} [Nonempty ι]
    (k m : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (D : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (d : ∀ i, integralCompactlySupportedCohomology k (U i) →ₗ[ℤ]
      integralSingularHomology m (U i))
    (hd : ∀ i, Function.Bijective (d i))
    (hnat : ∀ i, (integralSingularHomologyMap m (singularSubspaceInclusion (U i))).comp
      (d i) = D.comp (integralCompactlySupportedCohomologyPushforward k
        (singularSubspaceInclusion (U i)) (hU i).isOpenEmbedding_subtypeVal))
    (htrans : ∀ i j (hij : U i ⊆ U j),
      (integralSingularHomologyMap m (ContinuousMap.inclusion hij)).comp (d i) =
        (d j).comp (integralCompactlySupportedCohomologyPushforward k
          (ContinuousMap.inclusion hij) (_root_.Topology.IsOpenEmbedding.inclusion hij
            ((hU i).preimage continuous_subtype_val)))) :
    Function.Bijective D := by
  constructor
  · apply (injective_iff_map_eq_zero D).mpr
    intro α hα
    obtain ⟨i, β, rfl⟩ :=
      integralCompactlySupportedCohomology_exists_representative_of_directed_open_cover
        k U hU hdir hcover α
    have hz : integralSingularHomologyMap m (singularSubspaceInclusion (U i)) (d i β) = 0 :=
      (LinearMap.congr_fun (hnat i) β).trans hα
    obtain ⟨j, hij, hj⟩ :=
      exists_integralSingularHomologyMap_inclusion_eq_zero_of_directed_open_cover
        m U hU hdir hcover i (d i β) hz
    let p := integralCompactlySupportedCohomologyPushforward k (ContinuousMap.inclusion hij)
      (_root_.Topology.IsOpenEmbedding.inclusion hij ((hU i).preimage continuous_subtype_val))
    have hp : p β = 0 := (hd j).injective
      (((LinearMap.congr_fun (htrans i j hij) β).symm.trans hj).trans (map_zero (d j)).symm)
    have he := LinearMap.congr_fun (integralCompactlySupportedCohomologyPushforward_comp
      k (ContinuousMap.inclusion hij) (singularSubspaceInclusion (U j))
      (_root_.Topology.IsOpenEmbedding.inclusion hij ((hU i).preimage continuous_subtype_val))
      (hU j).isOpenEmbedding_subtypeVal) β
    change integralCompactlySupportedCohomologyPushforward k (singularSubspaceInclusion (U i))
      (hU i).isOpenEmbedding_subtypeVal β =
      integralCompactlySupportedCohomologyPushforward k (singularSubspaceInclusion (U j))
        (hU j).isOpenEmbedding_subtypeVal (p β) at he
    exact he.trans ((congrArg (integralCompactlySupportedCohomologyPushforward k
      (singularSubspaceInclusion (U j)) (hU j).isOpenEmbedding_subtypeVal) hp).trans (map_zero _))
  · intro γ
    obtain ⟨i, δ, hδ⟩ := exists_integralSingularHomologyMap_eq_of_directed_open_cover
      m U hU hdir hcover γ
    obtain ⟨β, hβ⟩ := (hd i).surjective δ
    refine ⟨integralCompactlySupportedCohomologyPushforward k
      (singularSubspaceInclusion (U i)) (hU i).isOpenEmbedding_subtypeVal β, ?_⟩
    exact (LinearMap.congr_fun (hnat i) β).symm.trans
      ((congrArg (integralSingularHomologyMap m (singularSubspaceInclusion (U i))) hβ).trans hδ)


theorem exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_directed_open_cover
    [T2Space X] {ι : Type v} [Nonempty ι]
    (k m : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ)
    (ci : ∀ i, ∀ K : Compacts (U i), integralRelativeHomology (k + m) (K : Set (U i))ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from
          compl_subset_compl.mpr h) (cX L) = cX K)
    (hi : ∀ i (K L : Compacts (U i)) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id (U i))
        (show MapsTo (ContinuousMap.id (U i)) (L : Set (U i))ᶜ (K : Set (U i))ᶜ from
          compl_subset_compl.mpr h) (ci i L) = ci i K)
    (hc : ∀ i (K : Compacts (U i)),
      integralRelativeHomologyMap (k + m) (singularSubspaceInclusion (U i))
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (ci i K) =
          cX (K.map (singularSubspaceInclusion (U i)) continuous_subtype_val))
    (d : ∀ i, integralCompactlySupportedCohomology k (U i) →ₗ[ℤ]
      integralSingularHomology m (U i))
    (hd : ∀ i (K : Compacts (U i)) (α : integralRelativeCohomology k (K : Set (U i))ᶜ),
      d i (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set (U i))ᶜ k m α (ci i K))
    (hbij : ∀ i, Function.Bijective (d i)) :
    ∃! D : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X,
      (∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K)) ∧
      Function.Bijective D := by
  obtain ⟨D, hD, huniq⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m cX hX
  refine ⟨D, ⟨hD, ?_⟩, fun D' hD' => huniq D' hD'.1⟩
  apply compact_support_cap_bijective_of_directed_natural k m U hU hdir hcover D d hbij
  · intro i
    exact compact_support_cap_natural_of_representatives k m
      (singularSubspaceInclusion (U i)) (hU i).isOpenEmbedding_subtypeVal
      (ci i) cX (hi i) hX (hc i) (d i) D (hd i) hD
  · intro i j hij
    apply compact_support_cap_natural_of_representatives k m (ContinuousMap.inclusion hij)
      (_root_.Topology.IsOpenEmbedding.inclusion hij ((hU i).preimage continuous_subtype_val))
      (ci i) (ci j) (hi i) (hi j) ?_ (d i) (d j) (hd i) (hd j)
    exact integralRelativeHomology_family_map_of_comp (k + m)
      (ContinuousMap.inclusion hij) (singularSubspaceInclusion (U j))
      (Set.inclusion_injective hij) (hU j).isOpenEmbedding_subtypeVal
      (ci i) (ci j) cX (hc i) (hc j)

theorem integralCompactlySupportedCohomology_cap_bijective_of_local_generators_of_directed_open_cover
    [T2Space X] {ι : Type v}
    (k m : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hgen : ∀ p : X, Function.Bijective (fun z : ℤ => z • cX {p}))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K))
    (hlocal : ∀ i
      (c : ∀ K : Compacts (U i), integralRelativeHomology (k + m) (K : Set (U i))ᶜ),
      (∀ (K L : Compacts (U i)) (h : K ≤ L),
        integralRelativeHomologyMap (k + m) (ContinuousMap.id (U i))
          (show (L : Set (U i))ᶜ ⊆ (K : Set (U i))ᶜ from compl_subset_compl.mpr h) (c L) = c K) →
      (∀ p : U i, Function.Bijective (fun z : ℤ => z • c {p})) →
      ∀ D : integralCompactlySupportedCohomology k (U i) →ₗ[ℤ] integralSingularHomology m (U i),
        (∀ (K : Compacts (U i)) (α : integralRelativeCohomology k (K : Set (U i))ᶜ),
          D (integralRelativeToCompactlySupportedCohomology k K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set (U i))ᶜ k m α (c K)) →
          Function.Bijective D) :
    Function.Bijective DX := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let _ : IsEmpty X := ⟨fun x => by
      have hx : x ∈ ⋃ i, U i := hcover ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact isEmptyElim i⟩
    let _ := integralCompactlySupportedCohomology_subsingleton_of_isEmpty (X := X) k
    let _ : Subsingleton (integralSingularHomology m X) := by
      cases m with
      | zero =>
        let e := integralTotallyDisconnectedZeroEquiv (X := X)
        exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
      | succ n =>
        exact integralSingularHomology_subsingleton_of_totallyDisconnected (n + 1)
          (Nat.succ_ne_zero n) X
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | inr hι =>
    have hexists (i : ι) := exists_unique_compact_homology_family_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion (U i)) (hU i).isOpenEmbedding_subtypeVal cX hX
    choose ci hci using fun i => (hexists i).exists
    have hcap (i : ι) := exists_unique_integralCompactlySupportedCohomology_cap
      k m (ci i) (hci i).1
    choose Di hDi using fun i => (hcap i).exists
    have hbij (i : ι) : Function.Bijective (Di i) := by
      apply hlocal i (ci i) (hci i).1 ?_ (Di i) (hDi i)
      intro p
      apply (compact_homology_family_local_generator_iff_of_isOpenEmbedding (k + m)
        (singularSubspaceInclusion (U i)) (hU i).isOpenEmbedding_subtypeVal p
        (ci i) cX ((hci i).2 {p})).mpr
      exact hgen p.val
    obtain ⟨D, ⟨hD, hD_bij⟩, _⟩ :=
      exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_directed_open_cover
        k m U hU hdir hcover cX ci hX (fun i => (hci i).1) (fun i => (hci i).2) Di hDi hbij
    have heq : DX = D := integralCompactlySupportedCohomology_hom_ext k
      (fun K α => (hDX K α).trans (hD K α).symm)
    exact heq.symm ▸ hD_bij

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapDirectedUnion.lean ======
