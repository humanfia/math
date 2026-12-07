-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactSupport.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeVanishing.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeMayerVietoris.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactVanishing.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldCompactHomology.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldFundamentalClass.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Hausdorff
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainSupport
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Submission.DG.External.CanonicalTopology.Topology.Homology.Relative
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Submission.DG.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Submission.DG.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalStarConvex
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
import Mathlib.Topology.Connected.Clopen
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalOrientation
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import Submission.DG.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactSupport.lean ======
section



section

open Set

universe u

namespace DifferentialGeometry.Topology

theorem exists_compact_carrier_integral_singular_chain
    {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X)
    (c : (integralSingularChains X).X n) (hc : c ∈ integralSingularChainsIn n A) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ c ∈ integralSingularChainsIn n K := by
  classical
  let S := (integralSingularChainRepr n X c).support
  refine ⟨⋃ σ ∈ S, range (integralSingularSimplexEquiv n X σ), ?_, ?_, ?_⟩
  · exact S.isCompact_biUnion fun σ _ =>
      isCompact_range (integralSingularSimplexEquiv n X σ).continuous
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨σ, hσ, hx⟩
    exact (integralSingularChainsIn_mem_iff n A c).mp hc σ
      (Finsupp.mem_support_iff.mp hσ) hx
  · apply (integralSingularChainsIn_mem_iff n _ c).mpr
    intro σ hσ x hx
    exact mem_iUnion₂.mpr ⟨σ, Finsupp.mem_support_iff.mpr hσ, hx⟩

end DifferentialGeometry.Topology

end


section

open Set

namespace DifferentialGeometry.Topology

private theorem exists_compact_neighborhood_avoiding_integral_chain
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (c : (integralSingularChains X).X n) (hc : c ∈ integralSingularChainsIn n Kᶜ) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ interior L ∧ L ⊆ U ∧
      c ∈ integralSingularChainsIn n Lᶜ := by
  obtain ⟨F, hF, hFK, hcF⟩ := exists_compact_carrier_integral_singular_chain n Kᶜ c hc
  have hKF : K ⊆ Fᶜ := by
    intro x hx hxF
    exact hFK hxF hx
  obtain ⟨L, hL, hKL, hLUF⟩ := exists_compact_between hK
    (hU.inter hF.isClosed.isOpen_compl) (subset_inter hKU hKF)
  refine ⟨L, hL, hKL, hLUF.trans inter_subset_left, ?_⟩
  apply integralSingularChainsIn_mono n (show F ⊆ Lᶜ from ?_) hcF
  intro x hxF hxL
  exact (hLUF hxL).2 hxF

end DifferentialGeometry.Topology

end


section

open CategoryTheory CategoryTheory.Limits Set

universe v

namespace DifferentialGeometry.Topology

theorem exists_relative_homology_class_on_compact_neighborhood
    {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (a : integralRelativeHomology n Kᶜ) :
    ∃ (L : Set X) (hKL : K ⊆ interior L), IsCompact L ∧ L ⊆ U ∧
      ∃ b : integralRelativeHomology n Lᶜ,
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) Lᶜ Kᶜ from
            fun _ hx hxK => hx (interior_subset (hKL hxK))) b = a := by
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective ((integralRelativeChains Kᶜ).sc n) a
  let πK : integralSingularChains X ⟶ integralRelativeChains Kᶜ :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion Kᶜ))
  obtain ⟨c, hc⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion Kᶜ)) n z.val
  let m := (ComplexShape.down ℕ).next n
  have hdcK : πK.f m ((integralSingularChains X).d n m c) = 0 := by
    have h := congrArg (fun f : (integralSingularChains X).X n ⟶
      (integralRelativeChains Kᶜ).X m => f c) (πK.comm n m)
    change (integralRelativeChains Kᶜ).d n m (πK.f n c) =
      πK.f m ((integralSingularChains X).d n m c) at h
    rw [← h]
    change (integralRelativeChains Kᶜ).d n m
      ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion Kᶜ))).f n c) = 0
    rw [hc]
    exact z.property
  have hdc : (integralSingularChains X).d n m c ∈ integralSingularChainsIn m Kᶜ := by
    rw [integralSingularChainsIn_eq_range]
    exact (chainCokernelπ_eq_zero_iff _ m _).mp hdcK
  obtain ⟨L, hL, hKL, hLU, hdcL⟩ := exists_compact_neighborhood_avoiding_integral_chain
    m K U hK hU hKU ((integralSingularChains X).d n m c) hdc
  let πL : integralSingularChains X ⟶ integralRelativeChains Lᶜ :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion Lᶜ))
  have hdcLzero : πL.f m ((integralSingularChains X).d n m c) = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ m _).mpr
    rw [integralSingularChainsIn_eq_range] at hdcL
    obtain ⟨d, hd⟩ := hdcL
    exact ⟨d, hd⟩
  let w : LinearMap.ker ((integralRelativeChains Lᶜ).sc n).g.hom :=
    ⟨πL.f n c, by
      change (integralRelativeChains Lᶜ).d n m (πL.f n c) = 0
      have h := congrArg (fun f : (integralSingularChains X).X n ⟶
        (integralRelativeChains Lᶜ).X m => f c) (πL.comm n m)
      exact h.trans hdcLzero⟩
  let hLK : MapsTo (ContinuousMap.id X) Lᶜ Kᶜ :=
    fun _ hx hxK => hx (interior_subset (hKL hxK))
  let ρ := integralRelativeChainMap (ContinuousMap.id X) hLK
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} ℤ)
    (ComplexShape.down ℕ) n).map ρ
  refine ⟨L, hKL, hL, hLU, moduleHomologyClass ((integralRelativeChains Lᶜ).sc n) w, ?_⟩
  change ShortComplex.homologyMap φ
    (moduleHomologyClass ((integralRelativeChains Lᶜ).sc n) w) = a
  rw [moduleHomologyClass_map]
  have hwz : moduleCycleMap φ w = z := by
    apply Subtype.ext
    change ρ.f n (πL.f n c) = z.val
    have h := integralRelativeChainMap_π (ContinuousMap.id X) hLK
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact (congrArg (fun f : integralSingularChains X ⟶ integralRelativeChains Kᶜ =>
      f.f n c) h).trans hc
  rw [hwz]
  exact hz

end DifferentialGeometry.Topology

end


section

open CategoryTheory CategoryTheory.Limits Set

universe v

namespace DifferentialGeometry.Topology

theorem exists_compact_neighborhood_relative_restriction_eq_zero
    {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (K U : Set X) (x : X) (hxK : x ∈ K) (hU : IsOpen U) (hxU : x ∈ U)
    (a : integralRelativeHomology n Kᶜ)
    (ha : integralRelativeHomologyMap n (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) Kᶜ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hxK)) a = 0) :
    ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧ L ⊆ U ∧
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show MapsTo (ContinuousMap.id X) Kᶜ (K ∩ L)ᶜ from
          compl_subset_compl.mpr inter_subset_left) a = 0 := by
  let hKx : MapsTo (ContinuousMap.id X) Kᶜ ({x}ᶜ : Set X) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hxK)
  let ρx := integralRelativeChainMap (ContinuousMap.id X) hKx
  let φx := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} ℤ)
    (ComplexShape.down ℕ) n).map ρx
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective ((integralRelativeChains Kᶜ).sc n) a
  have hz0 : moduleHomologyClass ((integralRelativeChains ({x}ᶜ : Set X)).sc n)
      (moduleCycleMap φx z) = 0 := by
    rw [← moduleHomologyClass_map]
    change integralRelativeHomologyMap n (ContinuousMap.id X) hKx
      (moduleHomologyClass ((integralRelativeChains Kᶜ).sc n) z) = 0
    rw [hz]
    exact ha
  obtain ⟨d, hd⟩ := (moduleHomologyClass_eq_zero_iff _ _).mp hz0
  let p := (ComplexShape.down ℕ).prev n
  let πK : integralSingularChains X ⟶ integralRelativeChains Kᶜ :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion Kᶜ))
  let πx : integralSingularChains X ⟶ integralRelativeChains ({x}ᶜ : Set X) :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion ({x}ᶜ : Set X)))
  obtain ⟨c, hc⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion Kᶜ)) n z.val
  obtain ⟨e, he⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion ({x}ᶜ : Set X))) p d
  change πK.f n c = z.val at hc
  change πx.f p e = d at he
  change (integralRelativeChains ({x}ᶜ : Set X)).d p n d = ρx.f n z.val at hd
  have hprojx : ρx.f n (πK.f n c) = πx.f n c := by
    have h := integralRelativeChainMap_π (ContinuousMap.id X) hKx
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact congrArg (fun f : integralSingularChains X ⟶
      integralRelativeChains ({x}ᶜ : Set X) => f.f n c) h
  have hde : πx.f n ((integralSingularChains X).d p n e) = πx.f n c := by
    calc
      πx.f n ((integralSingularChains X).d p n e) =
          (integralRelativeChains ({x}ᶜ : Set X)).d p n (πx.f p e) :=
        (congrArg (fun f : (integralSingularChains X).X p ⟶
          (integralRelativeChains ({x}ᶜ : Set X)).X n => f e) (πx.comm p n)).symm
      _ = (integralRelativeChains ({x}ᶜ : Set X)).d p n d := by rw [he]
      _ = ρx.f n z.val := hd
      _ = ρx.f n (πK.f n c) := by rw [hc]
      _ = πx.f n c := hprojx
  have hrem : c - (integralSingularChains X).d p n e ∈
      integralSingularChainsIn n ({x}ᶜ : Set X) := by
    have hzero : πx.f n (c - (integralSingularChains X).d p n e) = 0 := by
      change (πx.f n).hom (c - (integralSingularChains X).d p n e) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hde.symm
    rw [integralSingularChainsIn_eq_range]
    exact (chainCokernelπ_eq_zero_iff _ n _).mp hzero
  obtain ⟨L, hL, hxL, hLU, hremL⟩ := exists_compact_neighborhood_avoiding_integral_chain
    n {x} U isCompact_singleton hU (singleton_subset_iff.mpr hxU)
    (c - (integralSingularChains X).d p n e) hrem
  let πL : integralSingularChains X ⟶ integralRelativeChains (K ∩ L)ᶜ :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (K ∩ L)ᶜ))
  have hremKL : c - (integralSingularChains X).d p n e ∈
      integralSingularChainsIn n (K ∩ L)ᶜ :=
    integralSingularChainsIn_mono n (compl_subset_compl.mpr inter_subset_right) hremL
  have hremzero : πL.f n (c - (integralSingularChains X).d p n e) = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ n _).mpr
    rw [integralSingularChainsIn_eq_range] at hremKL
    obtain ⟨b, hb⟩ := hremKL
    exact ⟨b, hb⟩
  have hremEq : πL.f n c = πL.f n ((integralSingularChains X).d p n e) := by
    change (πL.f n).hom (c - (integralSingularChains X).d p n e) = 0 at hremzero
    rw [map_sub] at hremzero
    exact sub_eq_zero.mp hremzero
  let hKL : MapsTo (ContinuousMap.id X) Kᶜ (K ∩ L)ᶜ :=
    compl_subset_compl.mpr inter_subset_left
  let ρL := integralRelativeChainMap (ContinuousMap.id X) hKL
  let φL := (HomologicalComplex.shortComplexFunctor (ModuleCat.{v} ℤ)
    (ComplexShape.down ℕ) n).map ρL
  refine ⟨L, hL, hxL (mem_singleton x), hLU, ?_⟩
  rw [← hz]
  change ShortComplex.homologyMap φL
    (moduleHomologyClass ((integralRelativeChains Kᶜ).sc n) z) = 0
  rw [moduleHomologyClass_map, moduleHomologyClass_eq_zero_iff]
  refine ⟨πL.f p e, ?_⟩
  change (integralRelativeChains (K ∩ L)ᶜ).d p n (πL.f p e) = ρL.f n z.val
  have hprojL : ρL.f n (πK.f n c) = πL.f n c := by
    have h := integralRelativeChainMap_π (ContinuousMap.id X) hKL
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact congrArg (fun f : integralSingularChains X ⟶ integralRelativeChains (K ∩ L)ᶜ =>
      f.f n c) h
  calc
    (integralRelativeChains (K ∩ L)ᶜ).d p n (πL.f p e) =
        πL.f n ((integralSingularChains X).d p n e) :=
      congrArg (fun f : (integralSingularChains X).X p ⟶
        (integralRelativeChains (K ∩ L)ᶜ).X n => f e) (πL.comm p n)
    _ = πL.f n c := hremEq.symm
    _ = ρL.f n (πK.f n c) := hprojL.symm
    _ = ρL.f n z.val := by rw [hc]

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactSupport.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeVanishing.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeHomology_univ_subsingleton
    {X : Type u} [TopologicalSpace X] (n : ℕ) :
    Subsingleton (integralRelativeHomology n (univ : Set X)) := by
  let : IsIso (TopCat.ofHom (singularSubspaceInclusion (univ : Set X))) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo
      (X := TopCat.of (univ : Set X)) (Y := TopCat.of X) (Homeomorph.Set.univ X)).hom)
  let : IsIso (integralSingularChainMap (singularSubspaceInclusion (univ : Set X))) :=
    inferInstance
  exact ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map_isZero
      (isZero_cokernel_of_epi (integralSingularChainMap (singularSubspaceInclusion (univ : Set X)))))

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeVanishing.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeMayerVietoris.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private def integralTwoSetQuotientChains (A B : Set X) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (integralSingularSmallInclusion (twoSetCover A B))

private def integralRelativeToTwoSetQuotient (A B : Set X) (i : Bool) :
    integralRelativeChains (twoSetCover A B i) ⟶ integralTwoSetQuotientChains A B :=
  cokernel.desc _ (cokernel.π (integralSingularSmallInclusion (twoSetCover A B))) (by
    erw [← integralSingularChainToSmall_inclusion (twoSetCover A B) i, Category.assoc,
      cokernel.condition, comp_zero])

private theorem integralRelativeToTwoSetQuotient_π (A B : Set X) (i : Bool) :
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (twoSetCover A B i))) ≫
      integralRelativeToTwoSetQuotient A B i =
      cokernel.π (integralSingularSmallInclusion (twoSetCover A B)) :=
  cokernel.π_desc _ _ _

private def integralRelativeIntersectionDiagonal (A B : Set X) :
    integralRelativeChains (A ∩ B) ⟶ integralRelativeChains A ⊞ integralRelativeChains B :=
  biprod.lift
    (integralRelativeChainMap (.id X) (show MapsTo (ContinuousMap.id X) (A ∩ B) A from
      fun _ h => h.1))
    (integralRelativeChainMap (.id X) (show MapsTo (ContinuousMap.id X) (A ∩ B) B from
      fun _ h => h.2))

private def integralRelativeTwoSetDifference (A B : Set X) :
    integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralTwoSetQuotientChains A B :=
  biprod.desc (integralRelativeToTwoSetQuotient A B false)
    (-integralRelativeToTwoSetQuotient A B true)

private theorem integralRelativeIntersectionDiagonal_comp_difference (A B : Set X) :
    integralRelativeIntersectionDiagonal A B ≫ integralRelativeTwoSetDifference A B = 0 := by
  let π₀ : integralSingularChains X ⟶ integralRelativeChains (A ∩ B) :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (A ∩ B)))
  let πA : integralSingularChains X ⟶ integralRelativeChains A :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))
  let πB : integralSingularChains X ⟶ integralRelativeChains B :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))
  let πS : integralSingularChains X ⟶ integralTwoSetQuotientChains A B :=
    cokernel.π (integralSingularSmallInclusion (twoSetCover A B))
  let f : integralRelativeChains (A ∩ B) ⟶ integralRelativeChains A :=
    integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left)
  let g : integralRelativeChains (A ∩ B) ⟶ integralRelativeChains B :=
    integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right)
  let qA : integralRelativeChains A ⟶ integralTwoSetQuotientChains A B :=
    integralRelativeToTwoSetQuotient A B false
  let qB : integralRelativeChains B ⟶ integralTwoSetQuotientChains A B :=
    integralRelativeToTwoSetQuotient A B true
  have hf : π₀ ≫ f = πA := by
    have h := integralRelativeChainMap_π (ContinuousMap.id X)
      (show A ∩ B ⊆ A from inter_subset_left)
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact h
  have hg : π₀ ≫ g = πB := by
    have h := integralRelativeChainMap_π (ContinuousMap.id X)
      (show A ∩ B ⊆ B from inter_subset_right)
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact h
  have hA : π₀ ≫ (f ≫ qA) = πS := by
    calc
      π₀ ≫ (f ≫ qA) = (π₀ ≫ f) ≫ qA := (Category.assoc _ _ _).symm
      _ = πA ≫ qA := congrArg (fun k => k ≫ qA) hf
      _ = πS := integralRelativeToTwoSetQuotient_π A B false
  have hB : π₀ ≫ (g ≫ qB) = πS := by
    calc
      π₀ ≫ (g ≫ qB) = (π₀ ≫ g) ≫ qB := (Category.assoc _ _ _).symm
      _ = πB ≫ qB := congrArg (fun k => k ≫ qB) hg
      _ = πS := integralRelativeToTwoSetQuotient_π A B true
  let : Epi π₀ := inferInstanceAs
    (Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion (A ∩ B)))))
  have heq : f ≫ qA = g ≫ qB := (cancel_epi π₀).mp (hA.trans hB.symm)
  change biprod.lift f g ≫ biprod.desc qA (-qB) = 0
  rw [biprod.lift_desc, Preadditive.comp_neg, heq, add_neg_cancel]

private def integralRelativeTwoSetSequence (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (integralRelativeIntersectionDiagonal A B)
    (integralRelativeTwoSetDifference A B)
    (integralRelativeIntersectionDiagonal_comp_difference A B)

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem integralRelativeProjection_eq_zero_iff (n : ℕ) (A : Set X)
    (c : (integralSingularChains X).X n) :
    (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n c = 0 ↔
      c ∈ integralSingularChainsIn n A := by
  rw [chainCokernelπ_eq_zero_iff, integralSingularChainsIn_eq_range]
  rfl

private theorem integralRelativeRestriction_projection (n : ℕ) (A B : Set X) (hAB : A ⊆ B)
    (c : (integralSingularChains X).X n) :
    (integralRelativeChainMap (ContinuousMap.id X) hAB).f n
      ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n c) =
      (cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))).f n c := by
  have h := integralRelativeChainMap_π (ContinuousMap.id X) hAB
  rw [integralSingularChainMap_id, Category.id_comp] at h
  exact congrArg (fun f : integralSingularChains X ⟶ integralRelativeChains B => f.f n c) h

private theorem integralRelativeToTwoSetQuotient_projection (n : ℕ) (A B : Set X) (i : Bool)
    (c : (integralSingularChains X).X n) :
    (integralRelativeToTwoSetQuotient A B i).f n
      ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion (twoSetCover A B i)))).f n c) =
      (cokernel.π (integralSingularSmallInclusion (twoSetCover A B))).f n c :=
  congrArg (fun f : integralSingularChains X ⟶ integralTwoSetQuotientChains A B => f.f n c)
    (integralRelativeToTwoSetQuotient_π A B i)

private theorem integralTwoSetProjection_eq_zero_iff (n : ℕ) (A B : Set X)
    (c : (integralSingularChains X).X n) :
    (cokernel.π (integralSingularSmallInclusion (twoSetCover A B))).f n c = 0 ↔
      c ∈ integralSingularSmallChains n (twoSetCover A B) := by
  rw [chainCokernelπ_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    change b.val = c at hb
    exact hb ▸ b.property
  · intro hc
    exact ⟨⟨c, hc⟩, rfl⟩

private theorem chain_biprod_component_ext
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (n : ℕ) (z w : (K ⊞ L).X n)
    (hfst : (biprod.fst : K ⊞ L ⟶ K).f n z = (biprod.fst : K ⊞ L ⟶ K).f n w)
    (hsnd : (biprod.snd : K ⊞ L ⟶ L).f n z = (biprod.snd : K ⊞ L ⟶ L).f n w) :
    z = w := by
  have hz := congrArg (fun f : (K ⊞ L).X n ⟶ (K ⊞ L).X n => f z)
    (HomologicalComplex.biprod_total_f K L n)
  have hw := congrArg (fun f : (K ⊞ L).X n ⟶ (K ⊞ L).X n => f w)
    (HomologicalComplex.biprod_total_f K L n)
  change (biprod.inl : K ⟶ K ⊞ L).f n ((biprod.fst : K ⊞ L ⟶ K).f n z) +
    (biprod.inr : L ⟶ K ⊞ L).f n ((biprod.snd : K ⊞ L ⟶ L).f n z) = z at hz
  change (biprod.inl : K ⟶ K ⊞ L).f n ((biprod.fst : K ⊞ L ⟶ K).f n w) +
    (biprod.inr : L ⟶ K ⊞ L).f n ((biprod.snd : K ⊞ L ⟶ L).f n w) = w at hw
  rw [hfst, hsnd] at hz
  exact hz.symm.trans hw

private theorem integralRelativeIntersectionDiagonal_fst (n : ℕ) (A B : Set X)
    (c : (integralRelativeChains (A ∩ B)).X n) :
    (biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains A).f n
      ((integralRelativeIntersectionDiagonal A B).f n c) =
      (integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left)).f n c :=
  congrArg (fun f : integralRelativeChains (A ∩ B) ⟶ integralRelativeChains A => f.f n c)
    (biprod.lift_fst _ _)

private theorem integralRelativeIntersectionDiagonal_snd (n : ℕ) (A B : Set X)
    (c : (integralRelativeChains (A ∩ B)).X n) :
    (biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains B).f n
      ((integralRelativeIntersectionDiagonal A B).f n c) =
      (integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right)).f n c :=
  congrArg (fun f : integralRelativeChains (A ∩ B) ⟶ integralRelativeChains B => f.f n c)
    (biprod.lift_snd _ _)

private theorem integralRelativeTwoSetDifference_apply (n : ℕ) (A B : Set X)
    (z : (integralRelativeChains A ⊞ integralRelativeChains B).X n) :
    (integralRelativeTwoSetDifference A B).f n z =
      (integralRelativeToTwoSetQuotient A B false).f n
        ((biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains A).f n z) -
      (integralRelativeToTwoSetQuotient A B true).f n
        ((biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains B).f n z) := by
  have h : integralRelativeTwoSetDifference A B =
      biprod.fst ≫ integralRelativeToTwoSetQuotient A B false -
      biprod.snd ≫ integralRelativeToTwoSetQuotient A B true := by
    change biprod.desc (integralRelativeToTwoSetQuotient A B false)
      (-integralRelativeToTwoSetQuotient A B true) = _
    rw [biprod.desc_eq, Preadditive.comp_neg, ← sub_eq_add_neg]
  exact congrArg (fun f : integralRelativeChains A ⊞ integralRelativeChains B ⟶
    integralTwoSetQuotientChains A B => f.f n z) h

private theorem integralRelativeIntersectionDiagonal_injective (n : ℕ) (A B : Set X) :
    Function.Injective ((integralRelativeIntersectionDiagonal A B).f n) := by
  apply (injective_iff_map_eq_zero ((integralRelativeIntersectionDiagonal A B).f n).hom).mpr
  intro z hz
  obtain ⟨c, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion (A ∩ B))) n z
  let π₀ : integralSingularChains X ⟶ integralRelativeChains (A ∩ B) :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (A ∩ B)))
  let πA : integralSingularChains X ⟶ integralRelativeChains A :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))
  let πB : integralSingularChains X ⟶ integralRelativeChains B :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))
  change (integralRelativeIntersectionDiagonal A B).f n
    (π₀.f n c) = 0 at hz
  let pA : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains A := biprod.fst
  let pB : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains B := biprod.snd
  have hA : πA.f n c = 0 := by
    calc
      πA.f n c = (integralRelativeChainMap (ContinuousMap.id X)
          (show A ∩ B ⊆ A from inter_subset_left)).f n (π₀.f n c) :=
        (integralRelativeRestriction_projection n (A ∩ B) A inter_subset_left c).symm
      _ = pA.f n ((integralRelativeIntersectionDiagonal A B).f n (π₀.f n c)) :=
        (integralRelativeIntersectionDiagonal_fst n A B (π₀.f n c)).symm
      _ = pA.f n 0 := congrArg (fun w => pA.f n w) hz
      _ = 0 := map_zero (pA.f n).hom
  have hB : πB.f n c = 0 := by
    calc
      πB.f n c = (integralRelativeChainMap (ContinuousMap.id X)
          (show A ∩ B ⊆ B from inter_subset_right)).f n (π₀.f n c) :=
        (integralRelativeRestriction_projection n (A ∩ B) B inter_subset_right c).symm
      _ = pB.f n ((integralRelativeIntersectionDiagonal A B).f n (π₀.f n c)) :=
        (integralRelativeIntersectionDiagonal_snd n A B (π₀.f n c)).symm
      _ = pB.f n 0 := congrArg (fun w => pB.f n w) hz
      _ = 0 := map_zero (pB.f n).hom
  apply (integralRelativeProjection_eq_zero_iff n (A ∩ B) c).mpr
  rw [integralSingularChainsIn_inter]
  exact ⟨(integralRelativeProjection_eq_zero_iff n A c).mp hA,
    (integralRelativeProjection_eq_zero_iff n B c).mp hB⟩

private theorem integralRelativeTwoSetDifference_surjective (n : ℕ) (A B : Set X) :
    Function.Surjective ((integralRelativeTwoSetDifference A B).f n) := by
  intro z
  obtain ⟨c, rfl⟩ := chainCokernelπ_surjective
    (integralSingularSmallInclusion (twoSetCover A B)) n z
  refine ⟨(biprod.inl : integralRelativeChains A ⟶
    integralRelativeChains A ⊞ integralRelativeChains B).f n
      ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n c), ?_⟩
  have h := congrArg (fun f : integralRelativeChains A ⟶ integralTwoSetQuotientChains A B => f.f n
    ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n c))
    (biprod.inl_desc (integralRelativeToTwoSetQuotient A B false)
      (-integralRelativeToTwoSetQuotient A B true))
  exact h.trans (integralRelativeToTwoSetQuotient_projection n A B false c)

private theorem integralRelativeTwoSetSequence_exact (n : ℕ) (A B : Set X)
    (z : (integralRelativeChains A ⊞ integralRelativeChains B).X n)
    (hz : (integralRelativeTwoSetDifference A B).f n z = 0) :
    ∃ c : (integralRelativeChains (A ∩ B)).X n,
      (integralRelativeIntersectionDiagonal A B).f n c = z := by
  obtain ⟨a, ha⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) n
    ((biprod.fst : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains A).f n z)
  obtain ⟨b, hb⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion B)) n
    ((biprod.snd : integralRelativeChains A ⊞ integralRelativeChains B ⟶ integralRelativeChains B).f n z)
  rw [integralRelativeTwoSetDifference_apply, ← ha, ← hb,
    integralRelativeToTwoSetQuotient_projection, integralRelativeToTwoSetQuotient_projection] at hz
  let πS : integralSingularChains X ⟶ integralTwoSetQuotientChains A B :=
    cokernel.π (integralSingularSmallInclusion (twoSetCover A B))
  change πS.f n a - πS.f n b = 0 at hz
  have hsmall : (cokernel.π (integralSingularSmallInclusion (twoSetCover A B))).f n (a - b) = 0 :=
    (map_sub (πS.f n).hom a b).trans hz
  rw [integralTwoSetProjection_eq_zero_iff, integralSingularTwoSetSmallChains_eq,
    Submodule.mem_sup] at hsmall
  obtain ⟨s, hs, t, ht, hst⟩ := hsmall
  have hc : a - s = b + t := by
    calc
      a - s = b + (a - b) - s := by abel
      _ = b + (s + t) - s := by rw [hst]
      _ = b + t := by abel
  let π₀ : integralSingularChains X ⟶ integralRelativeChains (A ∩ B) :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (A ∩ B)))
  let πA : integralSingularChains X ⟶ integralRelativeChains A :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))
  let πB : integralSingularChains X ⟶ integralRelativeChains B :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))
  have hs0 : πA.f n s = 0 := (integralRelativeProjection_eq_zero_iff n A s).mpr hs
  have ht0 : πB.f n t = 0 := (integralRelativeProjection_eq_zero_iff n B t).mpr ht
  refine ⟨π₀.f n (a - s), ?_⟩
  apply chain_biprod_component_ext n
  · calc
      _ = (integralRelativeChainMap (ContinuousMap.id X)
          (show A ∩ B ⊆ A from inter_subset_left)).f n (π₀.f n (a - s)) :=
        integralRelativeIntersectionDiagonal_fst n A B (π₀.f n (a - s))
      _ = πA.f n (a - s) := integralRelativeRestriction_projection n (A ∩ B) A inter_subset_left (a - s)
      _ = πA.f n a - πA.f n s := map_sub (πA.f n).hom a s
      _ = πA.f n a := by rw [hs0, sub_zero]
      _ = _ := ha
  · calc
      _ = (integralRelativeChainMap (ContinuousMap.id X)
          (show A ∩ B ⊆ B from inter_subset_right)).f n (π₀.f n (a - s)) :=
        integralRelativeIntersectionDiagonal_snd n A B (π₀.f n (a - s))
      _ = πB.f n (a - s) := integralRelativeRestriction_projection n (A ∩ B) B inter_subset_right (a - s)
      _ = πB.f n (b + t) := congrArg (fun c => πB.f n c) hc
      _ = πB.f n b + πB.f n t := map_add (πB.f n).hom b t
      _ = πB.f n b := by rw [ht0, add_zero]
      _ = _ := hb

private theorem integralRelativeTwoSetSequence_shortExact (A B : Set X) :
    (integralRelativeTwoSetSequence A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    exact integralRelativeTwoSetSequence_exact n A B
  · exact (ModuleCat.mono_iff_injective _).mpr (integralRelativeIntersectionDiagonal_injective n A B)
  · exact (ModuleCat.epi_iff_surjective _).mpr (integralRelativeTwoSetDifference_surjective n A B)

private theorem integralRelativeTwoSetHomology_exact (n : ℕ) (A B : Set X) :
    Function.Exact
      (HomologicalComplex.homologyMap (integralRelativeIntersectionDiagonal A B) n).hom
      (HomologicalComplex.homologyMap (integralRelativeTwoSetDifference A B) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralRelativeTwoSetSequence_shortExact A B).homology_exact₂ n)

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private def twoSetSubspaceCover (A B : Set X) : Bool → Set ↥(A ∪ B) :=
  twoSetCover (subspaceIntersection A (A ∪ B)) (subspaceIntersection B (A ∪ B))

private theorem integralTwoSetSmallMap_mem (n : ℕ) (A B : Set X)
    (c : integralSingularSmallChains n (twoSetSubspaceCover A B)) :
    (integralSingularChainMap (singularSubspaceInclusion (A ∪ B))).f n c.val ∈
      integralSingularSmallChains n (twoSetCover A B) := by
  have h : integralSingularSmallChains n (twoSetSubspaceCover A B) ≤
      Submodule.comap
        ((integralSingularChainMap (singularSubspaceInclusion (A ∪ B))).f n).hom
        (integralSingularSmallChains n (twoSetCover A B)) := by
    apply iSup_le
    intro i b hb
    apply Submodule.mem_iSup_of_mem i
    apply integralSingularChainsIn_map n (singularSubspaceInclusion (A ∪ B)) _ hb
    cases i <;> exact fun _ hz => hz
  exact h c.property

private def integralTwoSetSmallMap (A B : Set X) :
    integralSingularSmallComplex (twoSetSubspaceCover A B) ⟶
      integralSingularSmallComplex (twoSetCover A B) where
  f n := ModuleCat.ofHom
    (((integralSingularChainMap (singularSubspaceInclusion (A ∪ B))).f n).hom.restrict
      (fun c hc => integralTwoSetSmallMap_mem n A B ⟨c, hc⟩))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f : (integralSingularChains ↥(A ∪ B)).X n ⟶
      (integralSingularChains X).X m => f c.val)
        ((integralSingularChainMap (singularSubspaceInclusion (A ∪ B))).comm n m)

private theorem integralTwoSetSmallMap_inclusion (A B : Set X) :
    integralTwoSetSmallMap A B ≫ integralSingularSmallInclusion (twoSetCover A B) =
      integralSingularSmallInclusion (twoSetSubspaceCover A B) ≫
        integralSingularChainMap (singularSubspaceInclusion (A ∪ B)) := rfl

private theorem integralTwoSetSmallMap_isIso (A B : Set X) : IsIso (integralTwoSetSmallMap A B) := by
  have hf (n : ℕ) : IsIso ((integralTwoSetSmallMap A B).f n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro c d h
      apply Subtype.ext
      apply integralSingularChainInclusion_injective n (A ∪ B)
      exact congrArg Subtype.val h
    · intro z
      obtain ⟨a, b, hab⟩ := integralSingularTwoSetSmallChains_decompose n A B z
      let fA : C(A, ↥(A ∪ B)) :=
        ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
      let fB : C(B, ↥(A ∪ B)) :=
        ⟨fun x => ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩
      have hA : (integralSingularChainMap fA).f n a ∈
          integralSingularSmallChains n (twoSetSubspaceCover A B) := by
        apply Submodule.mem_iSup_of_mem false
        apply integralSingularChainsIn_map n fA
          (show MapsTo fA univ (subspaceIntersection A (A ∪ B)) from fun x _ => x.property)
        rw [integralSingularChainsIn_univ]
        exact Submodule.mem_top
      have hB : (integralSingularChainMap fB).f n b ∈
          integralSingularSmallChains n (twoSetSubspaceCover A B) := by
        apply Submodule.mem_iSup_of_mem true
        apply integralSingularChainsIn_map n fB
          (show MapsTo fB univ (subspaceIntersection B (A ∪ B)) from fun x _ => x.property)
        rw [integralSingularChainsIn_univ]
        exact Submodule.mem_top
      refine ⟨⟨(integralSingularChainMap fA).f n a + (integralSingularChainMap fB).f n b,
        (integralSingularSmallChains n (twoSetSubspaceCover A B)).add_mem hA hB⟩, ?_⟩
      apply Subtype.ext
      change (integralSingularChainMap (singularSubspaceInclusion (A ∪ B))).f n
        ((integralSingularChainMap fA).f n a + (integralSingularChainMap fB).f n b) = z.val
      rw [map_add]
      have hFA : integralSingularChainMap fA ≫
          integralSingularChainMap (singularSubspaceInclusion (A ∪ B)) =
          integralSingularChainMap (singularSubspaceInclusion A) := by
        rw [← integralSingularChainMap_comp]
        rfl
      have hFB : integralSingularChainMap fB ≫
          integralSingularChainMap (singularSubspaceInclusion (A ∪ B)) =
          integralSingularChainMap (singularSubspaceInclusion B) := by
        rw [← integralSingularChainMap_comp]
        rfl
      have ha := congrArg (fun f : integralSingularChains A ⟶ integralSingularChains X => f.f n a) hFA
      have hb := congrArg (fun f : integralSingularChains B ⟶ integralSingularChains X => f.f n b) hFB
      exact (congrArg₂ (· + ·) ha hb).trans hab
  let := hf
  exact HomologicalComplex.Hom.isIso_of_components _

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private def integralTwoSetSmallToUnion (A B : Set X) :
    integralSingularSmallComplex (twoSetCover A B) ⟶ integralSingularChains ↥(A ∪ B) := by
  let := integralTwoSetSmallMap_isIso A B
  exact (asIso (integralTwoSetSmallMap A B)).inv ≫
    integralSingularSmallInclusion (twoSetSubspaceCover A B)

private theorem integralTwoSetSmallToUnion_comp_inclusion (A B : Set X) :
    integralTwoSetSmallToUnion A B ≫
      integralSingularChainMap (singularSubspaceInclusion (A ∪ B)) =
      integralSingularSmallInclusion (twoSetCover A B) := by
  let F := integralTwoSetSmallMap A B
  let : IsIso F := integralTwoSetSmallMap_isIso A B
  have hleft : F ≫ integralTwoSetSmallToUnion A B =
      integralSingularSmallInclusion (twoSetSubspaceCover A B) := by
    change (asIso F).hom ≫ ((asIso F).inv ≫
      integralSingularSmallInclusion (twoSetSubspaceCover A B)) = _
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  apply (cancel_epi F).mp
  calc
    F ≫ (integralTwoSetSmallToUnion A B ≫
        integralSingularChainMap (singularSubspaceInclusion (A ∪ B))) =
        (F ≫ integralTwoSetSmallToUnion A B) ≫
          integralSingularChainMap (singularSubspaceInclusion (A ∪ B)) :=
      (Category.assoc _ _ _).symm
    _ = integralSingularSmallInclusion (twoSetSubspaceCover A B) ≫
        integralSingularChainMap (singularSubspaceInclusion (A ∪ B)) :=
      congrArg (fun f => f ≫ integralSingularChainMap (singularSubspaceInclusion (A ∪ B))) hleft
    _ = F ≫ integralSingularSmallInclusion (twoSetCover A B) :=
      (integralTwoSetSmallMap_inclusion A B).symm

private theorem integralTwoSetSmallToUnion_quasiIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (integralTwoSetSmallToUnion A B) := by
  have hopen : ∀ i, IsOpen (twoSetSubspaceCover A B i) := by
    intro i
    cases i with
    | false => exact hA.preimage continuous_subtype_val
    | true => exact hB.preimage continuous_subtype_val
  have hcover : ∀ x : ↥(A ∪ B), ∃ i, x ∈ twoSetSubspaceCover A B i := by
    intro x
    rcases x.property with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  let := integralTwoSetSmallMap_isIso A B
  let := integralSingularSmallInclusion_quasiIso (twoSetSubspaceCover A B) hopen hcover
  change QuasiIso ((asIso (integralTwoSetSmallMap A B)).inv ≫
    integralSingularSmallInclusion (twoSetSubspaceCover A B))
  infer_instance

private def integralTwoSetQuotientComparison (A B : Set X) :
    integralTwoSetQuotientChains A B ⟶ integralRelativeChains (A ∪ B) :=
  cokernel.map (integralSingularSmallInclusion (twoSetCover A B))
    (integralSingularChainMap (singularSubspaceInclusion (A ∪ B)))
    (integralTwoSetSmallToUnion A B) (𝟙 (integralSingularChains X))
    ((Category.comp_id _).trans (integralTwoSetSmallToUnion_comp_inclusion A B).symm)

private theorem integralTwoSetQuotientComparison_π (A B : Set X) :
    cokernel.π (integralSingularSmallInclusion (twoSetCover A B)) ≫
      integralTwoSetQuotientComparison A B =
      cokernel.π (integralSingularChainMap (singularSubspaceInclusion (A ∪ B))) := by
  exact (cokernel.π_desc _ _ _).trans (Category.id_comp _)

private theorem integralTwoSetQuotientComparison_quasiIso (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) : QuasiIso (integralTwoSetQuotientComparison A B) := by
  let S := ShortComplex.mk (integralSingularSmallInclusion (twoSetCover A B))
    (cokernel.π _) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _)
      mono_f := integralSingularSmallInclusion_mono (twoSetCover A B)
      epi_g := inferInstanceAs (Epi (cokernel.π (integralSingularSmallInclusion (twoSetCover A B)))) }
  let φ : S ⟶ integralRelativeChainSequence (A ∪ B) :=
    { τ₁ := integralTwoSetSmallToUnion A B
      τ₂ := 𝟙 (integralSingularChains X)
      τ₃ := integralTwoSetQuotientComparison A B
      comm₁₂ := (integralTwoSetSmallToUnion_comp_inclusion A B).trans (Category.comp_id _).symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralRelativeChainSequence_shortExact (A ∪ B))
    (integralTwoSetSmallToUnion_quasiIso A B hA hB)
    (inferInstanceAs (QuasiIso (𝟙 (integralSingularChains X))))

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set HomologicalComplex

universe u

namespace DifferentialGeometry.Topology

private theorem homologyMap_comp_apply
    {K L M : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) (g : L ⟶ M)
    (n : ℕ) (a : K.homology n) :
    homologyMap g n (homologyMap f n a) = homologyMap (f ≫ g) n a :=
  congrArg (fun h : K.homology n ⟶ M.homology n => h a) (homologyMap_comp f g n).symm

private theorem homology_biprod_fst_pair
    (K L : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (a : K.homology n) (b : L.homology n) :
    homologyMap (biprod.fst : K ⊞ L ⟶ K) n
      (homologyMap (biprod.inl : K ⟶ K ⊞ L) n a +
        homologyMap (biprod.inr : L ⟶ K ⊞ L) n b) = a := by
  rw [map_add, homologyMap_comp_apply, homologyMap_comp_apply,
    biprod.inl_fst, biprod.inr_fst, homologyMap_id, homologyMap_zero]
  exact add_zero a

private theorem homology_biprod_snd_pair
    (K L : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (a : K.homology n) (b : L.homology n) :
    homologyMap (biprod.snd : K ⊞ L ⟶ L) n
      (homologyMap (biprod.inl : K ⟶ K ⊞ L) n a +
        homologyMap (biprod.inr : L ⟶ K ⊞ L) n b) = b := by
  rw [map_add, homologyMap_comp_apply, homologyMap_comp_apply,
    biprod.inl_snd, biprod.inr_snd, homologyMap_id, homologyMap_zero]
  exact zero_add b

private theorem homology_biprod_desc_pair
    {K L M : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ M) (g : L ⟶ M)
    (n : ℕ) (a : K.homology n) (b : L.homology n) :
    homologyMap (biprod.desc f g) n
      (homologyMap (biprod.inl : K ⟶ K ⊞ L) n a +
        homologyMap (biprod.inr : L ⟶ K ⊞ L) n b) =
      homologyMap f n a + homologyMap g n b := by
  rw [map_add, homologyMap_comp_apply, homologyMap_comp_apply,
    biprod.inl_desc, biprod.inr_desc]

variable {X : Type u} [TopologicalSpace X]

private theorem integralRelativeToTwoSetQuotient_comp_comparison (A B : Set X) (i : Bool) :
    integralRelativeToTwoSetQuotient A B i ≫ integralTwoSetQuotientComparison A B =
      integralRelativeChainMap (ContinuousMap.id X)
        (show twoSetCover A B i ⊆ A ∪ B from by
          cases i
          · exact subset_union_left
          · exact subset_union_right) := by
  let πi : integralSingularChains X ⟶ integralRelativeChains (twoSetCover A B i) :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (twoSetCover A B i)))
  let πS : integralSingularChains X ⟶ integralTwoSetQuotientChains A B :=
    cokernel.π (integralSingularSmallInclusion (twoSetCover A B))
  let πU : integralSingularChains X ⟶ integralRelativeChains (A ∪ B) :=
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion (A ∪ B)))
  have hi : twoSetCover A B i ⊆ A ∪ B := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  let r : integralRelativeChains (twoSetCover A B i) ⟶ integralRelativeChains (A ∪ B) :=
    integralRelativeChainMap (ContinuousMap.id X) hi
  have hr : πi ≫ r = πU := by
    have h := integralRelativeChainMap_π (ContinuousMap.id X) hi
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact h
  let : Epi πi := inferInstanceAs
    (Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion (twoSetCover A B i)))))
  apply (cancel_epi πi).mp
  calc
    πi ≫ (integralRelativeToTwoSetQuotient A B i ≫ integralTwoSetQuotientComparison A B) =
        (πi ≫ integralRelativeToTwoSetQuotient A B i) ≫ integralTwoSetQuotientComparison A B :=
      (Category.assoc _ _ _).symm
    _ = πS ≫ integralTwoSetQuotientComparison A B :=
      congrArg (fun f => f ≫ integralTwoSetQuotientComparison A B)
        (integralRelativeToTwoSetQuotient_π A B i)
    _ = πU := integralTwoSetQuotientComparison_π A B
    _ = πi ≫ r := hr.symm

theorem exists_relative_homology_inter_class (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B)
    (a : integralRelativeHomology n A) (b : integralRelativeHomology n B)
    (hab : integralRelativeHomologyMap n (ContinuousMap.id X)
        (show A ⊆ A ∪ B from subset_union_left) a =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show B ⊆ A ∪ B from subset_union_right) b) :
    ∃ c : integralRelativeHomology n (A ∩ B),
      integralRelativeHomologyMap n (ContinuousMap.id X)
          (show A ∩ B ⊆ A from inter_subset_left) c = a ∧
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show A ∩ B ⊆ B from inter_subset_right) c = b := by
  let K := integralRelativeChains A
  let L := integralRelativeChains B
  let z : (K ⊞ L).homology n :=
    homologyMap (biprod.inl : K ⟶ K ⊞ L) n a +
      homologyMap (biprod.inr : L ⟶ K ⊞ L) n b
  let qA : K ⟶ integralTwoSetQuotientChains A B := integralRelativeToTwoSetQuotient A B false
  let qB : L ⟶ integralTwoSetQuotientChains A B := integralRelativeToTwoSetQuotient A B true
  let δ := integralRelativeTwoSetDifference A B
  let ρ := integralTwoSetQuotientComparison A B
  let : QuasiIso ρ := integralTwoSetQuotientComparison_quasiIso A B hA hB
  have hpair : homologyMap δ n z = homologyMap qA n a - homologyMap qB n b := by
    have h := homology_biprod_desc_pair qA (-qB) n a b
    rw [homologyMap_neg] at h
    change homologyMap δ n z =
      (homologyMap qA n).hom a + (-homologyMap qB n).hom b at h
    rw [ModuleCat.hom_neg, LinearMap.neg_apply] at h
    simpa only [sub_eq_add_neg] using h
  have hzero : homologyMap δ n z = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyMap ρ n)).mp inferInstance
    rw [hpair, map_sub, map_zero, homologyMap_comp_apply, homologyMap_comp_apply]
    rw [integralRelativeToTwoSetQuotient_comp_comparison,
      integralRelativeToTwoSetQuotient_comp_comparison]
    exact sub_eq_zero.mpr hab
  obtain ⟨c, hc⟩ := (integralRelativeTwoSetHomology_exact n A B z).mp hzero
  refine ⟨c, ?_, ?_⟩
  · have h := congrArg (fun v => homologyMap (biprod.fst : K ⊞ L ⟶ K) n v) hc
    rw [homologyMap_comp_apply] at h
    have hfst : integralRelativeIntersectionDiagonal A B ≫ (biprod.fst : K ⊞ L ⟶ K) =
        integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left) :=
      biprod.lift_fst _ _
    rw [hfst] at h
    exact h.trans (homology_biprod_fst_pair K L n a b)
  · have h := congrArg (fun v => homologyMap (biprod.snd : K ⊞ L ⟶ L) n v) hc
    rw [homologyMap_comp_apply] at h
    have hsnd : integralRelativeIntersectionDiagonal A B ≫ (biprod.snd : K ⊞ L ⟶ L) =
        integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right) :=
      biprod.lift_snd _ _
    rw [hsnd] at h
    exact h.trans (homology_biprod_snd_pair K L n a b)

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits Set HomologicalComplex

universe u

namespace DifferentialGeometry.Topology

private theorem homology_biprod_pair_projections
    (K L : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ) (v : (K ⊞ L).homology n) :
    homologyMap (biprod.inl : K ⟶ K ⊞ L) n
        (homologyMap (biprod.fst : K ⊞ L ⟶ K) n v) +
      homologyMap (biprod.inr : L ⟶ K ⊞ L) n
        (homologyMap (biprod.snd : K ⊞ L ⟶ L) n v) = v := by
  have h := congrArg (fun f : K ⊞ L ⟶ K ⊞ L => homologyMap f n)
    (biprod.total (X := K) (Y := L))
  rw [homologyMap_add, homologyMap_comp, homologyMap_comp, homologyMap_id] at h
  exact congrArg (fun f : (K ⊞ L).homology n ⟶ (K ⊞ L).homology n => f v) h

variable {X : Type u} [TopologicalSpace X]

private theorem integralRelativeIntersectionDiagonal_homology_injective
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    [Subsingleton (integralRelativeHomology (n + 1) (A ∪ B))] :
    Function.Injective (homologyMap (integralRelativeIntersectionDiagonal A B) n) := by
  let ρ := integralTwoSetQuotientComparison A B
  let : QuasiIso ρ := integralTwoSetQuotientComparison_quasiIso A B hA hB
  have hρ : Function.Injective (homologyMap ρ (n + 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let : Subsingleton ((integralTwoSetQuotientChains A B).homology (n + 1)) :=
    ⟨fun a b => hρ (Subsingleton.elim _ _)⟩
  let : Subsingleton ((integralRelativeTwoSetSequence A B).X₃.homology (n + 1)) :=
    inferInstanceAs (Subsingleton ((integralTwoSetQuotientChains A B).homology (n + 1)))
  have hS := integralRelativeTwoSetSequence_shortExact A B
  let d := hS.δ (n + 1) n (by simp)
  have hexact : Function.Exact d.hom
      (homologyMap (integralRelativeIntersectionDiagonal A B) n).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hS.homology_exact₁ (n + 1) n (by simp))
  apply (LinearMap.injective_iff_eq_zero_of_exact hexact).mpr
  apply LinearMap.ext
  intro a
  have ha : a = 0 := Subsingleton.elim _ _
  exact (congrArg d.hom ha).trans (map_zero d.hom)

theorem relative_homology_inter_eq_of_restrictions_eq
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    [Subsingleton (integralRelativeHomology (n + 1) (A ∪ B))]
    (c d : integralRelativeHomology n (A ∩ B))
    (hfst : integralRelativeHomologyMap n (ContinuousMap.id X)
        (show A ∩ B ⊆ A from inter_subset_left) c =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show A ∩ B ⊆ A from inter_subset_left) d)
    (hsnd : integralRelativeHomologyMap n (ContinuousMap.id X)
        (show A ∩ B ⊆ B from inter_subset_right) c =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show A ∩ B ⊆ B from inter_subset_right) d) : c = d := by
  let K := integralRelativeChains A
  let L := integralRelativeChains B
  let f := integralRelativeIntersectionDiagonal A B
  have hp : f ≫ (biprod.fst : K ⊞ L ⟶ K) =
      integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ A from inter_subset_left) :=
    biprod.lift_fst _ _
  have hq : f ≫ (biprod.snd : K ⊞ L ⟶ L) =
      integralRelativeChainMap (ContinuousMap.id X) (show A ∩ B ⊆ B from inter_subset_right) :=
    biprod.lift_snd _ _
  have hp' : homologyMap (biprod.fst : K ⊞ L ⟶ K) n (homologyMap f n c) =
      homologyMap (biprod.fst : K ⊞ L ⟶ K) n (homologyMap f n d) := by
    rw [homologyMap_comp_apply, homologyMap_comp_apply, hp]
    exact hfst
  have hq' : homologyMap (biprod.snd : K ⊞ L ⟶ L) n (homologyMap f n c) =
      homologyMap (biprod.snd : K ⊞ L ⟶ L) n (homologyMap f n d) := by
    rw [homologyMap_comp_apply, homologyMap_comp_apply, hq]
    exact hsnd
  apply integralRelativeIntersectionDiagonal_homology_injective n A B hA hB
  have h := homology_biprod_pair_projections K L n (homologyMap f n c)
  rw [hp', hq'] at h
  exact h.symm.trans (homology_biprod_pair_projections K L n (homologyMap f n d))

theorem exists_unique_relative_homology_inter_class (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B)
    [Subsingleton (integralRelativeHomology (n + 1) (A ∪ B))]
    (a : integralRelativeHomology n A) (b : integralRelativeHomology n B)
    (hab : integralRelativeHomologyMap n (ContinuousMap.id X)
        (show A ⊆ A ∪ B from subset_union_left) a =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show B ⊆ A ∪ B from subset_union_right) b) :
    ∃! c : integralRelativeHomology n (A ∩ B),
      integralRelativeHomologyMap n (ContinuousMap.id X)
          (show A ∩ B ⊆ A from inter_subset_left) c = a ∧
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show A ∩ B ⊆ B from inter_subset_right) c = b := by
  obtain ⟨c, hc, hd⟩ := exists_relative_homology_inter_class n A B hA hB a b hab
  refine ⟨c, ⟨hc, hd⟩, ?_⟩
  intro d hd'
  exact relative_homology_inter_eq_of_restrictions_eq n A B hA hB d c
    (hd'.1.trans hc.symm) (hd'.2.trans hd.symm)

end DifferentialGeometry.Topology

end

noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem exists_relative_homology_union_class (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L)
    (a : integralRelativeHomology n Kᶜ) (b : integralRelativeHomology n Lᶜ)
    (hab : integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Kᶜ ⊆ (K ∩ L)ᶜ from compl_subset_compl.mpr inter_subset_left) a =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Lᶜ ⊆ (K ∩ L)ᶜ from compl_subset_compl.mpr inter_subset_right) b) :
    ∃ c : integralRelativeHomology n (K ∪ L)ᶜ,
      integralRelativeHomologyMap n (ContinuousMap.id X)
          (show (K ∪ L)ᶜ ⊆ Kᶜ from compl_subset_compl.mpr subset_union_left) c = a ∧
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show (K ∪ L)ᶜ ⊆ Lᶜ from compl_subset_compl.mpr subset_union_right) c = b := by
  have aux (C D : Set X) (hC : C = Kᶜ ∩ Lᶜ) (hD : D = Kᶜ ∪ Lᶜ)
      (hCK : MapsTo (ContinuousMap.id X) C Kᶜ)
      (hCL : MapsTo (ContinuousMap.id X) C Lᶜ)
      (hKD : MapsTo (ContinuousMap.id X) Kᶜ D)
      (hLD : MapsTo (ContinuousMap.id X) Lᶜ D)
      (h : integralRelativeHomologyMap n (ContinuousMap.id X) hKD a =
        integralRelativeHomologyMap n (ContinuousMap.id X) hLD b) :
      ∃ c : integralRelativeHomology n C,
        integralRelativeHomologyMap n (ContinuousMap.id X) hCK c = a ∧
          integralRelativeHomologyMap n (ContinuousMap.id X) hCL c = b := by
    subst C
    subst D
    exact exists_relative_homology_inter_class n Kᶜ Lᶜ
      hK.isOpen_compl hL.isOpen_compl a b h
  exact aux (K ∪ L)ᶜ (K ∩ L)ᶜ (compl_union K L) (compl_inter K L)
    (fun _ hx hk => hx (Or.inl hk)) (fun _ hx hl => hx (Or.inr hl))
    (fun _ hx hkl => hx hkl.1) (fun _ hx hkl => hx hkl.2) hab

theorem exists_relative_homology_disjoint_union_class (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L)
    (a : integralRelativeHomology n Kᶜ) (b : integralRelativeHomology n Lᶜ) :
    ∃ c : integralRelativeHomology n (K ∪ L)ᶜ,
      integralRelativeHomologyMap n (ContinuousMap.id X)
          (show (K ∪ L)ᶜ ⊆ Kᶜ from compl_subset_compl.mpr subset_union_left) c = a ∧
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show (K ∪ L)ᶜ ⊆ Lᶜ from compl_subset_compl.mpr subset_union_right) c = b := by
  have hI : K ∩ L = ∅ := disjoint_iff_inter_eq_empty.mp hKL
  have : Subsingleton (integralRelativeHomology n (K ∩ L)ᶜ) := by
    rw [hI]
    simpa only [compl_empty] using
      integralRelativeHomology_univ_subsingleton (X := X) n
  exact exists_relative_homology_union_class n K L hK hL a b (Subsingleton.elim _ _)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeMayerVietoris.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactVanishing.lean ======
section



section

noncomputable section

open CategoryTheory Module Set

universe u

namespace DifferentialGeometry.Topology

private theorem integralRelativeHomology_empty_complement_subsingleton
    {X : Type u} [TopologicalSpace X] (n : ℕ) :
    Subsingleton (integralRelativeHomology n (∅ : Set X)ᶜ) := by
  simpa only [compl_empty] using integralRelativeHomology_univ_subsingleton (X := X) n

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem integralRelativeHomology_subsingleton_of_bounded_starConvex
    (n : ℕ) (hn : finrank ℝ E < n) {K : Set E} {c : E}
    (hs : StarConvex ℝ c K) (hb : Bornology.IsBounded K) :
    Subsingleton (integralRelativeHomology n Kᶜ) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact integralRelativeHomology_empty_complement_subsingleton n
  · let := integralLocalHomology_subsingleton_of_finrank_lt n hn c
    let e := (integralBoundedStarConvexLocalHomologyIso n (hs.mem hK) hs hb).toLinearEquiv
    exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

theorem integralRelativeHomology_subsingleton_of_bounded_convex
    (n : ℕ) (hn : finrank ℝ E < n) {K : Set E}
    (hK : Convex ℝ K) (hb : Bornology.IsBounded K) :
    Subsingleton (integralRelativeHomology n Kᶜ) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact integralRelativeHomology_empty_complement_subsingleton n
  · exact integralRelativeHomology_subsingleton_of_bounded_starConvex n hn (hK.starConvex hc) hb

theorem integralRelativeHomology_subsingleton_of_compact_convex
    (n : ℕ) (hn : finrank ℝ E < n) {K : Set E}
    (hK : Convex ℝ K) (hc : IsCompact K) :
    Subsingleton (integralRelativeHomology n Kᶜ) :=
  integralRelativeHomology_subsingleton_of_bounded_convex n hn hK hc.isBounded

end DifferentialGeometry.Topology

end

end


section

open Set

namespace DifferentialGeometry.Topology

private theorem exists_finite_closed_ball_neighborhood
    {E : Type*} [PseudoMetricSpace E] (K U : Set E)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : K → ℝ, (∀ x, 0 < r x) ∧ ∃ t : Finset K,
      K ⊆ interior (⋃ x ∈ t, Metric.closedBall x.val (r x)) ∧
      (⋃ x ∈ t, Metric.closedBall x.val (r x)) ⊆ U := by
  classical
  have hlocal (x : K) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val r ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU x.property))
  choose r hr hsub using hlocal
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨r, hr, t, ht.trans ?_, ?_⟩
  · apply (isOpen_biUnion fun (x : K) (_ : x ∈ t) =>
      Metric.isOpen_ball (x := x.val) (ε := r x)).subset_interior_iff.mpr
    exact iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  · exact iUnion₂_subset fun x _ => hsub x

end DifferentialGeometry.Topology

end


section

noncomputable section

open Set Module

universe u v

namespace DifferentialGeometry.Topology

private theorem relative_union_subsingleton_of_inter
    {X : Type u} [TopologicalSpace X] (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L)
    [Subsingleton (integralRelativeHomology n Kᶜ)]
    [Subsingleton (integralRelativeHomology n Lᶜ)]
    [Subsingleton (integralRelativeHomology (n + 1) (K ∩ L)ᶜ)] :
    Subsingleton (integralRelativeHomology n (K ∪ L)ᶜ) := by
  let : Subsingleton (integralRelativeHomology (n + 1) (Kᶜ ∪ Lᶜ)) := by
    rw [← compl_inter]
    infer_instance
  rw [compl_union]
  exact ⟨fun a b => relative_homology_inter_eq_of_restrictions_eq n Kᶜ Lᶜ
    hK.isOpen_compl hL.isOpen_compl a b (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private theorem relative_finite_convex_union_vanishing
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type v} (s : Finset ι) (K : ι → Set E)
    (hconv : ∀ i ∈ s, Convex ℝ (K i)) (hcompact : ∀ i ∈ s, IsCompact (K i))
    (n : ℕ) (hn : finrank ℝ E < n) :
    Subsingleton (integralRelativeHomology n (⋃ i ∈ s, K i)ᶜ) := by
  classical
  induction s using Finset.induction_on generalizing K n with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty] using
      integralRelativeHomology_univ_subsingleton (X := E) n
  | @insert i s hi ih =>
    have hci : Convex ℝ (K i) := hconv i (Finset.mem_insert_self i s)
    have hki : IsCompact (K i) := hcompact i (Finset.mem_insert_self i s)
    have hcs : ∀ j ∈ s, Convex ℝ (K j) :=
      fun j hj => hconv j (Finset.mem_insert_of_mem hj)
    have hks : ∀ j ∈ s, IsCompact (K j) :=
      fun j hj => hcompact j (Finset.mem_insert_of_mem hj)
    let U := ⋃ j ∈ s, K j
    have hU : IsCompact U := s.isCompact_biUnion hks
    let := integralRelativeHomology_subsingleton_of_compact_convex n hn hci hki
    let : Subsingleton (integralRelativeHomology n Uᶜ) := ih K hcs hks n hn
    let : Subsingleton (integralRelativeHomology (n + 1) (K i ∩ U)ᶜ) := by
      have h := ih (fun j => K i ∩ K j)
        (fun j hj => hci.inter (hcs j hj))
        (fun j hj => hki.inter (hks j hj)) (n + 1) (by omega)
      simpa only [U, inter_iUnion] using h
    have h := relative_union_subsingleton_of_inter n (K i) U hki.isClosed hU.isClosed
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left, U] using h

end DifferentialGeometry.Topology

end

end


section

noncomputable section

open Set Module

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeHomology_subsingleton_of_compact
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : finrank ℝ E < n) (K : Set E) (hK : IsCompact K) :
    Subsingleton (integralRelativeHomology n Kᶜ) := by
  have hz (a : integralRelativeHomology n Kᶜ) : a = 0 := by
    obtain ⟨L, hKL, _, _, b, hb⟩ := exists_relative_homology_class_on_compact_neighborhood
      n K univ hK isOpen_univ (subset_univ _) a
    obtain ⟨r, _, t, hKC, hCL⟩ := exists_finite_closed_ball_neighborhood
      K (interior L) hK isOpen_interior hKL
    let C := ⋃ x ∈ t, Metric.closedBall x.val (r x)
    let : Subsingleton (integralRelativeHomology n Cᶜ) :=
      relative_finite_convex_union_vanishing t (fun x => Metric.closedBall x.val (r x))
        (fun x _ => convex_closedBall x.val (r x))
        (fun x _ => isCompact_closedBall x.val (r x)) n hn
    have hLC : MapsTo (ContinuousMap.id E) Lᶜ Cᶜ :=
      fun _ hx hxC => hx (interior_subset (hCL hxC))
    have hCK : MapsTo (ContinuousMap.id E) Cᶜ Kᶜ :=
      fun _ hx hxK => hx (interior_subset (hKC hxK))
    have hcomp := integralRelativeHomologyMap_comp n (ContinuousMap.id E)
      (ContinuousMap.id E) hLC hCK
    calc
      a = integralRelativeHomologyMap n (ContinuousMap.id E)
          (show MapsTo (ContinuousMap.id E) Lᶜ Kᶜ from
            fun _ hx hxK => hx (interior_subset (hKL hxK))) b := hb.symm
      _ = integralRelativeHomologyMap n (ContinuousMap.id E) hCK
          (integralRelativeHomologyMap n (ContinuousMap.id E) hLC b) := by
        exact congrArg (fun f : integralRelativeHomology n Lᶜ →ₗ[ℤ]
          integralRelativeHomology n Kᶜ => f b) hcomp
      _ = integralRelativeHomologyMap n (ContinuousMap.id E) hCK 0 :=
        congrArg _ (Subsingleton.elim _ _)
      _ = 0 := map_zero _
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CompactVanishing.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldCompactHomology.lean ======
section



section

noncomputable section

open CategoryTheory Module Set

universe u v

namespace DifferentialGeometry.Topology

private theorem relative_compact_chart_high_degree_vanishing
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] (n : ℕ) (hn : finrank ℝ E < n)
    (e : OpenPartialHomeomorph X E) (K : Set X) (hK : IsCompact K)
    (hs : K ⊆ e.source) : Subsingleton (integralRelativeHomology n Kᶜ) := by
  have himage : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hs)
  have ht : e '' K ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  have hinverse : e.symm '' (e '' K) = K :=
    e.toPartialEquiv.symm_image_image_of_subset_source hs
  let := integralRelativeHomology_subsingleton_of_compact n hn (e '' K) himage
  have h := (integralRelativeHomologyOpenPartialHomeomorphIso n e
    (e '' K) himage ht).toLinearEquiv
  rw [hinverse] at h
  exact ⟨fun a b => h.injective (Subsingleton.elim _ _)⟩

private theorem relative_finite_chart_union_high_degree_vanishing
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] {ι : Type v}
    (s : Finset ι) (e : ι → OpenPartialHomeomorph X E) (K : ι → Set X)
    (hcompact : ∀ i ∈ s, IsCompact (K i)) (hsource : ∀ i ∈ s, K i ⊆ (e i).source)
    (n : ℕ) (hn : finrank ℝ E < n) :
    Subsingleton (integralRelativeHomology n (⋃ i ∈ s, K i)ᶜ) := by
  classical
  induction s using Finset.induction_on generalizing K n with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty] using
      integralRelativeHomology_univ_subsingleton (X := X) n
  | @insert i s hi ih =>
    have hki : IsCompact (K i) := hcompact i (Finset.mem_insert_self i s)
    have hsi : K i ⊆ (e i).source := hsource i (Finset.mem_insert_self i s)
    have hks : ∀ j ∈ s, IsCompact (K j) :=
      fun j hj => hcompact j (Finset.mem_insert_of_mem hj)
    have hss : ∀ j ∈ s, K j ⊆ (e j).source :=
      fun j hj => hsource j (Finset.mem_insert_of_mem hj)
    let U := ⋃ j ∈ s, K j
    have hU : IsCompact U := s.isCompact_biUnion hks
    let := relative_compact_chart_high_degree_vanishing n hn (e i) (K i) hki hsi
    let : Subsingleton (integralRelativeHomology n Uᶜ) := ih K hks hss n hn
    let : Subsingleton (integralRelativeHomology (n + 1) ((K i)ᶜ ∪ Uᶜ)) := by
      rw [← compl_inter]
      have h := ih (fun j => K i ∩ K j)
        (fun j hj => hki.inter (hks j hj))
        (fun j hj => inter_subset_right.trans (hss j hj)) (n + 1) (by omega)
      simpa only [U, inter_iUnion] using h
    have h : Subsingleton (integralRelativeHomology n (K i ∪ U)ᶜ) := by
      rw [compl_union]
      exact ⟨fun a b => relative_homology_inter_eq_of_restrictions_eq n (K i)ᶜ Uᶜ
        hki.isClosed.isOpen_compl hU.isClosed.isOpen_compl a b
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left, U] using h

theorem integralRelativeHomology_subsingleton_of_finrank_lt
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : finrank ℝ E < n) (K : Set X) (hK : IsCompact K) :
    Subsingleton (integralRelativeHomology n Kᶜ) := by
  classical
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have hlocal (x : K) : ∃ C : Set X, IsCompact C ∧ x.val ∈ interior C ∧
      C ⊆ (chartAt E x.val).source := by
    obtain ⟨C, hC, hxC, hCs⟩ := exists_compact_between isCompact_singleton
      (chartAt E x.val).open_source (singleton_subset_iff.mpr (mem_chart_source E x.val))
    exact ⟨C, hC, hxC (mem_singleton _), hCs⟩
  choose C hC hxC hCs using hlocal
  have hcover : K ⊆ ⋃ x : K, interior (C x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxC _⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (C x))
    (fun _ => isOpen_interior) hcover
  have hEq : (⋃ x ∈ s, K ∩ C x) = K := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun _ _ => inter_subset_left
    · intro x hx
      rcases mem_iUnion₂.mp (hs hx) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, hy, hx, interior_subset hxy⟩
  have h := relative_finite_chart_union_high_degree_vanishing s
    (fun x : K => chartAt E x.val) (fun x => K ∩ C x)
    (fun x _ => hK.inter (hC x)) (fun x _ => inter_subset_right.trans (hCs x)) n hn
  rwa [hEq] at h

end DifferentialGeometry.Topology

end

end


section

open Set Module

universe u

namespace DifferentialGeometry.Topology

private theorem relative_restriction_union_eq_zero
    {X : Type u} [TopologicalSpace X] (n : ℕ) (K A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B)
    [Subsingleton (integralRelativeHomology (n + 1) (A ∩ B)ᶜ)]
    (hAK : A ⊆ K) (hBK : B ⊆ K) (a : integralRelativeHomology n Kᶜ)
    (ha : integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ Aᶜ from compl_subset_compl.mpr hAK) a = 0)
    (hb : integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ Bᶜ from compl_subset_compl.mpr hBK) a = 0) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ (A ∪ B)ᶜ from compl_subset_compl.mpr (union_subset hAK hBK)) a = 0 := by
  let hKU : MapsTo (ContinuousMap.id X) Kᶜ (A ∪ B)ᶜ :=
    compl_subset_compl.mpr (union_subset hAK hBK)
  let hUA : MapsTo (ContinuousMap.id X) (A ∪ B)ᶜ Aᶜ :=
    compl_subset_compl.mpr subset_union_left
  let hUB : MapsTo (ContinuousMap.id X) (A ∪ B)ᶜ Bᶜ :=
    compl_subset_compl.mpr subset_union_right
  let b := integralRelativeHomologyMap n (ContinuousMap.id X) hKU a
  have hbA : integralRelativeHomologyMap n (ContinuousMap.id X) hUA b = 0 := by
    have h := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
      (ContinuousMap.id X) (ContinuousMap.id X) hKU hUA) a
    exact h.symm.trans ha
  have hbB : integralRelativeHomologyMap n (ContinuousMap.id X) hUB b = 0 := by
    have h := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
      (ContinuousMap.id X) (ContinuousMap.id X) hKU hUB) a
    exact h.symm.trans hb
  let : Subsingleton (integralRelativeHomology (n + 1) (Aᶜ ∪ Bᶜ)) := by
    rw [← compl_inter]
    infer_instance
  have aux (C : Set X) (hC : C = Aᶜ ∩ Bᶜ)
      (hCA : MapsTo (ContinuousMap.id X) C Aᶜ)
      (hCB : MapsTo (ContinuousMap.id X) C Bᶜ) (c : integralRelativeHomology n C)
      (hcA : integralRelativeHomologyMap n (ContinuousMap.id X) hCA c = 0)
      (hcB : integralRelativeHomologyMap n (ContinuousMap.id X) hCB c = 0) : c = 0 := by
    subst C
    apply relative_homology_inter_eq_of_restrictions_eq n Aᶜ Bᶜ
      hA.isOpen_compl hB.isOpen_compl c 0
    · simpa only [map_zero] using hcA
    · simpa only [map_zero] using hcB
  exact aux (A ∪ B)ᶜ (compl_union A B) hUA hUB b hbA hbB

end DifferentialGeometry.Topology

end


section

open Set

universe u

namespace DifferentialGeometry.Topology

private theorem relative_compact_class_eq_zero_of_compact_vanishing
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (K : Set X) (hK : IsCompact K)
    (hvan : ∀ L : Set X, IsCompact L → L ⊆ K →
      Subsingleton (integralRelativeHomology (n + 1) Lᶜ))
    (a : integralRelativeHomology n Kᶜ)
    (ha : ∀ x (hx : x ∈ K), integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = 0) : a = 0 := by
  have hp : ∃ (L : Set X) (hLK : L ⊆ K), IsCompact L ∧ K ⊆ L ∧
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK) a = 0 := by
    apply hK.induction_on (p := fun S => ∃ (L : Set X) (hLK : L ⊆ K),
      IsCompact L ∧ S ⊆ L ∧ integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK) a = 0)
    · let : Subsingleton (integralRelativeHomology n (∅ : Set X)ᶜ) := by
        simpa only [compl_empty] using integralRelativeHomology_univ_subsingleton (X := X) n
      exact ⟨∅, empty_subset K, isCompact_empty, subset_rfl, Subsingleton.elim _ _⟩
    · intro S T hST hT
      obtain ⟨L, hLK, hL, hTL, haL⟩ := hT
      exact ⟨L, hLK, hL, hST.trans hTL, haL⟩
    · intro S T hS hT
      obtain ⟨L, hLK, hL, hSL, haL⟩ := hS
      obtain ⟨N, hNK, hN, hTN, haN⟩ := hT
      let : Subsingleton (integralRelativeHomology (n + 1) (L ∩ N)ᶜ) :=
        hvan (L ∩ N) (hL.inter hN) (inter_subset_left.trans hLK)
      exact ⟨L ∪ N, union_subset hLK hNK, hL.union hN, union_subset_union hSL hTN,
        relative_restriction_union_eq_zero n K L N hL.isClosed hN.isClosed hLK hNK a haL haN⟩
    · intro x hx
      obtain ⟨L, hL, hxL, _, haL⟩ := exists_compact_neighborhood_relative_restriction_eq_zero
        n K univ x hx isOpen_univ (mem_univ x) a (ha x hx)
      refine ⟨K ∩ interior L, inter_mem_nhdsWithin K (isOpen_interior.mem_nhds hxL),
        K ∩ L, inter_subset_left, hK.inter hL, ?_, haL⟩
      exact inter_subset_inter_right K interior_subset
  obtain ⟨L, hLK, _, hKL, haL⟩ := hp
  have hLK' : L = K := subset_antisymm hLK hKL
  subst L
  rw [integralRelativeHomologyMap_id] at haL
  exact haL

end DifferentialGeometry.Topology

end


section

open Set Module

universe u

namespace DifferentialGeometry.Topology

theorem integralRelativeHomology_eq_zero_of_local_restrictions
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (K : Set X) (hK : IsCompact K)
    (a : integralRelativeHomology n Kᶜ)
    (ha : ∀ x (hx : x ∈ K), integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = 0) : a = 0 := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  exact relative_compact_class_eq_zero_of_compact_vanishing n K hK
    (fun L hL _ => integralRelativeHomology_subsingleton_of_finrank_lt
      (E := E) (n + 1) (by omega) L hL) a ha

theorem integralRelativeHomology_eq_of_local_restrictions
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (K : Set X) (hK : IsCompact K)
    (a b : integralRelativeHomology n Kᶜ)
    (hab : ∀ x (hx : x ∈ K), integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Kᶜ ⊆ ({x}ᶜ : Set X) from
          compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) b) : a = b := by
  apply sub_eq_zero.mp
  apply integralRelativeHomology_eq_zero_of_local_restrictions
    (E := E) n hn K hK (a - b)
  intro x hx
  rw [map_sub, hab x hx, sub_self]

theorem exists_nonzero_local_restriction_of_compact
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (K : Set X) (hK : IsCompact K)
    (a : integralRelativeHomology n Kᶜ) (ha : a ≠ 0) :
    ∃ (x : X) (hx : x ∈ K), integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a ≠ 0 := by
  by_contra h
  apply ha
  apply integralRelativeHomology_eq_zero_of_local_restrictions (E := E) n hn K hK a
  intro x hx
  by_contra hxa
  exact h ⟨x, hx, hxa⟩

end DifferentialGeometry.Topology

end


section

open Set Module

universe u

namespace DifferentialGeometry.Topology

private theorem relative_local_restriction_comp
    {X : Type u} [TopologicalSpace X] (n : ℕ) (K L : Set X) (hLK : L ⊆ K)
    (x : X) (hx : x ∈ L) (a : integralRelativeHomology n Kᶜ) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr (hLK hx))) a =
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Lᶜ ⊆ ({x}ᶜ : Set X) from
          compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
        (integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK) a) :=
  LinearMap.congr_fun (integralRelativeHomologyMap_comp n
    (ContinuousMap.id X) (ContinuousMap.id X)
    (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK)
    (show Lᶜ ⊆ ({x}ᶜ : Set X) from
      compl_subset_compl.mpr (singleton_subset_iff.mpr hx))) a

theorem exists_unique_compact_class_of_locally_realized_family
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (K : Set X) (hK : IsCompact K)
    (μ : ∀ x : X, integralLocalHomology n x)
    (hlocal : ∀ x ∈ K, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
      ∃ a : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ K ∩ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({y}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy.2)) a = μ y) :
    ∃! a : integralRelativeHomology n Kᶜ, ∀ x (hx : x ∈ K),
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show Kᶜ ⊆ ({x}ᶜ : Set X) from
          compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = μ x := by
  have hp : ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ L ⊆ K ∧
      ∃ a : integralRelativeHomology n Lᶜ, ∀ x (hx : x ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({x}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = μ x := by
    apply hK.induction_on (p := fun S => ∃ L : Set X, IsCompact L ∧ S ⊆ L ∧ L ⊆ K ∧
      ∃ a : integralRelativeHomology n Lᶜ, ∀ x (hx : x ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({x}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = μ x)
    · exact ⟨∅, isCompact_empty, subset_rfl, empty_subset K, 0, fun _ hx => hx.elim⟩
    · intro S T hST hT
      obtain ⟨L, hL, hTL, hLK, a, ha⟩ := hT
      exact ⟨L, hL, hST.trans hTL, hLK, a, ha⟩
    · intro S T hS hT
      obtain ⟨A, hA, hSA, hAK, a, ha⟩ := hS
      obtain ⟨B, hB, hTB, hBK, b, hb⟩ := hT
      let hAI : MapsTo (ContinuousMap.id X) Aᶜ (A ∩ B)ᶜ :=
        compl_subset_compl.mpr inter_subset_left
      let hBI : MapsTo (ContinuousMap.id X) Bᶜ (A ∩ B)ᶜ :=
        compl_subset_compl.mpr inter_subset_right
      have hab : integralRelativeHomologyMap n (ContinuousMap.id X) hAI a =
          integralRelativeHomologyMap n (ContinuousMap.id X) hBI b := by
        apply integralRelativeHomology_eq_of_local_restrictions
          (E := E) n hn (A ∩ B) (hA.inter hB)
        intro x hx
        calc
          integralRelativeHomologyMap n (ContinuousMap.id X)
              (show (A ∩ B)ᶜ ⊆ ({x}ᶜ : Set X) from
                compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
              (integralRelativeHomologyMap n (ContinuousMap.id X) hAI a) =
              integralRelativeHomologyMap n (ContinuousMap.id X)
                (show Aᶜ ⊆ ({x}ᶜ : Set X) from
                  compl_subset_compl.mpr (singleton_subset_iff.mpr hx.1)) a :=
            (relative_local_restriction_comp n A (A ∩ B) inter_subset_left x hx a).symm
          _ = μ x := ha x hx.1
          _ = integralRelativeHomologyMap n (ContinuousMap.id X)
              (show Bᶜ ⊆ ({x}ᶜ : Set X) from
                compl_subset_compl.mpr (singleton_subset_iff.mpr hx.2)) b := (hb x hx.2).symm
          _ = integralRelativeHomologyMap n (ContinuousMap.id X)
              (show (A ∩ B)ᶜ ⊆ ({x}ᶜ : Set X) from
                compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
              (integralRelativeHomologyMap n (ContinuousMap.id X) hBI b) :=
            relative_local_restriction_comp n B (A ∩ B) inter_subset_right x hx b
      obtain ⟨c, hcA, hcB⟩ := exists_relative_homology_union_class n A B
        hA.isClosed hB.isClosed a b hab
      refine ⟨A ∪ B, hA.union hB, union_subset_union hSA hTB, union_subset hAK hBK, c, ?_⟩
      intro x hx
      rcases hx with hx | hx
      · calc
          integralRelativeHomologyMap n (ContinuousMap.id X) _ c =
              integralRelativeHomologyMap n (ContinuousMap.id X)
                (show Aᶜ ⊆ ({x}ᶜ : Set X) from
                  compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
                (integralRelativeHomologyMap n (ContinuousMap.id X)
                  (show (A ∪ B)ᶜ ⊆ Aᶜ from compl_subset_compl.mpr subset_union_left) c) :=
            relative_local_restriction_comp n (A ∪ B) A subset_union_left x hx c
          _ = μ x := by rw [hcA]; exact ha x hx
      · calc
          integralRelativeHomologyMap n (ContinuousMap.id X) _ c =
              integralRelativeHomologyMap n (ContinuousMap.id X)
                (show Bᶜ ⊆ ({x}ᶜ : Set X) from
                  compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
                (integralRelativeHomologyMap n (ContinuousMap.id X)
                  (show (A ∪ B)ᶜ ⊆ Bᶜ from compl_subset_compl.mpr subset_union_right) c) :=
            relative_local_restriction_comp n (A ∪ B) B subset_union_right x hx c
          _ = μ x := by rw [hcB]; exact hb x hx
    · intro x hx
      obtain ⟨L, hL, hxL, a, ha⟩ := hlocal x hx
      refine ⟨K ∩ interior L, inter_mem_nhdsWithin K (isOpen_interior.mem_nhds hxL),
        K ∩ L, hK.inter hL, inter_subset_inter_right K interior_subset, inter_subset_left,
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ (K ∩ L)ᶜ from compl_subset_compl.mpr inter_subset_right) a, ?_⟩
      intro y hy
      exact (relative_local_restriction_comp n L (K ∩ L) inter_subset_right y hy a).symm.trans
        (ha y hy)
  obtain ⟨L, _, hKL, hLK, a, ha⟩ := hp
  have hLK' : L = K := subset_antisymm hLK hKL
  subst L
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact integralRelativeHomology_eq_of_local_restrictions (E := E) n hn K hK b a
    (fun x hx => (hb x hx).trans (ha x hx).symm)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldCompactHomology.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldFundamentalClass.lean ======
section


section

open Set Module
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

private theorem absolute_restriction_apply
    {X : Type u} [TopologicalSpace X] (n : ℕ) {K L : Set X} (hLK : L ⊆ K)
    (a : integralSingularHomology n X) :
    integralRelativeHomologyMap n (ContinuousMap.id X)
      (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK)
      (integralAbsoluteToRelative n Kᶜ a) = integralAbsoluteToRelative n Lᶜ a := by
  have h := LinearMap.congr_fun (integralAbsoluteToRelative_natural n (ContinuousMap.id X)
    (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr hLK)) a
  simpa only [LinearMap.comp_apply, integralSingularHomologyMap_id, LinearMap.id_apply] using h.symm

theorem exists_unique_absolute_class_of_locally_realized_family
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [CompactSpace X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (μ : ∀ x : X, integralLocalHomology n x)
    (hlocal : ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
      ∃ a : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({y}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = μ y) :
    ∃! a : integralSingularHomology n X, ∀ x : X,
      integralAbsoluteToRelative n ({x}ᶜ : Set X) a = μ x := by
  have hex := exists_unique_compact_class_of_locally_realized_family
    (E := E) n hn univ isCompact_univ μ (fun x _ => by
      obtain ⟨L, hL, hx, a, ha⟩ := hlocal x
      exact ⟨L, hL, hx, a, fun y hy => ha y hy.2⟩)
  simp only [mem_univ, forall_true_left] at hex
  obtain ⟨b, hb, huniq⟩ := hex
  have hbij : Function.Bijective (integralAbsoluteToRelative n (univ : Set X)ᶜ) := by
    rw [compl_univ]
    exact (integralAbsoluteToRelativeEmptyEquiv n X).bijective
  let e := LinearEquiv.ofBijective (integralAbsoluteToRelative n (univ : Set X)ᶜ) hbij
  have hmap (a : integralSingularHomology n X) (x : X) :
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show (univ : Set X)ᶜ ⊆ ({x}ᶜ : Set X) from
          compl_subset_compl.mpr (subset_univ _)) (e a) =
      integralAbsoluteToRelative n ({x}ᶜ : Set X) a := by
    change integralRelativeHomologyMap n (ContinuousMap.id X)
      (show (univ : Set X)ᶜ ⊆ ({x}ᶜ : Set X) from
          compl_subset_compl.mpr (subset_univ _))
      (integralAbsoluteToRelative n (univ : Set X)ᶜ a) = _
    exact absolute_restriction_apply n (subset_univ {x}) a
  refine ⟨e.symm b, ?_, ?_⟩
  · intro x
    rw [← hmap, e.apply_symm_apply]
    exact hb x
  · intro a ha
    apply e.injective
    rw [e.apply_symm_apply]
    apply huniq
    intro x
    rw [hmap]
    exact ha x

private theorem isOpen_absolute_local_zero_set
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (a : integralSingularHomology n X) :
    IsOpen {x : X | integralAbsoluteToRelative n ({x}ᶜ : Set X) a = 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨L, _, hxL, _, hz⟩ := exists_compact_neighborhood_relative_restriction_eq_zero
    n univ univ x (mem_univ x) isOpen_univ (mem_univ x)
    (integralAbsoluteToRelative n (univ : Set X)ᶜ a)
    ((absolute_restriction_apply n (subset_univ {x}) a).trans hx)
  rw [absolute_restriction_apply n inter_subset_left] at hz
  filter_upwards [isOpen_interior.mem_nhds hxL] with y hy
  have hyL : ({y} : Set X) ⊆ univ ∩ L :=
    singleton_subset_iff.mpr ⟨mem_univ y, interior_subset hy⟩
  rw [← absolute_restriction_apply n hyL a, hz, map_zero]

private theorem isClopen_absolute_local_zero_set_of_local_generators
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (n : ℕ) (μ a : integralSingularHomology n X)
    (hμ : ∀ x : X, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative n ({x}ᶜ : Set X) μ)) :
    IsClopen {x : X | integralAbsoluteToRelative n ({x}ᶜ : Set X) a = 0} := by
  refine ⟨?_, isOpen_absolute_local_zero_set n a⟩
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨k, hk⟩ := (hμ x).2 (integralAbsoluteToRelative n ({x}ᶜ : Set X) a)
  change k • integralAbsoluteToRelative n ({x}ᶜ : Set X) μ =
    integralAbsoluteToRelative n ({x}ᶜ : Set X) a at hk
  have hzero : integralAbsoluteToRelative n ({x}ᶜ : Set X) (a - k • μ) = 0 := by
    rw [map_sub, map_zsmul, hk, sub_self]
  filter_upwards [(isOpen_absolute_local_zero_set n (a - k • μ)).mem_nhds hzero] with y hy
  intro hya
  change integralAbsoluteToRelative n ({y}ᶜ : Set X) a = 0 at hya
  have hk0 : k = 0 := by
    apply (hμ y).1
    change k • integralAbsoluteToRelative n ({y}ᶜ : Set X) μ =
      (0 : ℤ) • integralAbsoluteToRelative n ({y}ᶜ : Set X) μ
    rw [zero_smul]
    rw [map_sub, map_zsmul, hya] at hy
    exact neg_eq_zero.mp (by simpa only [zero_sub] using hy)
  apply hx
  change integralAbsoluteToRelative n ({x}ᶜ : Set X) a = 0
  rw [← hk, hk0, zero_smul]

private theorem absolute_eq_zero_of_local_restrictions
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [CompactSpace X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (a : integralSingularHomology n X)
    (ha : ∀ x : X, integralAbsoluteToRelative n ({x}ᶜ : Set X) a = 0) : a = 0 := by
  have hz : integralAbsoluteToRelative n (univ : Set X)ᶜ a = 0 := by
    apply integralRelativeHomology_eq_zero_of_local_restrictions
      (E := E) n hn univ isCompact_univ
    intro x hx
    rw [absolute_restriction_apply n (subset_univ {x})]
    exact ha x
  rw [compl_univ] at hz
  apply (integralAbsoluteToRelativeEmptyEquiv n X).injective
  change integralAbsoluteToRelative n (∅ : Set X) a = integralAbsoluteToRelative n (∅ : Set X) 0
  simpa only [map_zero] using hz

theorem integralAbsoluteToRelative_bijective_of_local_generators
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [CompactSpace X]
    [PreconnectedSpace X] (n : ℕ) (hn : finrank ℝ E ≤ n)
    (μ : integralSingularHomology n X)
    (hμ : ∀ y : X, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative n ({y}ᶜ : Set X) μ)) (x : X) :
    Function.Bijective (integralAbsoluteToRelative n ({x}ᶜ : Set X)) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro a ha
    have heq := (isClopen_absolute_local_zero_set_of_local_generators n μ a hμ).eq_univ ⟨x, ha⟩
    apply absolute_eq_zero_of_local_restrictions (E := E) n hn a
    intro y
    have hy : y ∈ {y : X | integralAbsoluteToRelative n ({y}ᶜ : Set X) a = 0} := by
      rw [heq]
      exact mem_univ y
    exact hy
  · intro b
    obtain ⟨k, hk⟩ := (hμ x).2 b
    exact ⟨k • μ, (map_zsmul _ _ _).trans hk⟩

private theorem absolute_generator_of_local_generators
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [CompactSpace X]
    [PreconnectedSpace X] (n : ℕ) (hn : finrank ℝ E ≤ n)
    (μ : integralSingularHomology n X)
    (hμ : ∀ y : X, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative n ({y}ᶜ : Set X) μ)) (x : X) :
    Function.Bijective (fun k : ℤ => k • μ) := by
  have hp := integralAbsoluteToRelative_bijective_of_local_generators (E := E) n hn μ hμ x
  refine ⟨?_, ?_⟩
  · intro k l h
    apply (hμ x).1
    have heq := congrArg (integralAbsoluteToRelative n ({x}ᶜ : Set X)) h
    simpa only [map_zsmul] using heq
  · intro a
    obtain ⟨k, hk⟩ := (hμ x).2 (integralAbsoluteToRelative n ({x}ᶜ : Set X) a)
    refine ⟨k, hp.1 ?_⟩
    simpa only [map_zsmul] using hk

theorem exists_unique_absolute_generator_of_locally_realized_family
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [CompactSpace X]
    [PreconnectedSpace X] [Nonempty X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (μ : ∀ x : X, integralLocalHomology n x)
    (hgen : ∀ x : X, Function.Bijective (fun k : ℤ => k • μ x))
    (hlocal : ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
      ∃ a : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({y}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = μ y) :
    ∃ a : integralSingularHomology n X,
      (∀ x : X, integralAbsoluteToRelative n ({x}ᶜ : Set X) a = μ x) ∧
      (∀ b : integralSingularHomology n X,
        (∀ x : X, integralAbsoluteToRelative n ({x}ᶜ : Set X) b = μ x) → b = a) ∧
      Function.Bijective (fun k : ℤ => k • a) ∧
      ∀ x : X, Function.Bijective (integralAbsoluteToRelative n ({x}ᶜ : Set X)) := by
  obtain ⟨a, ha, hu⟩ := exists_unique_absolute_class_of_locally_realized_family
    (E := E) n hn μ hlocal
  have hgena : ∀ x : X, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative n ({x}ᶜ : Set X) a) := by
    intro x
    rw [ha x]
    exact hgen x
  exact ⟨a, ha, hu,
    absolute_generator_of_local_generators (E := E) n hn a hgena (Classical.arbitrary X),
    integralAbsoluteToRelative_bijective_of_local_generators (E := E) n hn a hgena⟩

end DifferentialGeometry.Topology

open CategoryTheory Bundle
open scoped Manifold

namespace DifferentialGeometry.Topology

open Classical in
theorem exists_unique_absolute_generator_of_tangent_orientation_locality
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [PreconnectedSpace M] [Nonempty M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (hlocal : ∀ p : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E p).source),
      IsOpen U ∧ p ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
        (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (hUs hx))).toLinearEquiv
          (o x)) =
          (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (mem_chart_source E p))).toLinearEquiv
          (o p))) :
    ∃ a : integralSingularHomology (Module.finrank ℝ E) M,
      (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom)
          (integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set M) a) =
            if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) ∧
      (∀ b : integralSingularHomology (Module.finrank ℝ E) M,
        (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
          ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom)
            (integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set M) b) =
              if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) → b = a) ∧
      Function.Bijective (fun k : ℤ => k • a) ∧
      ∀ x : M, Function.Bijective
        (integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set M)) := by
  let normalizedChartLocalIso (n : ℕ) (p x : M) (hx : x ∈ (chartAt E p).source) :
      integralLocalHomology n x ≅ integralLocalHomology n (0 : E) :=
    integralLocalHomologyOpenPartialHomeomorphIso n (chartAt E p) x hx ≪≫
      integralRelativeHomologyHomeomorphIso n (Homeomorph.subRight (chartAt E p x))
        ({chartAt E p x}ᶜ : Set E) {0}ᶜ
        (fun _ hz => sub_ne_zero.mpr hz)
        (fun z hz heq => by
          apply hz
          change z + chartAt E p x = chartAt E p x at heq
          exact add_right_cancel (heq.trans (zero_add _).symm))
  let tangentChartOrientation (p x : M) (hx : x ∈ (chartAt E p).source)
      (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))) :
      Orientation ℝ E (Fin (Module.finrank ℝ E)) :=
    Orientation.map _
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv o
  obtain ⟨μ, ⟨hmaps, hreal⟩, _⟩ :=
    exists_locally_realized_family_of_tangent_orientation_locality o ω c hlocal
  have hgen (x : M) : Function.Bijective (fun k : ℤ => k • μ x) := by
    let e := (normalizedChartLocalIso (Module.finrank ℝ E) x x
      (mem_chart_source E x)).toLinearEquiv
    let d := if tangentChartOrientation x x (mem_chart_source E x) (o x) = ω then c else -c
    have hd : Function.Bijective (fun k : ℤ => k • d) := by
      dsimp only [d]
      split_ifs
      · exact hc
      · refine ⟨?_, ?_⟩
        · intro k l h
          apply neg_injective
          apply hc.1
          simpa only [neg_zsmul, zsmul_neg] using h
        · intro b
          obtain ⟨k, hk⟩ := hc.2 b
          exact ⟨-k, by simpa only [neg_zsmul, zsmul_neg, neg_neg] using hk⟩
    have hmap (k : ℤ) : e (k • μ x) = k • d := by
      rw [map_zsmul]
      change k • (normalizedChartLocalIso (Module.finrank ℝ E) x x
        (mem_chart_source E x)).hom.hom (μ x) = k • d
      have hcoord : (normalizedChartLocalIso (Module.finrank ℝ E) x x
          (mem_chart_source E x)).hom.hom (μ x) = d := hmaps x x (mem_chart_source E x)
      rw [hcoord]
    refine ⟨?_, ?_⟩
    · intro k l h
      apply hd.1
      change k • d = l • d
      change k • μ x = l • μ x at h
      rw [← hmap k, ← hmap l, h]
    · intro b
      obtain ⟨k, hk⟩ := hd.2 (e b)
      exact ⟨k, e.injective ((hmap k).trans hk)⟩
  obtain ⟨a, ha, hu, hga, hpa⟩ := exists_unique_absolute_generator_of_locally_realized_family
    (E := E) (Module.finrank ℝ E) le_rfl μ hgen hreal
  refine ⟨a, ?_, ?_, hga, hpa⟩
  · intro p x hx
    rw [ha x]
    exact hmaps p x hx
  · intro b hb
    apply hu b
    intro x
    apply (normalizedChartLocalIso (Module.finrank ℝ E) x x
      (mem_chart_source E x)).toLinearEquiv.injective
    exact (hb x x (mem_chart_source E x)).trans (hmaps x x (mem_chart_source E x)).symm

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

open Classical in
theorem exists_unique_absolute_generator_of_tangent_local_frames
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [PreconnectedSpace M] [Nonempty M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (hframes : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ s : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace 𝓘(ℝ, E) x,
        ∃ hs : IsLocalFrameOn 𝓘(ℝ, E) E 0 s U,
          ∀ (x : M) (hx : x ∈ U), (hs.toBasisAt hx).orientation = o x) :
    ∃ a : integralSingularHomology (Module.finrank ℝ E) M,
      (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom)
          (integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set M) a) =
            if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) ∧
      (∀ b : integralSingularHomology (Module.finrank ℝ E) M,
        (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
          ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom)
            (integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set M) b) =
              if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) → b = a) ∧
      Function.Bijective (fun k : ℤ => k • a) ∧
      ∀ x : M, Function.Bijective
        (integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set M)) := by
  exact exists_unique_absolute_generator_of_tangent_orientation_locality o ω c hc
    (tangent_orientation_locality_of_local_frames o hframes)

end DifferentialGeometry.Topology

end

section

open Bundle Module Set
open scoped Manifold

universe u

namespace DifferentialGeometry.Topology

theorem integralAbsoluteToRelative_bijective_of_simplyConnected
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [SimplyConnectedSpace M] (p : M) :
    Function.Bijective (integralAbsoluteToRelative (finrank ℝ E) ({p}ᶜ : Set M)) := by
  let ω := (Module.finBasis ℝ E).orientation
  let ωp := Orientation.map (Fin (finrank ℝ E))
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using
        mem_chart_source E p)).symm.toLinearEquiv ω
  obtain ⟨o, _, hlocal⟩ := exists_tangent_orientation_locality_of_simplyConnected p ωp
  obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator (0 : E)
  obtain ⟨_, _, _, _, hpoints⟩ :=
    exists_unique_absolute_generator_of_tangent_orientation_locality o ω c hc hlocal
  exact hpoints p

theorem exists_unique_absolute_class_of_simplyConnected
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [SimplyConnectedSpace M] (p : M)
    (c : integralLocalHomology (finrank ℝ E) p) :
    ∃! a : integralSingularHomology (finrank ℝ E) M,
      integralAbsoluteToRelative (finrank ℝ E) ({p}ᶜ : Set M) a = c := by
  have h := integralAbsoluteToRelative_bijective_of_simplyConnected (E := E) p
  obtain ⟨a, ha⟩ := h.2 c
  exact ⟨a, ha, fun b hb => h.1 (hb.trans ha.symm)⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldFundamentalClass.lean ======
