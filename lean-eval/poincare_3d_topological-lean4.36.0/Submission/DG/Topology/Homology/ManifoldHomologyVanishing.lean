-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldHomologyGenerator.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CompactCap.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/VanishingBasis.lean, DifferentialGeometry/Topology/OpenBox.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapHomeomorph.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapCover.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapBasis.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/EuclideanOpen.lean, DifferentialGeometry/Topology/Homology/LocalOrientation.lean, DifferentialGeometry/Topology/Homology/CompactHomologyFamily.lean, DifferentialGeometry/Topology/Manifold/ChartBasis.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/Manifold.lean, DifferentialGeometry/Topology/Homology/ManifoldCapDuality.lean, DifferentialGeometry/Topology/Homology/ManifoldHomologyVanishing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass
import Submission.DG.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import Submission.DG.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.CapNaturality
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.OpenCoverInduction
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.Vanishing
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.Homeomorph
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Submission.DG.Topology.Homology.CompactHomologyOpenEmbedding
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.CapDirectedUnion
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.CapGluing
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.EuclideanHomeomorph
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalOrientation
import Mathlib.Topology.Sets.Compacts
import Submission.DG.Topology.Homology.EuclideanLocalTop
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Submission.DG.External.CanonicalTopology.Topology.Homology.CochainCones

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldHomologyGenerator.lean ======
section

noncomputable section

open CategoryTheory Module Set
open scoped Manifold

universe u

namespace DifferentialGeometry.Topology

private theorem exists_manifold_local_generator
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] (p : M) :
    ∃ c : integralLocalHomology (finrank ℝ E) p,
      Function.Bijective (fun k : ℤ => k • c) := by
  obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator (chartAt E p p)
  let e := (integralLocalHomologyChartIso (Y := E) (finrank ℝ E) p).toLinearEquiv
  refine ⟨e.symm c, ?_⟩
  simpa only [Function.comp_def, map_zsmul] using e.symm.bijective.comp hc

theorem exists_integralSingularHomology_generator_of_simplyConnected
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [SimplyConnectedSpace M] :
    ∃ a : integralSingularHomology (finrank ℝ E) M,
      Function.Bijective (fun k : ℤ => k • a) ∧
      ∀ x : M, Function.Bijective (fun k : ℤ =>
        k • integralAbsoluteToRelative (finrank ℝ E) ({x}ᶜ : Set M) a) := by
  let p := Classical.arbitrary M
  obtain ⟨c, hc⟩ := exists_manifold_local_generator (E := E) p
  let e := LinearEquiv.ofBijective
    (integralAbsoluteToRelative (finrank ℝ E) ({p}ᶜ : Set M))
    (integralAbsoluteToRelative_bijective_of_simplyConnected (E := E) p)
  have ha : Function.Bijective (fun k : ℤ => k • e.symm c) := by
    simpa only [Function.comp_def, map_zsmul] using e.symm.bijective.comp hc
  refine ⟨e.symm c, ha, ?_⟩
  intro x
  simpa only [Function.comp_def, map_zsmul] using
    (integralAbsoluteToRelative_bijective_of_simplyConnected (E := E) x).comp ha

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ManifoldHomologyGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CompactCap.lean ======
section


open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

theorem integralCompactlySupportedCohomology_cap_bijective_iff_of_absolute
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (k m : ℕ) (a : integralSingularHomology (k + m) X)
    (D : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (hD : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α
          (integralAbsoluteToRelative (k + m) (K : Set X)ᶜ a)) :
    Function.Bijective D ↔ Function.Bijective (fun α : integralSingularCohomology k X => integralSingularCohomologyCapProduct k m α a) := by
  obtain ⟨D', ⟨hD', hcomp⟩, _⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap_of_absolute k m a
  have hDD' : D = D' := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hD K α).trans (hD' K α).symm)
  have heq : (D : integralCompactlySupportedCohomology k X → integralSingularHomology m X) =
      (fun α : integralSingularCohomology k X => integralSingularCohomologyCapProduct k m α a) ∘
        integralCompactlySupportedToSingularCohomology k X := by
    funext α
    rw [hDD']
    exact hcomp α
  rw [heq]
  exact Function.Bijective.of_comp_iff _
    (integralCompactlySupportedToSingularCohomology_bijective (X := X) k)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CompactCap.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/VanishingBasis.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [T2Space X]

private theorem integralCompactlySupportedCohomology_subsingleton_sUnion_of_directed
    (n : ℕ) (S : Set (Set X)) (hdir : DirectedOn (· ⊆ ·) S)
    (hopen : ∀ U ∈ S, IsOpen U)
    (hvan : ∀ U ∈ S, Subsingleton (integralCompactlySupportedCohomology n U)) :
    Subsingleton (integralCompactlySupportedCohomology n ↥(⋃₀ S)) := by
  let W := ⋃₀ S
  let V : S → Set W := fun U => Subtype.val ⁻¹' (U : Set X)
  apply integralCompactlySupportedCohomology_subsingleton_of_directed_open_cover n V
  · intro U
    exact (hopen U U.property).preimage continuous_subtype_val
  · intro U V
    obtain ⟨T, hT, hUT, hVT⟩ := hdir U U.property V V.property
    exact ⟨⟨T, hT⟩, preimage_mono hUT, preimage_mono hVT⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp x.property
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
  · intro U
    let e : V U ≃ₜ (U : Set X) :=
      (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : W → X)).homeomorphOfSubsetRange
        (by
          intro x hx
          exact ⟨⟨x, mem_sUnion.mpr ⟨U, U.property, hx⟩⟩, rfl⟩)
    let _ := hvan U U.property
    exact (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective n e).injective.subsingleton

theorem integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_basis
    {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B ∨ U ∩ V = ∅)
    (d : ℕ) (hseed : ∀ U ∈ B, ∀ n, d < n →
      Subsingleton (integralCompactlySupportedCohomology n U))
    {W : Set X} (hW : IsOpen W) (n : ℕ) (hn : d < n) :
    Subsingleton (integralCompactlySupportedCohomology n W) := by
  let P : Set X → Prop := fun U => ∀ n, d < n →
    Subsingleton (integralCompactlySupportedCohomology n U)
  have hP : P W := hB.isOpen_induction_of_union_of_directed_sUnion
      (P := P) hinter
      (fun n _ => integralCompactlySupportedCohomology_subsingleton_of_isEmpty n)
      hseed
      (fun U V hU hV hPU hPV hPuv n hn => by
        let _ := hPU n hn
        let _ := hPV n hn
        let _ := hPuv (n + 1) (hn.trans (Nat.lt_succ_self n))
        exact integralCompactlySupportedCohomology_subsingleton_union n U V hU hV)
      (fun S hSne hdir hS n hn =>
        integralCompactlySupportedCohomology_subsingleton_sUnion_of_directed n S hdir
          (fun U hU => (hS U hU).1) (fun U hU => (hS U hU).2 n hn)) hW
  exact hP n hn

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/VanishingBasis.lean ======

-- ====== begin DifferentialGeometry/Topology/OpenBox.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u v w

namespace DifferentialGeometry.Topology


private def realIooHomeomorph (a b : ℝ) (h : a < b) : ℝ ≃ₜ Set.Ioo a b := by
  let r := (b - a) / 2
  let c := (a + b) / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  exact (orderIsoIooNegOneOne ℝ).toHomeomorph.trans
    ((Homeomorph.image (affineHomeomorph r c hr.ne')
      (Set.Ioo (-1 : ℝ) 1)).trans
      (Homeomorph.setCongr (by
        rw [affineHomeomorph_image_Ioo r c (-1 : ℝ) 1 hr]
        congr 1 <;> dsimp [r, c] <;> ring)))

def piIooHomeomorph {ι : Type*} (a b : ι → ℝ) (h : ∀ i, a i < b i) :
    (ι → ℝ) ≃ₜ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) :=
  (Homeomorph.piCongrRight fun i => realIooHomeomorph (a i) (b i) (h i)).trans
    { toEquiv := (Equiv.Set.univPi fun i => Set.Ioo (a i) (b i)).symm
      continuous_toFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }


theorem isTopologicalBasis_pi_Ioo {ι : Type u} [Finite ι] {X : ι → Type v}
    [∀ i, LinearOrder (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, OrderTopology (X i)] [∀ i, NoMinOrder (X i)] [∀ i, NoMaxOrder (X i)] :
    IsTopologicalBasis {s : Set (∀ i, X i) |
      ∃ a b : ∀ i, X i, s = Set.pi Set.univ (fun i => Set.Ioo (a i) (b i))} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s ⟨a, b, rfl⟩
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  · intro x s hxs hs
    obtain ⟨U, hU, hUs⟩ := isOpen_pi_iff'.mp hs x hxs
    have hinterval : ∀ i, ∃ a b : X i, x i ∈ Ioo a b ∧ Ioo a b ⊆ U i :=
      fun i => mem_nhds_iff_exists_Ioo_subset.mp ((hU i).1.mem_nhds (hU i).2)
    choose a b hx hab using hinterval
    refine ⟨Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)), ⟨a, b, rfl⟩, ?_, ?_⟩
    · exact fun i _ => hx i
    · exact (Set.pi_mono fun i _ => hab i).trans hUs



variable {ι κ : Type*}

private theorem pi_Ioo_inter (a b c d : ι → ℝ) :
    (univ.pi (fun i => Ioo (a i) (b i))) ∩ (univ.pi (fun i => Ioo (c i) (d i))) =
      univ.pi (fun i => Ioo (max (a i) (c i)) (min (b i) (d i))) := by
  rw [← pi_inter_distrib]
  congr 1
  funext i
  exact Ioo_inter_Ioo

private theorem exists_pi_Ioo_eq_biInter (s : Finset κ) (hs : s.Nonempty)
    (a b : κ → ι → ℝ) :
    ∃ c d : ι → ℝ, (⋂ j ∈ s, univ.pi (fun i => Ioo (a j i) (b j i))) =
      univ.pi (fun i => Ioo (c i) (d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert j s hj ih =>
    by_cases h : s.Nonempty
    · obtain ⟨c, d, hcd⟩ := ih h
      refine ⟨fun i => max (a j i) (c i), fun i => min (b j i) (d i), ?_⟩
      rw [Finset.set_biInter_insert, hcd, pi_Ioo_inter]
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      exact ⟨a j, b j, by simp⟩


theorem nonempty_homeomorph_biInter_pi_Ioo (s : Finset κ) (a b : κ → ι → ℝ)
    (h : (⋂ j ∈ s, univ.pi (fun i => Ioo (a j i) (b j i))).Nonempty) :
    Nonempty ((⋂ j ∈ s, univ.pi (fun i => Ioo (a j i) (b j i))) ≃ₜ (ι → ℝ)) := by
  by_cases hs : s.Nonempty
  · obtain ⟨c, d, hcd⟩ := exists_pi_Ioo_eq_biInter s hs a b
    obtain ⟨x, hx⟩ := h
    rw [hcd] at hx
    have hab (i : ι) : c i < d i := (hx i (mem_univ i)).1.trans (hx i (mem_univ i)).2
    exact ⟨(Homeomorph.setCongr hcd).trans (piIooHomeomorph c d hab).symm⟩
  · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨(Homeomorph.setCongr (show (⋂ j ∈ (∅ : Finset κ),
      univ.pi (fun i => Ioo (a j i) (b j i))) = univ from by ext; simp)).trans
      (Homeomorph.Set.univ _)⟩


theorem exists_isTopologicalBasis_inter_homeomorph_of_homeomorph_pi
    {X : Type u} [TopologicalSpace X] [Finite ι] (e : X ≃ₜ (ι → ℝ)) :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧
      (∀ S ∈ B, ∀ T ∈ B, S ∩ T ∈ B) ∧
      ∀ S ∈ B, S.Nonempty → Nonempty (S ≃ₜ X) := by
  let A : Set (Set (ι → ℝ)) :=
    {S | ∃ a b : ι → ℝ, S = univ.pi (fun i => Ioo (a i) (b i))}
  refine ⟨(preimage e) '' A, e.isInducing.isTopologicalBasis isTopologicalBasis_pi_Ioo, ?_, ?_⟩
  · rintro S ⟨S', ⟨a, b, rfl⟩, rfl⟩ T ⟨T', ⟨c, d, rfl⟩, rfl⟩
    refine ⟨univ.pi (fun i => Ioo (max (a i) (c i)) (min (b i) (d i))),
      ⟨fun i => max (a i) (c i), fun i => min (b i) (d i), rfl⟩, ?_⟩
    rw [← preimage_inter, pi_Ioo_inter]
  · rintro S ⟨S', ⟨a, b, rfl⟩, rfl⟩ ⟨x, hx⟩
    have hab (i : ι) : a i < b i := (hx i (mem_univ i)).1.trans (hx i (mem_univ i)).2
    exact ⟨(e.sets rfl).trans ((piIooHomeomorph a b hab).symm.trans e.symm)⟩


theorem exists_isTopologicalBasis_inter_homeomorph_of_finiteDimensional
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] :
    ∃ B : Set (Set E), IsTopologicalBasis B ∧
      (∀ S ∈ B, ∀ T ∈ B, S ∩ T ∈ B) ∧
      ∀ S ∈ B, S.Nonempty → Nonempty (S ≃ₜ E) :=
  exists_isTopologicalBasis_inter_homeomorph_of_homeomorph_pi
    (Module.finBasis ℝ E).equivFunL.toHomeomorph

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/OpenBox.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapHomeomorph.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

theorem integralCompactlySupportedCohomology_cap_bijective_of_homeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (k m : ℕ) (e : X ≃ₜ Y)
    (cY : ∀ K : Compacts Y, integralRelativeHomology (k + m) (K : Set Y)ᶜ)
    (hY : ∀ (K L : Compacts Y) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id Y)
        (show MapsTo (ContinuousMap.id Y) (L : Set Y)ᶜ (K : Set Y)ᶜ from
          compl_subset_compl.mpr h) (cY L) = cY K)
    (hpoints : ∀ p : Y, Function.Bijective (fun z : ℤ => z • cY {p}))
    (hXcap : ∀ (cX : ∀ K : Compacts X,
        integralRelativeHomology (k + m) (K : Set X)ᶜ),
      (∀ (K L : Compacts X) (h : K ≤ L),
        integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
          (show MapsTo (ContinuousMap.id X) (L : Set X)ᶜ (K : Set X)ᶜ from
            compl_subset_compl.mpr h) (cX L) = cX K) →
      (∀ p : X, Function.Bijective (fun z : ℤ => z • cX {p})) →
      ∀ (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ]
        integralSingularHomology m X),
      (∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
        DX (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K)) →
      Function.Bijective DX)
    (DY : integralCompactlySupportedCohomology k Y →ₗ[ℤ]
      integralSingularHomology m Y)
    (hDY : ∀ (L : Compacts Y) (β : integralRelativeCohomology k (L : Set Y)ᶜ),
      DY (integralRelativeToCompactlySupportedCohomology k L β) =
        integralRelativeCohomologyCapToAbsolute (L : Set Y)ᶜ k m β (cY L)) :
    Function.Bijective DY := by
  let f : C(X, Y) := ⟨e, e.continuous⟩
  obtain ⟨cX, ⟨hX, htransport⟩, _⟩ :=
    exists_unique_compact_homology_family_of_isOpenEmbedding (k + m) f
      e.isOpenEmbedding cY hY
  have hpointsX : ∀ p : X, Function.Bijective (fun z : ℤ => z • cX {p}) := by
    intro p
    exact (compact_homology_family_local_generator_iff_of_isOpenEmbedding
      (k + m) f e.isOpenEmbedding p cX cY (htransport {p})).mpr (hpoints (f p))
  obtain ⟨DX, DY', hDX, hDY', hnat⟩ :=
    exists_integralCompactlySupportedCohomology_cap_natural
      k m f e.isOpenEmbedding cX cY hX hY htransport
  have hDXbij : Function.Bijective DX := hXcap cX hX hpointsX DX hDX
  have hhom : Function.Bijective (integralSingularHomologyMap m f) := by
    exact ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) m).obj
      integralSingularCoefficients).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)).toLinearEquiv).bijective
  have hDY'bij : Function.Bijective DY' := by
    apply (Function.Bijective.of_comp_iff DY'
      (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective k e)).mp
    have hbij := hhom.comp hDXbij
    change Function.Bijective ((integralSingularHomologyMap m f).comp DX) at hbij
    rw [hnat] at hbij
    exact hbij
  have hEq : DY = DY' := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hDY K α).trans (hDY' K α).symm)
  rw [hEq]
  exact hDY'bij

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapHomeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapCover.lean ======
section


noncomputable section

open CategoryTheory Set TopologicalSpace

namespace DifferentialGeometry.Topology

private theorem cap_cover_exists_of_degree_eq
    {S : Type} [TopologicalSpace S] (n i j : ℕ) (hdeg : n = i + j)
    (c : ∀ K : Compacts S, integralRelativeHomology n (K : Set S)ᶜ)
    (hc : ∀ (K L : Compacts S) (h : K ≤ L),
      integralRelativeHomologyMap n (ContinuousMap.id S)
          (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (c L) = c K)
    (hp : ∀ p : S, Function.Bijective (fun z : ℤ => z • c {p}))
    (hlocal : ∀ (c : ∀ K : Compacts S, integralRelativeHomology (i + j) (K : Set S)ᶜ),
      (∀ (K L : Compacts S) (h : K ≤ L),
        integralRelativeHomologyMap (i + j) (ContinuousMap.id S)
          (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (c L) = c K) →
      (∀ p : S, Function.Bijective (fun z : ℤ => z • c {p})) →
      ∀ D : integralCompactlySupportedCohomology i S →ₗ[ℤ] integralSingularHomology j S,
        (∀ (K : Compacts S) (α : integralRelativeCohomology i (K : Set S)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology i K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ i j α (c K)) → Function.Bijective D) :
    ∃ D : integralCompactlySupportedCohomology i S →ₗ[ℤ] integralSingularHomology j S,
      (∀ (K : Compacts S) (α : integralRelativeCohomology i (K : Set S)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology i K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ i j α
          ((eqToHom (congrArg (fun q => integralRelativeHomology q (K : Set S)ᶜ) hdeg)) (c K))) ∧
      Function.Bijective D := by
  subst n
  obtain ⟨D, hD, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap i j c hc
  exact ⟨D, hD, hlocal c hc hp D hD⟩

theorem integralCompactlySupportedCohomology_cap_bijective_of_two_open_cover
    {X : Type} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hlocal : ∀ (S : Set X), (S = U ∨ S = V ∨ S = U ∩ V) →
      ∀ (i j : ℕ), i + j = n →
      ∀ (cS : ∀ K : Compacts S, integralRelativeHomology (i + j) (K : Set S)ᶜ),
      (∀ (K L : Compacts S) (h : K ≤ L),
        integralRelativeHomologyMap (i + j) (ContinuousMap.id S)
          (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (cS L) = cS K) →
      (∀ p : S, Function.Bijective (fun z : ℤ => z • cS {p})) →
      ∀ D : integralCompactlySupportedCohomology i S →ₗ[ℤ] integralSingularHomology j S,
        (∀ (K : Compacts S) (α : integralRelativeCohomology i (K : Set S)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology i K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ i j α (cS K)) → Function.Bijective D)
    (hvanish : ∀ q : ℕ, n < q →
      Subsingleton (integralCompactlySupportedCohomology q ↥(U ∩ V)))
    (k m : ℕ) (hkm : k + m = n)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ)
    (hXfamily : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
          (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hpoint : ∀ p : X, Function.Bijective (fun z : ℤ => z • cX {p}))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K)) :
    Function.Bijective DX := by
  obtain ⟨cU, ⟨hcU, hcUX⟩, _⟩ :=
    exists_unique_compact_homology_family_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal cX hXfamily
  have hpU (p : U) : Function.Bijective (fun z : ℤ => z • cU {p}) :=
    (compact_homology_family_local_generator_iff_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal p
      cU cX (hcUX {p})).mpr (hpoint p)
  obtain ⟨DU, hDU, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m cU hcU
  have hbijDU := hlocal U (Or.inl rfl) k m hkm cU hcU hpU DU hDU
  obtain ⟨cV, ⟨hcV, hcVX⟩, _⟩ :=
    exists_unique_compact_homology_family_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal cX hXfamily
  have hpV (p : V) : Function.Bijective (fun z : ℤ => z • cV {p}) :=
    (compact_homology_family_local_generator_iff_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal p
      cV cX (hcVX {p})).mpr (hpoint p)
  obtain ⟨DV, hDV, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m cV hcV
  have hbijDV := hlocal V (Or.inr (Or.inl rfl)) k m hkm cV hcV hpV DV hDV
  obtain ⟨cW, ⟨hcW, hcWX⟩, _⟩ :=
    exists_unique_compact_homology_family_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion (U ∩ V)) (hU.inter hV).isOpenEmbedding_subtypeVal cX hXfamily
  have hpW (p : ↥(U ∩ V)) : Function.Bijective (fun z : ℤ => z • cW {p}) :=
    (compact_homology_family_local_generator_iff_of_isOpenEmbedding (k + m)
      (singularSubspaceInclusion (U ∩ V)) (hU.inter hV).isOpenEmbedding_subtypeVal p
      cW cX (hcWX {p})).mpr (hpoint p)
  obtain ⟨DW, hDW, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m cW hcW
  have hbijDW := hlocal (U ∩ V) (Or.inr (Or.inr rfl)) k m hkm cW hcW hpW DW hDW
  cases m with
  | zero =>
    let _ := hvanish (k + 1) (by omega)
    exact integralCompactlySupportedCohomology_cap_bijective_zero_of_two_open_cover
      k U V hU hV hcover cX cU cV cW hXfamily hcUX hcVX hcWX
      DX DU DV DW hDX hDU hDV hDW hbijDW.surjective hbijDU hbijDV
  | succ r =>
    have hdeg : k + r + 1 = (k + 1) + r := by omega
    obtain ⟨EU, hEU, hbijEU⟩ := cap_cover_exists_of_degree_eq
      (k + r + 1) (k + 1) r hdeg cU hcU hpU
      (hlocal U (Or.inl rfl) (k + 1) r (by omega))
    obtain ⟨EV, hEV, hbijEV⟩ := cap_cover_exists_of_degree_eq
      (k + r + 1) (k + 1) r hdeg cV hcV hpV
      (hlocal V (Or.inr (Or.inl rfl)) (k + 1) r (by omega))
    obtain ⟨EW, hEW, hbijEW⟩ := cap_cover_exists_of_degree_eq
      (k + r + 1) (k + 1) r hdeg cW hcW hpW
      (hlocal (U ∩ V) (Or.inr (Or.inr rfl)) (k + 1) r (by omega))
    exact integralCompactlySupportedCohomology_cap_bijective_succ_of_two_open_cover
      k r U V hU hV hcover cX cU cV cW hXfamily hcUX hcVX hcWX
      DX DU DV DW EU EV EW hDX hDU hDV hDW hEU hEV hEW
      hbijDW.surjective hbijDU hbijDV hbijEW hbijEU.injective hbijEV.injective

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapCover.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapBasis.lean ======
section


noncomputable section

open Set TopologicalSpace

namespace DifferentialGeometry.Topology

private theorem compact_support_cap_bijective_preimage_subtypeVal
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S T : Set X) (hTS : T ⊆ S) (k m : ℕ)
    (hTcap : ∀ (c : ∀ K : Compacts T, integralRelativeHomology (k + m) (K : Set T)ᶜ),
      (∀ (K L : Compacts T) (h : K ≤ L),
        integralRelativeHomologyMap (k + m) (ContinuousMap.id T)
          (show (L : Set T)ᶜ ⊆ (K : Set T)ᶜ from compl_subset_compl.mpr h) (c L) = c K) →
      (∀ p : T, Function.Bijective (fun z : ℤ => z • c {p})) →
      ∀ D : integralCompactlySupportedCohomology k T →ₗ[ℤ] integralSingularHomology m T,
        (∀ (K : Compacts T) (α : integralRelativeCohomology k (K : Set T)ᶜ),
          D (integralRelativeToCompactlySupportedCohomology k K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set T)ᶜ k m α (c K)) →
        Function.Bijective D)
    (c : ∀ K : Compacts ((Subtype.val : S → X) ⁻¹' T),
      integralRelativeHomology (k + m) (K : Set ((Subtype.val : S → X) ⁻¹' T))ᶜ)
    (hc : ∀ (K L : Compacts ((Subtype.val : S → X) ⁻¹' T)) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id ((Subtype.val : S → X) ⁻¹' T))
        (show (L : Set ((Subtype.val : S → X) ⁻¹' T))ᶜ ⊆
          (K : Set ((Subtype.val : S → X) ⁻¹' T))ᶜ from compl_subset_compl.mpr h) (c L) = c K)
    (hp : ∀ p : ((Subtype.val : S → X) ⁻¹' T), Function.Bijective (fun z : ℤ => z • c {p}))
    (D : integralCompactlySupportedCohomology k ((Subtype.val : S → X) ⁻¹' T) →ₗ[ℤ]
      integralSingularHomology m ((Subtype.val : S → X) ⁻¹' T))
    (hD : ∀ (K : Compacts ((Subtype.val : S → X) ⁻¹' T))
      (α : integralRelativeCohomology k (K : Set ((Subtype.val : S → X) ⁻¹' T))ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set ((Subtype.val : S → X) ⁻¹' T))ᶜ k m α (c K)) :
    Function.Bijective D := by
  let e := _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (show T ⊆ range (Subtype.val : S → X) from fun x hx => ⟨⟨x, hTS hx⟩, rfl⟩)
  exact integralCompactlySupportedCohomology_cap_bijective_of_homeomorph
    k m e.symm c hc hp hTcap D hD


private theorem compact_support_cap_bijective_of_directed_sUnion
    {X : Type} [TopologicalSpace X] [T2Space X]
    (k m : ℕ) (S : Set (Set X))
    (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ U ∈ S, IsOpen U)
    (hlocal : ∀ U ∈ S, ∀
      (c : ∀ K : Compacts U, integralRelativeHomology (k + m) (K : Set U)ᶜ),
      (∀ (K L : Compacts U) (h : K ≤ L),
        integralRelativeHomologyMap (k + m) (ContinuousMap.id U)
          (show (L : Set U)ᶜ ⊆ (K : Set U)ᶜ from compl_subset_compl.mpr h) (c L) = c K) →
      (∀ p : U, Function.Bijective (fun z : ℤ => z • c {p})) →
      ∀ D : integralCompactlySupportedCohomology k U →ₗ[ℤ] integralSingularHomology m U,
        (∀ (K : Compacts U) (α : integralRelativeCohomology k (K : Set U)ᶜ),
          D (integralRelativeToCompactlySupportedCohomology k K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m α (c K)) →
          Function.Bijective D)
    (cS : ∀ K : Compacts (⋃₀ S), integralRelativeHomology (k + m) (K : Set (⋃₀ S))ᶜ)
    (hS : ∀ (K L : Compacts (⋃₀ S)) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id (⋃₀ S))
        (show (L : Set (⋃₀ S))ᶜ ⊆ (K : Set (⋃₀ S))ᶜ from
          compl_subset_compl.mpr h) (cS L) = cS K)
    (hgen : ∀ p : ⋃₀ S, Function.Bijective (fun z : ℤ => z • cS {p}))
    (D : integralCompactlySupportedCohomology k (⋃₀ S) →ₗ[ℤ]
      integralSingularHomology m (⋃₀ S))
    (hD : ∀ (K : Compacts (⋃₀ S)) (α : integralRelativeCohomology k (K : Set (⋃₀ S))ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set (⋃₀ S))ᶜ k m α (cS K)) :
    Function.Bijective D := by
  let U : S → Set (⋃₀ S) := fun i => Subtype.val ⁻¹' (i : Set X)
  have hU (i : S) : IsOpen (U i) := (hopen i i.property).preimage continuous_subtype_val
  have hUdir : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨W, hWS, hiW, hjW⟩ := hdir i i.property j j.property
    exact ⟨⟨W, hWS⟩, preimage_mono hiW, preimage_mono hjW⟩
  have hcover : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨V, hVS, hpV⟩ := p.property
    exact mem_iUnion.mpr ⟨⟨V, hVS⟩, hpV⟩
  apply integralCompactlySupportedCohomology_cap_bijective_of_local_generators_of_directed_open_cover
    k m U hU hUdir hcover cS hS hgen D hD
  intro i ci hi hgi Di hDi
  let e : U i ≃ₜ (i : Set X) :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by simpa only [Subtype.range_val] using subset_sUnion_of_mem i.property)
  exact integralCompactlySupportedCohomology_cap_bijective_of_homeomorph
    k m e.symm ci hi hgi (hlocal i i.property) Di hDi



theorem integralCompactlySupportedCohomology_cap_bijective_of_basis
    {X : Type} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (B : Set (Set X)) (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B ∨ U ∩ V = ∅)
    (hseed : ∀ S ∈ B, ∀ i j : ℕ, i + j = n →
      ∀ (c : ∀ K : Compacts S, integralRelativeHomology (i + j) (K : Set S)ᶜ),
      (∀ (K L : Compacts S) (h : K ≤ L),
        integralRelativeHomologyMap (i + j) (ContinuousMap.id S)
          (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (c L) = c K) →
      (∀ p : S, Function.Bijective (fun z : ℤ => z • c {p})) →
      ∀ D : integralCompactlySupportedCohomology i S →ₗ[ℤ] integralSingularHomology j S,
        (∀ (K : Compacts S) (α : integralRelativeCohomology i (K : Set S)ᶜ),
          D (integralRelativeToCompactlySupportedCohomology i K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ i j α (c K)) →
          Function.Bijective D)
    (hvanish : ∀ q : ℕ, n < q → ∀ S : Set X, IsOpen S →
      Subsingleton (integralCompactlySupportedCohomology q S))
    (W : Set X) (hW : IsOpen W) (k m : ℕ) (hkm : k + m = n)
    (cW : ∀ K : Compacts W, integralRelativeHomology (k + m) (K : Set W)ᶜ)
    (hWfamily : ∀ (K L : Compacts W) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id W)
        (show (L : Set W)ᶜ ⊆ (K : Set W)ᶜ from compl_subset_compl.mpr h) (cW L) = cW K)
    (hpoint : ∀ p : W, Function.Bijective (fun z : ℤ => z • cW {p}))
    (DW : integralCompactlySupportedCohomology k W →ₗ[ℤ] integralSingularHomology m W)
    (hDW : ∀ (K : Compacts W) (α : integralRelativeCohomology k (K : Set W)ᶜ),
      DW (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set W)ᶜ k m α (cW K)) :
    Function.Bijective DW := by
  let P : Set X → Prop := fun S => ∀ i j : ℕ, i + j = n →
    ∀ (c : ∀ K : Compacts S, integralRelativeHomology (i + j) (K : Set S)ᶜ),
    (∀ (K L : Compacts S) (h : K ≤ L),
      integralRelativeHomologyMap (i + j) (ContinuousMap.id S)
        (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (c L) = c K) →
    (∀ p : S, Function.Bijective (fun z : ℤ => z • c {p})) →
    ∀ D : integralCompactlySupportedCohomology i S →ₗ[ℤ] integralSingularHomology j S,
      (∀ (K : Compacts S) (α : integralRelativeCohomology i (K : Set S)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology i K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ i j α (c K)) →
        Function.Bijective D
  have hempty : P ∅ := by
    have hP : P (⋃₀ (∅ : Set (Set X))) := by
      intro i j _
      exact compact_support_cap_bijective_of_directed_sUnion (X := X) i j ∅
        (by intro U hU; exact hU.elim)
        (by intro U hU; exact hU.elim)
        (by intro U hU; exact hU.elim)
    simpa only [Set.sUnion_empty] using hP
  have hunion : ∀ U V : Set X, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) →
      P (U ∪ V) := by
    intro U V hU hV hPU hPV hPI i j hij c hc hp D hD
    let A : Set ↥(U ∪ V) := Subtype.val ⁻¹' U
    let C : Set ↥(U ∪ V) := Subtype.val ⁻¹' V
    have hA : IsOpen A := hU.preimage continuous_subtype_val
    have hC : IsOpen C := hV.preimage continuous_subtype_val
    apply integralCompactlySupportedCohomology_cap_bijective_of_two_open_cover
      n A C hA hC (fun p => p.property) ?_ ?_ i j hij c hc hp D hD
    · intro T hT a b hab
      rcases hT with rfl | rfl | rfl
      · exact compact_support_cap_bijective_preimage_subtypeVal (U ∪ V) U
          subset_union_left a b (hPU a b hab)
      · exact compact_support_cap_bijective_preimage_subtypeVal (U ∪ V) V
          subset_union_right a b (hPV a b hab)
      · exact compact_support_cap_bijective_preimage_subtypeVal (U ∪ V) (U ∩ V)
          (inter_subset_left.trans subset_union_left) a b (hPI a b hab)
    · intro q hq
      let e : ↥(A ∩ C) ≃ₜ ↥(U ∩ V) :=
        _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
          (show U ∩ V ⊆ range (Subtype.val : ↥(U ∪ V) → X) from
            fun x hx => ⟨⟨x, Or.inl hx.1⟩, rfl⟩)
      let _ := hvanish q hq (U ∩ V) (hU.inter hV)
      exact (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective q e).injective.subsingleton
  have hdirected : ∀ S : Set (Set X), S.Nonempty → DirectedOn (· ⊆ ·) S →
      (∀ U ∈ S, IsOpen U ∧ P U) → P (⋃₀ S) := by
    intro S _ hdir hS i j hij
    exact compact_support_cap_bijective_of_directed_sUnion i j S hdir
      (fun U hU => (hS U hU).1) (fun U hU => (hS U hU).2 i j hij)
  exact (hB.isOpen_induction_of_union_of_directed_sUnion hinter hempty hseed hunion
    hdirected hW) k m hkm cW hWfamily hpoint DW hDW

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapBasis.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/EuclideanOpen.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

theorem integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_finrank_lt
    (S : Set E) (hS : IsOpen S) (n : ℕ) (hn : Module.finrank ℝ E < n) :
    Subsingleton (integralCompactlySupportedCohomology n S) := by
  obtain ⟨B, hB, hinter, hhomeo⟩ :=
    exists_isTopologicalBasis_inter_homeomorph_of_finiteDimensional (E := E)
  apply integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_basis hB
    (fun U hU V hV => Or.inl (hinter U hU V hV)) (Module.finrank ℝ E) ?_ hS n hn
  intro U hU k hk
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact integralCompactlySupportedCohomology_subsingleton_of_isEmpty k
  · obtain ⟨e⟩ := hhomeo U hU hUne
    let ι := Module.Free.ChooseBasisIndex ℝ E
    let b : Module.Basis ι ℝ E := Module.Free.chooseBasis ℝ E
    let c : E ≃L[ℝ] (ι → ℝ) := b.equivFunL
    have hdim : k ≠ Module.finrank ℝ (ι → ℝ) := by
      rw [← c.toLinearEquiv.finrank_eq]
      exact hk.ne'
    exact integralCompactlySupportedCohomology_subsingleton_of_homeomorph_of_ne_finrank
      (c.symm.toHomeomorph.trans e.symm) k hdim

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

namespace DifferentialGeometry.Topology

private theorem compact_support_euclidean_open_seed
    {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    (S : Set E) (hS : S.Nonempty → Nonempty (S ≃ₜ E))
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cS : ∀ K : Compacts S, integralRelativeHomology (k + m) (K : Set S)ᶜ)
    (hcS : ∀ (K L : Compacts S) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id S)
        (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (cS L) = cS K)
    (hpS : ∀ p : S, Function.Bijective (fun z : ℤ => z • cS {p}))
    (D : integralCompactlySupportedCohomology k S →ₗ[ℤ] integralSingularHomology m S)
    (hD : ∀ (K : Compacts S) (α : integralRelativeCohomology k (K : Set S)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ k m α (cS K)) :
    Function.Bijective D := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · let _ := integralCompactlySupportedCohomology_subsingleton_of_isEmpty
      (X := (∅ : Set E)) k
    let _ : Subsingleton (integralSingularHomology m (∅ : Set E)) := by
      cases m with
      | zero =>
        let e := integralTotallyDisconnectedZeroEquiv (X := (∅ : Set E))
        exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
      | succ n =>
        exact integralSingularHomology_subsingleton_of_totallyDisconnected (n + 1)
          (Nat.succ_ne_zero n) (∅ : Set E)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨e⟩ := hS hSne
    let ι := Module.Free.ChooseBasisIndex ℝ E
    let b : Module.Basis ι ℝ E := Module.Free.chooseBasis ℝ E
    let c : E ≃L[ℝ] (ι → ℝ) := b.equivFunL
    have hdim : k + m = Module.finrank ℝ (ι → ℝ) :=
      hkm.trans c.toLinearEquiv.finrank_eq
    let eS : (ι → ℝ) ≃ₜ S := c.symm.toHomeomorph.trans e.symm
    obtain ⟨D', ⟨hD', hbij⟩, _⟩ :=
      exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_homeomorph_of_local_generator
        eS k m hdim 0 cS hcS (hpS (eS 0))
    have heq : D = D' := integralCompactlySupportedCohomology_hom_ext k
      (fun K α => (hD K α).trans (hD' K α).symm)
    exact heq.symm ▸ hbij

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

namespace DifferentialGeometry.Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

theorem integralCompactlySupportedCohomology_cap_bijective_of_isOpen
    (S : Set E) (hS : IsOpen S) (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cS : ∀ K : Compacts S, integralRelativeHomology (k + m) (K : Set S)ᶜ)
    (hcS : ∀ (K L : Compacts S) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id S)
        (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (cS L) = cS K)
    (hpS : ∀ p : S, Function.Bijective (fun z : ℤ => z • cS {p}))
    (D : integralCompactlySupportedCohomology k S →ₗ[ℤ] integralSingularHomology m S)
    (hD : ∀ (K : Compacts S) (α : integralRelativeCohomology k (K : Set S)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ k m α (cS K)) :
    Function.Bijective D := by
  obtain ⟨B, hB, hinter, hhomeo⟩ :=
    exists_isTopologicalBasis_inter_homeomorph_of_finiteDimensional (E := E)
  exact integralCompactlySupportedCohomology_cap_bijective_of_basis
    (Module.finrank ℝ E) B hB (fun U hU V hV => Or.inl (hinter U hU V hV))
    (fun U hU i j hij c hc hp DU hDU =>
      compact_support_euclidean_open_seed U (hhomeo U hU) i j hij c hc hp DU hDU)
    (fun q hq U hU => integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_finrank_lt
      U hU q hq) S hS k m hkm cS hcS hpS D hD

theorem exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_isOpen
    (S : Set E) (hS : IsOpen S) (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cS : ∀ K : Compacts S, integralRelativeHomology (k + m) (K : Set S)ᶜ)
    (hcS : ∀ (K L : Compacts S) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id S)
        (show (L : Set S)ᶜ ⊆ (K : Set S)ᶜ from compl_subset_compl.mpr h) (cS L) = cS K)
    (hpS : ∀ p : S, Function.Bijective (fun z : ℤ => z • cS {p})) :
    ∃! D : integralCompactlySupportedCohomology k S →ₗ[ℤ] integralSingularHomology m S,
      (∀ (K : Compacts S) (α : integralRelativeCohomology k (K : Set S)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set S)ᶜ k m α (cS K)) ∧
      Function.Bijective D := by
  obtain ⟨D, hD, huniq⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m cS hcS
  exact ⟨D, ⟨hD, integralCompactlySupportedCohomology_cap_bijective_of_isOpen
    S hS k m hkm cS hcS hpS D hD⟩, fun D' hD' => huniq D' hD'.1⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/EuclideanOpen.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/LocalOrientation.lean ======
section


noncomputable section

open CategoryTheory Set Bundle Module
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

open Classical in
theorem integralLocalHomology_generator_of_orientation_coordinates
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (p x : M) (hx : x ∈ (chartAt E p).source)
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E))
    (hc : Function.Bijective (fun z : ℤ => z • c))
    (a : integralLocalHomology (Module.finrank ℝ E) x)
    (ha : ((integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
        (show MapsTo (Homeomorph.subRight (chartAt E p x))
          ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E p) x hx).hom.hom) a =
        if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
          o) = ω then c else -c) :
    Function.Bijective (fun z : ℤ => z • a) := by
  classical
  let J := integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
      (chartAt E p) x hx ≪≫
    integralRelativeHomologyHomeomorphIso (Module.finrank ℝ E)
      (Homeomorph.subRight (chartAt E p x)) ({chartAt E p x}ᶜ : Set E) {0}ᶜ
      (fun _ hz => sub_ne_zero.mpr hz)
      (fun z hz heq => by
        apply hz
        change z + chartAt E p x = chartAt E p x at heq
        exact add_right_cancel (heq.trans (zero_add _).symm))
  let d := if (Orientation.map _
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv o) = ω
    then c else -c
  have hgen : Function.Bijective (fun z : ℤ => z • d) := by
    dsimp only [d]
    split_ifs
    · exact hc
    · refine ⟨?_, ?_⟩
      · intro z w h
        apply neg_injective
        apply hc.1
        simpa only [neg_zsmul, zsmul_neg] using h
      · intro b
        obtain ⟨z, hz⟩ := hc.2 b
        exact ⟨-z, by simpa only [neg_zsmul, zsmul_neg, neg_neg] using hz⟩
  have hJ : J.toLinearEquiv a = d := ha
  have hcomp : J.toLinearEquiv ∘ (fun z : ℤ => z • a) = fun z : ℤ => z • d := by
    funext z
    rw [Function.comp_apply, map_zsmul, hJ]
  rw [← hcomp] at hgen
  exact (J.toLinearEquiv.bijective.of_comp_iff' _).mp hgen

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/LocalOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactHomologyFamily.lean ======
section


noncomputable section

open Bundle Set TopologicalSpace Module
open scoped Manifold

universe u

namespace DifferentialGeometry.Topology

theorem exists_unique_compact_homology_family_of_locally_realized_family
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    (n : ℕ) (hn : finrank ℝ E ≤ n) (μ : ∀ x : X, integralLocalHomology n x)
    (hlocal : ∀ x : X, ∃ L : Set X, IsCompact L ∧ x ∈ interior L ∧
      ∃ a : integralRelativeHomology n Lᶜ, ∀ y (hy : y ∈ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show Lᶜ ⊆ ({y}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) a = μ y) :
    ∃! c : ∀ K : Compacts X, integralRelativeHomology n (K : Set X)ᶜ,
      (∀ (K L : Compacts X) (h : K ≤ L),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (c L) = c K) ∧
      ∀ (K : Compacts X) (x : X) (hx : x ∈ K),
        integralRelativeHomologyMap n (ContinuousMap.id X)
          (show (K : Set X)ᶜ ⊆ ({x}ᶜ : Set X) from
            compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) (c K) = μ x := by
  have hex (K : Compacts X) := exists_unique_compact_class_of_locally_realized_family
    (E := E) n hn (K : Set X) K.isCompact μ (fun x _ => by
      obtain ⟨L, hL, hx, a, ha⟩ := hlocal x
      exact ⟨L, hL, hx, a, fun y hy => ha y hy.2⟩)
  choose c hc huniq using hex
  refine ⟨c, ⟨?_, hc⟩, ?_⟩
  · intro K L hKL
    apply huniq K
    intro x hx
    have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp n
      (ContinuousMap.id X) (ContinuousMap.id X)
      (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr hKL)
      (show (K : Set X)ᶜ ⊆ ({x}ᶜ : Set X) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hx))) (c L)
    exact hcomp.symm.trans (hc L x (hKL hx))
  · intro d hd
    funext K
    exact huniq K (d K) (hd.2 K)

theorem exists_compact_homology_family_of_simplyConnected
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [SimplyConnectedSpace M] :
    ∃ c : ∀ K : Compacts M, integralRelativeHomology (Module.finrank ℝ E) (K : Set M)ᶜ,
      (∀ (K L : Compacts M) (h : K ≤ L),
        integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
          (show (L : Set M)ᶜ ⊆ (K : Set M)ᶜ from compl_subset_compl.mpr h) (c L) = c K) ∧
      ∀ p : M, Function.Bijective (fun z : ℤ => z • c {p}) := by
  let p := Classical.arbitrary M
  let ω := (Module.finBasis ℝ E).orientation
  let ωp := Orientation.map (Fin (Module.finrank ℝ E))
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using
        mem_chart_source E p)).symm.toLinearEquiv ω
  obtain ⟨o, _, hlocal⟩ := exists_tangent_orientation_locality_of_simplyConnected p ωp
  obtain ⟨a, ha⟩ := exists_integralLocalHomology_generator (0 : E)
  obtain ⟨μ, ⟨hmaps, hreal⟩, _⟩ :=
    exists_locally_realized_family_of_tangent_orientation_locality o ω a hlocal
  obtain ⟨c, ⟨hc, hpoints⟩, _⟩ :=
    exists_unique_compact_homology_family_of_locally_realized_family
      (E := E) (Module.finrank ℝ E) le_rfl μ hreal
  refine ⟨c, hc, ?_⟩
  intro x
  have hpoint := hpoints {x} x (by simp)
  rw [integralRelativeHomologyMap_id] at hpoint
  simp only [LinearMap.id_apply] at hpoint
  rw [hpoint]
  exact integralLocalHomology_generator_of_orientation_coordinates
    x x (mem_chart_source E x) (o x) ω a ha (μ x) (hmaps x x (mem_chart_source E x))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactHomologyFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ChartBasis.lean ======
section


open Set TopologicalSpace

namespace ChartedSpace

theorem exists_isTopologicalBasis_homeomorph_open
    (H M : Type*) [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] :
    ∃ B : Set (Set M), IsTopologicalBasis B ∧
      (∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B) ∧
      ∀ U ∈ B, ∃ S : Set H, IsOpen S ∧ Nonempty (U ≃ₜ S) := by
  let B : Set (Set M) := {U | IsOpen U ∧ ∃ p : M, U ⊆ (chartAt H p).source}
  refine ⟨B, ?_, ?_, ?_⟩
  · apply isTopologicalBasis_of_isOpen_of_nhds (s := B) (fun _ h => h.1)
    intro x U hx hU
    exact ⟨U ∩ (chartAt H x).source,
      ⟨hU.inter (chartAt H x).open_source, x, inter_subset_right⟩,
      ⟨hx, mem_chart_source H x⟩, inter_subset_left⟩
  · rintro U ⟨hU, p, hp⟩ V ⟨hV, _⟩
    exact ⟨hU.inter hV, p, inter_subset_left.trans hp⟩
  · rintro U ⟨hU, p, hp⟩
    exact ⟨(chartAt H p) '' U, (chartAt H p).isOpen_image_of_subset_source hU hp,
      ⟨(chartAt H p).homeomorphOfImageSubsetSource hp rfl⟩⟩

end ChartedSpace

namespace ModelWithCorners

theorem exists_isTopologicalBasis_homeomorph_open
    {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    ∃ B : Set (Set M), IsTopologicalBasis B ∧
      (∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B) ∧
      ∀ U ∈ B, ∃ S : Set E, IsOpen S ∧ Nonempty (U ≃ₜ S) := by
  obtain ⟨B, hB, hinter, hchart⟩ := ChartedSpace.exists_isTopologicalBasis_homeomorph_open H M
  refine ⟨B, hB, hinter, ?_⟩
  intro U hU
  obtain ⟨S, hS, ⟨e⟩⟩ := hchart U hU
  exact ⟨I.toHomeomorph '' S, I.toHomeomorph.isOpenMap _ hS,
    ⟨e.trans (I.toHomeomorph.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
      (subset_univ S) rfl)⟩⟩

end ModelWithCorners
end
-- ====== end DifferentialGeometry/Topology/Manifold/ChartBasis.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/Manifold.lean ======
section


noncomputable section

open Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

variable {E M : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

omit [ChartedSpace E M] in
private theorem compact_support_vanishing_of_chart_basis
    {B : Set (Set M)} (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hchart : ∀ U ∈ B, ∃ S : Set E, IsOpen S ∧ Nonempty (U ≃ₜ S))
    (W : Set M) (hW : IsOpen W) (n : ℕ) (hn : Module.finrank ℝ E < n) :
    Subsingleton (integralCompactlySupportedCohomology n W) := by
  apply integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_basis hB
    (fun U hU V hV => Or.inl (hinter U hU V hV)) (Module.finrank ℝ E) ?_ hW n hn
  intro U hU k hk
  obtain ⟨S, hS, ⟨e⟩⟩ := hchart U hU
  let _ := integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_finrank_lt S hS k hk
  exact (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective k e).injective.subsingleton

theorem integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_chartedSpace
    (W : Set M) (hW : IsOpen W) (n : ℕ) (hn : Module.finrank ℝ E < n) :
    Subsingleton (integralCompactlySupportedCohomology n W) := by
  obtain ⟨B, hB, hinter, hchart⟩ := ChartedSpace.exists_isTopologicalBasis_homeomorph_open E M
  exact compact_support_vanishing_of_chart_basis hB hinter hchart W hW n hn

theorem integralCompactlySupportedCohomology_subsingleton_of_chartedSpace
    (n : ℕ) (hn : Module.finrank ℝ E < n) :
    Subsingleton (integralCompactlySupportedCohomology n M) := by
  let _ := integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_chartedSpace
    (E := E) (univ : Set M) isOpen_univ n hn
  exact (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective n
    (Homeomorph.Set.univ M).symm).injective.subsingleton

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

universe u v

namespace DifferentialGeometry.Topology

variable {E M : Type u} {H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M]

theorem integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_boundaryless
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (W : Set M) (hW : IsOpen W) (n : ℕ) (hn : Module.finrank ℝ E < n) :
    Subsingleton (integralCompactlySupportedCohomology n W) := by
  obtain ⟨B, hB, hinter, hchart⟩ := I.exists_isTopologicalBasis_homeomorph_open M
  exact compact_support_vanishing_of_chart_basis hB hinter hchart W hW n hn

theorem integralCompactlySupportedCohomology_subsingleton_of_boundaryless
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (n : ℕ) (hn : Module.finrank ℝ E < n) :
    Subsingleton (integralCompactlySupportedCohomology n M) := by
  let _ := integralCompactlySupportedCohomology_subsingleton_of_isOpen_of_boundaryless
    I (univ : Set M) isOpen_univ n hn
  exact (integralCompactlySupportedCohomologyPushforward_homeomorph_bijective n
    (Homeomorph.Set.univ M).symm).injective.subsingleton

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace

namespace DifferentialGeometry.Topology

variable {E X : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X]

private theorem compact_support_cap_bijective_of_chart_basis
    (B : Set (Set X)) (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hchart : ∀ U ∈ B, ∃ S : Set E, IsOpen S ∧ Nonempty (U ≃ₜ S))
    (W : Set X) (hW : IsOpen W) (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cW : ∀ K : Compacts W, integralRelativeHomology (k + m) (K : Set W)ᶜ)
    (hcW : ∀ (K L : Compacts W) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id W)
        (show (L : Set W)ᶜ ⊆ (K : Set W)ᶜ from compl_subset_compl.mpr h) (cW L) = cW K)
    (hpW : ∀ p : W, Function.Bijective (fun z : ℤ => z • cW {p}))
    (D : integralCompactlySupportedCohomology k W →ₗ[ℤ] integralSingularHomology m W)
    (hD : ∀ (K : Compacts W) (α : integralRelativeCohomology k (K : Set W)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set W)ᶜ k m α (cW K)) :
    Function.Bijective D := by
  apply integralCompactlySupportedCohomology_cap_bijective_of_basis
    (Module.finrank ℝ E) B hB (fun U hU V hV => Or.inl (hinter U hU V hV))
    ?_ ?_ W hW k m hkm cW hcW hpW D hD
  · intro U hU i j hij c hc hp DU hDU
    obtain ⟨S, hS, ⟨e⟩⟩ := hchart U hU
    exact integralCompactlySupportedCohomology_cap_bijective_of_homeomorph
      i j e.symm c hc hp
      (fun cS hcS hpS DS hDS => integralCompactlySupportedCohomology_cap_bijective_of_isOpen
        S hS i j hij cS hcS hpS DS hDS) DU hDU
  · intro q hq S hS
    exact compact_support_vanishing_of_chart_basis hB hinter hchart S hS q hq

variable [ChartedSpace E X]

theorem integralCompactlySupportedCohomology_cap_bijective_of_isOpen_of_chartedSpace
    (W : Set X) (hW : IsOpen W) (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cW : ∀ K : Compacts W, integralRelativeHomology (k + m) (K : Set W)ᶜ)
    (hcW : ∀ (K L : Compacts W) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id W)
        (show (L : Set W)ᶜ ⊆ (K : Set W)ᶜ from compl_subset_compl.mpr h) (cW L) = cW K)
    (hpW : ∀ p : W, Function.Bijective (fun z : ℤ => z • cW {p}))
    (D : integralCompactlySupportedCohomology k W →ₗ[ℤ] integralSingularHomology m W)
    (hD : ∀ (K : Compacts W) (α : integralRelativeCohomology k (K : Set W)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set W)ᶜ k m α (cW K)) :
    Function.Bijective D := by
  obtain ⟨B, hB, hinter, hchart⟩ := ChartedSpace.exists_isTopologicalBasis_homeomorph_open E X
  exact compact_support_cap_bijective_of_chart_basis B hB hinter hchart
    W hW k m hkm cW hcW hpW D hD

theorem integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ)
    (hcX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hpX : ∀ p : X, Function.Bijective (fun z : ℤ => z • cX {p}))
    (D : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (hD : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K)) :
    Function.Bijective D := by
  apply integralCompactlySupportedCohomology_cap_bijective_of_homeomorph
    k m (Homeomorph.Set.univ X) cX hcX hpX ?_ D hD
  intro c hc hp DU hDU
  exact integralCompactlySupportedCohomology_cap_bijective_of_isOpen_of_chartedSpace
    (univ : Set X) isOpen_univ k m hkm c hc hp DU hDU

theorem exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ)
    (hcX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hpX : ∀ p : X, Function.Bijective (fun z : ℤ => z • cX {p})) :
    ∃! D : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X,
      (∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
        D (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX K)) ∧
      Function.Bijective D := by
  obtain ⟨D, hD, huniq⟩ := exists_unique_integralCompactlySupportedCohomology_cap k m cX hcX
  exact ⟨D, ⟨hD, integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
    k m hkm cX hcX hpX D hD⟩, fun D' hD' => huniq D' hD'.1⟩

end DifferentialGeometry.Topology

end

noncomputable section

open Set TopologicalSpace
open scoped Manifold

namespace DifferentialGeometry.Topology

theorem exists_integralCompactlySupportedCohomology_cap_bijective_of_simplyConnected
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [SimplyConnectedSpace M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E) :
    ∃ c : ∀ K : Compacts M, integralRelativeHomology (k + m) (K : Set M)ᶜ,
      (∀ (K L : Compacts M) (h : K ≤ L),
        integralRelativeHomologyMap (k + m) (ContinuousMap.id M)
          (show (L : Set M)ᶜ ⊆ (K : Set M)ᶜ from compl_subset_compl.mpr h) (c L) = c K) ∧
      (∀ p : M, Function.Bijective (fun z : ℤ => z • c {p})) ∧
      ∃! D : integralCompactlySupportedCohomology k M →ₗ[ℤ] integralSingularHomology m M,
        (∀ (K : Compacts M) (α : integralRelativeCohomology k (K : Set M)ᶜ),
          D (integralRelativeToCompactlySupportedCohomology k K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set M)ᶜ k m α (c K)) ∧
        Function.Bijective D := by
  have hex := exists_compact_homology_family_of_simplyConnected (E := E) (M := M)
  rw [← hkm] at hex
  obtain ⟨c, hc, hp⟩ := hex
  exact ⟨c, hc, hp,
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
      (E := E) k m hkm c hc hp⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/Manifold.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ManifoldCapDuality.lean ======
section


noncomputable section

open CategoryTheory Set TopologicalSpace
open scoped Manifold

namespace DifferentialGeometry.Topology

theorem integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    {E X : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (a : integralSingularHomology (k + m) X)
    (ha : ∀ p : X, Function.Bijective (fun z : ℤ =>
      z • integralAbsoluteToRelative (k + m) ({p}ᶜ : Set X) a)) :
    Function.Bijective (fun α : integralSingularCohomology k X =>
      integralSingularCohomologyCapProduct k m α a) := by
  let cX (K : Compacts X) : integralRelativeHomology (k + m) (K : Set X)ᶜ :=
    integralAbsoluteToRelative (k + m) (K : Set X)ᶜ a
  have hcX (K L : Compacts X) (h : K ≤ L) :
      integralRelativeHomologyMap (k + m) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K := by
    have hn := LinearMap.congr_fun (integralAbsoluteToRelative_natural (k + m)
      (ContinuousMap.id X)
      (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h)) a
    simpa only [LinearMap.comp_apply, integralSingularHomologyMap_id,
      LinearMap.id_apply] using hn.symm
  obtain ⟨D, ⟨hD, _⟩, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap_of_absolute k m a
  apply (integralCompactlySupportedCohomology_cap_bijective_iff_of_absolute k m a D hD).mp
  exact integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
    k m hkm cX hcX ha D hD

private theorem integralAbsoluteToRelative_generator_of_degree_eq
    {X : Type} [TopologicalSpace X] (n d : ℕ) (h : n = d)
    (a : integralSingularHomology d X)
    (ha : ∀ p : X, Function.Bijective (fun z : ℤ =>
      z • integralAbsoluteToRelative d ({p}ᶜ : Set X) a)) :
    ∀ p : X, Function.Bijective (fun z : ℤ => z • integralAbsoluteToRelative n ({p}ᶜ : Set X)
      ((eqToHom (congrArg (fun j => integralSingularHomology j X) h.symm)) a)) := by
  subst d
  exact ha

theorem exists_integralSingularHomology_generator_with_cap_bijections_of_simplyConnected
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [SimplyConnectedSpace M] :
    ∃ a : integralSingularHomology (Module.finrank ℝ E) M,
      Function.Bijective (fun z : ℤ => z • a) ∧
      (∀ p : M, Function.Bijective (fun z : ℤ =>
        z • integralAbsoluteToRelative (Module.finrank ℝ E) ({p}ᶜ : Set M) a)) ∧
      ∀ (k m : ℕ) (hkm : k + m = Module.finrank ℝ E),
        Function.Bijective (fun α : integralSingularCohomology k M =>
          integralSingularCohomologyCapProduct k m α
            ((eqToHom (congrArg (fun j => integralSingularHomology j M) hkm.symm)) a)) := by
  obtain ⟨a, hgen, hpoints⟩ :=
    exists_integralSingularHomology_generator_of_simplyConnected (E := E) (M := M)
  refine ⟨a, hgen, hpoints, ?_⟩
  intro k m hkm
  apply integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    (E := E) (X := M) k m hkm
  exact integralAbsoluteToRelative_generator_of_degree_eq (k + m) (Module.finrank ℝ E)
    hkm a hpoints

theorem exists_integralSingularHomology_cap_bijective_of_simplyConnected
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [CompactSpace M] [SimplyConnectedSpace M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E) :
    ∃ a : integralSingularHomology (k + m) M,
      Function.Bijective (fun α : integralSingularCohomology k M =>
        integralSingularCohomologyCapProduct k m α a) := by
  obtain ⟨a, _, _, ha⟩ :=
    exists_integralSingularHomology_generator_with_cap_bijections_of_simplyConnected
      (E := E) (M := M)
  exact ⟨(eqToHom (congrArg (fun j => integralSingularHomology j M) hkm.symm)) a,
    ha k m hkm⟩


end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/ManifoldCapDuality.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ManifoldHomologyVanishing.lean ======
section


noncomputable section

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) 1 X] [SimplyConnectedSpace X]

theorem integralSingularHomology_subsingleton_of_simplyConnected_of_one_add_eq_finrank
    (m : ℕ) (hm : 1 + m = Module.finrank ℝ E) :
    Subsingleton (integralSingularHomology m X) := by
  let _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨a, _, ha⟩ := exists_integralSingularHomology_generator_of_simplyConnected (E := E) (M := X)
  have hex : ∃ a : integralSingularHomology (1 + m) X,
      ∀ p : X, Function.Bijective (fun z : ℤ =>
        z • integralAbsoluteToRelative (1 + m) ({p}ᶜ : Set X) a) := by
    rw [hm]
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hex
  let _ := integralSingularCohomology_one_subsingleton (X := X)
  exact (integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    1 m hm a ha).surjective.subsingleton

theorem integralSingularHomology_two_subsingleton_of_simplyConnected_of_finrank_eq_three
    (hE : Module.finrank ℝ E = 3) : Subsingleton (integralSingularHomology 2 X) :=
  integralSingularHomology_subsingleton_of_simplyConnected_of_one_add_eq_finrank 2 hE.symm

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/ManifoldHomologyVanishing.lean ======
