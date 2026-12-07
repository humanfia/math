import Submission.SingularExcision.CellHomology.Excision

namespace Submission.SingularExcision.CellHomology

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open Submission.RelativeSingular
open Metric Set
open scoped Topology

set_option linter.style.haveILetI false

set_option backward.isDefEq.respectTransparency false in
lemma singularHomologyZeroMap_isIso_of_pathConnected
    (R : Type) [CommRing R] {X Y : TopCat} [Nonempty X]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    IsIso ((singularHomology R 0).map f) := by
  let sf : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Y := TopCat.toSSet.map f
  have hb : Function.Bijective (SSet.mapπ₀ sf) := by
    constructor
    · intro a b _
      exact Subsingleton.elim _ _
    · intro b
      let a : (TopCat.toSSet.obj X).π₀ := Classical.choice inferInstance
      exact ⟨a, Subsingleton.elim _ _⟩
  letI : IsIso (↾SSet.mapπ₀ sf) := (isIso_iff_bijective _).2 hb
  letI : IsIso ((ModuleCat.free R).map (↾SSet.mapπ₀ sf)) :=
    Functor.map_isIso (ModuleCat.free R) _
  let eX := CompatibilitySSet.freeHomologyZeroIso (TopCat.toSSet.obj X) R
  let eY := CompatibilitySSet.freeHomologyZeroIso (TopCat.toSSet.obj Y) R
  letI : IsIso eX.hom := eX.isIso_hom
  letI : IsIso eY.hom := eY.isIso_hom
  have hw : (singularHomology R 0).map f ≫ eY.hom =
      eX.hom ≫ (ModuleCat.free R).map (↾SSet.mapπ₀ sf) := by
    change HomologicalComplex.homologyMap ((freeComplexOnSSet R).map sf) 0 ≫ eY.hom =
      eX.hom ≫ (ModuleCat.free R).map (↾SSet.mapπ₀ sf)
    exact CompatibilitySSet.freeHomologyZeroIso_naturality
      (TopCat.toSSet.obj X) R sf
  have hcomp : IsIso (eX.hom ≫ (ModuleCat.free R).map (↾SSet.mapπ₀ sf)) :=
    IsIso.comp_isIso
  letI : IsIso (eX.hom ≫ (ModuleCat.free R).map (↾SSet.mapπ₀ sf)) := hcomp
  apply (isIso_comp_right_iff ((singularHomology R 0).map f) eY.hom).mp
  rw [hw]
  exact hcomp

lemma singularHomologyZeroMap_epi_of_nonempty
    (R : Type) [CommRing R] {X Y : TopCat} [Nonempty X]
    [PathConnectedSpace Y] (f : X ⟶ Y) :
    Epi ((singularHomology R 0).map f) := by
  let sf : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Y := TopCat.toSSet.map f
  let hm0 := HomologicalComplex.homologyMap ((freeComplexOnSSet R).map sf) 0
  change Epi hm0
  have hs : Function.Surjective (SSet.mapπ₀ sf) := by
    intro b
    let x : X := Classical.choice inferInstance
    let a : (TopCat.toSSet.obj X).π₀ :=
      TopCat.zerothHomotopyEquiv (ZerothHomotopy.mk x)
    exact ⟨a, Subsingleton.elim _ _⟩
  let m := (ModuleCat.free R).map (↾SSet.mapπ₀ sf)
  haveI : Epi m := by
    rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.mapDomain_surjective hs
  let eX := CompatibilitySSet.freeHomologyZeroIso (TopCat.toSSet.obj X) R
  let eY := CompatibilitySSet.freeHomologyZeroIso (TopCat.toSSet.obj Y) R
  letI : IsIso eX.hom := eX.isIso_hom
  letI : IsIso eY.hom := eY.isIso_hom
  have hw : hm0 ≫ eY.hom = eX.hom ≫ m := by
    exact CompatibilitySSet.freeHomologyZeroIso_naturality
      (TopCat.toSSet.obj X) R sf
  have heX : Epi eX.hom := by infer_instance
  have hm : Epi m := by infer_instance
  letI : Epi eX.hom := heX
  letI : Epi m := hm
  have hcomp : Epi (eX.hom ≫ m) := epi_comp eX.hom m
  have hleft : Epi (hm0 ≫ eY.hom) := by
    rw [hw]
    exact hcomp
  letI : Epi (hm0 ≫ eY.hom) := hleft
  have hfinal : Epi ((hm0 ≫ eY.hom) ≫ eY.inv) := epi_comp _ _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hfinal
  exact hfinal

lemma topologicalSimplexBoundary_pathConnected (n : ℕ) (hn : 1 < n) :
    PathConnectedSpace (topologicalSimplexBoundary n) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank]
    simpa using hn
  letI : PathConnectedSpace (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨G⟩ := sphereHomeomorphTopologicalSimplexBoundary n
  exact G.surjective.pathConnectedSpace G.continuous

lemma firstHomology_topologicalSimplexBoundary_isZero
    (n : ℕ) (hn : 1 < n) :
    IsZero ((singularHomology ℝ 1).obj
      (TopCat.of (topologicalSimplexBoundary (n + 1)))) := by
  let i := topologicalSimplexBoundaryInclTopologicalSimplex n
  let hi : Function.Injective i := Set.inclusion_injective
    (Set.inter_subset_left : topologicalSimplexBoundary n ⊆ topologicalSimplex n)
  let S := singularChainComplexPairShortComplex ℝ i
  let hS := singularChainComplexPairShortExact ℝ i hi
  have hij : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  let δ := singularHomologyConnectingHomomorphism ℝ 0 i hi
  have hX₁ : IsZero ((singularHomology ℝ 1).obj
      (TopCat.of (topologicalSimplex n))) :=
    isZero_singularHomology_of_contractibleSpace ℝ
      (TopCat.of (topologicalSimplex n))
      ((convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
        ⟨vertex n 0, (vertex n 0).property⟩) 1 one_ne_zero
  have hmapZero : HomologicalComplex.homologyMap S.g 1 = 0 := hX₁.eq_of_src _ _
  haveI : Mono δ := by
    exact ((hS.homology_exact₃ 1 0 hij).mono_g_iff).2 hmapZero
  letI : Nonempty (topologicalSimplexBoundary n) :=
    ⟨⟨vertex n 0, vertex_mem_boundary n (by omega) 0⟩⟩
  letI : PathConnectedSpace (topologicalSimplexBoundary n) :=
    topologicalSimplexBoundary_pathConnected n hn
  haveI : IsIso ((singularHomology ℝ 0).map i) :=
    singularHomologyZeroMap_isIso_of_pathConnected ℝ i
  haveI : Mono (HomologicalComplex.homologyMap S.f 0) := by
    change Mono ((singularHomology ℝ 0).map i)
    infer_instance
  have hδzero : δ = 0 :=
    ((hS.homology_exact₁ 1 0 hij).mono_g_iff).1 inferInstance
  have hrel : IsZero ((singularHomologyOfPair ℝ 1).obj (Arrow.mk i)) :=
    IsZero.of_mono_eq_zero δ hδzero
  exact (realRelativeBoundaryIsoData n 1 zero_lt_one).isZero_iff.mpr hrel

lemma topologicalSimplexBoundaryOne_positiveHomology_isZero
    (k : ℕ) (hk : k ≠ 0) :
    IsZero ((singularHomology ℝ k).obj
      (TopCat.of (topologicalSimplexBoundary 1))) := by
  let x0 : topologicalSimplexBoundary 1 :=
    ⟨vertex 1 0, vertex_mem_boundary 1 zero_lt_one 0⟩
  let x1 : topologicalSimplexBoundary 1 :=
    ⟨vertex 1 (1 : Fin 2), vertex_mem_boundary 1 zero_lt_one 1⟩
  let e : Fin 2 ≃ topologicalSimplexBoundary 1 :=
    equivFinTwoOfExactlyTwoElements x0 x1 (by
      intro h
      have hv := congrArg (fun x => x.1 0) h
      simp [x0, x1, vertex_coord_one, vertex_coord_zero] at hv)
      boundaryOfOneSimplex_desc
  letI : Fintype (topologicalSimplexBoundary 1) := Fintype.ofEquiv (Fin 2) e
  letI : DiscreteTopology (topologicalSimplexBoundary 1) := inferInstance
  exact isZero_singularHomology_of_totallyDisconnectedSpace ℝ _ k hk

lemma topologicalSimplexBoundary_positiveHomology_isZero_of_ne
    (n k : ℕ) (hk : 0 < k) (hne : k ≠ n) :
    IsZero ((singularHomology ℝ k).obj
      (TopCat.of (topologicalSimplexBoundary (n + 1)))) := by
  induction n generalizing k with
  | zero =>
      exact topologicalSimplexBoundaryOne_positiveHomology_isZero k (Nat.ne_of_gt hk)
  | succ n ih =>
      by_cases hk1 : k = 1
      · subst k
        exact firstHomology_topologicalSimplexBoundary_isZero (n + 1) (by omega)
      · have hkgt : 1 < k := by omega
        let q := k - 1
        have hq : 0 < q := by omega
        let d := (realRelativeBoundaryIsoData (n + 1) (q + 1) (by omega)).hom ≫
          singularHomologyConnectingHomomorphism ℝ q
            (topologicalSimplexBoundaryInclTopologicalSimplex (n + 1))
            (Set.inclusion_injective (Set.inter_subset_left :
              topologicalSimplexBoundary (n + 1) ⊆ topologicalSimplex (n + 1)))
        have hd : IsIso d := by
          dsimp only [d]
          exact homologyOfBoundary_dropDegree_isIso_of_relativeIso ℝ
            realRelativeBoundaryIsoData (n + 1) q hq
        letI : IsIso d := hd
        let e := asIso d
        have htarget : IsZero ((singularHomology ℝ q).obj
            (TopCat.of (topologicalSimplexBoundary (n + 1)))) :=
          ih q hq (by omega)
        have hsource := e.isZero_iff.mpr htarget
        change IsZero ((singularHomology ℝ (q + 1)).obj
          (TopCat.of (topologicalSimplexBoundary (n + 1 + 1)))) at hsource
        rw [show q + 1 = k by exact Nat.sub_add_cancel hkgt.le] at hsource
        exact hsource

lemma simplexPair_zeroHomology_isZero (n : ℕ) (hn : 0 < n) :
    IsZero ((singularHomologyOfPair ℝ 0).obj
      (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n))) := by
  let i := topologicalSimplexBoundaryInclTopologicalSimplex n
  let hi : Function.Injective i := Set.inclusion_injective
    (Set.inter_subset_left : topologicalSimplexBoundary n ⊆ topologicalSimplex n)
  let S := singularChainComplexPairShortComplex ℝ i
  let hS := singularChainComplexPairShortExact ℝ i hi
  letI : Nonempty (topologicalSimplexBoundary n) :=
    ⟨⟨vertex n 0, vertex_mem_boundary n hn 0⟩⟩
  haveI : Epi ((singularHomology ℝ 0).map i) :=
    singularHomologyZeroMap_epi_of_nonempty ℝ i
  haveI : Epi (HomologicalComplex.homologyMap S.f 0) := by
    change Epi ((singularHomology ℝ 0).map i)
    infer_instance
  have hzero : HomologicalComplex.homologyMap S.g 0 = 0 :=
    ((hS.homology_exact₂ 0).epi_f_iff).1 inferInstance
  haveI : Epi (S.g.f 0) := by
    dsimp [S, singularChainComplexPairShortComplex]
    infer_instance
  have hepi : Epi (HomologicalComplex.homologyMap S.g 0) := by
    apply HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    intro j hj
    simp [ComplexShape.down_Rel] at hj
  letI : Epi (HomologicalComplex.homologyMap S.g 0) := hepi
  exact @IsZero.of_epi_eq_zero _ _ _ _ _ _ hepi hzero

lemma topologicalSimplexBoundaryZero_zeroHomology_isZero :
    IsZero ((singularHomology ℝ 0).obj
      (TopCat.of (topologicalSimplexBoundary 0))) := by
  letI : IsEmpty (topologicalSimplexBoundary 0) := boundaryOfZeroSimplex_empty
  let e := CompatibilitySSet.freeHomologyZeroIso
    (TopCat.toSSet.obj (TopCat.of (topologicalSimplexBoundary 0))) ℝ
  apply e.isZero_iff.mpr
  let X := TopCat.toSSet.obj (TopCat.of (topologicalSimplexBoundary 0))
  have hnone : ¬ Nonempty X.π₀ := by
    rw [SSet.π₀.nonempty_iff X]
    rintro ⟨x⟩
    exact isEmptyElim (TopCat.toSSetObj₀Equiv x : topologicalSimplexBoundary 0)
  letI : IsEmpty X.π₀ := not_nonempty_iff.mp hnone
  let M := (ModuleCat.free ℝ).obj X.π₀
  have hs : Subsingleton M := ⟨fun x y ↦ by
    apply Finsupp.ext
    intro i
    exact isEmptyElim i⟩
  letI : Subsingleton M := hs
  exact ModuleCat.isZero_of_subsingleton M

noncomputable def topologicalSimplexZero_zeroHomologyIso :
    (singularHomology ℝ 0).obj (TopCat.of (topologicalSimplex 0)) ≅
      ModuleCat.of ℝ ℝ := by
  let X := TopCat.toSSet.obj (TopCat.of (topologicalSimplex 0))
  letI : X.IsConnected := inferInstance
  letI : Unique X.π₀ :=
    Classical.choice ((SSet.isConnected_iff_nonempty_unique X).mp inferInstance)
  let e : X.π₀ ≃ PUnit := Equiv.ofUnique _ _
  exact CompatibilitySSet.freeHomologyZeroIso X ℝ ≪≫
    (ModuleCat.free ℝ).mapIso e.toIso ≪≫
    (ModuleCat.FreeMonoidal.εIso ℝ).symm

noncomputable def simplexZero_relativeHomologyIso :
    (singularHomologyOfPair ℝ 0).obj
        (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex 0)) ≅
      ModuleCat.of ℝ ℝ := by
  let i := topologicalSimplexBoundaryInclTopologicalSimplex 0
  let hi : Function.Injective i := Set.inclusion_injective
    (Set.inter_subset_left : topologicalSimplexBoundary 0 ⊆ topologicalSimplex 0)
  let S := singularChainComplexPairShortComplex ℝ i
  let hS := singularChainComplexPairShortExact ℝ i hi
  have hmapZero : HomologicalComplex.homologyMap S.f 0 = 0 :=
    topologicalSimplexBoundaryZero_zeroHomology_isZero.eq_of_src _ _
  haveI : Mono (HomologicalComplex.homologyMap S.g 0) :=
    ((hS.homology_exact₂ 0).mono_g_iff).2 hmapZero
  haveI : Epi (S.g.f 0) := by
    dsimp [S, singularChainComplexPairShortComplex]
    infer_instance
  have hepi : Epi (HomologicalComplex.homologyMap S.g 0) := by
    apply HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    intro j hj
    simp [ComplexShape.down_Rel] at hj
  have hiso : IsIso (HomologicalComplex.homologyMap S.g 0) := by
    letI : Epi (HomologicalComplex.homologyMap S.g 0) := hepi
    exact isIso_of_mono_of_epi _
  letI : IsIso (HomologicalComplex.homologyMap S.g 0) := hiso
  exact (asIso (HomologicalComplex.homologyMap S.g 0)).symm ≪≫
    topologicalSimplexZero_zeroHomologyIso

lemma frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : AffineBasis (Fin (n + 1)) ℝ E)
    (x : frontier (convexHull ℝ (Set.range b))) :
    ((frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary n b x :
        topologicalSimplexBoundary n) : Fin (n + 1) → ℝ) =
      (((stdSimplexHomeomorphConvexHullOfAffineIndependent b b.ind').symm
        ⟨x.1, by
          have hclosed : IsClosed (convexHull ℝ (Set.range b)) :=
            Set.Finite.isClosed_convexHull ℝ (Set.finite_range b)
          simpa only [hclosed.closure_eq] using
            (frontier_subset_closure : frontier (convexHull ℝ (Set.range b)) ⊆
              closure (convexHull ℝ (Set.range b))) x.2⟩ :
        topologicalSimplex n) : Fin (n + 1) → ℝ) := by
  let G := (stdSimplexHomeomorphConvexHullOfAffineIndependent b b.ind').symm
  have hclosed : IsClosed (convexHull ℝ (Set.range b)) :=
    Set.Finite.isClosed_convexHull ℝ (Set.finite_range b)
  have hfrontier : frontier (convexHull ℝ (Set.range b)) ⊆
      convexHull ℝ (Set.range b) := by
    simpa only [hclosed.closure_eq] using
      (frontier_subset_closure : frontier (convexHull ℝ (Set.range b)) ⊆
        closure (convexHull ℝ (Set.range b)))
  let A :
      {y : convexHull ℝ (Set.range b) //
        (y : E) ∈ frontier (convexHull ℝ (Set.range b))} ≃ₜ
        frontier (convexHull ℝ (Set.range b)) :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      ((↑) : convexHull ℝ (Set.range b) → E)).homeomorphOfSubsetRange
      (s := frontier (convexHull ℝ (Set.range b)))
      (by
        intro y hy
        exact ⟨⟨y, hfrontier hy⟩, rfl⟩)
  let H :
      {y : convexHull ℝ (Set.range b) //
        (y : E) ∈ frontier (convexHull ℝ (Set.range b))} ≃ₜ
        {z : stdSimplex ℝ (Fin (n + 1)) //
          (z : Fin (n + 1) → ℝ) ∈ topologicalSimplexBoundary n} := G.subtype
    (by
      intro y
      rw [← stdSimplexToConvexHull_mem_frontier_iff n b (G y)]
      have hGy : stdSimplexToConvexHull ℝ b (G y) = y := by
        rw [← stdSimplexHomeomorphConvexHullOfAffineIndependent_apply b b.ind']
        exact (stdSimplexHomeomorphConvexHullOfAffineIndependent b b.ind').apply_symm_apply y
      rw [hGy])
  let B :
      {z : stdSimplex ℝ (Fin (n + 1)) //
        (z : Fin (n + 1) → ℝ) ∈ topologicalSimplexBoundary n} ≃ₜ
        topologicalSimplexBoundary n :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      ((↑) : stdSimplex ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)).homeomorphOfSubsetRange
      (s := topologicalSimplexBoundary n)
      (by
        intro z hz
        exact ⟨⟨z, hz.1⟩, rfl⟩)
  rw [show frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary n b =
      ((A.symm.trans H).trans B) from rfl]
  have hy : ((A.symm x).1 : E) = x.1 := by
    have hxy := congrArg (fun y : frontier (convexHull ℝ (Set.range b)) ↦ (y : E))
      (A.apply_symm_apply x)
    have hA : ((A (A.symm x) : frontier (convexHull ℝ (Set.range b))) : E) =
        ((A.symm x).1 : E) := rfl
    exact hA.symm.trans hxy
  change (G (A.symm x).1 : Fin (n + 1) → ℝ) = _
  rw [show (A.symm x).1 =
      (⟨x.1, by
        simpa only [hclosed.closure_eq] using
          (frontier_subset_closure : frontier (convexHull ℝ (Set.range b)) ⊆
            closure (convexHull ℝ (Set.range b))) x.2⟩ :
        convexHull ℝ (Set.range b)) from Subtype.ext hy]

abbrev StandardDisk (n : ℕ) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

abbrev StandardSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

def standardSphereInclusion (n : ℕ) :
    TopCat.of (StandardSphere n) ⟶ TopCat.of (StandardDisk n) :=
  TopCat.ofHom (ContinuousMap.inclusion Metric.sphere_subset_closedBall)

structure StandardDiskSimplexPairHomeomorph (n : ℕ) where
  total : StandardDisk n ≃ₜ topologicalSimplex n
  boundary : StandardSphere n ≃ₜ topologicalSimplexBoundary n
  comm (x : StandardSphere n) :
    (boundary x).1 = (total ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1

noncomputable def standardDiskSimplexPairHomeomorph (n : ℕ) :
    StandardDiskSimplexPairHomeomorph n := by
  by_cases hn : n = 0
  · subst n
    let diskPoint : StandardDisk 0 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let simplexPoint : topologicalSimplex 0 := vertex 0 0
    haveI : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
    haveI : Subsingleton (topologicalSimplex 0) :=
      ⟨fun _ _ => (stdSimplexHomeo (Fin (0 + 1))).symm.injective (Subsingleton.elim _ _)⟩
    let total : StandardDisk 0 ≃ₜ topologicalSimplex 0 :=
      { toFun := fun _ ↦ simplexPoint
        invFun := fun _ ↦ diskPoint
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun x ↦ Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    letI : IsEmpty (StandardSphere 0) :=
      Metric.sphere_isEmpty_of_subsingleton
    letI : IsEmpty (topologicalSimplexBoundary 0) := boundaryOfZeroSimplex_empty
    exact
      { total := total
        boundary := Homeomorph.empty
        comm := fun x ↦ isEmptyElim x }
  · have hcard :
        Fintype.card (Fin (n + 1)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    let b := Classical.choice
      (AffineBasis.exists_affineBasis_of_finiteDimensional
        (P := EuclideanSpace ℝ (Fin n)) hcard)
    let simplex : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range b)
    have hconvex : Convex ℝ simplex := convex_convexHull ℝ (Set.range b)
    have hnonempty : (interior simplex).Nonempty := by
      rw [show simplex = convexHull ℝ (Set.range b) by rfl,
        ← interiorOfConvexHullOfAffineBasis b]
      exact ⟨Fintype.linearCombination ℝ b
          ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) :
            Fin (n + 1) → ℝ), by
        refine ⟨(stdSimplex.barycenter : Fin (n + 1) → ℝ), ?_, rfl⟩
        constructor
        · exact (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).property
        · rintro ⟨i, hi⟩
          have hpos : 0 <
              ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) :
                Fin (n + 1) → ℝ) i := by
            change 0 < (Fintype.card (Fin (n + 1)) : ℝ)⁻¹
            exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩))
          exact (ne_of_gt hpos) hi⟩
    have hbounded : Bornology.IsBounded simplex := by
      rw [show simplex = convexHull ℝ (Set.range b) by rfl, isBounded_convexHull]
      exact (Set.finite_range b).isBounded
    let hex := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      hconvex hnonempty hbounded
    let F := Classical.choose hex
    have hFspec := Classical.choose_spec hex
    have hFcl := hFspec.2.1
    have hFfrontier := hFspec.2.2
    have hclosed : IsClosed simplex := by
      rw [show simplex = convexHull ℝ (Set.range b) by rfl]
      exact Set.Finite.isClosed_convexHull ℝ (Set.finite_range b)
    let ballToConvex : StandardDisk n ≃ₜ convexHull ℝ (Set.range b) := by
      refine F.symm.subtype ?_
      intro x
      constructor
      · intro hx
        have hx' : x ∈ F '' closure simplex := by
          rw [hFcl]
          exact hx
        rcases hx' with ⟨y, hy, rfl⟩
        simpa [simplex, hclosed.closure_eq] using hy
      · intro hx
        have hx' : F (F.symm x) ∈ F '' closure simplex := by
          refine ⟨F.symm x, ?_, rfl⟩
          simpa [simplex, hclosed.closure_eq] using hx
        rw [hFcl] at hx'
        simpa using hx'
    let sphereToFrontier : StandardSphere n ≃ₜ
        frontier (convexHull ℝ (Set.range b)) := by
      refine F.symm.subtype ?_
      intro x
      constructor
      · intro hx
        have hx' : x ∈ F '' frontier simplex := by
          rw [hFfrontier]
          exact hx
        rcases hx' with ⟨y, hy, rfl⟩
        simpa [simplex] using hy
      · intro hx
        have hx' : F (F.symm x) ∈ F '' frontier simplex := by
          refine ⟨F.symm x, ?_, rfl⟩
          simpa [simplex] using hx
        rw [hFfrontier] at hx'
        simpa using hx'
    let convexToSimplex :=
      (stdSimplexHomeomorphConvexHullOfAffineIndependent b b.ind').symm
    let frontierToBoundary :=
      frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary n b
    let total := ballToConvex.trans convexToSimplex
    let boundary := sphereToFrontier.trans frontierToBoundary
    exact
      { total := total
        boundary := boundary
        comm := by
          intro x
          change ((frontierToBoundary (sphereToFrontier x) :
              topologicalSimplexBoundary n) : Fin (n + 1) → ℝ) =
            ((convexToSimplex (ballToConvex
              ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) :
              topologicalSimplex n) : Fin (n + 1) → ℝ)
          rw [frontierConvexHullAffineBasisHomeomorphTopologicalSimplexBoundary_apply]
          congr 2 }

noncomputable def standardDiskSimplexArrowIso (n : ℕ) :
    Arrow.mk (standardSphereInclusion n) ≅
      Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n) :=
  Arrow.isoMk
    (TopCat.isoOfHomeo (standardDiskSimplexPairHomeomorph n).boundary)
    (TopCat.isoOfHomeo (standardDiskSimplexPairHomeomorph n).total)
    (by
      ext x
      apply Subtype.ext
      exact (standardDiskSimplexPairHomeomorph n).comm x)

noncomputable def simplexPair_relativeHomologyTopIso (n : ℕ) :
    (singularHomologyOfPair ℝ n).obj
        (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n)) ≅
      ModuleCat.of ℝ ℝ := by
  by_cases hn : n = 0
  · subst n
    exact simplexZero_relativeHomologyIso
  · exact (realRelativeBoundaryIsoData n n (Nat.zero_lt_of_ne_zero hn)).symm ≪≫
      nthHomologyOfBoundaryOfNPlusOneSimplexOfRelativeIso
        realRelativeBoundaryIsoData n (Nat.zero_lt_of_ne_zero hn)

lemma simplexPair_relativeHomology_isZero_of_ne
    (n k : ℕ) (hne : k ≠ n) :
    IsZero ((singularHomologyOfPair ℝ k).obj
      (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n))) := by
  by_cases hk : k = 0
  · subst k
    exact simplexPair_zeroHomology_isZero n (Nat.zero_lt_of_ne_zero hne.symm)
  · have hboundary := topologicalSimplexBoundary_positiveHomology_isZero_of_ne
      n k (Nat.zero_lt_of_ne_zero hk) hne
    exact (realRelativeBoundaryIsoData n k
      (Nat.zero_lt_of_ne_zero hk)).isZero_iff.mp hboundary

noncomputable def standardDisk_relativeHomologyTopIso (n : ℕ) :
    (singularHomologyOfPair ℝ n).obj
        (Arrow.mk (standardSphereInclusion n)) ≅ ModuleCat.of ℝ ℝ :=
  (singularHomologyOfPair ℝ n).mapIso (standardDiskSimplexArrowIso n) ≪≫
    simplexPair_relativeHomologyTopIso n

lemma standardDisk_relativeHomology_isZero_of_ne
    (n k : ℕ) (hne : k ≠ n) :
    IsZero ((singularHomologyOfPair ℝ k).obj
      (Arrow.mk (standardSphereInclusion n))) :=
  ((singularHomologyOfPair ℝ k).mapIso
    (standardDiskSimplexArrowIso n)).isZero_iff.mpr
      (simplexPair_relativeHomology_isZero_of_ne n k hne)

abbrev standardCellPair (n : ℕ) : TopPair :=
  TopPair.of (standardSphereInclusion n)
    (Topology.IsEmbedding.inclusion Metric.sphere_subset_closedBall)

noncomputable def standardCellRelativeHomologyConcreteIso (n k : ℕ) :
    RelativeSingularHomology (standardCellPair n) k ≅
      (singularHomologyOfPair ℝ k).obj
        (Arrow.mk (standardSphereInclusion n)) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ)
    (ComplexShape.down ℕ) k).mapIso
      (relativeSingularChainComplexIso (standardCellPair n))

noncomputable def standardCellRelativeHomologyTopIso (n : ℕ) :
    RelativeSingularHomology (standardCellPair n) n ≅ ModuleCat.of ℝ ℝ :=
  standardCellRelativeHomologyConcreteIso n n ≪≫
    standardDisk_relativeHomologyTopIso n

lemma standardCellRelativeHomology_isZero_of_ne
    (n k : ℕ) (hne : k ≠ n) :
    IsZero (RelativeSingularHomology (standardCellPair n) k) :=
  (standardCellRelativeHomologyConcreteIso n k).isZero_iff.mpr
    (standardDisk_relativeHomology_isZero_of_ne n k hne)

theorem standardCellRelativeHomology_finrank (n k : ℕ) :
    Module.finrank ℝ (RelativeSingularHomology (standardCellPair n) k) =
      if k = n then 1 else 0 := by
  by_cases hkn : k = n
  · subst k
    simpa using (standardCellRelativeHomologyTopIso n).toLinearEquiv.finrank_eq
  · rw [if_neg hkn]
    letI : Subsingleton (RelativeSingularHomology (standardCellPair n) k) :=
      ModuleCat.subsingleton_of_isZero
        (standardCellRelativeHomology_isZero_of_ne n k hkn)
    exact Module.finrank_zero_of_subsingleton

end
end Submission.SingularExcision.CellHomology
