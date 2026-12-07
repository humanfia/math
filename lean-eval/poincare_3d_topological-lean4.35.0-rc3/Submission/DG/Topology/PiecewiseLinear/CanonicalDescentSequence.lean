-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/UnboundedComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusDiskComplementConnected.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusTripleExterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalAnnularChainAssembly.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeSequenceStability.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalCompletionRows.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningExteriorDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningExteriorComponentDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningWitnessTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusAnnulusNullCircleComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerMixedComponent.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalStableEvenAnnuli.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSeedDescentSequence.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalDescentSequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Connected.BallComplement
import Submission.DG.Topology.PiecewiseLinear.CanonicalReturningAnnulusDeletion
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorDensity
import Submission.DG.Topology.PiecewiseLinear.PrismLateralCircleSides
import Submission.DG.Topology.PiecewiseLinear.TubeOfGraphDualCells
import Submission.DG.Topology.PiecewiseLinear.PLAnnulusEnds
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceState
import Submission.DG.Topology.PiecewiseLinear.CanonicalBridgeNormalizationSequence
import Submission.DG.Topology.PiecewiseLinear.CanonicalBridgeWindowReduction
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerSeams
import Submission.DG.Topology.PiecewiseLinear.DisjointRimDiskFamily
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskSeparation
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerMixedAnnulus
import Submission.DG.Topology.PiecewiseLinear.CircleCappingComponentInvariants
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Topology.PiecewiseLinear.CanonicalDisplayedSeparators
import Submission.DG.Topology.PiecewiseLinear.AnnularChainTopology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/UnboundedComplement.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology

theorem IsCompact.exists_not_isBounded_connectedComponentIn_compl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hd : 1 < Module.rank ℝ E) :
    ∃ x ∉ K, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) := by
  let _ : Nontrivial E := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hd)
  obtain ⟨r, hKr⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
  have hconn := (isPathConnected_compl_closedBall hd (0 : E) r).isConnected
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hout : (closedBall (0 : E) r)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hKr
  have hcomponent : (closedBall (0 : E) r)ᶜ ⊆ connectedComponentIn Kᶜ x :=
    hconn.isPreconnected.subset_connectedComponentIn hx hout
  refine ⟨x, hout hx, ?_⟩
  intro hbounded
  have hbound : Bornology.IsBounded (closedBall (0 : E) r ∪ (closedBall (0 : E) r)ᶜ) :=
    isBounded_closedBall.union (hbounded.subset hcomponent)
  rw [union_compl_self] at hbound
  exact NormedSpace.unbounded_univ ℝ E hbound

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/UnboundedComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusDiskComplementConnected.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem isConnected_prism_lateral_sdiff_iUnion {ι : Type*} [Finite ι]
    {D : ι → Set ((Fin 3 → ℝ) × ℝ)} (hD : ∀ i, IsPLBall 2 (D i))
    (hDA : ∀ i, D i ⊆ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsConnected ((stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) \ ⋃ i, D i) := by
  let A₀ := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0} : Set ℝ)
  let A₁ := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({1} : Set ℝ)
  let S := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪
    stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let Q : Option (Option ι) → Set ((Fin 3 → ℝ) × ℝ)
    | none => A₀
    | some none => A₁
    | some (some i) => D i
  have hΔ : IsPLBall 2 (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := isPLBall_stdSimplex 2
  have hQ : ∀ i, IsPLBall 2 (Q i) := by
    intro i
    cases i with
    | none => exact hΔ.of_isPLHomeomorphOn (hΔ.isPolyhedron.isPLHomeomorphOn_prod_const 0)
    | some i =>
      cases i with
      | none => exact hΔ.of_isPLHomeomorphOn (hΔ.isPolyhedron.isPLHomeomorphOn_prod_const 1)
      | some i => exact hD i
  have hQS : ∀ i, Q i ⊆ S := by
    intro i
    cases i with
    | none => exact fun x hx => Or.inl ⟨hx.1, Or.inl hx.2⟩
    | some i =>
      cases i with
      | none => exact fun x hx => Or.inl ⟨hx.1, Or.inr hx.2⟩
      | some i => exact fun x hx => Or.inr ⟨(hDA i hx).1, (hDA i hx).2.1.le,
          (hDA i hx).2.2.le⟩
  have h₀₁ : Disjoint A₀ A₁ := by
    apply disjoint_left.mpr
    rintro x ⟨-, hx₀⟩ ⟨-, hx₁⟩
    have h₀ : x.2 = 0 := hx₀
    have h₁ : x.2 = 1 := hx₁
    linarith
  have h₀D : ∀ i, Disjoint A₀ (D i) := by
    intro i
    apply disjoint_left.mpr
    rintro x ⟨-, hx₀⟩ hxD
    have h₀ : x.2 = 0 := hx₀
    have hpos := (hDA i hxD).2.1
    linarith
  have h₁D : ∀ i, Disjoint A₁ (D i) := by
    intro i
    apply disjoint_left.mpr
    rintro x ⟨-, hx₁⟩ hxD
    have h₁ : x.2 = 1 := hx₁
    have hlt := (hDA i hxD).2.2
    linarith
  have hQdis : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        cases j with
        | none => exact h₀₁
        | some j => exact h₀D j
    | some i =>
      cases i with
      | none =>
        cases j with
        | none => exact h₀₁.symm
        | some j =>
          cases j with
          | none => exact (hij rfl).elim
          | some j => exact h₁D j
      | some i =>
        cases j with
        | none => exact (h₀D i).symm
        | some j =>
          cases j with
          | none => exact (h₁D i).symm
          | some j => exact hdisj (fun h => hij (congrArg (some ∘ some) h))
  have hconn := isPLSphere_stdSimplex_prism_boundary.isConnected_sdiff_iUnion_of_isPLBall_two
    hQ hQS hQdis
  have heq : S \ ⋃ i, Q i = (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) \ ⋃ i, D i := by
    ext x
    constructor
    · rintro ⟨hxS, hxQ⟩
      have hn₀ : x ∉ A₀ := fun h => hxQ (mem_iUnion.mpr ⟨none, h⟩)
      have hn₁ : x ∉ A₁ := fun h => hxQ (mem_iUnion.mpr ⟨some none, h⟩)
      have hxlat : x ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
        rcases hxS with ⟨hxΔ, hx₀ | hx₁⟩ | hxlat
        · exact (hn₀ ⟨hxΔ, hx₀⟩).elim
        · exact (hn₁ ⟨hxΔ, hx₁⟩).elim
        · exact hxlat
      refine ⟨⟨hxlat.1, ?_, ?_⟩, ?_⟩
      · exact lt_of_le_of_ne hxlat.2.1 (fun h => hn₀ ⟨hxlat.1.1, h.symm⟩)
      · exact lt_of_le_of_ne hxlat.2.2 (fun h => hn₁ ⟨hxlat.1.1, h⟩)
      · intro hxD
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxD
        exact hxQ (mem_iUnion.mpr ⟨some (some i), hi⟩)
    · rintro ⟨hxlat, hxD⟩
      refine ⟨Or.inr ⟨hxlat.1, hxlat.2.1.le, hxlat.2.2.le⟩, ?_⟩
      intro hxQ
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxQ
      cases i with
      | none => exact hxlat.2.1.ne' hi.2
      | some i =>
        cases i with
        | none => exact hxlat.2.2.ne hi.2
        | some i => exact hxD (mem_iUnion.mpr ⟨i, hi⟩)
  rwa [heq] at hconn

theorem IsPLAnnulusWithEnds.isConnected_sdiff_ends_iUnion_of_isPLBall_two
    {ι : Type*} [Finite ι] {A J₀ J₁ : Set E3} (hA : IsPLAnnulusWithEnds A J₀ J₁)
    {D : ι → Set E3} (hD : ∀ i, IsPLBall 2 (D i))
    (hDA : ∀ i, D i ⊆ A \ (J₀ ∪ J₁))
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsConnected ((A \ (J₀ ∪ J₁)) \ ⋃ i, D i) := by
  classical
  obtain ⟨J, ρ, hJ, hρ, h₀, h₁⟩ := hA
  obtain ⟨f, hf⟩ := hJ
  let g := ρ ∘ Prod.map f id
  let L := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let O := stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1
  have hg : IsPLHomeomorphOn g L A :=
    (hf.prodMap (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id)).trans hρ
  have hg₀ : g '' (stdSimplexBoundary 2 ×ˢ ({0} : Set ℝ)) = J₀ := by
    simp only [g, image_comp, prodMap_image_prod, image_id, hf.image_eq, ← h₀]
  have hg₁ : g '' (stdSimplexBoundary 2 ×ˢ ({1} : Set ℝ)) = J₁ := by
    simp only [g, image_comp, prodMap_image_prod, image_id, hf.image_eq, ← h₁]
  have hOL : O ⊆ L := fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  have hgO : g '' O = A \ (J₀ ∪ J₁) := by
    have hdiff : O = L \ (stdSimplexBoundary 2 ×ˢ ({0} : Set ℝ) ∪
        stdSimplexBoundary 2 ×ˢ ({1} : Set ℝ)) := by
      ext x
      simp only [O, L, mem_prod, mem_Ioo, mem_sdiff, mem_Icc, mem_union, mem_singleton_iff]
      constructor
      · rintro ⟨hx, hlo, hhi⟩
        exact ⟨⟨hx, hlo.le, hhi.le⟩, fun h => h.elim (fun h => hlo.ne' h.2)
          (fun h => hhi.ne h.2)⟩
      · rintro ⟨⟨hx, hlo, hhi⟩, hn⟩
        exact ⟨hx, lt_of_le_of_ne hlo (fun h => hn (Or.inl ⟨hx, h.symm⟩)),
          lt_of_le_of_ne hhi (fun h => hn (Or.inr ⟨hx, h⟩))⟩
    have hends : stdSimplexBoundary 2 ×ˢ ({0} : Set ℝ) ∪
        stdSimplexBoundary 2 ×ˢ ({1} : Set ℝ) ⊆ L := by
      rintro x (⟨hx, hxt⟩ | ⟨hx, hxt⟩)
      · have ht : x.2 = 0 := hxt
        exact ⟨hx, by rw [ht]; exact ⟨le_rfl, zero_le_one⟩⟩
      · have ht : x.2 = 1 := hxt
        exact ⟨hx, by rw [ht]; exact ⟨zero_le_one, le_rfl⟩⟩
    rw [hdiff, hg.bijOn.injOn.image_sdiff_subset hends, hg.image_eq,
      image_union, hg₀, hg₁]
  let Q i := Function.invFunOn g L '' D i
  have hQA : ∀ i, D i ⊆ A := fun i => (hDA i).trans sdiff_subset
  have hQ : ∀ i, IsPLBall 2 (Q i) := fun i =>
    (hD i).of_isPLHomeomorphOn (hg.symm.restrict (hD i).isPolyhedron (hQA i))
  have hQO : ∀ i, Q i ⊆ O := by
    rintro i _ ⟨x, hxD, rfl⟩
    obtain ⟨y, hyO, hgy⟩ := hgO.symm.subset (hDA i hxD)
    rw [← hgy, hg.bijOn.invOn_invFunOn.1 (hOL hyO)]
    exact hyO
  have hQdis : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    have hxy' : y = x := hg.symm.bijOn.injOn (hQA j hyj) (hQA i hxi) hxy
    exact disjoint_left.mp (hdisj hij) hxi (hxy' ▸ hyj)
  have hconn := isConnected_prism_lateral_sdiff_iUnion hQ hQO hQdis
  have hQmap (i : ι) : g '' Q i = D i := by
    change g '' (Function.invFunOn g L '' D i) = D i
    rw [image_image]
    calc
      (g ∘ Function.invFunOn g L) '' D i = id '' D i :=
        image_congr fun x hx => hg.bijOn.invOn_invFunOn.2 (hQA i hx)
      _ = D i := image_id _
  have heq : g '' (O \ ⋃ i, Q i) = (A \ (J₀ ∪ J₁)) \ ⋃ i, D i := by
    rw [(hg.bijOn.injOn.mono hOL).image_sdiff_subset (iUnion_subset hQO), hgO, image_iUnion]
    simp only [hQmap]
  rw [← heq]
  exact hconn.image g (hg.isPiecewiseAffineOn.continuousOn.mono (sdiff_subset.trans hOL))

theorem IsPLAnnulusWithEnds.ends_subset_closure_sdiff_ends_sdiff
    {A J₀ J₁ : Set E3} (hA : IsPLAnnulusWithEnds A J₀ J₁) {D : Set E3}
    (hD : IsClosed D) (hdis : Disjoint (J₀ ∪ J₁) D) :
    J₀ ∪ J₁ ⊆ closure ((A \ (J₀ ∪ J₁)) \ D) := by
  classical
  obtain ⟨K, hKfin, hK, -, hKA, hKb⟩ := hA.exists_complex
  let _ : Finite K.faces := hKfin.to_subtype
  have hdense : A ⊆ closure (A \ (J₀ ∪ J₁)) := by
    rw [← hKA, ← hKb]
    exact hK.space_subset_closure_sdiff_boundaryComplex_space
  have hends : J₀ ∪ J₁ ⊆ A := by
    rw [← hKA, ← hKb]
    exact boundaryComplex_space_subset 2 K
  intro x hx
  have hxO : x ∈ Dᶜ := disjoint_left.mp hdis hx
  have hxcl : x ∈ closure (Dᶜ ∩ (A \ (J₀ ∪ J₁))) :=
    hD.isOpen_compl.inter_closure ⟨hxO, hdense (hends hx)⟩
  exact closure_mono (show Dᶜ ∩ (A \ (J₀ ∪ J₁)) ⊆ (A \ (J₀ ∪ J₁)) \ D from
    fun _ hy => ⟨hy.2, hy.1⟩) hxcl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusDiskComplementConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusTripleExterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_exterior_pair_of_annuli (h267 : Moise267) (M : Fin 3 → Set E3)
    {J₀ J₁ : Set E3} (hM : ∀ i, IsPLAnnulusWithEnds (M i) J₀ J₁)
    (hmeet : ∀ i j, i ≠ j → M i ∩ M j = J₀ ∪ J₁) :
    ∃ x, x ∉ ⋃ i, M i ∧ ¬ Bornology.IsBounded (connectedComponentIn (⋃ i, M i)ᶜ x) ∧
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        frontier (connectedComponentIn (⋃ i, M i)ᶜ x) = M i ∪ M j ∧
        ∀ y ∈ M k \ (J₀ ∪ J₁),
          Bornology.IsBounded (connectedComponentIn (M i ∪ M j)ᶜ y) := by
  choose K hKfin hK hKconn hspace hboundary using fun i => (hM i).exists_complex
  have hcompact : IsCompact (⋃ i, M i) := isCompact_iUnion fun i => by
    let _ : Finite (K i).faces := (hKfin i).to_subtype
    exact (hspace i) ▸ (isPolyhedron_space (K i)).isCompact
  obtain ⟨x, hx, hunbounded⟩ :=
    DifferentialGeometry.Topology.IsCompact.exists_not_isBounded_connectedComponentIn_compl
      hcompact (by rw [← Module.finrank_eq_rank']; simp)
  have hboundaryNe : (boundaryComplex 2 (K 0)).space.Nonempty := by
    rw [hboundary]
    obtain ⟨Q, ρ, hQ, -, h₀, -⟩ := hM 0
    rw [h₀]
    exact ((hQ.nonempty.prod (singleton_nonempty (0 : ℝ))).image ρ).mono subset_union_left
  have hdis (i j : Fin 3) (hij : i ≠ j) :
      Disjoint ((K i).space \ (boundaryComplex 2 (K i)).space)
        ((K j).space \ (boundaryComplex 2 (K j)).space) := by
    rw [hspace, hspace, hboundary, hboundary]
    exact disjoint_left.mpr fun _ hi hj => hi.2 ((hmeet i j hij).subset ⟨hi.1, hj.1⟩)
  have hunion : (⋃ i, (K i).space) = ⋃ i, M i := iUnion_congr hspace
  obtain ⟨i, j, k, hij, hik, hjk, hfront, hbounded⟩ :=
    h267 K hKfin hK hKconn (fun i j => (hboundary i).trans (hboundary j).symm)
      hboundaryNe hdis x (hunion ▸ hx) (hunion ▸ hunbounded)
  refine ⟨x, hx, hunbounded, i, j, k, hij, hik, hjk, ?_, ?_⟩
  · simpa only [hunion, hspace] using hfront
  · simpa only [hspace, hboundary] using hbounded

theorem IsPLAnnulusWithEnds.exists_exterior_complementary_annulus
    {C B₀ B₁ J₀ J₁ : Set E3} (hC : IsPLAnnulusWithEnds C J₀ J₁)
    (h267 : Moise267) (hB₀ : IsPLAnnulusWithEnds B₀ J₀ J₁)
    (hB₁ : IsPLAnnulusWithEnds B₁ J₀ J₁)
    (hC₀ : C ∩ B₀ = J₀ ∪ J₁) (hC₁ : C ∩ B₁ = J₀ ∪ J₁)
    (h₀₁ : B₀ ∩ B₁ = J₀ ∪ J₁) :
    let M : Fin 3 → Set E3 := ![C, B₀, B₁]
    ∃ (B : Set E3) (x : E3) (i j k : Fin 3),
      (B = B₀ ∨ B = B₁) ∧ (B = M i ∨ B = M j) ∧
      x ∉ ⋃ l, M l ∧ ¬ Bornology.IsBounded (connectedComponentIn (⋃ l, M l)ᶜ x) ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      frontier (connectedComponentIn (⋃ l, M l)ᶜ x) = M i ∪ M j ∧
      ∀ y ∈ M k \ (J₀ ∪ J₁),
        Bornology.IsBounded (connectedComponentIn (M i ∪ M j)ᶜ y) := by
  dsimp only
  let M : Fin 3 → Set E3 := ![C, B₀, B₁]
  have hM (i : Fin 3) : IsPLAnnulusWithEnds (M i) J₀ J₁ := by
    fin_cases i
    · exact hC
    · exact hB₀
    · exact hB₁
  have hmeet (i j : Fin 3) (hij : i ≠ j) : M i ∩ M j = J₀ ∪ J₁ := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hC₀
      | exact hC₁
      | exact h₀₁
      | exact (inter_comm _ _).trans hC₀
      | exact (inter_comm _ _).trans hC₁
      | exact (inter_comm _ _).trans h₀₁
  obtain ⟨x, hx, hunbounded, i, j, k, hij, hik, hjk, hfront, hbounded⟩ :=
    exists_exterior_pair_of_annuli h267 M hM hmeet
  have hchoice : ∃ B : Set E3, (B = B₀ ∨ B = B₁) ∧ (B = M i ∨ B = M j) := by
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => hij (hi.trans hj.symm)
      refine ⟨M j, ?_, Or.inr rfl⟩
      fin_cases j <;> simp_all [M]
    · refine ⟨M i, ?_, Or.inl rfl⟩
      fin_cases i <;> simp_all [M]
  obtain ⟨B, hB, hBfront⟩ := hchoice
  exact ⟨B, x, i, j, k, hB, hBfront, hx, hunbounded, hij, hik, hjk, hfront, hbounded⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusTripleExterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalAnnularChainAssembly.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem annulus_ends_subset {B J₀ J₁ : Set E3}
    (hB : IsPLAnnulusWithEnds B J₀ J₁) : J₀ ∪ J₁ ⊆ B := by
  obtain ⟨Q, ρ, -, hρ, rfl, rfl⟩ := hB
  rw [← image_union, ← hρ.image_eq]
  apply image_mono
  rintro p (hp | hp)
  · refine ⟨hp.1, ?_⟩
    rw [show p.2 = 0 from hp.2]
    exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨hp.1, ?_⟩
    rw [show p.2 = 1 from hp.2]
    exact ⟨zero_le_one, le_rfl⟩

theorem pairwise_disjoint_of_eventually_stable_canonical_rows [DecidableEq E3]
    {X : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3}
    (hX : ∀ n, IsCanonicalSurface (X n) S' T I P' a b) (B : ℤ → Set E3)
    (hstable : ∀ i, ∃ N, ∀ n, N ≤ n → (X n i).space = B i) :
    Pairwise fun i k => Disjoint (B i) (B k) := by
  intro i k hik
  obtain ⟨N, hN⟩ := hstable i
  obtain ⟨M, hM⟩ := hstable k
  simpa only [hN (max N M) (le_max_left _ _), hM (max N M) (le_max_right _ _)] using
    (hX (max N M)).piecesDisjoint hik

theorem IsCanonicalTower.isAnnularChain_of_eventually_stable_rows [DecidableEq E3]
    {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
    {Dimg Dbdimg W I : Set E3} {P' a b : E3}
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (X : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3)
    (hX : ∀ n, IsCanonicalSurface (X n) (fun j => φ '' S j) T'' I P' a b)
    (H B Jlo Jhi : ℤ → Set E3)
    (hstable : ∀ i, ∃ N, ∀ n, N ≤ n → (X n i).space = B i)
    (hH : ∀ i, IsPLAnnulusWithEnds (H i) (Jhi (i - 1)) (Jlo i))
    (hHT : ∀ i, H i ⊆ T'' (2 * i))
    (hB : ∀ i, IsPLAnnulusWithEnds (B i) (Jlo i) (Jhi i))
    (hlo : ∀ i, B i ∩ T'' (2 * i) = Jlo i)
    (hhi : ∀ i, B i ∩ T'' (2 * (i + 1)) = Jhi i)
    (hloGen : ∀ i, ∀ hsub : Jlo i ⊆ S'' (2 * i), ∀ x : Jlo i,
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(Jlo i, S'' (2 * i))) x))
    (hhiGen : ∀ i, ∀ hsub : Jhi i ⊆ S'' (2 * (i + 1)), ∀ x : Jhi i,
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(Jhi i, S'' (2 * (i + 1)))) x)) :
    IsAnnularChain H B Jlo Jhi (fun j => φ '' S j) S'' T'' P' := by
  have hcarrier (i : ℤ) :
      B i ⊆ φ '' S (2 * i) ∪ φ '' S (2 * i + 1) ∪ φ '' S (2 * i + 2) := by
    obtain ⟨N, hN⟩ := hstable i
    simpa only [hN N le_rfl, show 2 * (i + 1) = 2 * i + 2 by omega] using
      (hX N).carrier i
  have hBP (i : ℤ) : P' ∉ B i := by
    obtain ⟨N, hN⟩ := hstable i
    exact hN N le_rfl ▸ (hX N).centerNotMem i
  have hHP (i : ℤ) : P' ∉ H i := by
    have hinner : S'' (2 * i) ⊆ interior (φ '' S (2 * i)) := by
      simpa using (htw.config (2 * i)).innerSubset 0
    exact fun hx => htw.center_notMem_interior_outer _
      (hinner (htw.boundary_subset_solid _ (hHT i hx)))
  refine
    { half := hH
      halfSubset := hHT
      halfSubsetTorus := fun i => (hHT i).trans (htw.boundary_subset_outer _)
      bridge := hB
      bridgeSubset := hcarrier
      loSubset := fun i => (hlo i).symm.subset.trans inter_subset_right
      hiSubset := ?_
      loGenerator := hloGen
      hiGenerator := ?_
      halfInterBridge := ?_
      bridgeInterHalf := ?_
      halfDisjoint := ?_
      bridgeDisjoint := ?_
      halfBridgeDisjoint := ?_
      centerNotMem := fun i hx => hx.elim (hHP i) (hBP i) }
  · intro i
    simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using
      (hhi i).symm.subset.trans inter_subset_right
  · intro i
    rw [show 2 * i + 2 = 2 * (i + 1) by omega]
    exact hhiGen i
  · intro i
    apply Subset.antisymm
    · exact fun x hx => (hlo i).subset ⟨hx.2, hHT i hx.1⟩
    · exact fun x hx =>
        ⟨annulus_ends_subset (hH i) (Or.inr hx), ((hlo i).symm.subset hx).1⟩
  · intro i
    apply Subset.antisymm
    · exact fun x hx => (hhi i).subset ⟨hx.1, hHT (i + 1) hx.2⟩
    · intro x hx
      refine ⟨((hhi i).symm.subset hx).1, annulus_ends_subset (hH (i + 1)) ?_⟩
      exact Or.inl (by simpa only [add_sub_cancel_right] using hx)
  · intro i k hik
    exact (htw.apart (2 * i) (2 * k) (by rw [le_abs]; omega)).mono
      ((hHT i).trans (htw.boundary_subset_outer _))
      ((hHT k).trans (htw.boundary_subset_outer _))
  · exact fun i k hik => pairwise_disjoint_of_eventually_stable_canonical_rows hX B hstable hik
  · intro i k hki hprev
    apply disjoint_left.mpr
    intro x hxH hxB
    have hxS := htw.boundary_subset_outer _ (hHT i hxH)
    rcases hcarrier k hxB with (hxLo | hxMid) | hxHi
    · exact disjoint_left.mp (htw.apart (2 * i) (2 * k) (by rw [le_abs]; omega)) hxS hxLo
    · exact disjoint_left.mp (htw.apart (2 * i) (2 * k + 1) (by rw [le_abs]; omega)) hxS hxMid
    · exact disjoint_left.mp (htw.apart (2 * i) (2 * k + 2) (by rw [le_abs]; omega)) hxS hxHi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalAnnularChainAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeSequenceStability.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem mem_neg_natCast_pair_iff (i : ℤ) (n : ℕ) :
    i ∈ ({-(n : ℤ), (n : ℤ)} : Finset ℤ) ↔ i.natAbs = n := by
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using
    (Int.natAbs_eq_iff (a := i) (n := n)).symm

variable [DecidableEq E3]
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}
  {X : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3}

theorem IsCanonicalTower.nullTraceCount_antitone_of_bridge_normalizations
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {rows : ℕ → Finset ℤ} {F : ℕ → Set E3}
    (hstep : ∀ n, IsCanonicalBridgeNormalization (X n) (X (n + 1))
      (fun j => φ '' S j) S'' T'' I P' a b (rows n) (F n)) (k : ℤ) :
    Antitone (fun n =>
      nullTraceCount ((X n (k - 1)).space ∪ (X n k).space) (T'' (2 * k))) :=
  antitone_nat_of_succ_le fun n => (hstep n).nullTraceCount_le htw k

theorem IsCanonicalTower.endpoint_nullTraceCount_eq_zero_of_bridge_normalizations
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {F : ℕ → Set E3}
    (hstep : ∀ n, IsCanonicalBridgeNormalization (X n) (X (n + 1))
      (fun j => φ '' S j) S'' T'' I P' a b {-(n : ℤ), (n : ℤ)} (F n))
    (i : ℤ) {n : ℕ} (hn : i.natAbs + 1 ≤ n) :
    nullTraceCount ((X n (i - 1)).space ∪ (X n i).space) (T'' (2 * i)) = 0 ∧
      nullTraceCount ((X n i).space ∪ (X n (i + 1)).space) (T'' (2 * (i + 1))) = 0 := by
  have hi : i ∈ ({-(i.natAbs : ℤ), (i.natAbs : ℤ)} : Finset ℤ) :=
    (mem_neg_natCast_pair_iff i i.natAbs).mpr rfl
  have hz := (hstep i.natAbs).target.nullRank
  unfold windowNullRank at hz
  have hlo := (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_union_left _ hi)
  have hhi := (Finset.sum_eq_zero_iff.mp hz) (i + 1)
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hloLE := htw.nullTraceCount_antitone_of_bridge_normalizations hstep i hn
  have hhiLE := htw.nullTraceCount_antitone_of_bridge_normalizations hstep (i + 1) hn
  refine ⟨Nat.eq_zero_of_le_zero (hloLE.trans_eq hlo), ?_⟩
  simpa only [add_sub_cancel_right] using Nat.eq_zero_of_le_zero (hhiLE.trans_eq hhi)

theorem IsCanonicalTower.row_eq_of_bridge_normalizations
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {F : ℕ → Set E3}
    (hstep : ∀ n, IsCanonicalBridgeNormalization (X n) (X (n + 1))
      (fun j => φ '' S j) S'' T'' I P' a b {-(n : ℤ), (n : ℤ)} (F n))
    (i : ℤ) {n : ℕ} (hn : i.natAbs + 1 ≤ n) :
    X n i = X (i.natAbs + 1) i := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨hlo, hhi⟩ :=
      htw.endpoint_nullTraceCount_eq_zero_of_bridge_normalizations hstep i hn
    have hi : i ∉ ({-(n : ℤ), (n : ℤ)} : Finset ℤ) := by
      rw [mem_neg_natCast_pair_iff]
      omega
    exact ((hstep n).unchanged_of_endpoint_nullTraceCount_eq_zero htw i hi hlo hhi).trans ih

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalBridgeSequenceStability.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalCompletionRows.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalTower.exists_marked_annuli_of_bridge_normalizations
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314)
    (hstep : ∀ n, IsCanonicalBridgeNormalization (X n) (X (n + 1))
      (fun i => φ '' S i) S'' T'' I P' a b {-(n : ℤ), (n : ℤ)} ∅) :
    ∃ Jlo Jhi : ℤ → Set E3, ∀ i,
      IsPLAnnulusWithEnds (X (i.natAbs + 1) i).space (Jlo i) (Jhi i) ∧
      (X (i.natAbs + 1) i).space ∩ T'' (2 * i) = Jlo i ∧
      (X (i.natAbs + 1) i).space ∩ T'' (2 * (i + 1)) = Jhi i ∧
      ¬ boundsDiskIn (Jlo i) (T'' (2 * i)) ∧
      ¬ boundsDiskIn (Jhi i) (T'' (2 * (i + 1))) ∧
      (∀ hsub : Jlo i ⊆ S'' (2 * i), ∀ x : Jlo i,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(Jlo i, S'' (2 * i))) x)) ∧
      (∀ hsub : Jhi i ⊆ S'' (2 * (i + 1)), ∀ x : Jhi i,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
            C(Jhi i, S'' (2 * (i + 1)))) x)) := by
  have hmem (i : ℤ) : i ∈ ({-(i.natAbs : ℤ), (i.natAbs : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Int.natAbs_eq i with hi | hi
    · exact Or.inr hi
    · exact Or.inl hi
  choose Jlo Jhi hann hdis hlo hhi hloe hhie hmeetlo hmeethi using
    fun i => (hstep i.natAbs).exists_row_annulus htw h314 i (hmem i)
  refine ⟨Jlo, Jhi, fun i => ⟨hann i, hmeetlo i, hmeethi i, hloe i, hhie i, ?_, ?_⟩⟩
  · have htrace : Jlo i ∈ traceCircles
        ((X (i.natAbs + 1) (i - 1)).space ∪ (X (i.natAbs + 1) i).space) (T'' (2 * i)) :=
      traceCircles_subset_of_inter_subset
        ((hstep i.natAbs).target.surface.adjacentTrace i).traceCover
        (fun _ hx => ⟨Or.inr hx.1, hx.2⟩) (hlo i)
    exact (hstep i.natAbs).target.generators i (Finset.mem_union_left _ (hmem i))
      (Jlo i) htrace
  · have htrace : Jhi i ∈ traceCircles
        ((X (i.natAbs + 1) ((i + 1) - 1)).space ∪ (X (i.natAbs + 1) (i + 1)).space)
        (T'' (2 * (i + 1))) := by
      apply traceCircles_subset_of_inter_subset
        ((hstep i.natAbs).target.surface.adjacentTrace (i + 1)).traceCover ?_ (hhi i)
      rw [add_sub_cancel_right]
      exact fun _ hx => ⟨Or.inl hx.1, hx.2⟩
    exact (hstep i.natAbs).target.generators (i + 1)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hmem i, rfl⟩)) (Jhi i) htrace

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalCompletionRows.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningExteriorDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.exists_returning_exterior_annuli_and_separator
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (h267 : Moise267) (hI : IsOpen I)
    (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (i : ℤ) (c : ConnectedComponents (X i).space) {J₀ J₁ : Set E3}
    (hC : IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁)
    (hdis : Disjoint J₀ J₁) (k : ℤ) (hk : k = i ∨ k = i + 1)
    (h₀ : J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (h₁ : J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (hess₀ : ¬ boundsDiskIn J₀ (T'' (2 * i + 1)))
    (hess₁ : ¬ boundsDiskIn J₁ (T'' (2 * i + 1)))
    (hR : IsClosed (((↑) : I → E3) ⁻¹'
      (towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))))) :
    ∃ B₀ B₁ : Set E3, IsPLAnnulusWithEnds B₀ J₀ J₁ ∧
      IsPLAnnulusWithEnds B₁ J₀ J₁ ∧ T'' (2 * k) = B₀ ∪ B₁ ∧
      B₀ ∩ B₁ = J₀ ∪ J₁ ∧
      (connectedComponentComplex (X i) c).space ∩ T'' (2 * k) = J₀ ∪ J₁ ∧
      IsSeparatorIn I
        (towerSurface T'' (fun j => (X j).space) P' \
          ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))) {a} {b} ∧
      ∃ x, x ∉ (connectedComponentComplex (X i) c).space ∪ T'' (2 * k) ∧
        ¬ Bornology.IsBounded (connectedComponentIn
          ((connectedComponentComplex (X i) c).space ∪ T'' (2 * k))ᶜ x) ∧
        B₀ ⊆ frontier (connectedComponentIn
          ((connectedComponentComplex (X i) c).space ∪ T'' (2 * k))ᶜ x) := by
  let L := connectedComponentComplex (X i) c
  have hLX : L.space ⊆ (X i).space :=
    (subset_iUnion (fun d => (connectedComponentComplex (X i) d).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  obtain ⟨B₀, B₁, hB₀, hB₁, hcover, hmeet, hCT⟩ :=
    hX.exists_annulus_pair_of_returning_component htw h314 i c hC hdis k hk h₀ h₁
      hess₀ hess₁
  have h₀T : B₀ ⊆ T'' (2 * k) := subset_union_left.trans hcover.symm.subset
  have h₁T : B₁ ⊆ T'' (2 * k) := subset_union_right.trans hcover.symm.subset
  have hC₀ : L.space ∩ B₀ = J₀ ∪ J₁ := by
    apply Subset.antisymm
    · exact fun _ hx => hCT.subset ⟨hx.1, h₀T hx.2⟩
    · exact fun _ hx => ⟨(hCT.symm.subset hx).1, (hmeet.symm.subset hx).1⟩
  have hC₁ : L.space ∩ B₁ = J₀ ∪ J₁ := by
    apply Subset.antisymm
    · exact fun _ hx => hCT.subset ⟨hx.1, h₁T hx.2⟩
    · exact fun _ hx => ⟨(hCT.symm.subset hx).1, (hmeet.symm.subset hx).2⟩
  obtain ⟨B, x, r, s, t, hchoice, hfrontier, hx, hunbounded, -, -, -, hfront, -⟩ :=
    hC.exists_exterior_complementary_annulus h267 hB₀ hB₁ hC₀ hC₁ hmeet
  have hB : IsPLAnnulusWithEnds B J₀ J₁ :=
    hchoice.elim (fun h => h.symm ▸ hB₀) (fun h => h.symm ▸ hB₁)
  have hBT : B ⊆ T'' (2 * k) :=
    hchoice.elim (fun h => h.symm ▸ h₀T) (fun h => h.symm ▸ h₁T)
  have hCB : L.space ∩ B = J₀ ∪ J₁ :=
    hchoice.elim (fun h => h.symm ▸ hC₀) (fun h => h.symm ▸ hC₁)
  have hunion : (⋃ l : Fin 3, ![L.space, B₀, B₁] l) = L.space ∪ T'' (2 * k) := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hy
      fin_cases l
      · exact Or.inl hl
      · exact Or.inr (h₀T hl)
      · exact Or.inr (h₁T hl)
    · intro y hy
      rcases hy with hy | hy
      · exact mem_iUnion.mpr ⟨0, hy⟩
      · rcases hcover.subset hy with hy | hy
        · exact mem_iUnion.mpr ⟨1, hy⟩
        · exact mem_iUnion.mpr ⟨2, hy⟩
  have hBfront : B ⊆ frontier (connectedComponentIn (L.space ∪ T'' (2 * k))ᶜ x) := by
    rw [← hunion, hfront]
    rcases hfrontier with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hexterior : ∃ x, x ∉ L.space ∪ T'' (2 * k) ∧
      ¬ Bornology.IsBounded (connectedComponentIn (L.space ∪ T'' (2 * k))ᶜ x) ∧
      B ⊆ frontier (connectedComponentIn (L.space ∪ T'' (2 * k))ᶜ x) :=
    ⟨x, hunion ▸ hx, hunion ▸ hunbounded, hBfront⟩
  let V := (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪ φ '' S (2 * (i + 1))
  have hV : IsTopologicalSolidTorus V := by
    simpa only [V, show 2 * (i + 1) = 2 * i + 2 by omega] using
      htw.outer_triple_isTopologicalSolidTorus (2 * i)
  have hVI : V ⊆ I :=
    union_subset (union_subset (htw.subsetInterior _) (htw.subsetInterior _))
      (htw.subsetInterior _)
  have hTV : T'' (2 * k) ⊆ interior V := by
    have hinner : S'' (2 * k) ⊆ interior (φ '' S (2 * k)) := by
      simpa using (htw.config (2 * k)).innerSubset 0
    have houter : φ '' S (2 * k) ⊆ V := by
      rcases hk with rfl | rfl
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right
    exact (htw.boundary_subset_solid _).trans (hinner.trans (interior_mono houter))
  have hCM : L.space ⊆ towerSurface T'' (fun j => (X j).space) P' := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr (hLX hx)⟩)
  have hBM : B ⊆ towerSurface T'' (fun j => (X j).space) P' := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨k, Or.inl (hBT hx)⟩)
  have hVavoid : Disjoint V ({a, b} : Set E3) :=
    ((havoid (2 * i)).union_left (havoid (2 * i + 1))).union_left
      (havoid (2 * (i + 1)))
  have hsep : IsSeparatorIn I
      (towerSurface T'' (fun j => (X j).space) P' \
        (L.space \ (J₀ ∪ J₁))) {a} {b} := by
    exact ⟨hR, hC.separates_after_delete_interior hB hCB hI hV hVI
      (union_subset (hLX.trans (hX.interiorCarrier i)) (hBT.trans hTV)) hCM hBM hR
      (fun hx => disjoint_left.mp hVavoid hx (Or.inl rfl))
      (fun hx => disjoint_left.mp hVavoid hx (Or.inr rfl)) hX.separator.2⟩
  rcases hchoice with hchoice | hchoice
  · subst B
    exact ⟨B₀, B₁, hB₀, hB₁, hcover, hmeet, hCT, hsep, hexterior⟩
  · subst B
    exact ⟨B₁, B₀, hB₁, hB₀, hcover.trans (union_comm _ _),
      (inter_comm _ _).trans hmeet, hCT, hsep, hexterior⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningExteriorDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningExteriorComponentDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

open Classical in
theorem IsCanonicalAnnularWindow.exists_returning_component_deletion_of_moise267
    [d : DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {rows : Finset ℤ}
    (hX : IsCanonicalAnnularWindow X (fun j => φ '' S j) S'' T'' I P' a b rows)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (h267 : Moise267) (hI : IsOpen I)
    (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (i : ℤ) (c : ConnectedComponents (X i).space) {J₀ J₁ : Set E3}
    (hC : IsPLAnnulusWithEnds (connectedComponentComplex (X i) c).space J₀ J₁)
    (hdis : Disjoint J₀ J₁) (k : ℤ) (hk : k = i ∨ k = i + 1)
    (h₀ : J₀ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (h₁ : J₁ ∈ traceCircles (connectedComponentComplex (X i) c).space (T'' (2 * k)))
    (hess₀ : ¬ boundsDiskIn J₀ (T'' (2 * i + 1)))
    (hess₁ : ¬ boundsDiskIn J₁ (T'' (2 * i + 1)))
    {F : Set E3} (hF : Disjoint F ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁))) :
    ∃ (Y : ℤ → Geometry.SimplicialComplex ℝ E3) (B₀ B₁ : Set E3),
      IsCanonicalAnnularWindow Y (fun j => φ '' S j) S'' T'' I P' a b rows ∧
      IsCanonicalComponentDeletion i X Y c ∧
      IsReturningAnnulusDeletion I {a} {b} (connectedComponentComplex (X i) c).space
        J₀ J₁ (T'' (2 * k)) B₀ B₁ (towerSurface T'' (fun j => (X j).space) P')
        (towerSurface T'' (fun j => (Y j).space) P') F ∧
      ∃ x, x ∉ (connectedComponentComplex (X i) c).space ∪ T'' (2 * k) ∧
        ¬ Bornology.IsBounded (connectedComponentIn
          ((connectedComponentComplex (X i) c).space ∪ T'' (2 * k))ᶜ x) ∧
        B₀ ⊆ frontier (connectedComponentIn
          ((connectedComponentComplex (X i) c).space ∪ T'' (2 * k))ᶜ x) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ : Finite (X i).faces := (hX.surface.finiteFaces i).to_subtype
  let _ : Finite (connectedComponentComplex (X i) c).faces :=
    (connectedComponentComplex_faces_finite (X i) c).to_subtype
  obtain ⟨R, hRfin, hR, hRo, hRspace, hRb, he, hcount⟩ :=
    (hX.surface.manifold i).exists_component_complement (X i) (hX.surface.orientable i) c
  let _ : Finite R.faces := hRfin.to_subtype
  let Y := Function.update X i R
  have hdel : IsCanonicalComponentDeletion i X Y c :=
    { unchanged := fun j hji => Function.update_of_ne hji R X
      space := by simpa only [Y, Function.update_self] using hRspace
      retained := by
        rw [show Y i = R from Function.update_self i R X]
        exact he
      componentCount := by
        rw [show Y i = R from Function.update_self i R X]
        exact hcount }
  have hbd : (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = J₀ ∪ J₁ :=
    hC.boundaryComplex_space _
  have hsurface : towerSurface T'' (fun j => (Y j).space) P' =
      towerSurface T'' (fun j => (X j).space) P' \
        ((connectedComponentComplex (X i) c).space \ (J₀ ∪ J₁)) := by
    simpa only [hbd] using hdel.towerSurface_eq_sdiff_interior hX.surface htw
  have hclosed : IsClosed (((↑) : I → E3) ⁻¹'
      towerSurface T'' (fun j => (Y j).space) P') := by
    apply htw.isClosed_towerSurface
    · intro j
      by_cases hji : j = i
      · subst j
        simpa only [Y, Function.update_self] using (isPolyhedron_space R).isClosed
      · let _ : Finite (X j).faces := (hX.surface.finiteFaces j).to_subtype
        simpa only [hdel.unchanged j hji] using (isPolyhedron_space (X j)).isClosed
    · exact fun j => (hdel.space_subset j).trans (hX.surface.carrier j)
  obtain ⟨B₀, B₁, hB₀, hB₁, hT, hBB, hCT, hsepRaw, hexterior⟩ :=
    hX.surface.exists_returning_exterior_annuli_and_separator htw h314 h267 hI havoid
      i c hC hdis k hk h₀ h₁ hess₀ hess₁ (hsurface ▸ hclosed)
  have hsep : IsSeparatorIn I (towerSurface T'' (fun j => (Y j).space) P') {a} {b} :=
    hsurface.symm ▸ hsepRaw
  have hY : IsCanonicalSurface Y (fun j => φ '' S j) T'' I P' a b :=
    hX.surface.of_component_complement i c R hR hRo hRspace hRb hsep
  have hCM : (connectedComponentComplex (X i) c).space ⊆
      towerSurface T'' (fun j => (X j).space) P' := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr ((iUnion_connectedComponentComplex_space
      (X i)).subset (mem_iUnion.mpr ⟨c, hx⟩))⟩)
  have hTM : T'' (2 * k) ⊆ towerSurface T'' (fun j => (X j).space) P' :=
    fun x hx => Or.inl (mem_iUnion.mpr ⟨k, Or.inl hx⟩)
  have hfixed : towerSurface T'' (fun j => (Y j).space) P' ∩ F =
      towerSurface T'' (fun j => (X j).space) P' ∩ F := by
    apply hdel.towerSurface_inter_eq hX.surface htw
    simpa only [hbd] using hF
  exact ⟨Y, B₀, B₁, hX.of_component_deletion hdel hY, hdel,
    ⟨hC, hB₀, hB₁, hT, hBB, hCT, hCM, hTM, hsurface, hsep, hfixed⟩, hexterior⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningExteriorComponentDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningWitnessTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X Y : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem HasCanonicalBridgeWitnesses.of_returning_component_deletion
    (hX : HasCanonicalBridgeWitnesses X T'')
    (hstate : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i : ℤ) (c₀ : ConnectedComponents (X i).space)
    (hreturn : IsCanonicalReturningComponent X T'' i c₀)
    (hd : IsCanonicalComponentDeletion i X Y c₀) : HasCanonicalBridgeWitnesses Y T'' := by
  intro j
  obtain ⟨c, G₀, G₁, h₀, h₁, he₀, he₁⟩ := hX j
  by_cases hji : j = i
  · subst j
    have hne : c ≠ c₀ := by
      intro hc
      exact hstate.not_returning_component_of_opposite_seams htw i c h₀ h₁ (hc.symm ▸ hreturn)
    obtain ⟨e, he⟩ := hd.retained
    refine ⟨e ⟨c, hne⟩, G₀, G₁, ?_, ?_, he₀, he₁⟩
    · simpa only [he ⟨c, hne⟩] using h₀
    · simpa only [he ⟨c, hne⟩] using h₁
  · rw [hd.unchanged j hji]
    exact ⟨c, G₀, G₁, h₀, h₁, he₀, he₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalReturningWitnessTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusAnnulusNullCircleComplement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLTorus.exists_connected_annulus_subset_avoiding_null_circles
    {T B : Set E3} (hT : IsPLTorus T) {ι κ : Type*} [Finite κ]
    (E : ι → Set E3) (hE : ∀ i, IsPLSphere 1 (E i)) (hET : ∀ i, E i ⊆ T)
    (hess : ∀ i, ¬ boundsDiskIn (E i) T) {i₀ i₁ : ι}
    (hB : IsPLAnnulusWithEnds B (E i₀) (E i₁))
    (hcomp : ∀ x ∈ B \ (E i₀ ∪ E i₁),
      connectedComponentIn (T \ ⋃ i, E i) x = B \ (E i₀ ∪ E i₁))
    (Q : κ → Set E3) (hQdis : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQE : ∀ j i, Disjoint (Q j) (E i)) (hnull : ∀ j, boundsDiskIn (Q j) T) :
    ∃ U : Set E3, IsConnected U ∧ U ⊆ B \ (E i₀ ∪ E i₁) ∧
      Disjoint U (⋃ j, Q j) ∧ E i₀ ∪ E i₁ ⊆ closure U := by
  classical
  let τ := {j : κ // (Q j ∩ (B \ (E i₀ ∪ E i₁))).Nonempty}
  choose D r hr hDT hQr using fun j : τ => hnull j
  have hDball : ∀ j, IsPLBall 2 (D j) := fun j => ⟨r j, hr j⟩
  have hQD : ∀ j : τ, Q j ⊆ D j := by
    intro j
    rw [hQr j, ← (hr j).image_eq]
    exact image_mono fun x hx => hx.1
  have hDE : ∀ j i, Disjoint (D j) (E i) := by
    intro j i
    apply hT.disjoint_disk_of_essential_circle (hr j) (hDT j) (hE i) (hET i)
    · rw [← hQr j]
      exact (hQE j i).symm
    · exact hess i
  have hDcut : ∀ j, D j ⊆ T \ ⋃ i, E i := by
    intro j x hx
    refine ⟨hDT j hx, ?_⟩
    intro hxE
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxE
    exact disjoint_left.mp (hDE j i) hx hi
  have hDB : ∀ j, D j ⊆ B \ (E i₀ ∪ E i₁) := by
    intro j
    obtain ⟨x, hxQ, hxB⟩ := j.property
    exact ((hDball j).isConnected.isPreconnected.subset_connectedComponentIn
      (hQD j hxQ) (hDcut j)).trans (hcomp x hxB).subset
  obtain ⟨K, hKfin, hK, hKc, hKT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite K.faces := hKfin.to_subtype
  have hDK : ∀ j, D j ⊆ K.space := fun j => (hDT j).trans hKT.symm.subset
  have hrdis : Pairwise fun i j => Disjoint (r i '' stdSimplexBoundary 2)
      (r j '' stdSimplexBoundary 2) := by
    intro i j hij
    rw [← hQr i, ← hQr j]
    exact hQdis (Subtype.coe_injective.ne hij)
  have hpair : ∀ i j, (K.space \ (D i ∪ D j)).Nonempty := by
    intro i j
    obtain ⟨x, hx⟩ := (hE i₀).nonempty
    refine ⟨x, hKT.symm.subset (hET i₀ hx), ?_⟩
    rintro (hxi | hxj)
    · exact disjoint_left.mp (hDE i i₀) hxi hx
    · exact disjoint_left.mp (hDE j i₀) hxj hx
  obtain ⟨μ, hμ, F, hFD, hFdis, hFcover⟩ :=
    hK.exists_disjoint_disk_subfamily_of_disjoint_boundaries hKc hr hDK hrdis hpair
  let _ : Finite μ := hμ
  have hFball : ∀ j, IsPLBall 2 (F j) := by
    intro j
    obtain ⟨i, hi⟩ := hFD j
    rw [← hi]
    exact hDball i
  have hFB : ∀ j, F j ⊆ B \ (E i₀ ∪ E i₁) := by
    intro j
    obtain ⟨i, hi⟩ := hFD j
    rw [← hi]
    exact hDB i
  let U := (B \ (E i₀ ∪ E i₁)) \ ⋃ j, F j
  have hU : IsConnected U :=
    hB.isConnected_sdiff_ends_iUnion_of_isPLBall_two hFball hFB hFdis
  have hUQ : Disjoint U (⋃ j, Q j) := by
    apply disjoint_left.mpr
    intro x hxU hxQ
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxQ
    let j' : τ := ⟨j, ⟨x, hj, hxU.1⟩⟩
    apply hxU.2
    rw [hFcover]
    exact mem_iUnion.mpr ⟨j', hQD j' hj⟩
  have hFclosed : IsClosed (⋃ j, F j) :=
    isClosed_iUnion_of_finite fun j => (hFball j).isPolyhedron.isClosed
  have hends : Disjoint (E i₀ ∪ E i₁) (⋃ j, F j) := by
    apply disjoint_left.mpr
    intro x hxEnds hxF
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxF
    exact (hFB j hj).2 hxEnds
  exact ⟨U, hU, sdiff_subset, hUQ,
    hB.ends_subset_closure_sdiff_ends_sdiff hFclosed hends⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusAnnulusNullCircleComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerMixedComponent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.exists_mixed_oddPiece_component
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ (Glo Ghi : Set E3) (x : E3),
      Glo ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * i)) ∧
      Ghi ∈ traceCircles (canonicalOddPiece S'' T'' i) (T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn Glo (T'' (2 * i + 1)) ∧
      ¬ boundsDiskIn Ghi (T'' (2 * i + 1)) ∧ x ∈ canonicalOddPiece S'' T'' i ∧
      Glo ∪ Ghi ⊆ connectedComponentIn (canonicalOddPiece S'' T'' i) x := by
  classical
  obtain ⟨Glo, Ghi, B, hlo, hhi, hloe, hhie, hB, hBT, hBdis, -, -, hcomp⟩ :=
    htw.exists_mixed_oddPiece_annulus i
  let Γ := {G ∈ oddTorusSeams T'' i | ¬ boundsDiskIn G (T'' (2 * i + 1))}
  let Λ := {G ∈ oddTorusSeams T'' i | boundsDiskIn G (T'' (2 * i + 1))}
  have hΛfin : Λ.Finite := (htw.finite_oddTorusSeams i).subset fun _ hG => hG.1
  let _ := hΛfin.to_subtype
  have hlo' : Glo ∈ traceCircles (T'' (2 * i)) (T'' (2 * i + 1)) := by
    simpa only [traceCircles, htw.oddPiece_inter_even, inter_comm] using hlo
  have hhi' : Ghi ∈ traceCircles (T'' (2 * i + 1)) (T'' (2 * (i + 1))) := by
    simpa only [traceCircles, htw.oddPiece_inter_even] using hhi
  let lo : Γ := ⟨Glo, Or.inl hlo', hloe⟩
  let hi : Γ := ⟨Ghi, Or.inr hhi', hhie⟩
  have hΓsphere : ∀ G : Γ, IsPLSphere 1 (G : Set E3) := by
    intro G
    rcases G.property.1 with hG | hG
    · exact traceCircles_isPLSphere hG
    · exact traceCircles_isPLSphere hG
  have hΓsub : ∀ G : Γ, (G : Set E3) ⊆ T'' (2 * i + 1) := by
    intro G
    rcases G.property.1 with hG | hG
    · exact (traceCircles_subset hG).trans inter_subset_right
    · exact (traceCircles_subset hG).trans inter_subset_left
  have hΛdis : Pairwise fun G H : Λ => Disjoint (G : Set E3) (H : Set E3) := by
    intro G H hne
    exact htw.oddTorusSeams_pairwiseDisjoint i G.property.1 H.property.1
      (fun heq => hne (Subtype.ext heq))
  have hΛΓ : ∀ (G : Λ) (H : Γ), Disjoint (G : Set E3) (H : Set E3) := by
    intro G H
    apply htw.oddTorusSeams_pairwiseDisjoint i G.property.1 H.property.1
    intro heq
    exact H.property.2 (heq ▸ G.property.2)
  have hunion : (⋃ G : Γ, (G : Set E3)) = ⋃ G ∈ Γ, G := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  have hcomp' : ∀ x ∈ B \ ((lo : Set E3) ∪ hi),
      connectedComponentIn (T'' (2 * i + 1) \ ⋃ G : Γ, (G : Set E3)) x =
        B \ ((lo : Set E3) ∪ hi) := by
    rw [hunion]
    exact hcomp
  obtain ⟨U, hU, hUB, hUnull, hends⟩ :=
    (htw.boundary_isPLTorus (2 * i + 1)).exists_connected_annulus_subset_avoiding_null_circles
      (fun G : Γ => (G : Set E3)) hΓsphere hΓsub (fun G => G.property.2)
      (i₀ := lo) (i₁ := hi) hB hcomp' (fun G : Λ => (G : Set E3)) hΛdis hΛΓ
      (fun G => G.property.2)
  have hUT : U ⊆ T'' (2 * i + 1) := hUB.trans (sdiff_subset.trans hBT)
  have hUdis : ∀ G ∈ oddTorusSeams T'' i, Disjoint U G := by
    intro G hG
    by_cases hnull : boundsDiskIn G (T'' (2 * i + 1))
    · exact hUnull.mono Subset.rfl (subset_iUnion (fun H : Λ => (H : Set E3)) ⟨G, hG, hnull⟩)
    · exact hBdis.mono hUB fun x hx => mem_iUnion₂.mpr ⟨G, ⟨hG, hnull⟩, hx⟩
  have hUlo : Disjoint U (frontier (S'' (2 * i))) := by
    rw [← htw.boundary_eq]
    apply disjoint_left.mpr
    intro x hxU hxT
    obtain ⟨G, hG, hxG⟩ := mem_iUnion₂.mp
      ((htw.traceCircles_cover (2 * i)).subset ⟨hxT, hUT hxU⟩)
    exact disjoint_left.mp (hUdis G (Or.inl hG)) hxU hxG
  have hUhi : Disjoint U (frontier (S'' (2 * (i + 1)))) := by
    rw [← htw.boundary_eq]
    apply disjoint_left.mpr
    intro x hxU hxT
    have hcover : T'' (2 * i + 1) ∩ T'' (2 * (i + 1)) =
        ⋃ G ∈ traceCircles (T'' (2 * i + 1)) (T'' (2 * (i + 1))), G := by
      simpa only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] using
        htw.traceCircles_cover (2 * i + 1)
    obtain ⟨G, hG, hxG⟩ := mem_iUnion₂.mp (hcover.subset ⟨hUT hxU, hxT⟩)
    exact disjoint_left.mp (hUdis G (Or.inr hG)) hxU hxG
  have houtside (k : ℤ) (H : Set E3) (hH : H.Nonempty) (hHcl : H ⊆ closure U)
      (hHR : Disjoint H (S'' k)) (hUR : Disjoint U (frontier (S'' k))) :
      Disjoint U (interior (S'' k)) := by
    apply disjoint_left.mpr
    intro x hxU hxI
    have hUI : U ⊆ interior (S'' k) :=
      DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
        hU.isPreconnected hUR ⟨x, hxU, hxI⟩
    have hcl : closure U ⊆ S'' k :=
      closure_minimal (hUI.trans interior_subset) (htw.solid_isPolyhedron k).isClosed
    obtain ⟨y, hy⟩ := hH
    exact disjoint_left.mp hHR hy (hcl (hHcl hy))
  have hsolidDis : Disjoint (S'' (2 * i)) (S'' (2 * (i + 1))) :=
    htw.solid_disjoint (by rw [le_abs]; omega)
  have hloSub : Glo ⊆ S'' (2 * i) :=
    (traceCircles_subset hlo).trans (inter_subset_right.trans (htw.boundary_subset_solid _))
  have hhiSub : Ghi ⊆ S'' (2 * (i + 1)) :=
    (traceCircles_subset hhi).trans (inter_subset_right.trans (htw.boundary_subset_solid _))
  have hlow := houtside (2 * i) Ghi (traceCircles_isPLSphere hhi).nonempty
    (subset_union_right.trans hends) (hsolidDis.symm.mono hhiSub Subset.rfl) hUlo
  have hhigh := houtside (2 * (i + 1)) Glo (traceCircles_isPLSphere hlo).nonempty
    (subset_union_left.trans hends) (hsolidDis.mono hloSub Subset.rfl) hUhi
  have hUrow : U ⊆ canonicalOddPiece S'' T'' i := by
    intro x hx
    refine ⟨hUT hx, ?_⟩
    rintro (hxl | hxh)
    · exact disjoint_left.mp hlow hx hxl
    · exact disjoint_left.mp hhigh hx (by
        simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using hxh)
  have hclRow : closure U ⊆ canonicalOddPiece S'' T'' i :=
    closure_minimal hUrow (htw.oddPiece_isPolyhedron i).isClosed
  obtain ⟨x, hx⟩ := hU.nonempty
  exact ⟨Glo, Ghi, x, hlo, hhi, hloe, hhie, hUrow hx,
    hends.trans (hU.closure.isPreconnected.subset_connectedComponentIn (subset_closure hx) hclRow)⟩

theorem IsCanonicalTower.exists_oddPiece_component_with_essential_seams
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i : ℤ) (X : Geometry.SimplicialComplex ℝ E3)
    (hX : X.space = canonicalOddPiece S'' T'' i) :
    ∃ (c : ConnectedComponents X.space) (Glo Ghi : Set E3),
      Glo ∈ traceCircles (connectedComponentComplex X c).space (T'' (2 * i)) ∧
      Ghi ∈ traceCircles (connectedComponentComplex X c).space (T'' (2 * (i + 1))) ∧
      ¬ boundsDiskIn Glo (T'' (2 * i + 1)) ∧ ¬ boundsDiskIn Ghi (T'' (2 * i + 1)) := by
  obtain ⟨Glo, Ghi, x, hlo, hhi, hloe, hhie, hx, hmarks⟩ :=
    htw.exists_mixed_oddPiece_component i
  let p : X.space := ⟨x, hX.symm ▸ hx⟩
  let c := ConnectedComponents.mk p
  have hspace : (connectedComponentComplex X c).space =
      connectedComponentIn (canonicalOddPiece S'' T'' i) x := by
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    change connectedComponentIn X.space x = _
    rw [hX]
  have hsub : (connectedComponentComplex X c).space ⊆ X.space := by
    rw [hspace, hX]
    exact connectedComponentIn_subset _ _
  have hloX : Glo ∈ traceCircles X.space (T'' (2 * i)) := hX.symm ▸ hlo
  have hhiX : Ghi ∈ traceCircles X.space (T'' (2 * (i + 1))) := hX.symm ▸ hhi
  refine ⟨c, Glo, Ghi, (mem_traceCircles_iff_subset hloX hsub).mpr ?_,
    (mem_traceCircles_iff_subset hhiX hsub).mpr ?_, hloe, hhie⟩
  · rw [hspace]
    exact subset_union_left.trans hmarks
  · rw [hspace]
    exact subset_union_right.trans hmarks

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerMixedComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalStableEvenAnnuli.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem annulus_ends_isPLSphere {B J₀ J₁ : Set E3}
    (hB : IsPLAnnulusWithEnds B J₀ J₁) : IsPLSphere 1 J₀ ∧ IsPLSphere 1 J₁ := by
  obtain ⟨Q, ρ, hQ, hρ, rfl, rfl⟩ := hB
  have hlevel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsPLSphere 1 (ρ '' (Q ×ˢ {t})) :=
    hQ.of_isPLHomeomorphOn ((hQ.isPolyhedron.isPLHomeomorphOn_prod_const t).trans
      (hρ.restrict (isPolyhedron_prod_singleton hQ.isPolyhedron t)
        (prod_mono Subset.rfl (singleton_subset_iff.mpr ht))))
  exact ⟨hlevel 0 ⟨le_rfl, zero_le_one⟩, hlevel 1 ⟨zero_le_one, le_rfl⟩⟩

theorem IsCanonicalTower.exists_complementary_even_annuli_of_eventually_stable_rows
    [DecidableEq E3]
    {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
    {Dimg Dbdimg W I : Set E3} {P' a b : E3}
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (X : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3)
    (hX : ∀ n, IsCanonicalSurface (X n) (fun j => φ '' S j) T'' I P' a b)
    (B Jlo Jhi : ℤ → Set E3)
    (hstable : ∀ i, ∃ N, ∀ n, N ≤ n → (X n i).space = B i)
    (hB : ∀ i, IsPLAnnulusWithEnds (B i) (Jlo i) (Jhi i))
    (hlo : ∀ i, B i ∩ T'' (2 * i) = Jlo i)
    (hhi : ∀ i, B i ∩ T'' (2 * (i + 1)) = Jhi i)
    (hloEss : ∀ i, ¬ boundsDiskIn (Jlo i) (T'' (2 * i)))
    (hhiEss : ∀ i, ¬ boundsDiskIn (Jhi i) (T'' (2 * (i + 1)))) :
    ∃ H H' : ℤ → Set E3, ∀ i,
      IsPLAnnulusWithEnds (H i) (Jhi (i - 1)) (Jlo i) ∧
      IsPLAnnulusWithEnds (H' i) (Jhi (i - 1)) (Jlo i) ∧
      H i ∪ H' i = T'' (2 * i) ∧ H i ∩ H' i = Jhi (i - 1) ∪ Jlo i := by
  have hpairs (i : ℤ) : ∃ H H' : Set E3,
      IsPLAnnulusWithEnds H (Jhi (i - 1)) (Jlo i) ∧
      IsPLAnnulusWithEnds H' (Jhi (i - 1)) (Jlo i) ∧
      H ∪ H' = T'' (2 * i) ∧ H ∩ H' = Jhi (i - 1) ∪ Jlo i := by
    have hsolid : IsCombinatorialSolidTorus (S'' (2 * i)) := by
      simpa using (htw.config (2 * i)).isPolyhedralSolidTorus 0
    have h₀T : Jhi (i - 1) ⊆ T'' (2 * i) := by
      simpa only [sub_add_cancel] using (hhi (i - 1)).symm.subset.trans inter_subset_right
    have h₁T : Jlo i ⊆ T'' (2 * i) := (hlo i).symm.subset.trans inter_subset_right
    have hdis : Disjoint (Jhi (i - 1)) (Jlo i) :=
      (pairwise_disjoint_of_eventually_stable_canonical_rows hX B hstable
        (by omega : i - 1 ≠ i)).mono
        ((hhi (i - 1)).symm.subset.trans inter_subset_left)
        ((hlo i).symm.subset.trans inter_subset_left)
    obtain ⟨H, H', hH, hH', hcover, hinter⟩ :=
      hsolid.exists_annulus_pair_of_essential_circles
        (annulus_ends_isPLSphere (hB (i - 1))).2 (annulus_ends_isPLSphere (hB i)).1
        (h₀T.trans (htw.boundary_eq _).subset) (h₁T.trans (htw.boundary_eq _).subset) hdis
        (by simpa only [sub_add_cancel, ← htw.boundary_eq] using hhiEss (i - 1))
        (by simpa only [← htw.boundary_eq] using hloEss i)
    exact ⟨H, H', hH, hH', hcover.trans (htw.boundary_eq _).symm, hinter⟩
  choose H H' h using hpairs
  exact ⟨H, H', h⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalStableEvenAnnuli.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSeedDescentSequence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_annular_chain_sequence [DecidableEq E3]
    (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices) (hv : v ∈ K.vertices)
    (huv : u ≠ v) (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3))
    (h303 : Moise303) (h286 : Moise286) (h314 : Moise314)
    {Y : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hY : IsCanonicalSurface Y (fun i => φ '' S i) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (hmodel : ∀ i, HasEssentialBoundaryPLEmbeddings (Y i) (T'' (2 * i + 1)))
    (hwitness : HasCanonicalBridgeWitnesses Y T'') :
    ∃ (H B Jlo Jhi : ℤ → Set E3) (M : ℕ → Set E3),
      IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P' ∧
      M 0 = towerSurface T'' (fun i => (Y i).space) P' ∧
      (∀ n, IsSeparatorIn (interior (h '' C u ∪ h '' C v)) (M n) {h u} {h v}) ∧
      (∀ n, P' ∈ M n) ∧
      IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' annularChain H B P') ∧
      ∀ x ∈ interior (h '' C u ∪ h '' C v), x ≠ P' →
        ∃ U ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, M n ∩ U = annularChain H B P' ∩ U := by
  obtain ⟨X, hzero, hstep⟩ := hY.exists_bridge_normalization_sequence ht hu hv huv he htw
    havoid h303 h286 h314 hmodel hwitness (fun n => {-(n : ℤ), (n : ℤ)})
  let B : ℤ → Set E3 := fun i => (X (i.natAbs + 1) i).space
  have hX (n : ℕ) := (hstep n).source
  have hstable (i : ℤ) (n : ℕ) (hn : i.natAbs + 1 ≤ n) : (X n i).space = B i :=
    congrArg Geometry.SimplicialComplex.space (htw.row_eq_of_bridge_normalizations hstep i hn)
  have hevent (i : ℤ) : ∃ N, ∀ n, N ≤ n → (X n i).space = B i :=
    ⟨i.natAbs + 1, hstable i⟩
  obtain ⟨Jlo, Jhi, hrow⟩ := htw.exists_marked_annuli_of_bridge_normalizations h314 hstep
  have hB (i : ℤ) : IsPLAnnulusWithEnds (B i) (Jlo i) (Jhi i) := (hrow i).1
  have hlo (i : ℤ) : B i ∩ T'' (2 * i) = Jlo i := (hrow i).2.1
  have hhi (i : ℤ) : B i ∩ T'' (2 * (i + 1)) = Jhi i := (hrow i).2.2.1
  obtain ⟨H, H', hhalf⟩ := htw.exists_complementary_even_annuli_of_eventually_stable_rows
    X hX B Jlo Jhi hevent hB hlo hhi
    (fun i => (hrow i).2.2.2.1) (fun i => (hrow i).2.2.2.2.1)
  have hchain := htw.isAnnularChain_of_eventually_stable_rows X hX H B Jlo Jhi hevent
    (fun i => (hhalf i).1) (fun i => subset_union_left.trans (hhalf i).2.2.1.subset)
    hB hlo hhi (fun i => (hrow i).2.2.2.2.2.1) (fun i => (hrow i).2.2.2.2.2.2)
  obtain ⟨M, hM₀, hM, hMP, hlocal⟩ := htw.exists_displayed_separators_of_stable_rows
    isOpen_interior havoid hX H H' B Jlo Jhi hstable hhalf hlo hhi
  refine ⟨H, B, Jlo, Jhi, M, hchain, ?_, hM, hMP,
    IsAnnularChain.isClosed_preimage_annularChain htw hchain, hlocal⟩
  simpa only [hzero] using hM₀

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSeedDescentSequence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalDescentSequence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Leaves

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}

open Classical in
theorem exists_descentSequence (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v) (he : ({u, v} : Finset E3) ∈ K.faces)
    (hP' : P' = h (({u, v} : Finset E3).centroid ℝ id))
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ i : ℤ, Disjoint (φ '' S i) ({h u, h v} : Set E3))
    (hcl : IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹'
      initialSurface S'' T'' P'))
    (hsep : Separates (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹'
        initialSurface S'' T'' P')
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v}))
    (h303 : Moise303) (h286 : Moise286) (h267 : Moise267) (h314 : Moise314) :
    ∃ (H B Jlo Jhi : ℤ → Set E3) (M : ℕ → Set E3),
      IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P' ∧
      M 0 = initialSurface S'' T'' P' ∧
      (∀ n, IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' M n)) ∧
      (∀ n, Separates (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' M n)
        (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
        (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v})) ∧
      (∀ n, P' ∈ M n) ∧
      IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' annularChain H B P') ∧
      ∀ x ∈ interior (h '' C u ∪ h '' C v), x ≠ P' →
        ∃ U ∈ 𝓝 x, ∃ n₀ : ℕ, ∀ n ≥ n₀, M n ∩ U = annularChain H B P' ∩ U := by
  rcases hP' with rfl
  obtain ⟨X₀, U, Y, hspace, -, hclass, hclosed, hY, -⟩ :=
    IsCanonicalTower.exists_initial_annular_window ht hu hv huv he htw havoid hcl hsep
      h303 h286 h314 {0} (F := ∅) (fun _ _ => empty_disjoint _) (fun _ _ => empty_disjoint _)
  have hwitness₀ : HasCanonicalBridgeWitnesses X₀ T'' := fun i =>
    htw.exists_oddPiece_component_with_essential_seams i (X₀ i) (hspace i)
  have hwitness :=
    (hwitness₀.of_null_splits htw h314 (towerWindowSeams {0}) hclass.splits).of_closed_reduction
      hclosed
  have hseed : ∃ Z : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalAnnularWindow Z (fun i => φ '' S i) S'' T''
        (interior (h '' C u ∪ h '' C v))
        (h (({u, v} : Finset E3).centroid ℝ id)) (h u) (h v) {0} ∧
      HasCanonicalBridgeWitnesses Z T'' := by
    by_cases hreturn : ∃ c : ConnectedComponents (Y 0).space,
        IsCanonicalReturningComponent Y T'' 0 c
    · obtain ⟨c, hc⟩ := hreturn
      obtain ⟨k, G₀, G₁, hk, hC, hdis, h₀, h₁, he₀, he₁⟩ := hc
      obtain ⟨Z, -, -, hZ, hd, -⟩ :=
        hY.exists_returning_component_deletion_of_moise267 htw h314 h267 isOpen_interior
          havoid 0 c hC hdis k hk h₀ h₁ he₀ he₁ (F := ∅) (empty_disjoint _)
      exact ⟨Z, hZ,
        hwitness.of_returning_component_deletion hY.surface htw 0 c
          ⟨k, G₀, G₁, hk, hC, hdis, h₀, h₁, he₀, he₁⟩ hd⟩
    · exact ⟨Y, hY, hwitness⟩
  obtain ⟨Z, hZ, hZw⟩ := hseed
  obtain ⟨H, B, Jlo, Jhi, M, hchain, -, hM, hMP, hlimit, hlocal⟩ :=
    hZ.surface.exists_annular_chain_sequence ht hu hv huv he htw havoid h303 h286 h314
      hZ.embeddings hZw
  let M' : ℕ → Set E3 := fun n => match n with
    | 0 => initialSurface S'' T'' (h (({u, v} : Finset E3).centroid ℝ id))
    | n + 1 => M n
  refine ⟨H, B, Jlo, Jhi, M', hchain, rfl, ?_, ?_, ?_, hlimit, ?_⟩
  · intro n
    cases n with
    | zero => exact hcl
    | succ n => exact (hM n).1
  · intro n
    cases n with
    | zero => exact hsep
    | succ n => exact (hM n).2
  · intro n
    cases n with
    | zero => exact Or.inr rfl
    | succ n => exact hMP n
  · intro x hx hxP
    obtain ⟨U, hU, N, hN⟩ := hlocal x hx hxP
    refine ⟨U, hU, N + 1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n => exact hN n (by omega)

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalDescentSequence.lean ======
