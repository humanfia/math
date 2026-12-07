-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CenteredPrismBallPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLPieceBallInterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLPieceCrossingFrontiers.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLPieceConjugateEmbedding.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocalFrontierCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/ManifoldPointTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellMarkerMove.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedPiercedCells.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitCenteredPrism
import Submission.DG.Topology.PiecewiseLinear.ExhaustionGeneral
import Submission.DG.Topology.PiecewiseLinear.PieceParametrization
import Submission.DG.Topology.PiecewiseLinear.PolyhedralBallTopology
import Submission.DG.Topology.PiecewiseLinear.PieceInclusion
import Submission.DG.Topology.PiecewiseLinear.PieceTransition
import Submission.DG.Topology.PiecewiseLinear.StageTransport
import Submission.DG.Topology.PiecewiseLinear.CompactEmbeddingApproximation
import Submission.DG.Topology.PiecewiseLinear.PLCellOnPolyhedralBall
import Submission.DG.Topology.PiecewiseLinear.Section34PiercedBallModel
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapSource
import Mathlib.Topology.Closure
import Submission.DG.Topology.PiecewiseLinear.AmbientPointMove
import Submission.DG.Topology.PiecewiseLinear.ChartConjugate
import Submission.DG.Topology.PiecewiseLinear.Pasting
import Mathlib.Topology.Connected.LocallyConnected
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CenteredPrismBallPair.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem centered_prism_piece_in
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Set X} (R : PLPieceIn F 3 X Y)
    {P : Set E} (hP : IsPLBall 2 P) {C₀ C₁ : Set X}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hCY : C₀ ∪ C₁ ⊆ Y) :
    ∃ T : PLPieceIn (E × ℝ) 3 X (C₀ ∪ C₁),
      T.complex.space = P ×ˢ Icc (-1 : ℝ) 1 ∧
      T.map '' (P ×ˢ Icc (-1 : ℝ) 0) = C₀ ∧
      T.map '' (P ×ˢ Icc (0 : ℝ) 1) = C₁ ∧
      T.map '' (P ×ˢ {(0 : ℝ)}) = C₀ ∩ C₁ := by
  classical
  have h₀Y : C₀ ⊆ Y := subset_union_left.trans hCY
  have h₁Y : C₁ ⊆ Y := subset_union_right.trans hCY
  obtain ⟨S₀, hspace₀, hmap₀⟩ := R.exists_restrict_of_isPolyhedralBall h₀ h₀Y
  obtain ⟨S₁, hspace₁, hmap₁⟩ := R.exists_restrict_of_isPolyhedralBall h₁ h₁Y
  let : Finite S₀.complex.faces := S₀.finite_faces.to_subtype
  let : Finite S₁.complex.faces := S₁.finite_faces.to_subtype
  have hK₀ : IsPLBall 3 S₀.complex.space :=
    hspace₀.symm ▸ h₀.isPLBall_inter_preimage R h₀Y
  have hK₁ : IsPLBall 3 S₁.complex.space :=
    hspace₁.symm ▸ h₁.isPLBall_inter_preimage R h₁Y
  have hinter : S₀.complex.space ∩ S₁.complex.space =
      R.complex.space ∩ R.map ⁻¹' (C₀ ∩ C₁) := by
    rw [hspace₀, hspace₁]
    ext x
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have hKD : IsPLBall 2 (S₀.complex.space ∩ S₁.complex.space) := by
    rw [hinter]
    exact hD.isPLBall_inter_preimage R (inter_subset_left.trans h₀Y)
  have hDK₀ : S₀.complex.space ∩ S₁.complex.space ⊆
      (boundaryComplex 3 S₀.complex).space := by
    intro x hx
    have hxfront : S₀.map x ∈ frontier C₀ := by
      rw [hmap₀]
      exact hD₀ ⟨(hspace₀.subset hx.1).2, (hspace₁.subset hx.2).2⟩
    rw [S₀.frontier_eq_image_boundaryComplex hK₀.isCombinatorialManifoldWithBoundary] at hxfront
    obtain ⟨y, hy, hyx⟩ := hxfront
    exact S₀.bijOn.injOn (boundaryComplex_space_subset 3 S₀.complex hy) hx.1 hyx ▸ hy
  have hDK₁ : S₀.complex.space ∩ S₁.complex.space ⊆
      (boundaryComplex 3 S₁.complex).space := by
    intro x hx
    have hxfront : S₁.map x ∈ frontier C₁ := by
      rw [hmap₁]
      exact hD₁ ⟨(hspace₀.subset hx.1).2, (hspace₁.subset hx.2).2⟩
    rw [S₁.frontier_eq_image_boundaryComplex hK₁.isCombinatorialManifoldWithBoundary] at hxfront
    obtain ⟨y, hy, hyx⟩ := hxfront
    exact S₁.bijOn.injOn (boundaryComplex_space_subset 3 S₁.complex hy) hx.2 hyx ▸ hy
  obtain ⟨p, hp⟩ := hP
  obtain ⟨d, hd⟩ := hKD
  obtain ⟨ρ, hρ, -, hlower, hupper⟩ :=
    exists_isPLHomeomorphOn_centered_prism_of_boundary_disk_pair ⟨p, hp⟩
      S₀.complex S₁.complex hK₀ hK₁ hDK₀ hDK₁ rfl (hp.symm.trans hd)
  have hQ : IsPolyhedron (S₀.complex.space ∪ S₁.complex.space) :=
    hK₀.isPolyhedron.union hK₁.isPolyhedron
  have hQR : S₀.complex.space ∪ S₁.complex.space ⊆ R.complex.space := by
    rw [hspace₀, hspace₁]
    exact union_subset inter_subset_left inter_subset_left
  obtain ⟨S, hSQ, hSR⟩ := R.exists_restrict_of_isPolyhedron hQ hQR
  have himage₀ : R.map '' S₀.complex.space = C₀ := by
    rw [← hmap₀]
    exact S₀.bijOn.image_eq
  have himage₁ : R.map '' S₁.complex.space = C₁ := by
    rw [← hmap₁]
    exact S₁.bijOn.image_eq
  have himage : R.map '' (S₀.complex.space ∪ S₁.complex.space) = C₀ ∪ C₁ := by
    rw [image_union, himage₀, himage₁]
  obtain ⟨J, hJfin, hJP⟩ :=
    ((show IsPLBall 2 P from ⟨p, hp⟩).isPolyhedron.prod
      (isHPolytope_Icc (a := (-1 : ℝ)) (b := 1)).isPolyhedron).exists_simplicialComplex
  have hρS : IsPLHomeomorphOn ρ J.space S.complex.space := by
    rw [hJP, hSQ]
    exact hρ
  let T := S.precomp J hJfin hρS
  have hTl : T.map '' (P ×ˢ Icc (-1 : ℝ) 0) = C₀ := by
    change (S.map ∘ ρ) '' _ = C₀
    rw [image_comp, hlower, hSR, himage₀]
  have hTu : T.map '' (P ×ˢ Icc (0 : ℝ) 1) = C₁ := by
    change (S.map ∘ ρ) '' _ = C₁
    rw [image_comp, hupper, hSR, himage₁]
  have hmid : P ×ˢ {(0 : ℝ)} =
      (P ×ˢ Icc (-1 : ℝ) 0) ∩ (P ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, t⟩
    simp only [mem_prod, mem_singleton_iff, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨hx, by norm_num, le_rfl⟩, hx, le_rfl, by norm_num⟩
    · rintro ⟨⟨hx, -, ht⟩, -, ht', -⟩
      exact ⟨hx, le_antisymm ht ht'⟩
  have hlow : P ×ˢ Icc (-1 : ℝ) 0 ⊆ T.complex.space := by
    change P ×ˢ Icc (-1 : ℝ) 0 ⊆ J.space
    rw [hJP]
    exact prod_mono Subset.rfl (Icc_subset_Icc le_rfl zero_le_one)
  have hupp : P ×ˢ Icc (0 : ℝ) 1 ⊆ T.complex.space := by
    change P ×ˢ Icc (0 : ℝ) 1 ⊆ J.space
    rw [hJP]
    exact prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl)
  have hTm : T.map '' (P ×ˢ {(0 : ℝ)}) = C₀ ∩ C₁ :=
    (congrArg (fun A => T.map '' A) hmid).trans
      ((T.bijOn.injOn.image_inter hlow hupp).trans (congrArg₂ (· ∩ ·) hTl hTu))
  have hex : ∃ T : PLPieceIn (E × ℝ) 3 X (R.map ''
      (S₀.complex.space ∪ S₁.complex.space)),
      T.complex.space = P ×ˢ Icc (-1 : ℝ) 1 ∧
      T.map '' (P ×ˢ Icc (-1 : ℝ) 0) = C₀ ∧
      T.map '' (P ×ˢ Icc (0 : ℝ) 1) = C₁ ∧
      T.map '' (P ×ˢ {(0 : ℝ)}) = C₀ ∩ C₁ := ⟨T, hJP, hTl, hTu, hTm⟩
  rwa [himage] at hex

theorem exists_centered_prism_piece_of_boundary_disk_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [HasGroupoid X (plGroupoid 3)]
    {P : Set E} (hP : IsPLBall 2 P) {C₀ C₁ : Set X}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁) :
    ∃ T : PLPieceIn (E × ℝ) 3 X (C₀ ∪ C₁),
      T.complex.space = P ×ˢ Icc (-1 : ℝ) 1 ∧
      T.map '' (P ×ˢ Icc (-1 : ℝ) 0) = C₀ ∧
      T.map '' (P ×ˢ Icc (0 : ℝ) 1) = C₁ ∧
      T.map '' (P ×ˢ {(0 : ℝ)}) = C₀ ∩ C₁ := by
  let : Nonempty X := ⟨h₀.nonempty.some⟩
  obtain ⟨Y, -, ⟨R⟩, hCY, -⟩ := exists_pLPiece_of_isCompact (n := 3)
    (h₀.isPolyhedralManifoldWithBoundary.isCompact.union
      h₁.isPolyhedralManifoldWithBoundary.isCompact) isOpen_univ (subset_univ _)
  exact centered_prism_piece_in R.piece hP h₀ h₁ hD hD₀ hD₁ (hCY.trans interior_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CenteredPrismBallPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLPieceBallInterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem PLPieceIn.frontier_image_of_isPLBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    {W : Set X} (T : PLPieceIn E (n + 1) X W) (hdim : Module.finrank ℝ E = n + 1)
    {A : Set E} (hA : IsPLBall (n + 1) A) (hAT : A ⊆ T.complex.space) :
    frontier (T.map '' A) = T.map '' frontier A := by
  classical
  obtain ⟨S, hSA, hST⟩ := T.exists_restrict_of_isPolyhedron hA.isPolyhedron hAT
  let : Finite S.complex.faces := S.finite_faces.to_subtype
  have hS : IsPLBall (n + 1) S.complex.space := hSA.symm ▸ hA
  rw [S.frontier_eq_image_boundaryComplex hS.isCombinatorialManifoldWithBoundary,
    ← frontier_space_eq_boundaryComplex_space_of_finrank hdim S.complex
      hS.isCombinatorialManifoldWithBoundary, hSA, hST]

theorem PLPieceIn.image_interior_of_isPLBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    {W : Set X} (T : PLPieceIn E (n + 1) X W) (hdim : Module.finrank ℝ E = n + 1)
    {A : Set E} (hA : IsPLBall (n + 1) A) (hAT : A ⊆ T.complex.space) :
    T.map '' interior A = interior (T.map '' A) := by
  rw [← self_sdiff_frontier A,
    (T.bijOn.injOn.mono hAT).image_sdiff_subset hA.isPolyhedron.isClosed.frontier_subset,
    ← T.frontier_image_of_isPLBall hdim hA hAT, self_sdiff_frontier]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLPieceBallInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLPieceCrossingFrontiers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem PLPieceIn.crossing_sides_of_isPLBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    {W : Set X} (T : PLPieceIn E (n + 1) X W) (hdim : Module.finrank ℝ E = n + 1)
    {A B : Set E} (hA : IsPLBall (n + 1) A) (hB : IsPLBall (n + 1) B)
    (hAT : A ⊆ T.complex.space) (hBT : B ⊆ T.complex.space)
    (hin : frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B))
    (hout : frontier A ∩ frontier B ⊆ closure (frontier A \ B)) :
    (frontier (T.map '' A) ∩ frontier (T.map '' B) ⊆
      closure (frontier (T.map '' A) ∩ interior (T.map '' B))) ∧
    frontier (T.map '' A) ∩ frontier (T.map '' B) ⊆
      closure (frontier (T.map '' A) \ (T.map '' B)) := by
  have hAf := T.frontier_image_of_isPLBall hdim hA hAT
  have hBf := T.frontier_image_of_isPLBall hdim hB hBT
  have hBi := T.image_interior_of_isPLBall hdim hB hBT
  have hfrontAT : frontier A ⊆ T.complex.space :=
    hA.isPolyhedron.isClosed.frontier_subset.trans hAT
  have hfrontBT : frontier B ⊆ T.complex.space :=
    hB.isPolyhedron.isClosed.frontier_subset.trans hBT
  have hfront : frontier (T.map '' A) ∩ frontier (T.map '' B) =
      T.map '' (frontier A ∩ frontier B) :=
    (congrArg₂ (· ∩ ·) hAf hBf).trans (T.bijOn.injOn.image_inter hfrontAT hfrontBT).symm
  have htransfer {S : Set E} {V : Set X} (hST : S ⊆ T.complex.space)
      (hS : frontier A ∩ frontier B ⊆ closure S) (hSV : T.map '' S ⊆ V) :
      frontier (T.map '' A) ∩ frontier (T.map '' B) ⊆ closure V := by
    rw [hfront]
    exact (image_mono hS).trans
      ((T.continuousOn.mono (closure_minimal hST T.isPolyhedron_space.isClosed)).image_closure.trans
        (closure_mono hSV))
  constructor
  · apply htransfer (inter_subset_left.trans hfrontAT) hin
    rintro x ⟨y, hy, rfl⟩
    exact ⟨hAf.symm.subset ⟨y, hy.1, rfl⟩, hBi.subset ⟨y, hy.2, rfl⟩⟩
  · apply htransfer (sdiff_subset.trans hfrontAT) hout
    rintro x ⟨y, hy, rfl⟩
    refine ⟨hAf.symm.subset ⟨y, hy.1, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    exact hy.2 ((T.bijOn.injOn (hBT hz) (hfrontAT hy.1) hzy) ▸ hz)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLPieceCrossingFrontiers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLPieceConjugateEmbedding.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem isPLOn_conjugate_on_polyhedron {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {W : Set M} (T : PLPieceIn E n M W) {τ : E → E}
    (hτ : IsPiecewiseAffineOn τ T.complex.space) (hmap : MapsTo τ T.complex.space T.complex.space)
    {S : Set E} (hS : IsPolyhedron S) (hST : S ⊆ T.complex.space) :
    IsPLOn n n (T.map ∘ τ ∘ Function.invFunOn T.map T.complex.space) (T.map '' S) := by
  obtain ⟨R, -, -⟩ := T.exists_restrict_of_isPolyhedron hS hST
  obtain ⟨Q⟩ := R.exists_pLPiece
  have hSW : T.map '' S ⊆ W := image_subset_iff.mpr fun _ hx => T.bijOn.mapsTo (hST hx)
  let q := Function.invFunOn T.map T.complex.space ∘ Q.piece.map
  have hq : IsPiecewiseAffineOn q Q.piece.complex.space :=
    Q.piece.isPiecewiseAffineOn_transition_of_subset T hSW
  have hqm : MapsTo q Q.piece.complex.space T.complex.space :=
    fun _ hx => T.bijOn.surjOn.mapsTo_invFunOn (hSW (Q.piece.bijOn.mapsTo hx))
  have hpa : IsPiecewiseAffineOn (τ ∘ q) Q.piece.complex.space := by
    have hp := hτ.comp hq
    have hs : Q.piece.complex.space ⊆ q ⁻¹' T.complex.space := hqm
    rwa [inter_eq_left.mpr hs] at hp
  have hpl := T.isPLOn_comp hpa (hmap.comp hqm)
  apply Q.piece.isPLOn_of_eqOn_comp_invFunOn hpl
  intro x hx
  dsimp [q, Function.comp_def]
  rw [Q.piece.bijOn.invOn_invFunOn.2 hx]

theorem PLPieceIn.exists_equiv_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [HasGroupoid M (plGroupoid n)] {W : Set M} (T : PLPieceIn E n M W)
    {τ : E → E} (hτ : IsPLHomeomorphOn τ T.complex.space T.complex.space)
    {K : Set E} (hfix : EqOn τ id (T.complex.space \ K)) :
    ∃ φ : M ≃ M, (∀ x ∈ T.complex.space, φ (T.map x) = T.map (τ x)) ∧
      EqOn φ id (T.map '' K)ᶜ ∧
      ∀ S : Set E, IsPolyhedron S → S ⊆ T.complex.space →
        IsPLHomeomorphInto n φ (T.map '' S) := by
  classical
  let q := Function.invFunOn T.map T.complex.space
  let σ := Function.invFunOn τ T.complex.space
  let F := T.map ∘ τ ∘ q
  let G := T.map ∘ σ ∘ q
  have hq : MapsTo q W T.complex.space := T.bijOn.surjOn.mapsTo_invFunOn
  have hσ : MapsTo σ T.complex.space T.complex.space := hτ.symm.bijOn.mapsTo
  have hFW : MapsTo F W W := T.bijOn.mapsTo.comp (hτ.bijOn.mapsTo.comp hq)
  have hGW : MapsTo G W W := T.bijOn.mapsTo.comp (hσ.comp hq)
  have hGF : LeftInvOn G F W := by
    intro x hx
    dsimp [G, F, q, σ, Function.comp_def]
    rw [T.bijOn.invOn_invFunOn.1 (hτ.bijOn.mapsTo (hq hx)),
      hτ.bijOn.invOn_invFunOn.1 (hq hx), T.bijOn.invOn_invFunOn.2 hx]
  have hFG : LeftInvOn F G W := by
    intro x hx
    dsimp [G, F, q, σ, Function.comp_def]
    rw [T.bijOn.invOn_invFunOn.1 (hσ (hq hx)),
      hτ.bijOn.invOn_invFunOn.2 (hq hx), T.bijOn.invOn_invFunOn.2 hx]
  let f := W.piecewise F id
  let g := W.piecewise G id
  have hgf : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ W
    · change W.piecewise G id (W.piecewise F id x) = x
      rw [piecewise_eq_of_mem W F id hx, piecewise_eq_of_mem W G id (hFW hx)]
      exact hGF hx
    · change W.piecewise G id (W.piecewise F id x) = x
      rw [piecewise_eq_of_notMem W F id hx]
      exact piecewise_eq_of_notMem W G id hx
  have hfg : Function.RightInverse g f := by
    intro x
    by_cases hx : x ∈ W
    · change W.piecewise F id (W.piecewise G id x) = x
      rw [piecewise_eq_of_mem W G id hx, piecewise_eq_of_mem W F id (hGW hx)]
      exact hFG hx
    · change W.piecewise F id (W.piecewise G id x) = x
      rw [piecewise_eq_of_notMem W G id hx]
      exact piecewise_eq_of_notMem W F id hx
  let φ : M ≃ M := ⟨f, g, hgf, hfg⟩
  have hφF : EqOn φ F W := fun x hx => piecewise_eq_of_mem W F id hx
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x hx
    rw [hφF (T.bijOn.mapsTo hx)]
    dsimp [F, q, Function.comp_def]
    rw [T.bijOn.invOn_invFunOn.1 hx]
  · intro x hx
    by_cases hxW : x ∈ W
    · have hqK : q x ∉ K := fun h => hx ⟨q x, h, T.bijOn.invOn_invFunOn.2 hxW⟩
      rw [hφF hxW]
      dsimp [F, Function.comp_def]
      rw [hfix ⟨hq hxW, hqK⟩]
      exact T.bijOn.invOn_invFunOn.2 hxW
    · exact piecewise_eq_of_notMem W F id hxW
  · intro S hS hST
    have hSF : IsPLOn n n F (T.map '' S) :=
      isPLOn_conjugate_on_polyhedron T hτ.isPiecewiseAffineOn hτ.bijOn.mapsTo hS hST
    have hSφ : IsPLOn n n φ (T.map '' S) := by
      intro x hx
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem (hSF x hx)
        _ hx
      rintro y ⟨z, hz, rfl⟩
      exact hφF (T.bijOn.mapsTo (hST hz))
    exact hSφ.isPLHomeomorphInto
      (hS.isCompact.image_of_continuousOn (T.continuousOn.mono hST)) φ.injective.injOn

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLPieceConjugateEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallTransport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_crossing_pierced_cell_pair_in_prism {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O : Set M} (T : PLPieceIn ((ℝ × ℝ) × ℝ) 3 M (C₀ ∪ C₁))
    (hT : T.complex.space = Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hT₀ : T.map '' (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = C₀)
    (hT₁ : T.map '' (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = C₁)
    (hTm : T.map '' (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ {(0 : ℝ)}) = C₀ ∩ C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1)) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      T.map '' (K ×ˢ Ioo (-1 : ℝ) 1) ⊆ interior A ∪ interior B ∧
      A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∀ p₀ ∈ T.map '' (K ×ˢ {(0 : ℝ)}), ∀ p₁ ∈ T.map '' (K ×ˢ {(0 : ℝ)}), p₀ ≠ p₁ →
        ∃ (L₀ L₁ : Set M) (q₀ q₁ : M), IsCompact L₀ ∧ IsCompact L₁ ∧
          IsConnected L₀ ∧ IsConnected L₁ ∧ Disjoint L₀ L₁ ∧
          p₀ ∈ L₀ ∧ q₀ ∈ L₀ ∧ p₁ ∈ L₁ ∧ q₁ ∈ L₁ ∧
          L₀ ⊆ interior A ∩ O ∧ L₁ ⊆ interior B ∩ O ∧ q₀ ∉ B ∧ q₁ ∉ A := by
  let P := Metric.closedBall (0 : ℝ × ℝ) 1
  have hP : IsPLBall 2 P := isPLBall_square_closedBall zero_lt_one
  have hcont : ContinuousOn T.map (P ×ˢ Icc (-1 : ℝ) 1) := hT ▸ T.continuousOn
  obtain ⟨a, ha, ha1, hslab⟩ := exists_pos_forall_prod_Icc_mem_of_isCompact
    hP.isPolyhedron.isCompact hcont hO (fun x hx => hDO (hTm.subset ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩))
  obtain ⟨A, B, f₀, f₁, hA, hB, hhalf₀, hhalf₁, hself₀, hself₁, hfix₀, hfix₁,
    hnonempty, hcircle, hmid, hlens,
    hAB, hcover, hAeq, hBeq, hinA, houtA, hinB, houtB, hroutes⟩ :=
    exists_crossing_pierced_square_ball_pair hK hKP ha ha1
  have hAT : A ⊆ T.complex.space :=
    subset_union_left.trans (hAB.trans hT.symm.subset)
  have hBT : B ⊆ T.complex.space :=
    subset_union_right.trans (hAB.trans hT.symm.subset)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
  have hcrossA := T.crossing_sides_of_isPLBall hdim hA hB hAT hBT hinA houtA
  have hcrossB := T.crossing_sides_of_isPLBall hdim hB hA hBT hAT
    (by simpa only [inter_comm] using hinB) (by simpa only [inter_comm] using houtB)
  rw [inter_comm (frontier (T.map '' B))] at hcrossB
  have hAf := T.frontier_image_of_isPLBall hdim hA hAT
  have hBf := T.frontier_image_of_isPLBall hdim hB hBT
  have hAi := T.image_interior_of_isPLBall hdim hA hAT
  have hBi := T.image_interior_of_isPLBall hdim hB hBT
  have hfrontAT : frontier A ⊆ T.complex.space :=
    hA.isPolyhedron.isClosed.frontier_subset.trans hAT
  have hfrontBT : frontier B ⊆ T.complex.space :=
    hB.isPolyhedron.isClosed.frontier_subset.trans hBT
  have hfront : frontier (T.map '' A) ∩ frontier (T.map '' B) =
      T.map '' (frontier A ∩ frontier B) :=
    (congrArg₂ (· ∩ ·) hAf hBf).trans (T.bijOn.injOn.image_inter hfrontAT hfrontBT).symm
  have hsphere : IsPolyhedralSphere (n := 3) 1 (T.map '' (frontier A ∩ frontier B)) := by
    obtain ⟨S, hS, -⟩ := T.exists_restrict_of_isPolyhedron hcircle.isPolyhedron
      (inter_subset_left.trans hfrontAT)
    exact isPolyhedralSphere_of_pieceIn S (hS.symm ▸ hcircle)
  have houtside {D E : Set ((ℝ × ℝ) × ℝ)} (hD : D ⊆ T.complex.space)
      (heq : D \ (univ ×ˢ Ioo (-a) a) = E \ (univ ×ˢ Ioo (-a) a)) :
      T.map '' D \ O ⊆ T.map '' E \ O := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    have hn : x ∉ univ ×ˢ Ioo (-a) a := by
      intro ht
      exact hy (hslab x.1 (hT.subset (hD hx)).1 x.2 ⟨ht.2.1.le, ht.2.2.le⟩)
    exact ⟨⟨x, (heq.subset ⟨hx, hn⟩).1, rfl⟩, hy⟩
  have hlow : P ×ˢ Icc (-1 : ℝ) 0 ⊆ T.complex.space := by
    rw [hT]
    exact prod_mono Subset.rfl (Icc_subset_Icc le_rfl zero_le_one)
  have hupp : P ×ˢ Icc (0 : ℝ) 1 ⊆ T.complex.space := by
    rw [hT]
    exact prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl)
  refine ⟨T.map '' A, T.map '' B, (T.isPolyhedralBall_image hA hAT).isPLCellOn,
    (T.isPolyhedralBall_image hB hBT).isPLCellOn, ?_, hfront.symm ▸ hsphere,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcrossA.1, hcrossA.2, hcrossB.1, hcrossB.2, ?_⟩
  · obtain ⟨x, hxA, hxB⟩ := hnonempty
    exact ⟨T.map x, hAi.subset ⟨x, hxA, rfl⟩, hBi.subset ⟨x, hxB, rfl⟩⟩
  · exact hfront.subset.trans ((image_mono hmid).trans hTm.subset)
  · rw [← T.bijOn.injOn.image_inter hAT hBT]
    rintro y ⟨x, hx, rfl⟩
    have hs := hlens hx
    exact hslab x.1 (interior_subset hs.1) x.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  · exact union_subset (image_subset_iff.mpr fun _ hx => T.bijOn.mapsTo (hAT hx))
      (image_subset_iff.mpr fun _ hx => T.bijOn.mapsTo (hBT hx))
  · simpa only [image_union, hAi, hBi] using image_mono (f := T.map) hcover
  · exact (Subset.antisymm (houtside hAT hAeq) (houtside hlow hAeq.symm)).trans
      (congrArg (fun S => S \ O) hT₀)
  · exact (Subset.antisymm (houtside hBT hBeq) (houtside hupp hBeq.symm)).trans
      (congrArg (fun S => S \ O) hT₁)
  · let L := P ×ˢ Icc (-a) a
    have hLT : L ⊆ T.complex.space := by
      rw [hT]
      exact prod_mono Subset.rfl (Icc_subset_Icc (by linarith) ha1)
    have hLf : ∀ f : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ,
        EqOn f id (univ ×ˢ Ioo (-a) a)ᶜ → EqOn f id (T.complex.space \ L) := by
      intro f hf x hx
      apply hf
      intro hxo
      exact hx.2 ⟨(hT.subset hx.1).1, hxo.2.1.le, hxo.2.2.le⟩
    obtain ⟨φ₀, he₀, hf₀, hpl₀⟩ := T.exists_equiv_conjugate (hT.symm ▸ hself₀) (hLf f₀ hfix₀)
    obtain ⟨φ₁, he₁, hf₁, hpl₁⟩ := T.exists_equiv_conjugate (hT.symm ▸ hself₁) (hLf f₁ hfix₁)
    have hpoly₀ := hP.isPolyhedron.prod (isPLBall_Icc (by norm_num : (-1 : ℝ) < 0)).isPolyhedron
    have hpoly₁ := hP.isPolyhedron.prod (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).isPolyhedron
    refine ⟨T.map '' L, φ₀, φ₁,
      (hP.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
        (T.continuousOn.mono hLT), ?_, hT₀ ▸ hpl₀ _ hpoly₀ hlow,
      hT₁ ▸ hpl₁ _ hpoly₁ hupp, ?_, ?_, hf₀, hf₁⟩
    · rintro y ⟨x, hx, rfl⟩
      exact hslab x.1 hx.1 x.2 hx.2
    · calc
        φ₀ '' C₀ = (φ₀ ∘ T.map) '' (P ×ˢ Icc (-1 : ℝ) 0) := by
          exact (congrArg (fun S => φ₀ '' S) hT₀.symm).trans (image_comp φ₀ T.map _).symm
        _ = (T.map ∘ f₀) '' (P ×ˢ Icc (-1 : ℝ) 0) :=
          image_congr fun x hx => he₀ x (hlow hx)
        _ = T.map '' A := by rw [image_comp, hhalf₀.bijOn.image_eq]
    · calc
        φ₁ '' C₁ = (φ₁ ∘ T.map) '' (P ×ˢ Icc (0 : ℝ) 1) := by
          exact (congrArg (fun S => φ₁ '' S) hT₁.symm).trans (image_comp φ₁ T.map _).symm
        _ = (T.map ∘ f₁) '' (P ×ˢ Icc (0 : ℝ) 1) :=
          image_congr fun x hx => he₁ x (hupp hx)
        _ = T.map '' B := by rw [image_comp, hhalf₁.bijOn.image_eq]
  · rintro p₀ ⟨x₀, hx₀, rfl⟩ p₁ ⟨x₁, hx₁, rfl⟩ hne
    obtain ⟨L₀, L₁, q₀, q₁, hL₀, hL₁, hc₀, hc₁, hd, hp₀, hq₀, hp₁, hq₁,
      hsub₀, hsub₁, hq₀B, hq₁A⟩ := hroutes x₀ hx₀ x₁ hx₁
        (fun he => hne (congrArg T.map he))
    have hLT₀ : L₀ ⊆ T.complex.space :=
      fun x hx => hAT (interior_subset (hsub₀ hx).1)
    have hLT₁ : L₁ ⊆ T.complex.space :=
      fun x hx => hBT (interior_subset (hsub₁ hx).1)
    have hLc₀ := T.continuousOn.mono hLT₀
    have hLc₁ := T.continuousOn.mono hLT₁
    refine ⟨T.map '' L₀, T.map '' L₁, T.map q₀, T.map q₁,
      hL₀.image_of_continuousOn hLc₀, hL₁.image_of_continuousOn hLc₁,
      hc₀.image T.map hLc₀, hc₁.image T.map hLc₁, hd.image T.bijOn.injOn hLT₀ hLT₁,
      ⟨x₀, hp₀, rfl⟩, ⟨q₀, hq₀, rfl⟩, ⟨x₁, hp₁, rfl⟩, ⟨q₁, hq₁, rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      have hs := hsub₀ hx
      exact ⟨hAi.subset ⟨x, hs.1, rfl⟩,
        hslab x.1 (hT.subset (hLT₀ hx)).1 x.2 ⟨hs.2.2.1.le, hs.2.2.2.le⟩⟩
    · rintro y ⟨x, hx, rfl⟩
      have hs := hsub₁ hx
      exact ⟨hBi.subset ⟨x, hs.1, rfl⟩,
        hslab x.1 (hT.subset (hLT₁ hx)).1 x.2 ⟨hs.2.2.1.le, hs.2.2.2.le⟩⟩
    · rintro ⟨x, hx, he⟩
      exact hq₀B ((T.bijOn.injOn (hBT hx) (hLT₀ hq₀) he) ▸ hx)
    · rintro ⟨x, hx, he⟩
      exact hq₁A ((T.bijOn.injOn (hAT hx) (hLT₁ hq₁) he) ▸ hx)

theorem exists_pierced_cell_pair_in_prism {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O : Set M} (T : PLPieceIn ((ℝ × ℝ) × ℝ) 3 M (C₀ ∪ C₁))
    (hT : T.complex.space = Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hT₀ : T.map '' (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = C₀)
    (hT₁ : T.map '' (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = C₁)
    (hTm : T.map '' (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ {(0 : ℝ)}) = C₀ ∩ C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1)) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      T.map '' (K ×ˢ Ioo (-1 : ℝ) 1) ⊆ interior A ∪ interior B ∧
      A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ) ∧
      ∀ p₀ ∈ T.map '' (K ×ˢ {(0 : ℝ)}), ∀ p₁ ∈ T.map '' (K ×ˢ {(0 : ℝ)}), p₀ ≠ p₁ →
        ∃ (L₀ L₁ : Set M) (q₀ q₁ : M), IsCompact L₀ ∧ IsCompact L₁ ∧
          IsConnected L₀ ∧ IsConnected L₁ ∧ Disjoint L₀ L₁ ∧
          p₀ ∈ L₀ ∧ q₀ ∈ L₀ ∧ p₁ ∈ L₁ ∧ q₁ ∈ L₁ ∧
          L₀ ⊆ interior A ∩ O ∧ L₁ ⊆ interior B ∩ O ∧ q₀ ∉ B ∧ q₁ ∉ A := by
  obtain ⟨A, B, hA, hB, hint, hcircle, hsub, hlens, hu, hcover, hAdiff, hBdiff,
    hmaps, -, -, -, -, hroutes⟩ :=
    exists_crossing_pierced_cell_pair_in_prism T hT hT₀ hT₁ hTm hO hDO hK hKP
  exact ⟨A, B, hA, hB, hint, hcircle, hsub, hlens, hu, hcover, hAdiff, hBdiff, hmaps, hroutes⟩

theorem exists_crossing_pierced_cell_pair_covering_compact {M : Type*} [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∀ p₀ ∈ G ∩ (C₀ ∩ C₁), ∀ p₁ ∈ G ∩ (C₀ ∩ C₁), p₀ ≠ p₁ →
        ∃ (L₀ L₁ : Set M) (q₀ q₁ : M), IsCompact L₀ ∧ IsCompact L₁ ∧
          IsConnected L₀ ∧ IsConnected L₁ ∧ Disjoint L₀ L₁ ∧
          p₀ ∈ L₀ ∧ q₀ ∈ L₀ ∧ p₁ ∈ L₁ ∧ q₁ ∈ L₁ ∧
          L₀ ⊆ interior A ∩ O ∧ L₁ ⊆ interior B ∩ O ∧ q₀ ∉ B ∧ q₁ ∉ A := by
  let P := Metric.closedBall (0 : ℝ × ℝ) 1
  have hP : IsPLBall 2 P := isPLBall_square_closedBall zero_lt_one
  obtain ⟨T, hT, hT₀, hT₁, hTm⟩ :=
    exists_centered_prism_piece_of_boundary_disk_pair hP h₀ h₁ hD hD₀ hD₁
  let L := T.complex.space ∩ T.map ⁻¹' G
  have hL : IsCompact L := T.isPolyhedron_space.isCompact.of_isClosed_subset
    (T.continuousOn.preimage_isClosed_of_isClosed T.isPolyhedron_space.isClosed hG.isClosed)
    inter_subset_left
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
  have hprism : IsPLBall 3 T.complex.space :=
    hT.symm ▸ isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1))
  have hInt : T.map '' interior T.complex.space = interior (C₀ ∪ C₁) := by
    have ht := T.image_interior_of_isPLBall hdim hprism Subset.rfl
    rwa [T.bijOn.image_eq] at ht
  have hLI : ∀ x ∈ L, x.1 ∈ interior P ∧ x.2 ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hInt.symm.subset (hGC hx.2)
    have heq := T.bijOn.injOn (interior_subset hy) hx.1 hyx
    have hxI : x ∈ interior T.complex.space := heq ▸ hy
    rwa [hT, interior_prod_eq, interior_Icc] at hxI
  let K := Prod.fst '' L
  have hK : IsCompact K := hL.image continuous_fst
  have hKP : K ⊆ interior P := by
    rintro x ⟨z, hz, rfl⟩
    exact (hLI z hz).1
  obtain ⟨A, B, hA, hB, hnonempty, hcircle, hmid, hlens, hAB, hcover, hAeq, hBeq,
    hmaps, hinA, houtA, hinB, houtB, hroutes⟩ :=
    exists_crossing_pierced_cell_pair_in_prism T hT hT₀ hT₁ hTm hO hDO hK hKP
  refine ⟨A, B, hA, hB, hnonempty, hcircle, hmid, hlens, hAB, ?_, hAeq, hBeq, hmaps,
    hinA, houtA, hinB, houtB, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := T.bijOn.surjOn (interior_subset (hGC hy))
    have hxL : x ∈ L := ⟨hx, hy⟩
    exact hcover ⟨x, ⟨⟨x, hxL, rfl⟩, (hLI x hxL).2⟩, rfl⟩
  · have hmidK : G ∩ (C₀ ∩ C₁) ⊆ T.map '' (K ×ˢ {(0 : ℝ)}) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := hTm.symm.subset hp.2
      have hxT : x ∈ T.complex.space := by
        rw [hT]
        exact ⟨hx.1, by have ht : x.2 = 0 := hx.2; rw [ht]; norm_num⟩
      exact ⟨x, ⟨⟨x, ⟨hxT, hp.1⟩, rfl⟩, hx.2⟩, rfl⟩
    exact fun p₀ hp₀ p₁ hp₁ hne => hroutes p₀ (hmidK hp₀) p₁ (hmidK hp₁) hne

theorem exists_pierced_cell_pair_covering_compact {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ) ∧
      ∀ p₀ ∈ G ∩ (C₀ ∩ C₁), ∀ p₁ ∈ G ∩ (C₀ ∩ C₁), p₀ ≠ p₁ →
        ∃ (L₀ L₁ : Set M) (q₀ q₁ : M), IsCompact L₀ ∧ IsCompact L₁ ∧
          IsConnected L₀ ∧ IsConnected L₁ ∧ Disjoint L₀ L₁ ∧
          p₀ ∈ L₀ ∧ q₀ ∈ L₀ ∧ p₁ ∈ L₁ ∧ q₁ ∈ L₁ ∧
          L₀ ⊆ interior A ∩ O ∧ L₁ ⊆ interior B ∩ O ∧ q₀ ∉ B ∧ q₁ ∉ A := by
  obtain ⟨A, B, hA, hB, hint, hcircle, hsub, hlens, hu, hcover, hAdiff, hBdiff,
    hmaps, -, -, -, -, hroutes⟩ :=
    exists_crossing_pierced_cell_pair_covering_compact h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
  exact ⟨A, B, hA, hB, hint, hcircle, hsub, hlens, hu, hcover, hAdiff, hBdiff, hmaps, hroutes⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocalFrontierCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem interior_inter_eq_of_inter_eq {X : Type*} [TopologicalSpace X]
    {A B V : Set X} (hV : IsOpen V) (heq : A ∩ V = B ∩ V) :
    interior A ∩ V = interior B ∩ V := by
  simpa only [interior_inter, hV.interior_eq] using congrArg interior heq

theorem frontier_inter_eq_of_isClosed_of_inter_eq {X : Type*} [TopologicalSpace X]
    {A B V : Set X} (hA : IsClosed A) (hB : IsClosed B) (hV : IsOpen V)
    (heq : A ∩ V = B ∩ V) : frontier A ∩ V = frontier B ∩ V := by
  have hi := interior_inter_eq_of_inter_eq hV heq
  rw [hA.frontier_eq, hB.frontier_eq]
  ext x
  have h := Set.ext_iff.mp heq x
  have h' := Set.ext_iff.mp hi x
  simp only [mem_inter_iff, mem_sdiff] at *
  tauto

theorem closure_subset_of_inter_eq {X : Type*} [TopologicalSpace X]
    {C S T V : Set X} (hV : IsOpen V) (hCV : C ⊆ V) (heq : S ∩ V = T ∩ V)
    (hCS : C ⊆ closure S) : C ⊆ closure T := by
  intro x hx
  apply mem_closure_iff.mpr
  intro O hO hxO
  obtain ⟨y, ⟨hyO, hyV⟩, hyS⟩ :=
    mem_closure_iff.mp (hCS hx) (O ∩ V) (hO.inter hV) ⟨hxO, hCV hx⟩
  exact ⟨y, hyO, (heq.subset ⟨hyS, hyV⟩).1⟩

theorem frontier_sides_of_inter_eq {X : Type*} [TopologicalSpace X]
    {C A B A' B' V : Set X} (hA : IsClosed A) (hA' : IsClosed A')
    (hV : IsOpen V) (hCV : C ⊆ V)
    (heA : A ∩ V = A' ∩ V) (heB : B ∩ V = B' ∩ V)
    (hin : C ⊆ closure (frontier A ∩ interior B))
    (hout : C ⊆ closure (frontier A \ B)) :
    (C ⊆ closure (frontier A' ∩ interior B')) ∧ C ⊆ closure (frontier A' \ B') := by
  have hAf := frontier_inter_eq_of_isClosed_of_inter_eq hA hA' hV heA
  have hBi := interior_inter_eq_of_inter_eq hV heB
  constructor
  · apply closure_subset_of_inter_eq hV hCV _ hin
    ext x
    have hf := Set.ext_iff.mp hAf x
    have hi := Set.ext_iff.mp hBi x
    simp only [mem_inter_iff] at *
    tauto
  · apply closure_subset_of_inter_eq hV hCV _ hout
    ext x
    have hf := Set.ext_iff.mp hAf x
    have hb := Set.ext_iff.mp heB x
    simp only [mem_inter_iff, mem_sdiff] at *
    tauto

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocalFrontierCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ManifoldPointTransport.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_local_supported_point_transport {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [HasGroupoid X (plGroupoid n)] {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ V C : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsCompact C ∧ C ⊆ U ∧
      ∀ q ∈ V, ∃ φ : X ≃ₜ X, IsPL n n φ ∧ EqOn φ id Cᶜ ∧ φ p = q := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hep : p ∈ e.source := mem_chart_source _ p
  have he : e ∈ (plGroupoid n).maximalAtlas X :=
    StructureGroupoid.chart_mem_maximalAtlas _ p
  have hO : IsOpen (e '' (e.source ∩ U)) := e.isOpen_image_source_inter hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (e p) ⟨p, ⟨hep, hp⟩, rfl⟩
  let C₀ := Metric.closedBall (e p) (r / 2)
  have hC₀ : IsCompact C₀ := isCompact_closedBall _ _
  have hC₀O : C₀ ⊆ e '' (e.source ∩ U) := by
    intro z hz
    exact hball (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr)))
  have hC₀t : C₀ ⊆ e.target := by
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := hC₀O hz
    exact e.map_source hx.1
  let C := e.symm '' C₀
  have hC : IsCompact C := hC₀.image_of_continuousOn (e.continuousOn_symm.mono hC₀t)
  have hCU : C ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hC₀O hz
    rw [e.left_inv hy.1]
    exact hy.2
  obtain ⟨δ, hδ, hmove⟩ := exists_isPLHomeomorphOn_small_point_move (p := e p)
    Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr))
  let V := (e.source ∩ e ⁻¹' Metric.ball (e p) δ) ∩ U
  have hV : IsOpen V := (e.isOpen_inter_preimage Metric.isOpen_ball).inter hU
  refine ⟨V, C, hV, ⟨⟨hep, Set.mem_preimage.mpr (Metric.mem_ball_self hδ)⟩, hp⟩, inter_subset_right, hC, hCU, ?_⟩
  intro q hq
  obtain ⟨k, hk, hkfix, hkp⟩ := hmove (e q) (Metric.mem_ball.mp hq.1.2)
  have hkC₀ : EqOn k id C₀ᶜ := fun z hz => hkfix fun hzb => hz (Metric.ball_subset_closedBall hzb)
  let φ := e.conjugateHomeomorph k hC₀ hC₀t hkC₀
  refine ⟨φ, isPL_conjugateHomeomorph e he k hk.isPiecewiseAffineOn hC₀ hC₀t hkC₀,
    e.conjugateMap_eqOn_compl hkC₀, ?_⟩
  change e.conjugateMap k p = q
  rw [e.conjugateMap_of_mem k hep, hkp, e.left_inv hq.1.1]

theorem exists_isPL_homeomorph_map_point_eqOn_compl {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [HasGroupoid X (plGroupoid n)] {U : Set X} (hU : IsOpen U) (hc : IsPreconnected U)
    {p q : X} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ (C : Set X) (φ : X ≃ₜ X), IsCompact C ∧ C ⊆ U ∧ IsPL n n φ ∧
      IsPL n n φ.symm ∧ EqOn φ id Cᶜ ∧ φ p = q := by
  let A : Set X := {x | x ∈ U ∧ ∃ (C : Set X) (φ : X ≃ₜ X),
    IsCompact C ∧ C ⊆ U ∧ IsPL n n φ ∧ EqOn φ id Cᶜ ∧ φ p = x}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, C, φ, hC, hCU, hφ, hfix, hφp⟩
    obtain ⟨V, D, hV, hxV, hVU, hD, hDU, hmove⟩ :=
      exists_local_supported_point_transport (n := n) hU hx
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    obtain ⟨ψ, hψ, hψfix, hψx⟩ := hmove y hy
    refine ⟨hVU hy, C ∪ D, φ.trans ψ, hC.union hD, union_subset hCU hDU, hψ.comp hφ, ?_, ?_⟩
    · intro z hz
      exact (congrArg ψ (hfix fun hzC => hz (Or.inl hzC))).trans
        (hψfix fun hzD => hz (Or.inr hzD))
    · exact (congrArg ψ hφp).trans hψx
  have hB : IsOpen (U \ A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU, hxA⟩
    obtain ⟨V, D, hV, hxV, hVU, hD, hDU, hmove⟩ :=
      exists_local_supported_point_transport (n := n) hU hxU
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    refine ⟨hVU hy, ?_⟩
    rintro ⟨-, C, φ, hC, hCU, hφ, hfix, hφp⟩
    obtain ⟨ψ, hψ, hψfix, hψx⟩ := hmove y hy
    have hψifix : EqOn ψ.symm id Dᶜ := fun z hz => ψ.symm_apply_eq.mpr (hψfix hz).symm
    apply hxA
    refine ⟨hxU, C ∪ D, φ.trans ψ.symm, hC.union hD, union_subset hCU hDU,
      (isPL_symm_of_homeomorph hψ).comp hφ, ?_, ?_⟩
    · intro z hz
      exact (congrArg ψ.symm (hfix fun hzC => hz (Or.inl hzC))).trans
        (hψifix fun hzD => hz (Or.inr hzD))
    · exact (congrArg ψ.symm hφp).trans (ψ.symm_apply_eq.mpr hψx.symm)
  have hpA : p ∈ A :=
    ⟨hp, ∅, Homeomorph.refl X, isCompact_empty, empty_subset U, isPL_id, fun _ _ => rfl, rfl⟩
  have hUA : U ⊆ A := hc.subset_left_of_subset_union hA hB disjoint_sdiff_right
    (fun x hx => by
      by_cases h : x ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩) ⟨p, hp, hpA⟩
  obtain ⟨C, φ, hC, hCU, hφ, hfix, hφp⟩ := (hUA hq).2
  exact ⟨C, φ, hC, hCU, hφ, isPL_symm_of_homeomorph hφ, hfix, hφp⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ManifoldPointTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellMarkerMove.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_excluding_point_preserving_union {M : Type*} [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {A B Bd U : Set M} (hB : IsPLCellOn 3 B Bd) (hU : IsOpen U) (hc : IsPreconnected U)
    (hUA : U ⊆ interior A) {p q : M} (hp : p ∈ U) (hq : q ∈ U) (hqB : q ∉ B) :
    ∃ C : Set M, IsPLCellOn 3 C (frontier C) ∧ p ∉ C ∧ A ∪ C = A ∪ B ∧
      interior A ∪ interior C = interior A ∪ interior B ∧
      frontier A ∩ frontier C = frontier A ∩ frontier B ∧ C \ U = B \ U ∧
      ((interior A ∩ interior C).Nonempty ↔ (interior A ∩ interior B).Nonempty) ∧
      ∃ (K : Set M) (φ : M ≃ₜ M), IsCompact K ∧ K ⊆ U ∧ IsPL 3 3 φ ∧
        φ '' B = C ∧ EqOn φ id Kᶜ := by
  obtain ⟨K, φ, hK, hKU, -, hφi, hfix, hφp⟩ :=
    exists_isPL_homeomorph_map_point_eqOn_compl (n := 3) hU hc hp hq
  have hfixU : EqOn φ id Uᶜ := fun x hx => hfix fun hxK => hx (hKU hxK)
  have hfixA : EqOn φ id (interior A)ᶜ :=
    fun x hx => hfixU fun hxU => hx (hUA hxU)
  have hmem (D : Set M) (x : M) : x ∈ φ.symm '' D ↔ φ x ∈ D := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [φ.apply_symm_apply] using hy
    · intro hx
      exact ⟨φ x, hx, φ.symm_apply_apply x⟩
  have hcell : IsPLCellOn 3 (φ.symm '' B) (φ.symm '' Bd) := by
    obtain ⟨P, r, u, hr, hu, hBe, hBde⟩ := hB
    have hP : IsCompact P := (IsPLBall.isPolyhedron ⟨r, hr⟩).isCompact
    have hcomp : IsPLHomeomorphInto 3 (φ.symm ∘ u) P :=
      (hφi.comp_isPLOn hu.isPLOn).isPLHomeomorphInto hP
        (fun _ hx _ hy he => hu.injOn hx hy (φ.symm.injective he))
    refine ⟨P, r, φ.symm ∘ u, hr, hcomp, ?_, ?_⟩
    · rw [hBe, image_comp]
    · rw [hBde, image_comp]
  refine ⟨φ.symm '' B, hcell.boundary_eq_frontier ▸ hcell, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem, hφp]
    exact hqB
  · ext x
    by_cases hx : x ∈ A
    · simp only [mem_union, hx, true_or]
    · have hxI : x ∉ interior A := fun hxI => hx (interior_subset hxI)
      simp only [mem_union, hx, false_or, hmem, hfixA hxI, id_eq]
  · rw [← φ.symm.image_interior]
    ext x
    by_cases hx : x ∈ interior A
    · simp only [mem_union, hx, true_or]
    · simp only [mem_union, hx, false_or, hmem, hfixA hx, id_eq]
  · rw [← φ.symm.image_frontier]
    ext x
    by_cases hx : x ∈ frontier A
    · have hxI : x ∉ interior A := hx.2
      simp only [mem_inter_iff, hx, true_and, hmem, hfixA hxI, id_eq]
    · simp only [mem_inter_iff, hx, false_and]
  · ext x
    by_cases hx : x ∈ U
    · simp only [mem_sdiff, hx, not_true_eq_false, and_false]
    · simp only [mem_sdiff, hx, not_false_eq_true, and_true, hmem, hfixU hx, id_eq]
  · have hAi (x : M) : φ x ∈ interior A ↔ x ∈ interior A := by
      constructor
      · intro hx
        by_contra hn
        exact hn (by simpa only [hfixA hn, id_eq] using hx)
      · intro hx
        by_contra hn
        have he : φ x = x := φ.injective (hfixA hn)
        exact hn (he.symm ▸ hx)
    rw [← φ.symm.image_interior]
    constructor
    · rintro ⟨x, hxA, hxB⟩
      exact ⟨φ x, (hAi x).mpr hxA, (hmem _ _).mp hxB⟩
    · rintro ⟨x, hxA, hxB⟩
      refine ⟨φ.symm x, (hAi _).mp ?_, ⟨x, hxB, rfl⟩⟩
      simpa only [φ.apply_symm_apply] using hxA
  · refine ⟨K, φ.symm, hK, hKU, hφi, rfl, ?_⟩
    intro x hx
    apply φ.injective
    simpa only [φ.apply_symm_apply, id_eq] using (hfix hx).symm

private theorem exists_disjoint_connected_open_supersets {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyConnectedSpace X] {K₀ K₁ U₀ U₁ : Set X}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hc₀ : IsConnected K₀) (hc₁ : IsConnected K₁)
    (hdisj : Disjoint K₀ K₁) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hsub₀ : K₀ ⊆ U₀) (hsub₁ : K₁ ⊆ U₁) :
    ∃ V₀ V₁ : Set X, IsOpen V₀ ∧ IsOpen V₁ ∧ IsPreconnected V₀ ∧ IsPreconnected V₁ ∧
      K₀ ⊆ V₀ ∧ K₁ ⊆ V₁ ∧ V₀ ⊆ U₀ ∧ V₁ ⊆ U₁ ∧ Disjoint V₀ V₁ := by
  obtain ⟨W₀, W₁, hW₀, hW₁, hKW₀, hKW₁, hWW⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK₀ hK₁ hdisj
  obtain ⟨p₀, hp₀⟩ := hc₀.nonempty
  obtain ⟨p₁, hp₁⟩ := hc₁.nonempty
  refine ⟨connectedComponentIn (W₀ ∩ U₀) p₀, connectedComponentIn (W₁ ∩ U₁) p₁,
    (hW₀.inter hU₀).connectedComponentIn, (hW₁.inter hU₁).connectedComponentIn,
    isPreconnected_connectedComponentIn, isPreconnected_connectedComponentIn,
    hc₀.isPreconnected.subset_connectedComponentIn hp₀ (subset_inter hKW₀ hsub₀),
    hc₁.isPreconnected.subset_connectedComponentIn hp₁ (subset_inter hKW₁ hsub₁),
    (connectedComponentIn_subset _ _).trans inter_subset_right,
    (connectedComponentIn_subset _ _).trans inter_subset_right, ?_⟩
  exact hWW.mono ((connectedComponentIn_subset _ _).trans inter_subset_left)
    ((connectedComponentIn_subset _ _).trans inter_subset_left)

theorem exists_marked_cell_pair_preserving_frontier_neighborhood {M : Type*} [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {A B Ad Bd O K₀ K₁ : Set M} (hA : IsPLCellOn 3 A Ad) (hB : IsPLCellOn 3 B Bd)
    (hO : IsOpen O) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hc₀ : IsConnected K₀) (hc₁ : IsConnected K₁) (hdisj : Disjoint K₀ K₁)
    (hsub₀ : K₀ ⊆ interior A ∩ O) (hsub₁ : K₁ ⊆ interior B ∩ O)
    {p₀ q₀ p₁ q₁ : M} (hp₀ : p₀ ∈ K₀) (hq₀ : q₀ ∈ K₀) (hq₀B : q₀ ∉ B)
    (hp₁ : p₁ ∈ K₁) (hq₁ : q₁ ∈ K₁) (hq₁A : q₁ ∉ A) :
    ∃ A' B' : Set M, IsPLCellOn 3 A' (frontier A') ∧ IsPLCellOn 3 B' (frontier B') ∧
      p₀ ∈ interior A' ∧ p₀ ∉ B' ∧ p₁ ∈ interior B' ∧ p₁ ∉ A' ∧
      A' ∪ B' = A ∪ B ∧ interior A' ∪ interior B' = interior A ∪ interior B ∧
      frontier A' ∩ frontier B' = frontier A ∩ frontier B ∧
      A' \ O = A \ O ∧ B' \ O = B \ O ∧
      ((interior A' ∩ interior B').Nonempty ↔ (interior A ∩ interior B).Nonempty) ∧
      (∃ V : Set M, IsOpen V ∧ frontier A ∩ frontier B ⊆ V ∧
        A' ∩ V = A ∩ V ∧ B' ∩ V = B ∩ V) ∧
      ∃ (K : Set M) (φ₀ φ₁ : M ≃ₜ M), IsCompact K ∧ K ⊆ O ∧
        IsPL 3 3 φ₀ ∧ IsPL 3 3 φ₁ ∧ φ₀ '' A = A' ∧ φ₁ '' B = B' ∧
        EqOn φ₀ id Kᶜ ∧ EqOn φ₁ id Kᶜ := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨U₀, U₁, hU₀, hU₁, hcU₀, hcU₁, hKU₀, hKU₁, hUV₀, hUV₁, hUU⟩ :=
    exists_disjoint_connected_open_supersets hK₀ hK₁ hc₀ hc₁ hdisj
      (isOpen_interior.inter hO) (isOpen_interior.inter hO) hsub₀ hsub₁
  obtain ⟨B', hB', hp₀B', huB, hiB, hfB, hdB, hnB, L₁, φ₁, hL₁, hL₁U, hφ₁, he₁, hf₁⟩ :=
    hB.exists_excluding_point_preserving_union hU₀ hcU₀
      (hUV₀.trans inter_subset_left) (hKU₀ hp₀) (hKU₀ hq₀) hq₀B
  have hU₁B' : U₁ ⊆ interior B' := by
    apply interior_maximal _ hU₁
    intro x hx
    have hxU₀ : x ∉ U₀ := fun hx₀ => Set.disjoint_left.mp hUU hx₀ hx
    exact (hdB.symm.subset ⟨interior_subset (hUV₁ hx).1, hxU₀⟩).1
  obtain ⟨A', hA', hp₁A', huA, hiA, hfA, hdA, hnA, L₀, φ₀, hL₀, hL₀U, hφ₀, he₀, hf₀⟩ :=
    hA.exists_excluding_point_preserving_union hU₁ hcU₁ hU₁B'
      (hKU₁ hp₁) (hKU₁ hq₁) hq₁A
  have hU₀A' : U₀ ⊆ interior A' := by
    apply interior_maximal _ hU₀
    intro x hx
    have hxU₁ : x ∉ U₁ := fun hx₁ => Set.disjoint_left.mp hUU hx hx₁
    exact (hdA.symm.subset ⟨interior_subset (hUV₀ hx).1, hxU₁⟩).1
  refine ⟨A', B', hA', hB', hU₀A' (hKU₀ hp₀), hp₀B', hU₁B' (hKU₁ hp₁), hp₁A',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      A' ∪ B' = B' ∪ A' := union_comm _ _
      _ = B' ∪ A := huA
      _ = A ∪ B' := union_comm _ _
      _ = A ∪ B := huB
  · calc
      interior A' ∪ interior B' = interior B' ∪ interior A' := union_comm _ _
      _ = interior B' ∪ interior A := hiA
      _ = interior A ∪ interior B' := union_comm _ _
      _ = interior A ∪ interior B := hiB
  · calc
      frontier A' ∩ frontier B' = frontier B' ∩ frontier A' := inter_comm _ _
      _ = frontier B' ∩ frontier A := hfA
      _ = frontier A ∩ frontier B' := inter_comm _ _
      _ = frontier A ∩ frontier B := hfB
  · ext x
    by_cases hx : x ∈ O
    · simp only [mem_sdiff, hx, not_true_eq_false, and_false]
    · have hxU₁ : x ∉ U₁ := fun hxU => hx (hUV₁ hxU).2
      simpa only [mem_sdiff, hx, hxU₁, not_false_eq_true, and_true] using
        Set.ext_iff.mp hdA x
  · ext x
    by_cases hx : x ∈ O
    · simp only [mem_sdiff, hx, not_true_eq_false, and_false]
    · have hxU₀ : x ∉ U₀ := fun hxU => hx (hUV₀ hxU).2
      simpa only [mem_sdiff, hx, hxU₀, not_false_eq_true, and_true] using
        Set.ext_iff.mp hdB x
  · have hnA' : (interior A' ∩ interior B').Nonempty ↔
        (interior A ∩ interior B').Nonempty := by
      simpa only [inter_comm (interior B')] using hnA
    exact hnA'.trans hnB
  · have hfixed (φ : M ≃ₜ M) (D V : Set M) (hf : EqOn φ id V) :
        (φ '' D) ∩ V = D ∩ V := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, he⟩, hxV⟩
        have hyx : y = x := φ.injective (he.trans (hf hxV).symm)
        exact ⟨hyx ▸ hy, hxV⟩
      · rintro ⟨hxD, hxV⟩
        exact ⟨⟨x, hxD, hf hxV⟩, hxV⟩
    refine ⟨(L₀ ∪ L₁)ᶜ, (hL₀.union hL₁).isClosed.isOpen_compl, ?_, ?_, ?_⟩
    · intro x hx hxL
      rcases hxL with hxL | hxL
      · exact hx.2.2 (hUV₁ (hL₀U hxL)).1
      · exact hx.1.2 (hUV₀ (hL₁U hxL)).1
    · rw [← he₀]
      exact hfixed φ₀ A _ fun _ hx => hf₀ fun hm => hx (Or.inl hm)
    · rw [← he₁]
      exact hfixed φ₁ B _ fun _ hx => hf₁ fun hm => hx (Or.inr hm)
  · exact ⟨L₀ ∪ L₁, φ₀, φ₁, hL₀.union hL₁,
      union_subset (hL₀U.trans (hUV₁.trans inter_subset_right))
        (hL₁U.trans (hUV₀.trans inter_subset_right)), hφ₀, hφ₁, he₀, he₁,
      fun _ hx => hf₀ (fun hm => hx (Or.inl hm)),
      fun _ hx => hf₁ (fun hm => hx (Or.inr hm))⟩

theorem exists_marked_cell_pair_of_disjoint_connected_routes {M : Type*} [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {A B Ad Bd O K₀ K₁ : Set M} (hA : IsPLCellOn 3 A Ad) (hB : IsPLCellOn 3 B Bd)
    (hO : IsOpen O) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hc₀ : IsConnected K₀) (hc₁ : IsConnected K₁) (hdisj : Disjoint K₀ K₁)
    (hsub₀ : K₀ ⊆ interior A ∩ O) (hsub₁ : K₁ ⊆ interior B ∩ O)
    {p₀ q₀ p₁ q₁ : M} (hp₀ : p₀ ∈ K₀) (hq₀ : q₀ ∈ K₀) (hq₀B : q₀ ∉ B)
    (hp₁ : p₁ ∈ K₁) (hq₁ : q₁ ∈ K₁) (hq₁A : q₁ ∉ A) :
    ∃ A' B' : Set M, IsPLCellOn 3 A' (frontier A') ∧ IsPLCellOn 3 B' (frontier B') ∧
      p₀ ∈ interior A' ∧ p₀ ∉ B' ∧ p₁ ∈ interior B' ∧ p₁ ∉ A' ∧
      A' ∪ B' = A ∪ B ∧ interior A' ∪ interior B' = interior A ∪ interior B ∧
      frontier A' ∩ frontier B' = frontier A ∩ frontier B ∧
      A' \ O = A \ O ∧ B' \ O = B \ O ∧
      ((interior A' ∩ interior B').Nonempty ↔ (interior A ∩ interior B).Nonempty) ∧
      ∃ (K : Set M) (φ₀ φ₁ : M ≃ₜ M), IsCompact K ∧ K ⊆ O ∧
        IsPL 3 3 φ₀ ∧ IsPL 3 3 φ₁ ∧ φ₀ '' A = A' ∧ φ₁ '' B = B' ∧
        EqOn φ₀ id Kᶜ ∧ EqOn φ₁ id Kᶜ := by
  obtain ⟨A', B', hA', hB', hp₀A', hp₀B', hp₁B', hp₁A', hu, hi, hf, hdA, hdB, hn, -, hmaps⟩ :=
    exists_marked_cell_pair_preserving_frontier_neighborhood hA hB hO hK₀ hK₁ hc₀ hc₁ hdisj
      hsub₀ hsub₁ hp₀ hq₀ hq₀B hp₁ hq₁ hq₁A
  exact ⟨A', B', hA', hB', hp₀A', hp₀B', hp₁B', hp₁A', hu, hi, hf, hdA, hdB, hn, hmaps⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellMarkerMove.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedPiercedCells.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_marked_pierced_cell_pair_of_mem_intersection {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) {p₀ p₁ : M}
    (hp₀ : p₀ ∈ C₀ ∩ C₁) (hp₁ : p₁ ∈ C₀ ∩ C₁)
    (hp₀I : p₀ ∈ interior (C₀ ∪ C₁)) (hp₁I : p₁ ∈ interior (C₀ ∪ C₁))
    (hne : p₀ ≠ p₁) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      p₀ ∈ interior A ∧ p₀ ∉ B ∧ p₁ ∈ interior B ∧ p₁ ∉ A ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  let H := G ∪ {p₀, p₁}
  have hH : IsCompact H := hG.union (isCompact_singleton.insert p₀)
  have hHC : H ⊆ interior (C₀ ∪ C₁) := by
    refine union_subset hGC ?_
    intro x hx
    rcases hx with rfl | hx
    · exact hp₀I
    · exact (mem_singleton_iff.mp hx).symm ▸ hp₁I
  obtain ⟨A, B, hA, hB, hn, hs, hm, hl, hab, hcover, hAd, hBd,
    hmaps, hinA, houtA, hinB, houtB, hroutes⟩ :=
    exists_crossing_pierced_cell_pair_covering_compact h₀ h₁ hD hD₀ hD₁ hO hDO hH hHC
  have hp₀H : p₀ ∈ H := Or.inr (Or.inl rfl)
  have hp₁H : p₁ ∈ H := Or.inr (Or.inr rfl)
  obtain ⟨K₀, K₁, q₀, q₁, hK₀, hK₁, hc₀, hc₁, hdisj, hp₀K, hq₀K, hp₁K, hq₁K,
    hsub₀, hsub₁, hq₀B, hq₁A⟩ := hroutes p₀ ⟨hp₀H, hp₀⟩ p₁ ⟨hp₁H, hp₁⟩ hne
  obtain ⟨A', B', hA', hB', hp₀A', hp₀B', hp₁B', hp₁A', hu, hi, hf, hdA, hdB, hn',
    hlocal, hcorrection⟩ :=
    exists_marked_cell_pair_preserving_frontier_neighborhood hA hB hO hK₀ hK₁ hc₀ hc₁ hdisj
      hsub₀ hsub₁ hp₀K hq₀K hq₀B hp₁K hq₁K hq₁A
  obtain ⟨V, hV, hCV, heA, heB⟩ := hlocal
  have hcrossA := frontier_sides_of_inter_eq hA.isCompact.isClosed hA'.isCompact.isClosed
    hV hCV heA.symm heB.symm hinA houtA
  have hcrossB := frontier_sides_of_inter_eq hB.isCompact.isClosed hB'.isCompact.isClosed
    hV hCV heB.symm heA.symm hinB houtB
  refine ⟨A', B', hA', hB', hp₀A', hp₀B', hp₁B', hp₁A', hn'.mpr hn,
    hf.symm ▸ hs, hf.subset.trans hm, ?_, hu.subset.trans hab,
    (subset_union_left.trans hcover).trans hi.symm.subset, hdA.trans hAd, hdB.trans hBd,
    hf.subset.trans hcrossA.1, hf.subset.trans hcrossA.2,
    hf.subset.trans hcrossB.1, hf.subset.trans hcrossB.2, ?_⟩
  · intro x hx
    by_contra hxO
    exact hxO (hl ⟨(hdA.subset ⟨hx.1, hxO⟩).1, (hdB.subset ⟨hx.2, hxO⟩).1⟩)
  · obtain ⟨D, φ₀, φ₁, hD, hDO, hφ₀, hφ₁, he₀, he₁, hf₀, hf₁⟩ := hmaps
    obtain ⟨K, ψ₀, ψ₁, hK, hKO, hψ₀, hψ₁, hi₀, hi₁, hg₀, hg₁⟩ := hcorrection
    refine ⟨D ∪ K, φ₀.trans ψ₀.toEquiv, φ₁.trans ψ₁.toEquiv, hD.union hK,
      union_subset hDO hKO, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hψ₀.comp_isPLOn hφ₀.isPLOn).isPLHomeomorphInto h₀.isPLCellOn.isCompact
        (ψ₀.injective.comp φ₀.injective).injOn
    · exact (hψ₁.comp_isPLOn hφ₁.isPLOn).isPLHomeomorphInto h₁.isPLCellOn.isCompact
        (ψ₁.injective.comp φ₁.injective).injOn
    · change (ψ₀ ∘ φ₀) '' C₀ = A'
      rw [image_comp, he₀, hi₀]
    · change (ψ₁ ∘ φ₁) '' C₁ = B'
      rw [image_comp, he₁, hi₁]
    · intro x hx
      change ψ₀ (φ₀ x) = x
      rw [hf₀ (fun hm => hx (Or.inl hm)), id_eq, hg₀ (fun hm => hx (Or.inr hm)), id_eq]
    · intro x hx
      change ψ₁ (φ₁ x) = x
      rw [hf₁ (fun hm => hx (Or.inl hm)), id_eq, hg₁ (fun hm => hx (Or.inr hm)), id_eq]

private theorem exists_ne_mem_disk_interior {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁) (p : M) :
    ∃ q ∈ C₀ ∩ C₁, q ∈ interior (C₀ ∪ C₁) ∧ q ≠ p := by
  let P := Metric.closedBall (0 : ℝ × ℝ) 1
  have hP : IsPLBall 2 P := isPLBall_square_closedBall zero_lt_one
  obtain ⟨T, hT, -, -, hTm⟩ :=
    exists_centered_prism_piece_of_boundary_disk_pair hP h₀ h₁ hD hD₀ hD₁
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
  have hprism : IsPLBall 3 T.complex.space :=
    hT.symm ▸ isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1))
  have hInt : T.map '' interior T.complex.space = interior (C₀ ∪ C₁) := by
    have ht := T.image_interior_of_isPLBall hdim hprism Subset.rfl
    rwa [T.bijOn.image_eq] at ht
  have hint (b : ℝ × ℝ) (hb : b ∈ interior P) :
      T.map (b, 0) ∈ C₀ ∩ C₁ ∧ T.map (b, 0) ∈ interior (C₀ ∪ C₁) := by
    refine ⟨hTm.subset ⟨(b, 0), ⟨interior_subset hb, rfl⟩, rfl⟩, hInt.subset ?_⟩
    refine ⟨(b, 0), ?_, rfl⟩
    rw [hT, interior_prod_eq, interior_Icc]
    exact ⟨hb, by norm_num⟩
  have hzero : (0 : ℝ × ℝ) ∈ interior P := by
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  have hhalf : ((1 / 2 : ℝ), (0 : ℝ)) ∈ interior P := by
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff]
    norm_num [Prod.norm_def]
  have hzeroT : ((0 : ℝ × ℝ), (0 : ℝ)) ∈ T.complex.space := by
    rw [hT]
    exact ⟨interior_subset hzero, by norm_num⟩
  have hhalfT : (((1 / 2 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ T.complex.space := by
    rw [hT]
    exact ⟨interior_subset hhalf, by norm_num⟩
  by_cases hp : T.map (0, 0) = p
  · refine ⟨T.map ((1 / 2, 0), 0), (hint _ hhalf).1, (hint _ hhalf).2, ?_⟩
    intro he
    have hx := T.bijOn.injOn hzeroT hhalfT (hp.trans he.symm)
    have hx' := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.1) hx
    norm_num at hx'
  · exact ⟨T.map (0, 0), (hint _ hzero).1, (hint _ hzero).2, hp⟩

private theorem exists_pierced_cell_pair_assigning_disk_markers {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) {p₀ p₁ : M}
    (hp₀I : p₀ ∈ C₀ ∩ C₁ → p₀ ∈ interior (C₀ ∪ C₁))
    (hp₁I : p₁ ∈ C₀ ∩ C₁ → p₁ ∈ interior (C₀ ∪ C₁))
    (hne : p₀ ≠ p₁) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (p₀ ∈ C₀ ∩ C₁ → p₀ ∈ interior A ∧ p₀ ∉ B) ∧
      (p₁ ∈ C₀ ∩ C₁ → p₁ ∈ interior B ∧ p₁ ∉ A) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  by_cases hp₀ : p₀ ∈ C₀ ∩ C₁
  · by_cases hp₁ : p₁ ∈ C₀ ∩ C₁
    · obtain ⟨A, B, hA, hB, hi₀, hn₀, hi₁, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB,
        hinA, houtA, hinB, houtB, hmaps⟩ :=
        exists_marked_pierced_cell_pair_of_mem_intersection h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
          hp₀ hp₁ (hp₀I hp₀) (hp₁I hp₁) hne
      exact ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB,
        fun _ => ⟨hi₀, hn₀⟩, fun _ => ⟨hi₁, hn₁⟩, hinA, houtA, hinB, houtB, hmaps⟩
    · obtain ⟨q, hq, hqI, hqp⟩ := exists_ne_mem_disk_interior h₀ h₁ hD hD₀ hD₁ p₀
      obtain ⟨A, B, hA, hB, hi₀, hn₀, -, -, hn, hs, hm, hl, hu, hc, hdA, hdB,
        hinA, houtA, hinB, houtB, hmaps⟩ :=
        exists_marked_pierced_cell_pair_of_mem_intersection h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
          hp₀ hq (hp₀I hp₀) hqI hqp.symm
      exact ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB,
        fun _ => ⟨hi₀, hn₀⟩, fun h => False.elim (hp₁ h), hinA, houtA, hinB, houtB, hmaps⟩
  · by_cases hp₁ : p₁ ∈ C₀ ∩ C₁
    · obtain ⟨q, hq, hqI, hqp⟩ := exists_ne_mem_disk_interior h₀ h₁ hD hD₀ hD₁ p₁
      obtain ⟨A, B, hA, hB, -, -, hi₁, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB,
        hinA, houtA, hinB, houtB, hmaps⟩ :=
        exists_marked_pierced_cell_pair_of_mem_intersection h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
          hq hp₁ hqI (hp₁I hp₁) hqp
      exact ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB,
        fun h => False.elim (hp₀ h), fun _ => ⟨hi₁, hn₁⟩, hinA, houtA, hinB, houtB, hmaps⟩
    · obtain ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB, hmaps, hinA, houtA, hinB, houtB, -⟩ :=
        exists_crossing_pierced_cell_pair_covering_compact h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
      exact ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB,
        fun h => False.elim (hp₀ h), fun h => False.elim (hp₁ h), hinA, houtA, hinB, houtB, hmaps⟩

theorem exists_crossing_pierced_cell_pair_excluding_opposite_markers
    {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) {p₀ p₁ : M} (hp₀ : p₀ ∈ C₀) (hp₁ : p₁ ∈ C₁)
    (hp₀I : p₀ ∈ C₀ ∩ C₁ → p₀ ∈ interior (C₀ ∪ C₁))
    (hp₁I : p₁ ∈ C₀ ∩ C₁ → p₁ ∈ interior (C₀ ∪ C₁))
    (hne : p₀ ≠ p₁) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (p₀ ∈ interior (C₀ ∪ C₁) → p₀ ∈ interior A) ∧ p₀ ∉ B ∧
      (p₁ ∈ interior (C₀ ∪ C₁) → p₁ ∈ interior B) ∧ p₁ ∉ A ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  let F : Set M := {p₀, p₁} \ (C₀ ∩ C₁)
  have hF : IsCompact F := ((finite_singleton p₁).insert p₀).sdiff.isCompact
  have hDF : Disjoint (C₀ ∩ C₁) F :=
    Set.disjoint_left.mpr fun _ hxD hxF => hxF.2 hxD
  obtain ⟨V, W, hV, hW, hDV, hFW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact
    hD.isPolyhedralManifoldWithBoundary.isCompact hF hDF
  have hDO' : C₀ ∩ C₁ ⊆ O ∩ V := subset_inter hDO hDV
  obtain ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB, hmark₀, hmark₁,
    hinA, houtA, hinB, houtB, hmaps⟩ :=
    exists_pierced_cell_pair_assigning_disk_markers h₀ h₁ hD hD₀ hD₁ (hO.inter hV) hDO'
      hG hGC hp₀I hp₁I hne
  have hout {D C : Set M} (hd : D \ (O ∩ V) = C \ (O ∩ V)) : D \ O = C \ O := by
    ext x
    by_cases hx : x ∈ O
    · simp only [mem_sdiff, hx, not_true_eq_false, and_false]
    · have hx' : x ∉ O ∩ V := fun hx' => hx hx'.1
      simpa only [mem_sdiff, hx, hx', not_false_eq_true, and_true] using Set.ext_iff.mp hd x
  have hmem {D C : Set M} (hd : D \ (O ∩ V) = C \ (O ∩ V)) {x : M} (hx : x ∈ W) :
      x ∈ D ↔ x ∈ C := by
    have hx' : x ∉ O ∩ V := fun hx' => Set.disjoint_left.mp hVW hx'.2 hx
    simpa only [mem_sdiff, hx', not_false_eq_true, and_true] using Set.ext_iff.mp hd x
  have hint {D C : Set M} (hd : D \ (O ∩ V) = C \ (O ∩ V)) {x : M}
      (hx : x ∈ W) (hxC : x ∈ interior C) : x ∈ interior D := by
    have hsub : W ∩ interior C ⊆ D := fun y hy => (hmem hd hy.1).mpr (interior_subset hy.2)
    exact interior_maximal hsub (hW.inter isOpen_interior) ⟨hx, hxC⟩
  have hp₀AB : (p₀ ∈ interior (C₀ ∪ C₁) → p₀ ∈ interior A) ∧ p₀ ∉ B := by
    by_cases hpD : p₀ ∈ C₀ ∩ C₁
    · exact ⟨fun _ => (hmark₀ hpD).1, (hmark₀ hpD).2⟩
    · have hpW : p₀ ∈ W := hFW ⟨Or.inl rfl, hpD⟩
      have hpB : p₀ ∉ C₁ := fun hpB => hpD ⟨hp₀, hpB⟩
      refine ⟨fun hpI => ?_, fun hpB' => hpB ((hmem hdB hpW).mp hpB')⟩
      have hpC : p₀ ∈ interior C₀ := interior_union_inter_interior_compl_right_subset
        ⟨hpI, by rwa [h₁.isPLCellOn.isCompact.isClosed.isOpen_compl.interior_eq]⟩
      exact hint hdA hpW hpC
  have hp₁AB : (p₁ ∈ interior (C₀ ∪ C₁) → p₁ ∈ interior B) ∧ p₁ ∉ A := by
    by_cases hpD : p₁ ∈ C₀ ∩ C₁
    · exact ⟨fun _ => (hmark₁ hpD).1, (hmark₁ hpD).2⟩
    · have hpW : p₁ ∈ W := hFW ⟨Or.inr rfl, hpD⟩
      have hpA : p₁ ∉ C₀ := fun hpA => hpD ⟨hpA, hp₁⟩
      refine ⟨fun hpI => ?_, fun hpA' => hpA ((hmem hdA hpW).mp hpA')⟩
      have hpC : p₁ ∈ interior C₁ := interior_union_inter_interior_compl_left_subset
        ⟨hpI, by rwa [h₀.isPLCellOn.isCompact.isClosed.isOpen_compl.interior_eq]⟩
      exact hint hdB hpW hpC
  obtain ⟨D, φ₀, φ₁, hD, hDO, hφ₀, hφ₁, he₀, he₁, hf₀, hf₁⟩ := hmaps
  exact ⟨A, B, hA, hB, hp₀AB.1, hp₀AB.2, hp₁AB.1, hp₁AB.2, hn, hs, hm,
    hl.trans inter_subset_left, hu, hc, hout hdA, hout hdB, hinA, houtA, hinB, houtB,
    D, φ₀, φ₁, hD, hDO.trans inter_subset_left, hφ₀, hφ₁, he₀, he₁, hf₀, hf₁⟩

theorem exists_crossing_marked_pierced_cell_pair_covering_compact {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) {p₀ p₁ : M} (hp₀ : p₀ ∈ C₀) (hp₁ : p₁ ∈ C₁)
    (hp₀I : p₀ ∈ interior (C₀ ∪ C₁)) (hp₁I : p₁ ∈ interior (C₀ ∪ C₁))
    (hne : p₀ ≠ p₁) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      p₀ ∈ interior A ∧ p₀ ∉ B ∧ p₁ ∈ interior B ∧ p₁ ∉ A ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  obtain ⟨A, B, hA, hB, hi₀, hn₀, hi₁, hn₁, hrest⟩ :=
    exists_crossing_pierced_cell_pair_excluding_opposite_markers h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
      hp₀ hp₁ (fun _ => hp₀I) (fun _ => hp₁I) hne
  exact ⟨A, B, hA, hB, hi₀ hp₀I, hn₀, hi₁ hp₁I, hn₁, hrest⟩

theorem exists_pierced_cell_pair_excluding_opposite_markers {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) {p₀ p₁ : M} (hp₀ : p₀ ∈ C₀) (hp₁ : p₁ ∈ C₁)
    (hp₀I : p₀ ∈ C₀ ∩ C₁ → p₀ ∈ interior (C₀ ∪ C₁))
    (hp₁I : p₁ ∈ C₀ ∩ C₁ → p₁ ∈ interior (C₀ ∪ C₁))
    (hne : p₀ ≠ p₁) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (p₀ ∈ interior (C₀ ∪ C₁) → p₀ ∈ interior A) ∧ p₀ ∉ B ∧
      (p₁ ∈ interior (C₀ ∪ C₁) → p₁ ∈ interior B) ∧ p₁ ∉ A ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  obtain ⟨A, B, hA, hB, hi₀, hn₀, hi₁, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB,
    -, -, -, -, hmaps⟩ :=
    exists_crossing_pierced_cell_pair_excluding_opposite_markers h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
      hp₀ hp₁ hp₀I hp₁I hne
  exact ⟨A, B, hA, hB, hi₀, hn₀, hi₁, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB, hmaps⟩

theorem exists_marked_pierced_cell_pair_covering_compact {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C₀ C₁ O G : Set M}
    (h₀ : IsPolyhedralBall (n := 3) 3 C₀) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (hD : IsPolyhedralBall (n := 3) 2 (C₀ ∩ C₁))
    (hD₀ : C₀ ∩ C₁ ⊆ frontier C₀) (hD₁ : C₀ ∩ C₁ ⊆ frontier C₁)
    (hO : IsOpen O) (hDO : C₀ ∩ C₁ ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (C₀ ∪ C₁)) {p₀ p₁ : M} (hp₀ : p₀ ∈ C₀) (hp₁ : p₁ ∈ C₁)
    (hp₀I : p₀ ∈ interior (C₀ ∪ C₁)) (hp₁I : p₁ ∈ interior (C₀ ∪ C₁))
    (hne : p₀ ≠ p₁) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      p₀ ∈ interior A ∧ p₀ ∉ B ∧ p₁ ∈ interior B ∧ p₁ ∉ A ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ C₀ ∩ C₁ ∧ A ∩ B ⊆ O ∧ A ∪ B ⊆ C₀ ∪ C₁ ∧
      G ⊆ interior A ∪ interior B ∧ A \ O = C₀ \ O ∧ B \ O = C₁ \ O ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ C₀ ∧ IsPLHomeomorphInto 3 φ₁ C₁ ∧
        φ₀ '' C₀ = A ∧ φ₁ '' C₁ = B ∧ EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  obtain ⟨A, B, hA, hB, hi₀, hn₀, hi₁, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB,
    -, -, -, -, hmaps⟩ :=
    exists_crossing_marked_pierced_cell_pair_covering_compact h₀ h₁ hD hD₀ hD₁ hO hDO hG hGC
      hp₀ hp₁ hp₀I hp₁I hne
  exact ⟨A, B, hA, hB, hi₀, hn₀, hi₁, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB, hmaps⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedPiercedCells.lean ======
