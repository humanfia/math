-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/FacePlanes.lean.
-- Adapted from o150/x0392 at 715ed45, FacePlanes.lean.
import Mathlib
import ChallengeDeps

open Set Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Two spanning planes in three-space meeting at a point have an entire affine line as
their intersection. The line parameter is a closed embedding. -/
private theorem plane_intersection_line (P Q : AffineSubspace ℝ R3)
    (dp : Module.finrank ℝ P.direction = 2) (dq : Module.finrank ℝ Q.direction = 2)
    (full : P ⊔ Q = ⊤) {w : R3} (pw : w ∈ P) (qw : w ∈ Q) :
    ∃ L : ℝ →ᵃ[ℝ] R3, IsClosedEmbedding L ∧ Set.range L = (P : Set R3) ∩ Q := by
  let M := P ⊓ Q
  have wm : w ∈ M := ⟨pw,qw⟩
  have dim : Module.finrank ℝ M.direction = 1 := by
    have eq := Submodule.finrank_sup_add_finrank_inf_eq P.direction Q.direction
    rw [← AffineSubspace.direction_sup_eq_sup_direction pw qw,full,AffineSubspace.direction_top,
      finrank_top,show Module.finrank ℝ R3 = 3 by simp [R3],dp,dq] at eq
    rw [AffineSubspace.direction_inf_of_mem pw qw]
    omega
  obtain ⟨v,hv,spans⟩ := finrank_eq_one_iff'.mp dim
  have ne : (v : R3) ≠ 0 := fun h => hv (Subtype.ext h)
  let L : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap w ((v:R3)+w)
  have ev (t : ℝ) : L t = t • (v:R3)+w := by simp [L,AffineMap.lineMap_apply]
  have cl : IsClosedEmbedding (fun t : ℝ => t • (v:R3) + w) :=
    (Homeomorph.addRight w).isClosedEmbedding.comp (isClosedEmbedding_smul_left ne)
  refine ⟨L,(funext ev) ▸ cl,?_⟩
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    rw [ev]
    exact AffineSubspace.vadd_mem_of_mem_direction (M.direction.smul_mem t v.2) wm
  · intro hz
    let dz : M.direction := ⟨z-w,M.vsub_mem_direction (show z ∈ M from hz) wm⟩
    obtain ⟨t,ht⟩ := spans dz
    have eq : t • (v:R3) = z-w := congrArg Subtype.val ht
    exact ⟨t,by rw [ev,eq,sub_add_cancel]⟩

/-- Supporting planes of two triangles in relative general position intersect in the
closed affine line carrying their physical overlap. -/
theorem line_of_crossing_triangles (p : R3 → R3) {s t : Finset R3} (st : Disjoint s t)
    (sc : s.card = 3) (tc : t.card = 3)
    (gen : ∀ u : Finset R3, u ⊆ s ∪ t → u.card ≤ 4 → AffineIndependent ℝ (fun i : u => p i))
    {w : R3} (hs : w ∈ convexHull ℝ (p '' (s : Set R3))) (ht : w ∈ convexHull ℝ (p '' (t : Set R3))) :
    ∃ L : ℝ →ᵃ[ℝ] R3, IsClosedEmbedding L ∧
      Set.range L = (affineSpan ℝ (p '' (s : Set R3)) : Set R3) ∩ affineSpan ℝ (p '' (t : Set R3)) := by
  classical
  let P (u : Finset R3) := affineSpan ℝ (p '' (u : Set R3))
  have rank (u : Finset R3) (sub : u ⊆ s ∪ t) (card : u.card = 3) : Module.finrank ℝ (P u).direction = 2 := by
    dsimp only [P]
    rw [direction_affineSpan,Set.image_eq_range]
    exact (gen u sub (by omega)).finrank_vectorSpan (by simpa using card)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have nv : v ∉ t := Finset.disjoint_left.mp st hv
  let A := insert v t
  have ca : A.card = 4 := by simp [A,nv,tc]
  have sub : A ⊆ s ∪ t := Finset.insert_subset (Finset.mem_union_left _ hv) Finset.subset_union_right
  have top : P A = ⊤ := by
    dsimp only [P]
    rw [Set.image_eq_range]
    apply (gen A sub ca.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simpa [R3] using ca
  apply plane_intersection_line (P s) (P t) (rank s Finset.subset_union_left sc)
    (rank t Finset.subset_union_right tc) _ (convexHull_subset_affineSpan _ hs) (convexHull_subset_affineSpan _ ht)
  apply top_unique
  rw [← top]
  apply affineSpan_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  rcases Finset.mem_insert.mp hi with rfl | h
  · exact le_sup_left (a := P s) (b := P t) (mem_affineSpan ℝ (mem_image_of_mem p hv))
  · exact le_sup_right (a := P s) (b := P t) (mem_affineSpan ℝ (mem_image_of_mem p h))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
