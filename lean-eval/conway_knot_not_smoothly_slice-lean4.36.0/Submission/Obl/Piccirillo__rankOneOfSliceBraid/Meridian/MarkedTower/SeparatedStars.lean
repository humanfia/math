-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SeparatedStars.lean.
-- Adapted from o150/x0392 at 715ed45, SeparatedStars.lean.
import Submission.Lib.PolyhedralRegions.Polytopes

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

private theorem separating_form (a b : R3) (ne : a ≠ b) :
    ∃ L : R3 →ᵃ[ℝ] ℝ, L a < -1 ∧ 1 < L b := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact ne (PiLp.ext h)
  let P := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap
  let L := (4 / (b i-a i)) • (P - AffineMap.const ℝ R3 (a i)) - AffineMap.const ℝ R3 2
  have val (x : R3) : L x = (4 / (b i-a i))*(x i-a i)-2 := rfl
  refine ⟨L,by rw [val]; ring_nf; norm_num,?_⟩
  rw [val,div_mul_cancel₀ _ (sub_ne_zero.mpr hi.symm)]
  norm_num

/-- Two disjoint compact sets can be separated even from each other's entire closed
stars in a finite arrangement. Two parallel cuts leave a gap for each pair of points. -/
theorem separate_compact_stars {R S : Set R3} (cr : IsCompact R) (cs : IsCompact S)
    (dis : Disjoint R S) :
    ∃ F : Finset (R3 →ᵃ[ℝ] ℝ), ∀ A : Arrangement, F ⊆ A.forms →
      ∀ x y, (R ∩ Dc A x).Nonempty → (S ∩ Dc A y).Nonempty → Disjoint (Dc A x) (Dc A y) := by
  classical
  let O (L : R3 →ᵃ[ℝ] ℝ) := {p : R3 × R3 | L p.1 < -1 ∧ 1 < L p.2}
  have op (L) : IsOpen (O L) := (isOpen_lt ((AffineMap.continuous_of_finiteDimensional L).comp continuous_fst)
    (continuous_const (y := (-1:ℝ)))).inter (isOpen_lt (continuous_const (y := (1:ℝ))) (L.continuous_of_finiteDimensional.comp continuous_snd))
  obtain ⟨G,cover⟩ := (cr.prod cs).elim_finite_subcover O op (by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨L,hl⟩ := separating_form a b (fun eq => Set.disjoint_left.mp dis ha (eq ▸ hb))
    exact mem_iUnion.mpr ⟨L,hl⟩)
  let low (L : R3 →ᵃ[ℝ] ℝ) := L + AffineMap.const ℝ R3 1
  let high (L : R3 →ᵃ[ℝ] ℝ) := L - AffineMap.const ℝ R3 1
  refine ⟨G.image low ∪ G.image high,?_⟩
  rintro A cuts x y ⟨a,ha,ax⟩ ⟨b,hb,byc⟩
  obtain ⟨L,hL,ab⟩ := mem_iUnion₂.mp (cover (show (a,b) ∈ R ×ˢ S from ⟨ha,hb⟩))
  have leftCut := cuts (Finset.mem_union_left _ (Finset.mem_image_of_mem low hL))
  have rightCut := cuts (Finset.mem_union_right _ (Finset.mem_image_of_mem high hL))
  obtain ⟨neg,pos⟩ := ab
  change L a < -1 at neg
  change 1 < L b at pos
  have ax' : low L x ≤ 0 := by
    by_contra! h
    have z : 0 ≤ L a + 1 := ax _ leftCut h.le
    linarith
  have by' : 0 ≤ high L y := by
    by_contra! h
    have z : L b - 1 ≤ 0 := neg_apply_nonneg.mp (byc _ (A.neg_mem rightCut) (neg_apply_nonneg.mpr h.le))
    linarith
  apply Set.disjoint_left.mpr
  intro z zx zy
  have lo : L z + 1 ≤ 0 := neg_apply_nonneg.mp (zx _ (A.neg_mem leftCut) (neg_apply_nonneg.mpr ax'))
  have hi : 0 ≤ L z - 1 := zy _ rightCut by'
  linarith

/-- Simultaneously refine a finite mesh and separate all new simplices meeting the marked
rim from all new simplices meeting the double locus. Their closed geometric hulls are
disjoint, even at vertices. -/
theorem refine_separated_stars (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    {R S : Set R3} (cr : IsCompact R) (cs : IsCompact S) (dis : Disjoint R S) :
    ∃ J : SimplicialComplex ℝ R3, J.faces.Finite ∧ J.space = K.space ∧
      (∀ u ∈ J.faces, ∃ s ∈ K.faces, convexHull ℝ (u : Set R3) ⊆ convexHull ℝ (s : Set R3)) ∧
      ∀ u ∈ J.faces, ∀ v ∈ J.faces, (R ∩ convexHull ℝ (u : Set R3)).Nonempty →
        (S ∩ convexHull ℝ (v : Set R3)).Nonempty →
        Disjoint (convexHull ℝ (u : Set R3)) (convexHull ℝ (v : Set R3)) := by
  classical
  have := fin.to_subtype
  obtain ⟨F,sep⟩ := separate_compact_stars cr cs dis
  obtain ⟨G,cuts⟩ := HasCutPlanes.finite_family (fun s : K.faces => convexHull ℝ (s.val : Set R3))
    (fun s => cuts_convexHull s.val)
  let A := ofForms (F ∪ G)
  have split := sep A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have hG := cuts A (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  have cells : IsUnionOfCells A K.space := by
    intro x hx y hy
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp hx
    exact K.convexHull_subset_space hs (hG ⟨s,hs⟩ x hx hy)
  have compact : IsCompact K.space := fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  refine ⟨complex A K.space,faces_finite _ _,space_eq_of_cells compact.isBounded cells,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hu
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp hx
    exact ⟨s,hs,sub.trans (hG ⟨s,hs⟩ x hx)⟩
  · rintro u hu v hv ⟨a,ar,au⟩ ⟨b,bs,bv⟩
    obtain ⟨x,_,ux⟩ := hull_subset_cell_of_face hu
    obtain ⟨y,_,vy⟩ := hull_subset_cell_of_face hv
    exact (split x y ⟨a,ar,ux au⟩ ⟨b,bs,vy bv⟩).mono ux vy

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
