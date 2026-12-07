-- Adapted from: here:o061
import Submission.Lib.PolyhedralRegions.Cells

/-! Finite sets of cuts for polytopes, including lower-dimensional faces. -/

open Set LeanEval.KnotTheory Submission.Lib.AffineArrangement Geometry
namespace Submission.Lib.PolyhedralRegions

/-- The barycentric coordinates of an extended basis cut out any one of its faces. -/
private theorem cuts_of_independent {s : Finset R3}
    (hi : AffineIndependent ℝ ((↑) : s → R3)) : HasCutPlanes (convexHull ℝ (s : Set R3)) := by
  classical
  obtain ⟨U, hsU, hUi, hUt⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis U ℝ R3 := ⟨Subtype.val, hUi, by rwa [Subtype.range_coe]⟩
  let := b.finite
  let := Fintype.ofFinite U
  let J := Finset.univ.filter fun i : U => b i ∈ s
  have hJ {i : U} : i ∈ J ↔ b i ∈ s := by simp [J]
  have hsub : (s : Set R3) ⊆ range b := fun p hp => ⟨⟨p, hsU hp⟩, rfl⟩
  refine ⟨Finset.univ.image b.coord, fun A hF x hx y hy => ?_⟩
  have hc (i : U) := hF (Finset.mem_image_of_mem b.coord (Finset.mem_univ i))
  have hposx : ∀ i, 0 ≤ b.coord i x := by
    have hx' := convexHull_mono (𝕜 := ℝ) hsub hx
    rwa [b.convexHull_eq_nonneg_coord] at hx'
  have hposy (i) : 0 ≤ b.coord i y := hy _ (hc i) (hposx i)
  have hzero (i : U) (hi : i ∉ J) : b.coord i y = 0 := by
    have hcoord : EqOn (b.coord i) (AffineMap.const ℝ R3 (0 : ℝ)) (s : Set R3) := by
      intro p hp
      let j : U := ⟨p, hsU hp⟩
      change b.coord i (b j) = 0
      apply b.coord_apply_ne
      rintro rfl
      exact hi (hJ.mpr hp)
    have hx0 : b.coord i x = 0 := AffineMap.eqOn_affineSpan hcoord (convexHull_subset_affineSpan _ hx)
    have hn := hy (-(b.coord i)) (A.neg_mem (hc i)) (neg_apply_nonneg.mpr hx0.le)
    exact le_antisymm (neg_apply_nonneg.mp hn) (hposy i)
  have hsum : ∑ i ∈ J, b.coord i y = 1 :=
    (Finset.sum_subset J.subset_univ (fun i _ hi => hzero i hi)).trans (b.sum_coord_apply_eq_one y)
  have hsum' : ∑ i ∈ J, b.coord i y • b i = y :=
    (Finset.sum_subset J.subset_univ (fun i _ hi => by rw [hzero i hi, zero_smul])).trans
      (b.linear_combination_coord_eq_self y)
  have hm := J.centerMass_mem_convexHull (fun i _ => hposy i) (hsum.symm ▸ zero_lt_one)
    (fun i hi => hJ.mp hi)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum, hsum'] at hm

/-- Any finite polytope has a finite set of cuts. Its vertices can be redundant. -/
theorem cuts_convexHull (s : Finset R3) : HasCutPlanes (convexHull ℝ (s : Set R3)) := by
  classical
  let U := s.powerset.filter fun t : Finset R3 => AffineIndependent ℝ ((↑) : t → R3)
  have heq : convexHull ℝ (s : Set R3) = ⋃ t : U, convexHull ℝ (t.val : Set R3) := by
    apply Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨t, hts, hi, ht⟩ := hx
      exact mem_iUnion.mpr ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, hi⟩⟩, ht⟩
    · exact iUnion_subset fun t => convexHull_mono (Finset.mem_powerset.mp
        (Finset.mem_filter.mp t.2).1 : t.val ⊆ s)
  rw [heq]
  exact HasCutPlanes.iUnion _ fun t => cuts_of_independent (Finset.mem_filter.mp t.2).2

theorem cuts_complex (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite) :
    HasCutPlanes K.space := by
  let := hK.to_subtype
  rw [SimplicialComplex.space, ← iUnion_subtype (· ∈ K.faces) (fun t => convexHull ℝ (t.val : Set R3))]
  exact HasCutPlanes.iUnion _ fun t => cuts_of_independent (K.indep t.2)

/-- Simplexwise affine images of a finite complex are unions of finitely many closed cells. -/
theorem cuts_complex_image (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite)
    (f : R3 → R3)
    (hf : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3))) :
    HasCutPlanes (f '' K.space) := by
  classical
  let := hK.to_subtype
  rw [SimplicialComplex.space, ← iUnion_subtype (· ∈ K.faces) (fun t => convexHull ℝ (t.val : Set R3)), image_iUnion]
  apply HasCutPlanes.iUnion
  intro t
  obtain ⟨L, hL⟩ := hf t t.2
  rw [hL.image_eq, L.image_convexHull, ← Finset.coe_image]
  exact cuts_convexHull _

end Submission.Lib.PolyhedralRegions
