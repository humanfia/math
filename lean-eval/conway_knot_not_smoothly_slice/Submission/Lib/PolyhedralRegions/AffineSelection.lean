-- Adapted from: here:o061
import Submission.Lib.PolyhedralRegions.Cells
import Submission.Lib.CubicalNeighborhood.Tetrahedra

/-! A continuous selection among finitely many affine maps on a regular polyhedral region
has a finite cover by full tetrahedra. Equality of any two formulas is constant on each
relative open cell after cutting by the coordinate differences. -/

open Set LeanEval.KnotTheory Submission.Lib.AffineArrangement Submission.Lib.PolyhedralPairs
namespace Submission.Lib.PolyhedralRegions

private theorem cuts_equalizer (f g : R3 →ᵃ[ℝ] R3) : HasCutPlanes {x | f x = g x} := by
  classical
  let φ (i : Fin 3) : R3 →ᵃ[ℝ] ℝ :=
    ((EuclideanSpace.proj i).toLinearMap.toAffineMap.comp f) -
      ((EuclideanSpace.proj i).toLinearMap.toAffineMap.comp g)
  have happ (i) (x) : φ i x = f x i - g x i := rfl
  refine ⟨Finset.univ.image φ, fun A hF x (hx : f x = g x) y hy => ?_⟩
  apply PiLp.ext
  intro i
  have hφ := hF (Finset.mem_image_of_mem φ (Finset.mem_univ i))
  have hzero : φ i x = 0 := by simp [happ, hx]
  have he := le_antisymm (neg_apply_nonneg.mp (hy _ (A.neg_mem hφ) (neg_apply_nonneg.mpr hzero.le)))
    (hy _ hφ hzero.ge)
  exact sub_eq_zero.mp ((happ i y).symm.trans he)

private theorem formula_on_cell {A : Arrangement} {S : Set R3} {f : R3 → R3}
    (hS : IsClosed S) (hcS : IsUnionOfCells A S) (hf : ContinuousOn f S)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (hF : ∀ x ∈ S, ∃ L ∈ F, f x = L x)
    (htie : ∀ L ∈ F, ∀ M ∈ F, IsUnionOfCells A {x | L x = M x})
    (x : R3) (hx : x ∈ S) : ∃ L ∈ F, EqOn f L (Dc A x) := by
  classical
  obtain ⟨L, hL, he⟩ := hF x hx
  let Z (M : R3 →ᵃ[ℝ] R3) : Set R3 := {y | y ∈ S ∧ f y = M y}
  have hc M : IsClosed (Z M) := hS.isClosed_eq hf M.continuous_of_finiteDimensional.continuousOn
  let B := F.filter fun M => M x ≠ L x
  let V : Set R3 := ⋃ M ∈ B, Z M
  have hV : IsClosed V := B.finite_toSet.isClosed_biUnion (fun M _ => hc M)
  have hac : Cc A x ⊆ Z L ∪ V := by
    intro y hy
    have hDc := Cc_subset_Dc x hy
    have hys := hcS x hx hDc
    obtain ⟨M,hM,hM'⟩ := hF y hys
    by_cases h : M x = L x
    · exact Or.inl ⟨hys, hM'.trans (htie M hM L hL x h hDc)⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨M, Finset.mem_filter.mpr ⟨hM,h⟩, hys, hM'⟩)
  have hsub : Cc A x ⊆ Z L := by
    intro y hy
    by_contra hz
    have hv := (hac hy).resolve_left hz
    obtain ⟨p, hp, hpl, hpv⟩ := isPreconnected_closed_iff.mp (convex_open_cell A x).isPreconnected
      _ _ (hc L) hV hac ⟨x, self_mem_Cc x, hx, he⟩ ⟨y, hy, hv⟩
    obtain ⟨M, hM, hMp⟩ := mem_iUnion₂.mp hpv
    obtain ⟨hMF, hn⟩ := Finset.mem_filter.mp hM
    have hxp : x ∈ Dc A p := (Dc_eq_of_mem_Cc hp).symm ▸ self_mem_Dc x
    exact hn (htie M hMF L hL p (hMp.2.symm.trans hpl.2) hxp)
  exact ⟨L, hL, fun _ hy =>
    ((closed_cell_subset_closure A x).trans (closure_minimal hsub (hc L)) hy).2⟩

/-- On a compact regular closed region with polyhedral frontier, a continuous finite affine
selection admits a finite cover by nondegenerate tetrahedra. -/
theorem affineCover_of_selection {S : Set R3} (hs : IsCompact S)
    (hreg : closure (interior S) = S) (hcut : HasCutPlanes (frontier S))
    {f : R3 → R3} (hf : ContinuousOn f S) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ S, ∃ L ∈ F, f x = L x) : AffineCoverOn f S := by
  classical
  obtain ⟨U,hU⟩ := hcut.of_frontier hs.isClosed
  let Z (i : F × F) := {x | i.1.val x = i.2.val x}
  obtain ⟨V,hV⟩ := HasCutPlanes.finite_family Z (fun i => cuts_equalizer i.1 i.2)
  let A := ofForms (U ∪ V)
  have hS := hU A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have hT := hV A (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  apply Submission.Lib.CubicalNeighborhood.affineCover_of_triangulation (complex A S)
    (faces_finite _ _) (space_eq_of_cells hs.isBounded hS) hreg
  intro s hs'
  obtain ⟨x, hx, hsub⟩ := hull_subset_cell_of_face hs'
  obtain ⟨L, _, he⟩ := formula_on_cell hs.isClosed hS hf F hF
    (fun L hL M hM => hT (⟨L,hL⟩,⟨M,hM⟩)) x hx
  exact ⟨L, he.mono hsub⟩

end Submission.Lib.PolyhedralRegions
