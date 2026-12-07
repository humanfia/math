-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/FiniteSkeleton.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SimplexAttachments
import Submission.Lib.CubicalNeighborhood.Tetrahedra
import Submission.Lib.PolyhedralRegions

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.CubicalNeighborhood

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

noncomputable def faceHull (s : Finset R3) : Set R3 := convexHull ℝ (s : Set R3)

/-- The boundary in the affine hull, including when the simplex is not full dimensional. -/
noncomputable def faceRim (s : Finset R3) : Set R3 := ⋃ i ∈ s, faceHull (s.erase i)

theorem faceHull_compact (s : Finset R3) : IsCompact (faceHull s) :=
  s.finite_toSet.isCompact_convexHull ℝ

theorem faceHull_subset_rim {s t : Finset R3} (hst : s ⊆ t) {i : R3}
    (hi : i ∈ t) (hmiss : i ∉ s) : faceHull s ⊆ faceRim t := by
  apply (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨hst,hmiss⟩))).trans
  exact subset_iUnion₂_of_subset i hi Subset.rfl

theorem inter_faceHull_subset_rim {M : SimplicialComplex ℝ R3} {s t : Finset R3}
    (hs : s ∈ M.faces) (ht : t ∈ M.faces) (hnot : ¬s ⊆ t) :
    faceHull s ∩ faceHull t ⊆ faceRim s := by
  obtain ⟨i,his,hit⟩ := Finset.not_subset.mp hnot
  have hsub : faceHull s ∩ faceHull t ⊆ faceHull (s ∩ t) := by
    simpa only [faceHull,Finset.coe_inter] using M.inter_subset_convexHull hs ht
  exact hsub.trans (faceHull_subset_rim Finset.inter_subset_left his
    (fun hm => hit (Finset.mem_inter.mp hm).2))

/-- For a full tetrahedron the intrinsic rim is exactly the ambient frontier. -/
theorem faceRim_eq_frontier {s : Finset R3} (hc : s.card = 4)
    (hi : AffineIndependent ℝ ((↑) : s → R3)) : faceRim s = frontier (faceHull s) := by
  classical
  let e := (Finset.equivFinOfCardEq hc).symm
  let t : Fin 4 → R3 := Subtype.val ∘ e
  have hti : AffineIndependent ℝ t := (affineIndependent_equiv e).mpr hi
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,hti,hti.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  have hr : range b = (s : Set R3) := (EquivLike.range_comp Subtype.val e).trans Subtype.range_coe
  have hmem (p : R3) : p ∈ range b ↔ p ∈ s := Set.ext_iff.mp hr p
  have hsol : faceHull s = convexHull ℝ (range b) := congrArg _ hr.symm
  have herase (i : Fin 4) : b '' (↑(Finset.univ.erase i) : Set (Fin 4)) = (↑(s.erase (b i)) : Set R3) := by
    ext y
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hj).1 (hti.injective he),
        (hmem _).mp (mem_range_self j)⟩
    · intro hy
      obtain ⟨hn,hs⟩ := Finset.mem_erase.mp hy
      obtain ⟨j,rfl⟩ := (hmem _).mpr hs
      exact ⟨j,Finset.mem_erase.mpr ⟨fun he => hn (congrArg b he),Finset.mem_univ _⟩,rfl⟩
  have eR : faceRim s = attachingFacets b Finset.univ Finset.univ := by
    ext x
    constructor
    · intro h
      obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp h
      obtain ⟨i,rfl⟩ := (hmem _).mpr hp
      refine mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,?_⟩
      simpa only [simplexFace,herase,faceHull] using hx
    · intro h
      obtain ⟨i,_,hx⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨b i,(hmem _).mp (mem_range_self i),by simpa only [simplexFace,herase,faceHull] using hx⟩
  have hwhole : simplexFace b Finset.univ = faceHull s := by simp [simplexFace,faceHull,hr]
  have incl : faceRim s ⊆ faceHull s :=
    iUnion₂_subset fun i _ => convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset i s))
  ext x
  constructor
  · intro h
    have hx := incl h
    obtain ⟨i,_,hi⟩ := (mem_attachingFacets_iff b _ _ (hwhole.symm ▸ hx)).mp (eR ▸ h)
    refine ⟨subset_closure hx,fun hn => ?_⟩
    rw [hsol,b.interior_convexHull] at hn
    exact (hn i).ne' hi
  · intro h
    have hx := (faceHull_compact s).isClosed.frontier_subset h
    have hn := h.2
    rw [hsol,b.interior_convexHull] at hn
    have neg : ¬∀ i, 0 < b.coord i x := hn
    push Not at neg
    obtain ⟨i,hi⟩ := neg
    have hnn : ∀ i, 0 ≤ b.coord i x := (congrArg (x ∈ ·) (hsol.trans b.convexHull_eq_nonneg_coord)).mp hx
    exact eR.symm ▸ (mem_attachingFacets_iff b _ _ (hwhole.symm ▸ hx)).mpr ⟨i,Finset.mem_univ _,hi.antisymm (hnn i)⟩

/-- Enumerate the solid tetrahedra of a finite regular closed complex without
repeating orderings. Their interiors miss all other closed tetrahedra. -/
theorem full_tetrahedral_mesh (M : SimplicialComplex ℝ R3) (hM : M.faces.Finite)
    (hr : closure (interior M.space) = M.space) :
    ∃ T : Finset (Fin 4 → R3), (⋃ t ∈ T, solid t) = M.space ∧
      (∀ t ∈ T, AffineIndependent ℝ t ∧ ∃ s ∈ M.faces, s.card = 4 ∧ range t = (s : Set R3)) ∧
      ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint (solid t) (interior (solid u)) := by
  classical
  let F := hM.toFinset.filter fun s => s.card = 4
  have inF {s} : s ∈ F ↔ s ∈ M.faces ∧ s.card = 4 := by simp [F]
  let v (i : F) : Fin 4 → R3 := Subtype.val ∘ (Finset.equivFinOfCardEq (inF.mp i.2).2).symm
  have hv (i : F) : range (v i) = (i.val:Set R3) := (EquivLike.range_comp _ _).trans Subtype.range_coe
  let T := Finset.univ.image v
  have enumerate {t} : t ∈ T ↔ ∃ i : F, v i = t := by simp [T]
  have hTs (i : F) : solid (v i) = faceHull i := congrArg (convexHull ℝ) (hv i)
  have incl (i : F) := M.convexHull_subset_space (inF.mp i.2).1
  have hcl : IsClosed (⋃ t ∈ T, solid t) := T.finite_toSet.isClosed_biUnion fun t _ =>
    ((finite_range t).isCompact_convexHull ℝ).isClosed
  refine ⟨T,Subset.antisymm (iUnion₂_subset fun t ht => ?_) ?_,?_,?_⟩
  · obtain ⟨i,rfl⟩ := enumerate.mp ht
    exact hTs i ▸ incl i
  · obtain ⟨S,hint,hS⟩ := full_faces_interior M hM
    rw [← hr,← hint]
    apply closure_minimal (interior_subset.trans ?_) hcl
    apply iUnion₂_subset
    intro t ht
    obtain ⟨hi,s,hs,he⟩ := hS t ht
    have hc : s.card = 4 := by
      have eq := congrArg Set.ncard he
      rw [Set.ncard_range_of_injective hi.injective,Set.ncard_coe_finset] at eq
      simpa using eq.symm
    let i : F := ⟨s,inF.mpr ⟨hs,hc⟩⟩
    apply (subset_iUnion₂_of_subset (v i) (enumerate.mpr ⟨i,rfl⟩) ?_)
    exact (congrArg (convexHull ℝ) (he.trans (hv i).symm)).subset
  · intro t ht
    obtain ⟨i,rfl⟩ := enumerate.mp ht
    exact ⟨(affineIndependent_equiv _).mpr (M.indep (inF.mp i.2).1),i,(inF.mp i.2).1,(inF.mp i.2).2,hv i⟩
  · intro t ht u hu hne
    obtain ⟨i,rfl⟩ := enumerate.mp ht
    obtain ⟨j,rfl⟩ := enumerate.mp hu
    have hns : ¬j.val ⊆ i.val := fun he => hne (congrArg v (Subtype.ext
      (Finset.eq_of_subset_of_card_le he ((inF.mp i.2).2.trans (inF.mp j.2).2.symm).le).symm))
    rw [hTs,hTs,Set.disjoint_left]
    intro x hxi hxj
    have hm := inter_faceHull_subset_rim (inF.mp j.2).1 (inF.mp i.2).1 hns ⟨interior_subset hxj,hxi⟩
    rw [faceRim_eq_frontier (inF.mp j.2).2 (M.indep (inF.mp j.2).1)] at hm
    exact hm.2 hxj

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
