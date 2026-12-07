-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/MidsectionMap.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/MidsectionMap.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SectionMarking

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Coordinates Plane)
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

theorem section_frame (t : Fin 4 → R3) (ht : AffineIndependent ℝ t) :
    ∃ a : Coordinates ≃ᵃ[ℝ] R3, ∀ i, a (sectionVertices i) = t i := by
  let b : AffineBasis (Fin 4) ℝ Coordinates := ⟨sectionVertices,sectionIndependent,
    sectionIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  let c : AffineBasis (Fin 4) ℝ R3 := ⟨t,ht,ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [R3])⟩
  let L := (b.basisOf 0).equiv (c.basisOf 0) (Equiv.refl _)
  let a := ((AffineEquiv.constVAdd ℝ Coordinates (-sectionVertices 0)).trans L.toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ R3 (t 0))
  refine ⟨a,fun i => ?_⟩
  change t 0 + L (-sectionVertices 0 + sectionVertices i) = t i
  rw [neg_add_eq_sub]
  by_cases h : i = 0
  · simp [h]
  · have eq := Module.Basis.equiv_apply (b := b.basisOf 0) (i := ⟨i,h⟩) (b' := c.basisOf 0) (e := Equiv.refl _)
    have eq' : L (sectionVertices i - sectionVertices 0) = t i - t 0 := by
      simp only [Equiv.refl_apply,AffineBasis.basisOf_apply] at eq
      exact eq
    rw [eq',add_sub_cancel]

/-- The prescribed triangular midsection joining two vertices and the midpoint of the opposite edge. -/
noncomputable def midsectionDisk (t : Fin 4 → R3) : Set R3 :=
  convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2, t 3} : Set R3)

/-- Every marking of the midsection that fixes its rim extends to a change of the
tetrahedron fixed on its entire frontier. -/
theorem extend_midsection_marking (t : Fin 4 → R3) (ht : AffineIndependent ℝ t)
    (d : midsectionDisk t ≃ₜ midsectionDisk t)
    (rim : ∀ x : midsectionDisk t, x.val ∈ frontier (solid t) → d x = x) :
    ∃ e : solid t ≃ₜ solid t, FixesBoundary e ∧
      ∀ (x : solid t) (hx : x.val ∈ midsectionDisk t), (e x).val = (d ⟨x.val,hx⟩).val := by
  obtain ⟨a,ha⟩ := section_frame t ht
  let H := a.toContinuousAffineEquiv.toHomeomorph
  have sol : H '' sectionSolid = solid t := by
    change a.toAffineMap '' convexHull ℝ (range sectionVertices) = convexHull ℝ (range t)
    rw [a.toAffineMap.image_convexHull,← range_comp]
    congr 2
    exact funext ha
  have disk : (fun w : Plane => H (w,0)) '' unitTriangle = midsectionDisk t := by
    rw [← image_image,horizontal_section]
    change a.toAffineMap '' convexHull ℝ _ = _
    rw [a.toAffineMap.image_convexHull]
    simp [midsectionDisk,ha]
  let S := (H.image sectionSolid).trans (Homeomorph.setCongr sol)
  have sv (x : sectionSolid) : (S x).val = H x.val := rfl
  let f (w : unitTriangle) : midsectionDisk t := ⟨H (w.val,0),disk ▸ mem_image_of_mem _ w.2⟩
  have fi : Injective f := fun _ _ h => Subtype.ext (congrArg Prod.fst (H.injective (congrArg Subtype.val h)))
  have fs : Surjective f := by
    rintro ⟨x,hm⟩
    rw [← disk] at hm
    obtain ⟨w,hw,he⟩ := hm
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  let : CompactSpace unitTriangle := isCompact_iff_compactSpace.mp
    (unitTriangle_hull ▸ (finite_range _).isCompact_convexHull ℝ)
  let A := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi,fs⟩)
    (((H.continuous.comp (continuous_subtype_val.prodMk continuous_const))).subtype_mk _)
  have av (w : unitTriangle) : (A w).val = H (w.val,0) := rfl
  let u := A.trans (d.trans A.symm)
  have onrim : ∀ w : unitTriangle, (w.val,(0:ℝ)) ∈ frontier sectionSolid → u w = w := by
    intro w hw
    have hf : (A w).val ∈ frontier (solid t) := by
      rw [av,← sol,← H.image_frontier]
      exact mem_image_of_mem _ hw
    change A.symm (d (A w)) = w
    rw [rim _ hf,A.symm_apply_apply]
  obtain ⟨v,vfix,vm⟩ := extend_section_marking u onrim
  refine ⟨S.symm.trans (v.trans S),?_,?_⟩
  · intro x hx
    obtain ⟨w,rfl⟩ := S.surjective x
    have hf : w.val ∈ frontier sectionSolid := by
      rw [sv,← sol,← H.image_frontier] at hx
      exact H.injective.mem_set_image.mp hx
    change S (v (S.symm (S w))) = S w
    rw [S.symm_apply_apply,vfix w hf]
  · intro x hx
    obtain ⟨w,hw⟩ := A.surjective (⟨x.val,hx⟩ : midsectionDisk t)
    let y : sectionSolid := ⟨(w.val,0),horizontal_mem w.2⟩
    have ey : S y = x := Subtype.ext (congrArg ((↑) : midsectionDisk t → R3) hw)
    change (S (v (S.symm x))).val = _
    rw [show S.symm x = y from S.symm_apply_eq.mpr ey.symm,sv,show (v y).val = _ from vm w,← av]
    change (A (A.symm (d (A w)))).val = _
    rw [A.apply_symm_apply,hw]

/-- Once a homeomorphism of the tetrahedron carries the disk to the prescribed
set, it can realize any specified parametrization agreeing with it on the rim. -/
theorem mark_installed_disk (t : Fin 4 → R3) (ht : AffineIndependent ℝ t) {P Q : Set R3}
    (sub : midsectionDisk t ⊆ solid t) (u : solid t ≃ₜ Q) (f : midsectionDisk t ≃ₜ P)
    (image : (fun x : solid t => (u x).val) '' {x | x.val ∈ midsectionDisk t} = P)
    (rim : ∀ x : midsectionDisk t, x.val ∈ frontier (solid t) →
      (u ⟨x.val,sub x.2⟩).val = (f x).val) :
    ∃ v : solid t ≃ₜ Q, (∀ x : solid t, x.val ∈ frontier (solid t) → v x = u x) ∧
      ∀ (x : solid t) (hx : x.val ∈ midsectionDisk t), (v x).val = (f ⟨x.val,hx⟩).val := by
  let embed (w : midsectionDisk t) : solid t := ⟨w.val,sub w.2⟩
  let g (w : midsectionDisk t) : P :=
    ⟨(u (embed w)).val,image ▸ mem_image_of_mem _ (show (embed w).val ∈ midsectionDisk t from w.2)⟩
  have gi : Injective g := fun x y he =>
    Subtype.ext (congrArg ((↑) : solid t → R3) (u.injective (Subtype.ext (congrArg ((↑) : P → R3) he))))
  have gs : Surjective g := by
    rintro ⟨y,hy⟩
    rw [← image] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x.val,hx⟩,rfl⟩
  have cmp : IsCompact (midsectionDisk t) := (by
    simp : ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3).Finite).isCompact_convexHull ℝ
  let : CompactSpace (midsectionDisk t) := isCompact_iff_compactSpace.mp cmp
  have cg : Continuous g :=
    (continuous_subtype_val.comp (u.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  let G := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨gi,gs⟩) cg
  let d := f.trans G.symm
  have onrim (w : midsectionDisk t) (hw : w.val ∈ frontier (solid t)) : d w = w := by
    apply G.injective
    change G (G.symm (f w)) = G w
    exact (G.apply_symm_apply _).trans (Subtype.ext (rim w hw).symm)
  obtain ⟨e,fix,mark⟩ := extend_midsection_marking t ht d onrim
  refine ⟨e.trans u,fun x hx => congrArg u (fix x hx),?_⟩
  intro x hx
  let w : midsectionDisk t := ⟨x.val,hx⟩
  have eq : e x = embed (d w) := Subtype.ext (mark x hx)
  change (u (e x)).val = (f w).val
  rw [eq]
  exact congrArg ((↑) : P → R3) (G.apply_symm_apply (f w))

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
