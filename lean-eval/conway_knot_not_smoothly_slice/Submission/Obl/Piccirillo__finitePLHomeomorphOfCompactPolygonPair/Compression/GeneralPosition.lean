-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GeneralPosition.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FaceInterpolation

/-! Relative general position for finitely many vertices. Fixed vertices may
satisfy arbitrary affine incidences. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function LeanEval.KnotTheory

private theorem fresh_vertex {ι : Type*} (V : Finset ι) (v : ι → R3)
    {U : Set R3} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, ∀ s ⊆ V, s.card ≤ 3 → x ∉ affineSpan ℝ (v '' (s : Set ι)) := by
  classical
  let F := V.powerset.filter (fun s => s.card ≤ 3)
  let A (s : F) := affineSpan ℝ (v '' (s.val : Set ι))
  have dense : Dense (⋂ s : F, (A s : Set R3)ᶜ) := by
    apply dense_iInter_of_isOpen (fun s => (A s).isClosed_of_finiteDimensional.isOpen_compl)
    intro s
    rw [← interior_eq_empty_iff_dense_compl,← not_nonempty_iff_eq_empty]
    intro hint
    have ht : A s = ⊤ := (A s).affineSpan_coe.symm.trans ((A s).convex.interior_nonempty_iff_affineSpan_eq_top.mp hint)
    let f (a : s.val) := v a.val
    have hr : range f = v '' (s.val : Set ι) := Set.range_domRestrict v _
    have hc : Fintype.card s.val ≤ Module.finrank ℝ R3 := by
      rw [Fintype.card_coe]
      simpa [R3] using (Finset.mem_filter.mp s.property).2
    have hcard : ENat.card s.val ≤ ↑(Module.finrank ℝ R3) := by
      rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hc
    apply affineSpan_range_ne_top_of_card_le_finrank ℝ hcard f
    rwa [hr]
  obtain ⟨x,hx,hs⟩ := dense.inter_open_nonempty U hu hn
  refine ⟨x,hx,fun s hV hc => ?_⟩
  exact mem_iInter.mp hs ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV,hc⟩⟩

/-- Perturb a finite family of points with an individually prescribed open
neighborhood at each movable vertex. Any at most four vertices become
affinely independent provided their fixed subfamily already was. -/
theorem relative_general_position {ι : Type*} [DecidableEq ι] (fixed free : Finset ι) (dis : Disjoint free fixed)
    (h : ι → R3) (U : ι → Set R3) (hu : ∀ i ∈ free, IsOpen (U i) ∧ (U i).Nonempty) :
    ∃ v : ι → R3, EqOn v h (fixed : Set ι) ∧ (∀ i ∈ free, v i ∈ U i) ∧
      ∀ s ⊆ fixed ∪ free, s.card ≤ 4 → AffineIndepOn ℝ h (↑s ∩ ↑fixed) →
        AffineIndepOn ℝ v (s : Set ι) := by
  classical
  induction free using Finset.induction_on with
  | empty =>
    refine ⟨h,fun _ _ => rfl,by simp,fun s hs _ hi => ?_⟩
    have inc : s ⊆ fixed := by simpa using hs
    rwa [inter_eq_left.mpr (show (s : Set ι) ⊆ fixed from inc)] at hi
  | insert a old fresh ih =>
    obtain ⟨da,dd⟩ := Finset.disjoint_insert_left.mp dis
    obtain ⟨g,gfix,gin,gind⟩ := ih dd (fun _ hi => hu _ (Finset.mem_insert_of_mem hi))
    obtain ⟨op,ne⟩ := hu a (Finset.mem_insert_self ..)
    obtain ⟨q,hq,out⟩ := fresh_vertex (fixed ∪ old) g op ne
    let v := update g a q
    have holds : EqOn v g ((fixed ∪ old : Finset ι) : Set ι) := by
      intro i hi
      have ine : i ≠ a := fun e => (Finset.notMem_union.mpr ⟨da,fresh⟩) (e ▸ hi)
      exact update_of_ne ine q g
    refine ⟨v,(holds.mono Finset.subset_union_left).trans gfix,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simpa [v] using hq
      · rw [holds (Finset.mem_union_right _ hi)]
        exact gin i hi
    · intro s hs hc hi
      by_cases ha : a ∈ s
      · let t := s.erase a
        have ht : t ⊆ fixed ∪ old := by
          intro i h
          obtain ⟨hne,his⟩ := Finset.mem_erase.mp h
          rcases Finset.mem_union.mp (hs his) with hh|hh
          · exact Finset.mem_union_left _ hh
          · exact Finset.mem_union_right _ ((Finset.mem_insert.mp hh).resolve_left hne)
        have htc : t.card ≤ 3 := by dsimp [t]; rw [Finset.card_erase_of_mem ha]; omega
        have sub : (t : Set ι) ⊆ s := Finset.erase_subset ..
        have tInd := gind t ht (htc.trans (by norm_num)) (hi.mono (inter_subset_inter_left _ sub))
        have eq : v '' (t : Set ι) = g '' (t : Set ι) := (holds.mono ht).image_eq
        have avoid : v a ∉ affineSpan ℝ (v '' (t : Set ι)) := by
          rw [eq,show v a = q from update_self ..]
          exact out t ht htc
        have ins := (tInd.congr (holds.mono ht).symm).insert avoid
        have seteq : insert a (t : Set ι) = (s : Set ι) := by
          rw [← Finset.coe_insert,Finset.insert_erase ha]
        exact seteq ▸ ins
      · have sub : s ⊆ fixed ∪ old := by
          intro i his
          rcases Finset.mem_union.mp (hs his) with hh|hh
          · exact Finset.mem_union_left _ hh
          · exact Finset.mem_union_right _ ((Finset.mem_insert.mp hh).resolve_left (fun e => ha (e ▸ his)))
        exact (gind s sub hc hi).congr (holds.mono sub).symm

theorem affineIndepOn_of_inj_pair {ι : Type*} (f : ι → R3) {s : Finset ι}
    (h : InjOn f s) (hc : s.card ≤ 2) : AffineIndepOn ℝ f (s : Set ι) := by
  classical
  by_cases htwo : s.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp htwo
    rw [Finset.coe_insert,Finset.coe_singleton,affineIndepOn_pair_iff ℝ hab]
    exact fun e => hab (h (by simp) (by simp) e)
  · let := Finset.card_le_one_iff_subsingleton_coe.mp (show s.card ≤ 1 by omega)
    exact affineIndependent_of_subsingleton ℝ _

/-- A vertex assignment with independent image vertices makes its affine
interpolant injective throughout the corresponding simplex. -/
theorem injective_on_simplex_of_image {s : Finset R3} (hs : s.Nonempty) (L : R3 →ᵃ[ℝ] R3)
    (hL : AffineIndepOn ℝ L (s : Set R3)) : InjOn L (convexHull ℝ (s : Set R3)) := by
  classical
  let v (x : s) := L x.val
  let := hs.coe_sort
  have hi : Injective v := fun x y hh => Subtype.ext (hL.injOn x.property y.property hh)
  let inv (y : R3) := (invFun v y).val
  have left (x : s) : inv (L x.val) = x.val := congrArg Subtype.val (leftInverse_invFun hi x)
  have indep : AffineIndepOn ℝ id ((s.image L : Finset R3) : Set R3) := by
    rw [Finset.coe_image]
    exact hL.id_image
  obtain ⟨M,hM⟩ := interpolate_independent_points indep inv
  have hl : EqOn (M.comp L) (AffineMap.id ℝ R3) (s : Set R3) := fun x hx =>
    (hM (Finset.mem_image_of_mem L hx)).trans (left ⟨x,hx⟩)
  have h : EqOn (M.comp L) (AffineMap.id ℝ R3) (convexHull ℝ (s : Set R3)) :=
    (AffineMap.eqOn_affineSpan hl).mono (convexHull_subset_affineSpan (s : Set R3))
  intro x hx y hy he
  exact (h hx).symm.trans ((congrArg M he).trans (h hy))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
