-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CellSeparation.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CellSeparation.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CutBallGluing

open Set Metric Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- The ambient interior of an embedded three-cell is connected and dense in the cell. -/
theorem three_cell_facts {W : Set R3} (e : closedBall (0:R3) 1 ≃ₜ W) :
    IsCompact W ∧ closure (interior W) = W ∧ IsConnected (interior W) := by
  classical
  let K := closedBall (0:R3) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  let f (x : R3) := if hx : x ∈ K then (e ⟨x,hx⟩).val else 0
  have vals (x : K) : f x.val = (e x).val := dite_eq_left x.2
  have cf : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp e.continuous).congr fun x => (vals x).symm)
  have im : f '' K = W := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [vals ⟨x,hx⟩]
      exact (e _).2
    · intro y hy
      let x := e.symm ⟨y,hy⟩
      exact ⟨x.val,x.2,(vals x).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  have intIm : f '' interior K = interior W := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let z : K := ⟨x,interior_subset hx⟩
      rw [vals z]
      exact (interior_iff_interior_image e z).mp hx
    · intro y hy
      let z := e.symm ⟨y,interior_subset hy⟩
      have eq : (e z).val = y := congrArg Subtype.val (e.apply_symm_apply _)
      exact ⟨z.val,(interior_iff_interior_image e z).mpr (eq.symm ▸ hy),(vals z).trans eq⟩
  have hk : interior K = ball 0 1 := interior_closedBall _ one_ne_zero
  have reg : closure (interior K) = K := hk ▸ closure_ball _ one_ne_zero
  have cmp := im ▸ hK.image_of_continuousOn cf
  refine ⟨cmp,(closure_minimal interior_subset cmp.isClosed).antisymm ?_,?_⟩
  · have lim := (show ContinuousOn f (closure (interior K)) by rwa [reg]).image_closure
    rwa [reg,im,intIm] at lim
  · rw [← intIm]
    exact (show IsConnected (interior K) from hk ▸ isConnected_ball zero_lt_one).image f
      (cf.mono interior_subset)

/-- The unbounded side of a round ball is connected. -/
theorem preconnected_ball_exterior : IsPreconnected (closedBall (0:R3) 1)ᶜ := by
  have rank : 1 < Module.rank ℝ R3 := by
    rw [← Module.finrank_eq_rank]
    norm_num [R3]
  let F (p : R3 × ℝ) := p.2 • p.1
  have im : F '' (sphere (0:R3) 1 ×ˢ Ioi (1:ℝ)) = (closedBall 0 1)ᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨⟨v,r⟩,⟨hv,hr⟩,rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      change ¬ (r • v ∈ closedBall 0 1)
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one hr),hv,mul_one]
      exact hr.not_ge
    · intro y hy
      have hr : 1 < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
      have hp := lt_trans zero_lt_one hr
      refine ⟨(‖y‖⁻¹ • y,‖y‖),⟨?_,hr⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
      · exact smul_inv_smul₀ hp.ne' y
  rw [← im]
  exact ((isPreconnected_sphere rank (0:R3) 1).prod isPreconnected_Ioi).image F
    (continuous_snd.smul continuous_fst).continuousOn

theorem convex_image_exterior {K : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K)
    (hin : (interior K).Nonempty) (h : R3 ≃ₜ R3) : IsPreconnected (h '' K)ᶜ := by
  obtain ⟨a,_,aball,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv hin cmp.isBounded
  rw [cmp.isClosed.closure_eq] at aball
  have round_img : (a.symm.trans h) '' closedBall 0 1 = h '' K := by
    rw [← aball]
    change h ∘ a.symm '' (a '' K) = h '' K
    rw [image_comp]
    exact congrArg (Set.image h) (a.toEquiv.symm_image_image K)
  rw [← round_img,← (a.symm.trans h).image_compl]
  exact preconnected_ball_exterior.image _ (a.symm.trans h).continuous.continuousOn

/-- A preconnected set avoiding the frontier of a closed region lies on one side. -/
theorem on_one_side {X : Type*} [TopologicalSpace X] {C W : Set X} (hC : IsPreconnected C)
    (hW : IsClosed W) (sep : Disjoint C (frontier W)) : C ⊆ interior W ∨ C ⊆ Wᶜ := by
  apply hC.subset_or_subset isOpen_interior hW.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases hw : x ∈ W
  · exact Or.inl (by_contra (fun hi => disjoint_left.mp sep hx ⟨subset_closure hw,hi⟩))
  · exact Or.inr hw

/-- A compact region bounded inside a compact set with connected exterior lies in that set. -/
theorem inside_of_frontier_subset {Q S : Set R3} (q : IsCompact Q) (s : IsCompact S)
    (exterior : IsPreconnected Qᶜ) (boundary : frontier S ⊆ Q) : S ⊆ Q := by
  have sep : Disjoint Qᶜ (frontier S) := disjoint_left.mpr fun _ hx hy => hx (boundary hy)
  rcases on_one_side exterior s.isClosed sep with hin | hout
  · exact ((q.union s).ne_univ (eq_univ_of_forall (fun x =>
      (Classical.em (x ∈ Q)).imp_right fun hn => interior_subset (hin hn)))).elim
  · exact fun x hx => by_contra (fun hn => hout hn hx)

/-- If two cut surfaces bound three-cells inside a common region, a point of
the second outer cap missing the first prevents their interiors from overlapping. -/
theorem cell_intersection_on_frontiers {Q S T P : Set R3}
    (s : IsCompact S)
    (regT : closure (interior T) = T) (ct : IsPreconnected (interior T))
    (tq : T ⊆ Q) (side : frontier S ⊆ frontier Q ∪ P) (pt : P ⊆ frontier T)
    (apart : (T \ S).Nonempty) : S ∩ T ⊆ frontier S ∩ frontier T := by
  have avoid : Disjoint (interior T) (frontier S) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases side hy with hq | hp
    · exact hq.2 (interior_mono tq hx)
    · exact (pt hp).2 hx
  have outside : interior T ⊆ Sᶜ := by
    rcases on_one_side ct s.isClosed avoid with inc | inc
    · have sub : T ⊆ S := regT ▸ closure_minimal (inc.trans interior_subset) s.isClosed
      exact (apart.elim fun _ h => h.2 (sub h.1)).elim
    · exact inc
  have ts : T ⊆ (interior S)ᶜ := by
    rw [← regT]
    exact closure_minimal (outside.trans (compl_subset_compl.mpr interior_subset)) isOpen_interior.isClosed_compl
  rintro x ⟨hs,ht⟩
  exact ⟨⟨subset_closure hs,ts ht⟩,subset_closure ht,fun hi => outside hi hs⟩

/-- An embedded compact convex body inside its prescribed image fills that
image as soon as it realizes the whole outer boundary parametrization. -/
theorem fills_prescribed_region {K W : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K)
    (hin : (interior K).Nonempty) (h : R3 ≃ₜ R3) (u : K ≃ₜ W) (sub : W ⊆ h '' K)
    (outer : ∀ (x : K), x.val ∈ frontier K → (u x).val = h x.val) : W = h '' K := by
  have regK := (cv.closure_interior_eq_closure_of_nonempty_interior hin).trans cmp.isClosed.closure_eq
  have reg : closure (interior (h '' K)) = h '' K := by
    rw [← h.image_interior,← h.image_closure,regK]
  have conn : IsPreconnected (interior (h '' K)) := by
    rw [← h.image_interior]
    exact cv.interior.isPreconnected.image _ h.continuous.continuousOn
  have cmpW : IsCompact W := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp cmp
    exact isCompact_iff_compactSpace.mpr u.compactSpace
  obtain ⟨d,hd⟩ := region_frontier_map cmp.isClosed cmpW.isClosed u
  have bound : frontier W ⊆ frontier (h '' K) := by
    intro y hy
    obtain ⟨x,hx⟩ := d.surjective ⟨y,hy⟩
    have eq : h x.val = y := (outer _ x.2).symm.trans ((hd x).symm.trans (congrArg Subtype.val hx))
    rw [← h.image_frontier]
    exact ⟨x.val,x.2,eq⟩
  obtain ⟨v,hv⟩ := hin
  let x : K := ⟨v,interior_subset hv⟩
  have ii := (interior_iff_interior_image u x).mp hv
  have sep : Disjoint (interior (h '' K)) (frontier W) :=
    disjoint_left.mpr fun _ hi hw => (bound hw).2 hi
  have out := (on_one_side conn cmpW.isClosed sep).resolve_right fun hh =>
    hh (interior_mono sub ii) (u x).2
  exact sub.antisymm (reg ▸ closure_minimal (out.trans interior_subset) cmpW.isClosed)

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
