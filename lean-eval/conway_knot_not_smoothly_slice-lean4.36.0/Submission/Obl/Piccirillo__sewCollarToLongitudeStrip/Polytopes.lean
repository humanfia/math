import Submission.Lib.KirbyBands

/-! Finite unions of rational polytopes. We use their graphs to compose PL
charts without requiring the two triangle lists to have matching subdivisions. -/

namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip

open Set
open Submission.Lib.KirbyBands
noncomputable section

variable {E F G : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  [AddCommGroup G] [Module ℚ G]

/-- A finite union of convex hulls of finite rational point sets. -/
inductive Poly : Set E → Prop
  | hull (s : Finset E) : Poly (convexHull ℚ (s : Set E))
  | union {S T : Set E} : Poly S → Poly T → Poly (S ∪ T)

namespace Poly

theorem finiteHull {s : Set E} (hs : s.Finite) : Poly (convexHull ℚ s) := by
  simpa using hull hs.toFinset

theorem empty : Poly (∅ : Set E) := by simpa using hull (∅ : Finset E)

theorem biUnion {ι : Type*} (s : Finset ι) (U : ι → Set E) (h : ∀ i ∈ s, Poly (U i)) :
    Poly (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (E := E))
  | insert a s ha ih =>
    simpa using (h a (Finset.mem_insert_self a s)).union
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem image {S : Set E} (h : Poly S) (A : E →ᵃ[ℚ] F) : Poly (A '' S) := by
  induction h with
  | hull s => rw [A.image_convexHull]; exact finiteHull (s.finite_toSet.image _)
  | union _ _ ih jh => rw [image_union]; exact ih.union jh

theorem prod {S : Set E} {T : Set F} (h : Poly S) (k : Poly T) : Poly (S ×ˢ T) := by
  induction h with
  | union _ _ ih jh => rw [union_prod]; exact ih.union jh
  | hull s =>
    induction k with
    | union _ _ ih jh => rw [prod_union]; exact ih.union jh
    | hull t =>
      rw [← convexHull_prod]
      exact finiteHull (s.finite_toSet.prod t.finite_toSet)

theorem interval (a b : ℚ) : Poly (Icc a b) := by
  by_cases h : a ≤ b
  · rw [← segment_eq_Icc h, ← convexHull_pair]
    exact finiteHull (toFinite _)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h)]
    exact empty

private theorem split_segment (a b : E) (t : ℚ) (ht : t ∈ Icc 0 1) :
    let c := AffineMap.lineMap a b t
    segment ℚ a b = segment ℚ a c ∪ segment ℚ c b := by
  let L : ℚ →ᵃ[ℚ] E := AffineMap.lineMap a b
  have eq : segment ℚ 0 1 = segment ℚ 0 t ∪ segment ℚ t 1 := by
    rw [segment_eq_Icc zero_le_one, segment_eq_Icc ht.1, segment_eq_Icc ht.2]
    exact (Icc_union_Icc_eq_Icc ht.1 ht.2).symm
  simpa only [image_union, image_segment, L, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using congrArg (L '' ·) eq

private theorem split_hull (u : Set E) (a b c : E)
    (h : segment ℚ a b = segment ℚ a c ∪ segment ℚ c b) :
    convexHull ℚ ({a,b} ∪ u) =
      convexHull ℚ ({a,c} ∪ u) ∪ convexHull ℚ ({c,b} ∪ u) := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simpa only [union_empty, convexHull_pair] using h
  · simp only [convexHull_union (insert_nonempty _ _) hu, convexHull_pair, h,
      convexJoin_union_left]

private theorem cut_nonpositive (s : Finset E) (A : E →ᵃ[ℚ] ℚ) (hs : ∀ x ∈ s, A x ≤ 0) :
    Poly (convexHull ℚ (s : Set E) ∩ {x | 0 ≤ A x}) := by
  classical
  let t := s.filter (fun x => A x = 0)
  suffices convexHull ℚ (s : Set E) ∩ {x | 0 ≤ A x} = convexHull ℚ (t : Set E) by
    rw [this]; exact hull _
  apply Subset.antisymm
  · intro x ⟨hx,hAx⟩
    obtain ⟨ι,fi,z,w,hz,_,hw,hw₁,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hm := Finset.univ.map_affineCombination z w hw₁ A
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hw₁, hx',
      Function.comp_apply, smul_eq_mul] at hm
    have hn (i : ι) : w i * A (z i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw i).le (hs _ (hz (mem_range_self i)))
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp
      (le_antisymm (Finset.sum_nonpos (fun i _ => hn i)) (hm ▸ (show 0 ≤ A x from hAx)))
    apply mem_convexHull_of_exists_fintype w z (fun i => (hw i).le) hw₁ _ hx'
    intro i
    exact Finset.mem_filter.mpr ⟨hz (mem_range_self i),
      (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (hw i).ne'⟩
  · apply subset_inter
    · exact convexHull_mono (Finset.filter_subset _ _)
    · apply convexHull_min _ ((convex_Ici (𝕜 := ℚ) 0).affine_preimage A)
      intro x hx
      exact (Finset.mem_filter.mp hx).2.ge

/-- Clipping by an affine halfspace preserves finite polyhedrality. Subdivide
on a crossing edge. The new vertex lies on the plane, so either child has
strictly fewer vertices off the plane. -/
theorem cut {S : Set E} (h : Poly S) (A : E →ᵃ[ℚ] ℚ) : Poly (S ∩ {x | 0 ≤ A x}) := by
  classical
  induction h with
  | union _ _ ih jh => rw [union_inter_distrib_right]; exact ih.union jh
  | hull s =>
    let count (s : Finset E) := (s.filter (fun x => A x ≠ 0)).card
    induction hn : count s using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      by_cases hp : ∃ a ∈ s, A a < 0
      swap
      · push Not at hp
        have hsub : convexHull ℚ (s : Set E) ⊆ {x | 0 ≤ A x} :=
          convexHull_min (fun x hx => hp x hx) ((convex_Ici (𝕜 := ℚ) 0).affine_preimage A)
        rw [inter_eq_left.mpr hsub]
        exact hull _
      by_cases hq : ∃ b ∈ s, 0 < A b
      swap
      · push Not at hq
        exact cut_nonpositive s A hq
      obtain ⟨a,ha,hna⟩ := hp
      obtain ⟨b,hb,hpb⟩ := hq
      let t := -A a / (A b - A a)
      have hd : 0 < A b - A a := by linarith
      have ht : t ∈ Icc 0 1 := ⟨div_nonneg (by linarith) hd.le,
        (div_le_one hd).mpr (by linarith)⟩
      let c := AffineMap.lineMap a b t
      have hc : A c = 0 := by
        rw [show A c = _ from A.apply_lineMap a b t, AffineMap.lineMap_apply_module]
        dsimp [t]; field_simp; ring
      let u := (s.erase a).erase b
      have he : (s : Set E) = {a,b} ∪ (u : Set E) := by
        ext z; simp [u]; grind
      have hsplit := split_hull (u : Set E) a b c (split_segment a b t ht)
      rw [he, hsplit, union_inter_distrib_right]
      have step (w : E) (hw : w ∈ s) (hw' : A w ≠ 0) :
          count (insert c (s.erase w)) < n := by
        rw [← hn]
        simpa [count, Finset.filter_insert, Finset.filter_erase, hc] using
          Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hw,hw'⟩)
      have hleft : ({a,c} ∪ (u : Set E)) = ((insert c (s.erase b) : Finset E) : Set E) := by
        ext z; simp [u]; grind
      have hright : ({c,b} ∪ (u : Set E)) = ((insert c (s.erase a) : Finset E) : Set E) := by
        ext z; simp [u]; grind
      rw [hleft, hright]
      exact (ih _ (step b hb hpb.ne') _ rfl).union (ih _ (step a ha hna.ne) _ rfl)

theorem sliceeq {S : Set E} (h : Poly S) (A B : E →ᵃ[ℚ] ℚ) :
    Poly {x ∈ S | A x = B x} := by
  convert (h.cut (A - B)).cut (B - A) using 1
  ext x
  change (_ ∧ A x = B x) ↔ (_ ∧ 0 ≤ A x - B x) ∧ 0 ≤ B x - A x
  simp only [sub_nonneg]
  exact ⟨fun ⟨hx,he⟩ => ⟨⟨hx,he.ge⟩,he.le⟩, fun ⟨⟨hx,h₁⟩,h₂⟩ => ⟨hx,h₂.antisymm h₁⟩⟩

/-- Impose equality of two vector-valued affine maps, one coordinate at a time. -/
theorem equalizer [FiniteDimensional ℚ F] {S : Set E} (h : Poly S) (A B : E →ᵃ[ℚ] F) :
    Poly {x ∈ S | A x = B x} := by
  classical
  let b := Module.finBasis ℚ F
  have aux (t : Finset (Fin (Module.finrank ℚ F))) :
      Poly {x ∈ S | ∀ i ∈ t, b.repr (A x) i = b.repr (B x) i} := by
    induction t using Finset.induction_on with
    | empty => simpa using h
    | insert i t hi ih =>
      convert ih.sliceeq ((b.coord i).toAffineMap.comp A) ((b.coord i).toAffineMap.comp B) using 1
      ext x
      simp only [mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ b.repr (A x) i = b.repr (B x) i
      tauto
  simpa [b.ext_elem_iff] using aux Finset.univ

end Poly
end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
