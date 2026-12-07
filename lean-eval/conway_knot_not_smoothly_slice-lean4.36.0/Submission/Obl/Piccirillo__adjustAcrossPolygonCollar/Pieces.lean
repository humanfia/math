import Submission.Lib.SpliceCollar

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.SpliceCollar

noncomputable section

variable {E F G : Type*} [AddCommGroup E] [Module ℚ E]
  [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]

abbrev Walls (E : Type*) [AddCommGroup E] [Module ℚ E] := Finset (E →ᵃ[ℚ] ℚ)

def cell (W : Walls E) : Set E := {x | ∀ L ∈ W, 0 ≤ L x}

/-- Finite affine formulas with closed polyhedral domains, restricted to a given set. -/
def PiecewiseOn (f : E → F) (S : Set E) : Prop :=
  ∃ ps : Finset (Walls E × (E →ᵃ[ℚ] F)), ∀ x ∈ S,
    ∃ p ∈ ps, x ∈ cell p.1 ∧ EqOn f p.2 (S ∩ cell p.1)

theorem PiecewiseOn.mono {f : E → F} {S T : Set E} (h : PiecewiseOn f T) (hs : S ⊆ T) :
    PiecewiseOn f S := by
  obtain ⟨ps,hp⟩ := h
  refine ⟨ps, fun x hx => ?_⟩
  obtain ⟨p,hm,hc,he⟩ := hp x (hs hx)
  exact ⟨p,hm,hc,he.mono (inter_subset_inter_left _ hs)⟩

theorem PiecewiseOn.comp {f : E → F} {g : F → G} {S : Set E} {T : Set F}
    (hg : PiecewiseOn g T) (hf : PiecewiseOn f S) (hm : MapsTo f S T) :
    PiecewiseOn (g ∘ f) S := by
  classical
  obtain ⟨ps,hp⟩ := hf
  obtain ⟨qs,hq⟩ := hg
  let merge (p : Walls E × (E →ᵃ[ℚ] F)) (q : Walls F × (F →ᵃ[ℚ] G)) :=
    (p.1 ∪ q.1.image (fun L => L.comp p.2), q.2.comp p.2)
  refine ⟨(ps ×ˢ qs).image (fun z => merge z.1 z.2), fun x hx => ?_⟩
  obtain ⟨p,hp',hc,ef⟩ := hp x hx
  obtain ⟨q,hq',hd,eg⟩ := hq (f x) (hm hx)
  have iff (z : E) : z ∈ cell (merge p q).1 ↔ z ∈ cell p.1 ∧ p.2 z ∈ cell q.1 := by
    change (∀ L ∈ p.1 ∪ q.1.image (fun L => L.comp p.2), 0 ≤ L z) ↔ _
    rw [Finset.forall_mem_union,Finset.forall_mem_image]
    rfl
  refine ⟨merge p q,Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp',hq'⟩,rfl⟩,
    (iff x).mpr ⟨hc,?_⟩,?_⟩
  · rwa [← ef ⟨hx,hc⟩]
  · intro z hz
    obtain ⟨h₁,h₂⟩ := (iff z).mp hz.2
    have he := ef ⟨hz.1,h₁⟩
    change g (f z) = q.2 (p.2 z)
    rw [← he] at h₂ ⊢
    exact eg ⟨hm hz.1,h₂⟩

/-- Extend an independent vertex set to an affine basis. Coordinates outside the
simplex vanish and all remaining barycentric coordinates are nonnegative. -/
private theorem simplex_cell [FiniteDimensional ℚ E] (s : Finset E)
    (hs : AffineIndependent ℚ ((↑) : s → E)) :
    ∃ W : Walls E, cell W = convexHull ℚ (s : Set E) := by
  classical
  obtain ⟨t,hst,hi,ht⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let B : AffineBasis t ℚ E := ⟨Subtype.val,hi, by simpa only [Subtype.range_coe] using ht⟩
  let _ : Finite t := B.finite
  let _ := Fintype.ofFinite t
  let W := Finset.univ.image B.coord ∪
    (Finset.univ.filter (fun i : t => i.val ∉ s)).image (fun i => -B.coord i)
  refine ⟨W,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hn (i : t) : 0 ≤ B.coord i x :=
      hx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hz (i : t) (h : i.val ∉ s) : B.coord i x = 0 := by
      have h' := hx (-B.coord i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)))
      change 0 ≤ -(B.coord i x) at h'
      linarith [hn i]
    let I := Finset.univ.filter (fun i : t => i.val ∈ s)
    have sum (φ : t → ℚ) (h : ∀ i : t, i.val ∉ s → φ i = 0) :
        ∑ i ∈ I, φ i = ∑ i, φ i :=
      Finset.sum_subset (Finset.subset_univ _) (by simpa [I] using h)
    refine mem_convexHull_of_exists_fintype (fun i : I => B.coord i.val x)
      (fun i : I => B i.val) (fun i => hn _) ?_ ?_ ?_
    · rw [Finset.sum_coe_sort I (fun i => B.coord i x), sum _ hz, B.sum_coord_apply_eq_one]
    · exact fun i => (Finset.mem_filter.mp i.property).2
    · rw [Finset.sum_coe_sort I (fun i => B.coord i x • B i)]
      exact (Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi'
        have hs' : i.val ∉ s := by simpa [I] using hi'
        rw [hz i hs',zero_smul])).trans (B.linear_combination_coord_eq_self x)
  · apply convexHull_min
    · intro x hx L hL
      let j : t := ⟨x,hst hx⟩
      change 0 ≤ L (B j)
      rcases Finset.mem_union.mp hL with h|h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        rw [B.coord_apply]; split <;> norm_num
      · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp h
        have hn : i ≠ j := fun eq => (Finset.mem_filter.mp hi').2 (eq ▸ hx)
        change 0 ≤ -B.coord i (B j)
        simp [B.coord_apply_ne hn]
    · intro x hx y hy a b ha hb hab L hL
      exact ((convex_Ici (𝕜 := ℚ) (0 : ℚ)).affine_preimage L) (hx L hL) (hy L hL) ha hb hab

/-- A hull with dependent vertices is covered by the simplices on its independent subsets. -/
theorem hull_cells [FiniteDimensional ℚ E] (s : Finset E) :
    ∃ ws : Finset (Walls E), ∀ x ∈ convexHull ℚ (s : Set E),
      ∃ W ∈ ws, x ∈ cell W ∧ cell W ⊆ convexHull ℚ (s : Set E) := by
  classical
  let T := s.powerset.filter (fun t : Finset E => AffineIndependent ℚ ((↑) : t → E))
  choose W hw using fun t : T => simplex_cell t.val (Finset.mem_filter.mp t.property).2
  refine ⟨Finset.univ.image W,fun x hx => ?_⟩
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion,exists_prop] at hx
  obtain ⟨t,ht,hi,hm⟩ := hx
  let i : T := ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hi⟩⟩
  exact ⟨W i,Finset.mem_image_of_mem _ (Finset.mem_univ i), hw i ▸ hm, hw i ▸ convexHull_mono ht⟩

theorem collar_piecewise {p s} (C : Collar p s) : PiecewiseOn C.map (cylinder p) := by
  classical
  let T := C.faces.toFinset
  choose A ha using fun t : T => C.affineOn t.val (List.mem_toFinset.mp t.property)
  choose ws hws using fun t : T => hull_cells (Finset.univ.image t.val)
  refine ⟨Finset.univ.biUnion (fun t : T => (ws t).image (fun W => (W,A t))),fun x hx => ?_⟩
  rw [← C.cover] at hx
  obtain ⟨t,ht,hm⟩ := mem_iUnion₂.mp hx
  let i : T := ⟨t,List.mem_toFinset.mpr ht⟩
  have eq : (↑(Finset.univ.image i.val) : Set (Point × ℚ)) = range t := by simp [i]
  obtain ⟨W,hW,hin,hs⟩ := hws i x (eq ▸ hm)
  exact ⟨(W,A i),Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_image_of_mem _ hW⟩,hin,(ha i).mono (inter_subset_right.trans (hs.trans_eq (congrArg _ eq)))⟩

end
end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
