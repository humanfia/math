import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Expansion
import Submission.Lib.PolygonSubdivision

namespace Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

open LeanEval.KnotTheory Set AffineMap
noncomputable section

open Submission.Lib.PolygonalMoves Submission.Lib.PolygonSubdivision

private theorem affine_side_image {f : R3 → R3} {A : R3 →ᵃ[ℝ] R3} {a b : R3}
    (h : EqOn f A (side a b)) : f '' side a b = side (f a) (f b) := by
  rw [image_congr h, side, image_segment, ← h (left_mem_segment ..), ← h (right_mem_segment ..)]

theorem map_polyArc (f : R3 ≃ₜ R3) (hf : FinitePL f) {a b C} (h : PolyArc a b C) :
    PolyArc (f a) (f b) (f '' C) := by
  apply h.map f.injective
  apply finitePL_segment_induction f hf (fun x y => x ≠ y → PolyArc (f x) (f y) (f '' side x y))
  · intro x y A hA hxy
    rw [affine_side_image hA]
    exact .edge (f.injective.ne hxy)
  · intro x y p hp hl hr hxy
    have hx : x ≠ p := by
      rintro rfl
      exact hxy ((left_mem_openSegment_iff (𝕜 := ℝ)).mp hp)
    have hy : p ≠ y := by
      rintro rfl
      exact hxy ((right_mem_openSegment_iff (𝕜 := ℝ)).mp hp)
    have hseg := openSegment_subset_segment ℝ _ _ hp
    rw [← split_side hseg, image_union]
    apply (hl hx).join (hr hy)
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,ev⟩
    exact congrArg f (disjoint_subsegments hxy hseg u hu (f.injective ev ▸ hv))

abbrev Transport (f : R3 → R3) (S T : Set R3) :=
  Relation.EqvGen TriangleMove (f '' S) (f '' T)

/-- Replacing one boundary arc by the other while the rest of the polygon
is attached outside the disk. -/
def Sweeps (f : R3 → R3) (a b c : R3) : Prop :=
  ∀ C, PolyArc b a C → Attached C a b c →
    Transport f (side a b ∪ C) ((side a c ∪ side c b) ∪ C)

theorem Sweeps.swap {f a b c} (h : Sweeps f a b c) : Sweeps f b a c := by
  intro C hC hc
  have ht := h C hC.symm hc.swap
  rw [show side b a = side a b from segment_symm ..,
      show side b c = side c b from segment_symm ..,
      show side c a = side a c from segment_symm .., union_comm (side c b)]
  exact ht

theorem sweep_affine (f : R3 ≃ₜ R3) (hf : FinitePL f) {a b c : R3}
    (hind : Independent a b c) {A : R3 →ᵃ[ℝ] R3} (hA : EqOn f A (disk a b c)) :
    Sweeps f a b c := by
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  obtain ⟨hsab,hsac,hscb⟩ := disk_sides a b c
  have ab := affine_side_image (hA.mono hsab)
  have ac := affine_side_image (hA.mono hsac)
  have cb := affine_side_image (hA.mono hscb)
  have D : f '' disk a b c = disk (f a) (f b) (f c) := by
    rw [image_congr hA]
    simp [disk, A.image_convexHull, hA ha,hA hb,hA hc]
  intro C hC hclear
  apply Relation.EqvGen.rel
  simp only [image_union, ab,ac,cb]
  apply move_of_arc (map_polyArc f hf hC) _ (f.injective.ne hind.ne)
  · apply (embedded_append [f a] [f c] (f b)).2
    refine ⟨embedded_single (f.injective.ne hind.rotate.rotate.ne.symm),
      embedded_single (f.injective.ne hind.rotate.ne.symm), ?_⟩
    simp only [List.headD_cons, trace_single]
    change ∀ x ∈ side (f a) (f c), x ∈ side (f c) (f b) → x = f c
    rw [← ac, ← cb]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact congrArg f (hind.corner u hu (f.injective eq ▸ hv))
  · rintro _ ⟨x,hx,rfl⟩ hD
    rw [← D, f.injective.mem_set_image] at hD
    exact (hclear x hx hD).imp (congrArg f) (congrArg f)

private structure Cut (a b c p : R3) : Prop where
  left_subset : disk a p c ⊆ disk a b c
  right_subset : disk p b c ⊆ disk a b c
  b_outside : b ∉ disk a p c
  a_outside : a ∉ disk p b c
  pb_left : ∀ x ∈ side p b, x ∈ disk a p c → x = p
  ap_right : ∀ x ∈ side a p, x ∈ disk p b c → x = p
  ac_right : ∀ x ∈ side a c, x ∈ disk p b c → x = c

private theorem cut_facts {a b c p : R3} (hi : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) : Cut a b c p := by
  have hm := openSegment_subset_segment ℝ a b hp
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have hd := (disk_sides a b c).1 hm
  obtain ⟨L, hLa, hLb, hLp, hLc, hleft, hright⟩ := hi.split_separator hp
  refine ⟨disk_le (convex_convexHull ..) ha hd hc,
    disk_le (convex_convexHull ..) hd hb hc,
    fun h => hLb.not_ge (hleft _ h), fun h => hLa.not_ge (hright _ h),
    fun x hx h => endpoint_of_nonpos hLp hLb hx (hleft _ h), ?_, ?_⟩
  · intro x hx h
    exact endpoint_of_nonneg hLp hLa (by simpa only [side, segment_symm ℝ a p] using hx) (hright _ h)
  · intro x hx h
    exact endpoint_of_nonneg hLc hLa (by simpa only [side, segment_symm ℝ a c] using hx) (hright _ h)

private theorem apex_outside {a b c : R3} (hi : Independent a b c) : c ∉ side a b := by
  obtain ⟨L,ha,hb,hc⟩ := hi 0 0 1
  rw [side, segment_eq_image_lineMap]
  rintro ⟨t,_,he⟩
  have hh := congrArg L he
  simp [apply_lineMap, ha,hb,hc] at hh

/-- If the cut subdivides the old edge, first expand one half across the
left triangle and then contract across the right triangle. -/
private theorem sweep_cut_base {f : R3 → R3} {a b c p : R3} (hi : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (hl : Sweeps f a p c) (hr : Sweeps f c b p) :
    Sweeps f a b c := by
  have g := cut_facts hi hp
  have hm := openSegment_subset_segment ℝ a b hp
  have hpb := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).ne.symm
  have hac := hi.rotate.rotate.ne.symm
  have pbsub := (disk_sides p b c).1
  have acsub := (disk_sides a p c).2.1
  have hperm : disk c b p = disk p b c := by simp only [disk,insert_comm,pair_comm]
  intro C hC clear
  have c₁ : PolyArc p a (side p b ∪ C) := by
    apply (PolyArc.edge hpb).join hC
    intro x hx hxC
    exact (clear x hxC (g.right_subset (pbsub hx))).resolve_left (fun e => g.a_outside (e ▸ pbsub hx))
  have cl₁ : Attached (side p b ∪ C) a p c := by
    rintro x (hx|hx) h
    · exact Or.inr (g.pb_left x hx h)
    · exact Or.inl ((clear x hx (g.left_subset h)).resolve_right (fun e => g.b_outside (e ▸ h)))
  have c₂ : PolyArc b c (C ∪ side a c) := by
    apply hC.join (PolyArc.edge hac)
    intro x hxC hx
    exact (clear x hxC (g.left_subset (acsub hx))).resolve_right (fun e => g.b_outside (e ▸ acsub hx))
  have cl₂ : Attached (C ∪ side a c) c b p := by
    rintro x (hx|hx) h <;> rw [hperm] at h
    · exact Or.inr ((clear x hx (g.right_subset h)).resolve_left (fun e => g.a_outside (e ▸ h)))
    · exact Or.inl (g.ac_right x hx h)
  have step₁ := hl _ c₁ cl₁
  have step₂ := hr _ c₂ cl₂
  rw [← union_assoc (side a p) (side p b) C, split_side hm] at step₁
  apply Relation.EqvGen.trans _ _ _ step₁
  apply Relation.EqvGen.symm
  simpa only [union_assoc,union_comm,union_left_comm] using step₂

/-- If the cut subdivides a target edge, expand toward the cut point and
then expand the remaining edge across the second triangle. -/
private theorem sweep_cut_side {f : R3 → R3} {a b c p : R3} (hi : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (hl : Sweeps f a c p) (hr : Sweeps f p c b) :
    Sweeps f a c b := by
  have g := cut_facts hi hp
  have hm := openSegment_subset_segment ℝ a b hp
  have hleft := hi.split_left hp
  have hperm : disk a c b = disk a b c := by simp only [disk,pair_comm]
  have perm₁ : disk a c p = disk a p c := by simp only [disk,pair_comm]
  have perm₂ : disk p c b = disk p b c := by simp only [disk,pair_comm]
  intro C hC clear
  have hclear {x} (hx : x ∈ C) (hd : x ∈ disk a b c) : x = a ∨ x = c :=
    clear x hx (hperm ▸ hd)
  have cl₁ : Attached C a c p := fun x hx h => hclear hx (g.left_subset (perm₁ ▸ h))
  have c₂ : PolyArc c p (C ∪ side a p) := by
    apply hC.join (.edge hleft.ne)
    intro x hxC hx
    exact (hclear hxC (g.left_subset ((disk_sides a p c).1 hx))).resolve_right
      (fun e => apex_outside hleft (e ▸ hx))
  have cl₂ : Attached (C ∪ side a p) p c b := by
    rintro x (hx|hx) h <;> rw [perm₂] at h
    · exact Or.inr ((hclear hx (g.right_subset h)).resolve_left (fun e => g.a_outside (e ▸ h)))
    · exact Or.inl (g.ap_right x hx h)
  have step₁ := hl _ hC cl₁
  have step₂ := hr _ c₂ cl₂
  rw [← split_side hm]
  apply Relation.EqvGen.trans _ _ _ step₁
  simpa only [union_assoc,union_comm,union_left_comm] using step₂

/-- The subdivision induction uses an unordered set of three corners. -/
private def SweepsOn (f : R3 → R3) (V : Set R3) : Prop :=
  ∀ {a b c : R3}, {a,b,c} = V → Independent a b c → Sweeps f a b c

private theorem sweepsOn_of_sides {f : R3 → R3} {a b c : R3}
    (hab : Independent a b c → Sweeps f a b c)
    (hac : Independent a c b → Sweeps f a c b)
    (hbc : Independent b c a → Sweeps f b c a) : SweepsOn f {a,b,c} := by
  intro x y z he hi
  have hx : x ∈ ({a,b,c} : Set R3) := he ▸ mem_insert x _
  have hy : y ∈ ({a,b,c} : Set R3) := he ▸ (by simp : y ∈ ({x,y,z} : Set R3))
  have hz : z ∈ ({a,b,c} : Set R3) := he ▸ (by simp : z ∈ ({x,y,z} : Set R3))
  have hxy := hi.ne
  have hyz := hi.rotate.ne
  have hzx := hi.rotate.rotate.ne
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  all_goals first
    | contradiction
    | exact hab hi
    | exact hac hi
    | exact hbc hi
    | exact (hab hi.swap).swap
    | exact (hac hi.swap).swap
    | exact (hbc hi.swap).swap

private theorem sweep_split {f : R3 → R3} {a b c p : R3} (hp : p ∈ openSegment ℝ a b)
    (hl : SweepsOn f {a,p,c}) (hr : SweepsOn f {p,b,c}) :
    SweepsOn f {a,b,c} := by
  have halves {a b c p : R3} (hi : Independent a b c) (hp : p ∈ openSegment ℝ a b)
      (hl : SweepsOn f {a,p,c}) (hr : SweepsOn f {p,b,c}) :
      Sweeps f a b c ∧ Sweeps f a c b := by
    have left := hi.split_left hp
    have right := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
    constructor
    · exact sweep_cut_base hi hp (hl rfl left)
        (hr (by simp only [pair_comm,insert_comm]) right.rotate.swap)
    · exact sweep_cut_side hi hp (hl (by rw [pair_comm c p]) left.rotate.rotate.swap)
        (hr (by simp only [pair_comm,insert_comm]) right.rotate.rotate.swap)
  apply sweepsOn_of_sides
  · intro hi
    exact (halves hi hp hl hr).1
  · intro hi
    exact (halves hi.rotate.rotate.swap hp hl hr).2
  · intro hi
    exact (halves hi.rotate.rotate.swap (openSegment_symm ℝ a b ▸ hp)
      (by rw [insert_comm b p]; exact hr)
      (by rw [insert_comm p a]; exact hl)).2

theorem sweep_finitePL (f : R3 ≃ₜ R3) (hf : FinitePL f) {a b c : R3}
    (hi : Independent a b c) : Sweeps f a b c := by
  have leaf (u v w : R3) (A : R3 →ᵃ[ℝ] R3) (hA : EqOn f A (convexHull ℝ {u,v,w})) :
      SweepsOn f {u,v,w} := by
    intro x y z he hi'
    apply sweep_affine f hf hi' (A := A)
    rwa [disk, he]
  exact finitePL_triangle_induction f hf (SweepsOn f) leaf
    (fun _ _ _ _ hp hl hr => sweep_split hp hl hr) a b c rfl hi

end
end Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
