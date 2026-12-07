import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepCells

open Set Function LeanEval.KnotTheory AffineMap
open Submission.Lib.PolygonSubdivision Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

private abbrev Chords (f : R3 → R3) (D : Set R3) :=
  ∀ {x y : R3}, x ≠ y → side x y ⊆ D → PolyArc (f x) (f y) (f '' side x y)

private theorem cut_base {f : R3 → R3} {a b c p : R3} (hi : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (g : CutImages f a b c p) (chords : Chords f (disk a b c))
    (s₁ : SweepsDisk f a p c) (s₂ : SweepsDisk f c b p) : SweepsDisk f a b c := by
  have pb := (disk_sides p b c).1
  have ac := (disk_sides a p c).2.1
  have hm := openSegment_subset_segment ℝ a b hp
  obtain ⟨aD,bD,cD⟩ := disk_vertices a b c
  have conv : Convex ℝ (disk a b c) := convex_convexHull ..
  have pD := (disk_sides a b c).1 hm
  have p_ne_b := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).ne.symm
  have perm : disk c b p = disk p b c := by simp only [disk,insert_comm,pair_comm]
  intro C Cba clear
  have firstArc : PolyArc (f p) (f a) ((f '' side p b) ∪ C) := by
    apply (chords p_ne_b (conv.segment_subset pD bD)).join Cba
    intro x h e
    have right := image_mono pb h
    exact (clear x e (g.right right)).resolve_left (fun eq => g.omitA (eq ▸ right))
  have first := s₁ _ firstArc (by
    rintro x (hpb|hC) hL
    · exact Or.inr (g.sidePB x hpb hL)
    · exact Or.inl ((clear x hC (g.left hL)).resolve_right (fun eq => g.omitB (eq ▸ hL))))
  have secondArc : PolyArc (f b) (f c) (C ∪ f '' side a c) := by
    apply Cba.join (chords hi.rotate.rotate.ne.symm (conv.segment_subset aD cD))
    intro x e h
    have left := image_mono ac h
    exact (clear x e (g.left left)).resolve_right (fun eq => g.omitB (eq ▸ left))
  have second := s₂ _ secondArc (by
    rintro x (hC|hac) hR <;> rw [perm] at hR
    · exact Or.inr ((clear x hC (g.right hR)).resolve_left (fun eq => g.omitA (eq ▸ hR)))
    · exact Or.inl (g.sideAC x hac hR))
  rw [← union_assoc,← image_union,split_side hm] at first
  apply Relation.EqvGen.trans _ _ _ first
  apply Relation.EqvGen.symm
  simpa only [union_assoc,union_left_comm,union_comm] using second

private theorem cut_side {f : R3 → R3} {a b c p : R3} (hi : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (g : CutImages f a b c p) (chords : Chords f (disk a b c))
    (s₁ : SweepsDisk f a c p) (s₂ : SweepsDisk f p c b) : SweepsDisk f a c b := by
  have hm := openSegment_subset_segment ℝ a b hp
  have ap := (disk_sides a p c).1
  have aD := (disk_vertices a b c).1
  have pD := (disk_sides a b c).1 hm
  have conv : Convex ℝ (disk a b c) := convex_convexHull ..
  have perm (u v w : R3) : disk u v w = disk u w v := by simp only [disk,pair_comm]
  intro C Cca clear
  have keep {x} (hx : x ∈ C) (hD : x ∈ f '' disk a b c) := clear x hx (perm a b c ▸ hD)
  have first := s₁ C Cca (fun x hx hs => keep hx (g.left (perm a c p ▸ hs)))
  have secondArc : PolyArc (f c) (f p) (C ∪ f '' side a p) := by
    apply Cca.join (chords (hi.split_left hp).ne (conv.segment_subset aD pD))
    intro x hC hs
    exact (keep hC (g.left (image_mono ap hs))).resolve_right (fun eq => g.omitC (eq ▸ hs))
  have second := s₂ _ secondArc (by
    rintro x (hC|hs) hR <;> rw [perm p c b] at hR
    · exact Or.inr ((keep hC (g.right hR)).resolve_left (fun eq => g.omitA (eq ▸ hR)))
    · exact Or.inl (g.sideAP x hs hR))
  rw [← split_side hm,image_union]
  apply Relation.EqvGen.trans _ _ _ first
  simpa only [union_assoc,union_left_comm,union_comm] using second

private def AllSides (f : R3 → R3) (V : Set R3) :=
  ∀ {a b c : R3}, {a,b,c} = V → Independent a b c → SweepsDisk f a b c

private theorem all_of_three {f : R3 → R3} {a b c : R3}
    (ab : Independent a b c → SweepsDisk f a b c)
    (ac : Independent a c b → SweepsDisk f a c b)
    (bc : Independent b c a → SweepsDisk f b c a) : AllSides f {a,b,c} := by
  intro x y z eq hi
  have mem (w : R3) (hw : w ∈ ({x,y,z} : Set R3)) : w ∈ ({a,b,c} : Set R3) := eq ▸ hw
  have hx := mem x (by simp)
  have hy := mem y (by simp)
  have hz := mem z (by simp)
  have xy := hi.ne
  have yz := hi.rotate.ne
  have zx := hi.rotate.rotate.ne
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  all_goals first
    | contradiction
    | exact ab hi
    | exact ac hi
    | exact bc hi
    | exact (ab hi.swap).swap
    | exact (ac hi.swap).swap
    | exact (bc hi.swap).swap

/-- Both boundary paths of a marked physical PL triangle may be exchanged by
empty triangle moves in the presence of an arbitrary attached polygonal arc. -/
theorem sweep_chart {f : R3 → R3} {U : Set R3} (conv : Convex ℝ U)
    (cf : ContinuousOn f U) (inj : InjOn f U) (F : Finset (R3 →ᵃ[ℝ] R3))
    (sel : ∀ x ∈ U, ∃ A ∈ F, f x = A x) {a b c : R3}
    (au : a ∈ U) (bu : b ∈ U) (cu : c ∈ U) (hi : Independent a b c) : SweepsDisk f a b c := by
  let P (V : Set R3) := V ⊆ U → AllSides f V
  have halves {a b c p : R3} (aU : a ∈ U) (bU : b ∈ U) (cU : c ∈ U) (i : Independent a b c)
      (hp : p ∈ openSegment ℝ a b) (l : AllSides f {a,p,c}) (r : AllSides f {p,b,c}) :
      SweepsDisk f a b c ∧ SweepsDisk f a c b := by
    have sub := disk_le conv aU bU cU
    have g := cut_images i hp (inj.mono sub)
    have ch : Chords f (disk a b c) := fun ne seg => arc_of_formula_selection cf inj F sel ne (seg.trans sub)
    have li := i.split_left hp
    have ri := (i.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
    exact ⟨cut_base i hp g ch (l rfl li) (r (by simp only [pair_comm,insert_comm]) ri.rotate.swap),
      cut_side i hp g ch (l (by rw [pair_comm c p]) li.rotate.rotate.swap)
        (r (by simp only [pair_comm,insert_comm]) ri.rotate.rotate.swap)⟩
  have overall : P {a,b,c} := by
    apply triangle_cut_induction P _ (traceCuts F) conv _ a b c au bu cu
    · intro x y z p hp l r sub
      obtain ⟨xu,yu,zu⟩ : x ∈ U ∧ y ∈ U ∧ z ∈ U := ⟨sub (by simp),sub (by simp),sub (by simp)⟩
      have pu := conv.segment_subset xu yu (openSegment_subset_segment ℝ x y hp)
      have l' : AllSides f {x,p,z} := l (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro xu ⟨pu,zu⟩)
      have r' : AllSides f {p,y,z} := r (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro pu ⟨yu,zu⟩)
      apply all_of_three
      · exact fun i => (halves xu yu zu i hp l' r').1
      · exact fun i => (halves xu yu zu i.rotate.rotate.swap hp l' r').2
      · exact fun i => (halves yu xu zu i.rotate.rotate.swap (openSegment_symm ℝ x y ▸ hp)
          (by rw [insert_comm y p]; exact r') (by rw [insert_comm p x]; exact l')).2
    · intro x xu y yu z zu cuts sub u v w eq i
      have inside : disk u v w ⊆ U := by
        rw [disk,eq]
        exact convexHull_min sub conv
      exact on_uncut_triangle i (cf.mono inside) (inj.mono inside) F (fun x hx => sel x (inside hx))
        (fun L hL => eq ▸ cuts L hL)
  exact overall (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro au ⟨bu,cu⟩) rfl hi

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
