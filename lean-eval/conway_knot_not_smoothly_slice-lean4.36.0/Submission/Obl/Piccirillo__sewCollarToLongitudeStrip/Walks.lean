import Submission.Lib.SpliceCollar
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit
import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Graphs

namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (carrier_cons)
noncomputable section

def sides (x y : Point) (m : Loop) := (x :: m).zip (m ++ [y])

theorem sides_cons (x y z : Point) (m : Loop) : sides x y (z :: m) = (x,z) :: sides z y m := rfl

theorem sides_append (x y z : Point) (a b : Loop) :
    sides x z (a ++ y :: b) = sides x y a ++ sides y z b := by
  induction a generalizing x with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append,sides_cons,List.cons_append,ih]

theorem sides_reverse (x y : Point) (a : Loop) :
    sides y x a.reverse = ((sides x y a).reverse).map Prod.swap := by
  induction a generalizing x with
  | nil => rfl
  | cons c a ih =>
    simp only [List.reverse_cons, sides_cons]
    rw [show [c] = c :: ([] : Loop) from rfl, sides_append, ih]
    simp [sides]

theorem sides_edges (x : Point) (a : Loop) : edges (x :: a) = sides x x a := by
  simp [edges,sides]

theorem arc_eq (x y : Point) (a : Loop) : arc x y a = carrier (sides x y a) := by
  unfold arc sides
  apply congrArg carrier
  change (x :: (a ++ [y])).zip (a ++ [y]) = _
  simpa using (List.zip_append (l₁ := x::a) (r₁ := [y]) (l₂ := a++[y]) (r₂ := []) (by simp))

theorem carrier_append (a b : List Edge) : carrier (a ++ b) = carrier a ∪ carrier b := by
  ext p; simp [carrier, or_and_right, exists_or]

theorem arc_reverse (x y : Point) (b : Loop) : arc y x b.reverse = arc x y b := by
  rw [arc_eq,arc_eq,sides_reverse]
  ext p
  simp only [carrier, mem_ofPred_eq, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨e,⟨d,hd,rfl⟩,hp⟩
    exact ⟨d,hd,segment_symm ℚ d.2 d.1 ▸ hp⟩
  · rintro ⟨e,he,hp⟩
    exact ⟨e.swap,⟨e,he,rfl⟩,segment_symm ℚ e.1 e.2 ▸ hp⟩

theorem locus_circuit (x y : Point) (a b : Loop) :
    locus (circuit x y a b) = arc x y a ∪ arc x y b := by
  change carrier (edges (x :: (a ++ y :: b.reverse))) = _
  rw [sides_edges, sides_append, carrier_append, ← arc_eq, ← arc_eq, arc_reverse]

/-- Each edge occupies one unit of time. -/
def duration (m : Loop) : ℚ := m.length + 1

theorem duration_pos (m : Loop) : 0 < duration m := by unfold duration; positivity

theorem duration_cons (z : Point) (m : Loop) : duration (z::m) = duration m + 1 := by
  simp [duration]

def walk (x y : Point) : Loop → ℚ → Point
  | [], t => lineMap x y t
  | z::m, t => if t < 1 then lineMap x z t else walk z y m (t-1)

theorem walk_zero (x y : Point) (m : Loop) : walk x y m 0 = x := by cases m <;> simp [walk]

theorem walk_end (x y : Point) (m : Loop) : walk x y m (duration m) = y := by
  induction m generalizing x with
  | nil => simp [walk,duration]
  | cons z m ih => simp [walk, duration_cons, (duration_pos m).le, ih]

theorem walk_cons_left (x y z : Point) (m : Loop) {t : ℚ} (ht : t ≤ 1) :
    walk x y (z::m) t = lineMap x z t := by
  rcases ht.lt_or_eq with h | rfl
  · simp [walk,h]
  · simp [walk,walk_zero]

theorem walk_cons_right (x y z : Point) (m : Loop) {t : ℚ} (ht : 1 ≤ t) :
    walk x y (z::m) t = walk z y m (t-1) := by simp [walk, not_lt.mpr ht]

theorem walk_append_left (x y z : Point) (a b : Loop) {t : ℚ} (ht : t ≤ duration a) :
    walk x z (a ++ y :: b) t = walk x y a t := by
  induction a generalizing x t with
  | nil => exact walk_cons_left _ _ _ _ (by simpa [duration] using ht)
  | cons c a ih =>
    simp only [List.cons_append,walk]
    split
    · rfl
    · exact ih _ (by rw [duration_cons] at ht; linarith)

theorem walk_append_right (x y z : Point) (a b : Loop) {t : ℚ} (ht : duration a ≤ t) :
    walk x z (a ++ y :: b) t = walk y z b (t-duration a) := by
  induction a generalizing x t with
  | nil => simpa [duration] using walk_cons_right x z y b (show 1 ≤ t by simpa [duration] using ht)
  | cons c a ih =>
    rw [duration_cons] at ht ⊢
    rw [List.cons_append,walk_cons_right _ _ _ _ (by linarith [duration_pos a]),ih _ (by linarith)]
    congr 1; ring

theorem walk_image (x y : Point) (m : Loop) :
    walk x y m '' Icc 0 (duration m) = arc x y m := by
  rw [arc_eq]
  induction m generalizing x with
  | nil => ext; simp [walk,duration,sides,carrier,segment_eq_image_lineMap]
  | cons z m ih =>
    rw [sides_cons,carrier_cons,duration_cons, ← ih z, segment_eq_image_lineMap]
    ext p
    constructor
    · rintro ⟨t,⟨h₁,h₂⟩,rfl⟩
      by_cases h : t ≤ 1
      · exact Or.inl ⟨t,⟨h₁,h⟩,(walk_cons_left _ _ _ _ h).symm⟩
      · exact Or.inr ⟨t-1,⟨by linarith,by linarith⟩,(walk_cons_right _ _ _ _ (le_of_not_ge h)).symm⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · exact ⟨t,⟨ht.1,by linarith [ht.2,duration_pos m]⟩,walk_cons_left _ _ _ _ ht.2⟩
      · exact ⟨t+1,⟨by linarith [ht.1],by linarith [ht.2]⟩,by
          rw [walk_cons_right _ _ _ _ (by linarith [ht.1]),add_sub_cancel_right]⟩

/-- On the half-open clock interval, every point comes with a half-open edge
parameter and an index whose sum recovers the clock. -/
private theorem walk_repr (x y : Point) (m : Loop) (t : ℚ) (ht : t ∈ Ico 0 (duration m)) :
    ∃ (i : Fin (sides x y m).length), ∃ u ∈ Ico (0:ℚ) 1,
      t = i.val + u ∧ walk x y m t = lineMap (sides x y m)[i].1 (sides x y m)[i].2 u := by
  induction m generalizing x t with
  | nil => exact ⟨⟨0,by simp [sides]⟩,t,by simpa [duration] using ht,by simp,rfl⟩
  | cons z m ih =>
    by_cases h : t < 1
    · exact ⟨⟨0,by simp [sides_cons]⟩,t,⟨ht.1,h⟩,by simp,by simp [walk,h,sides_cons]⟩
    · obtain ⟨i,u,hu,he,hpos⟩ := ih z (t-1) ⟨by linarith, by linarith [ht.2, duration_cons z m]⟩
      refine ⟨⟨i.val+1,by simp [sides_cons]⟩,u,hu,by push_cast; linarith,?_⟩
      simpa [walk,h,sides_cons] using hpos

theorem walk_loop_inj {x : Point} {m : Loop} (hs : Simple (x::m)) :
    InjOn (walk x x m) (Ico 0 (duration m)) := by
  intro t ht s hs' he
  obtain ⟨i,u,hu,hti,hr⟩ := walk_repr x x m t ht
  obtain ⟨j,v,hv,hsj,hr'⟩ := walk_repr x x m s hs'
  let H (es : List Edge) := ∀ (i j : Fin es.length) (u v : ℚ),
    u ∈ Ico 0 1 → v ∈ Ico 0 1 → lineMap es[i].1 es[i].2 u = lineMap es[j].1 es[j].2 v →
    i = j ∧ u = v
  have hh : H (edges (x::m)) := fun i j s t hs' ht' he' =>
    hs.2 i j s t hs' ht' (by simpa only [lineMap_apply_module] using he')
  rw [sides_edges] at hh
  have hij := hh i j u v hu hv (hr.symm.trans (he.trans hr'))
  rw [hti, hsj, hij.1, hij.2]

theorem walk_pl {E : Type*} [AddCommGroup E] [Module ℚ E] {S : Set E} (hS : Poly S)
    (x y : Point) (m : Loop) (T : E →ᵃ[ℚ] ℚ) : PL S (fun z => walk x y m (T z)) := by
  induction m generalizing x T with
  | nil => exact PL.affine S hS ((lineMap x y).comp T)
  | cons z m ih =>
    let one := AffineMap.const ℚ E (1:ℚ)
    apply (PL.branch T one (PL.affine S hS ((lineMap x z).comp T)) (ih z (T-one)) ?_).congr
    · intro p _
      dsimp only
      split
      · exact (walk_cons_left _ _ _ _ ‹_›).symm
      · exact (walk_cons_right _ _ _ _ (le_of_not_ge ‹_›)).symm
    · intro p _ he
      change T p = 1 at he
      change lineMap x z (T p) = walk z y m (T p - 1)
      simp [he,walk_zero]

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
