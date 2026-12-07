import Submission.Obl.Surgery__localizedTetrahedronTori.PairSquare
import Submission.Obl.Surgery__localizedTetrahedronTori.LeafFlags

/-! Leaf controls on the full neighboring chambers give the separated images
and constant partner controls in the two-page square. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice
open Set Filter Topology Function
open scoped ContDiff
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For each leaf the enlarged room retains that hole alone. Hole collars
supply the local color constraints, and are disjoint from the other collars. -/
structure LeafRooms (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  body : Set X
  enlarged : LeafColor → Set X
  demand : LeafColor → Set X
  inside : ∀ c, body ⊆ enlarged c
  compact : ∀ c, IsCompact (demand c)
  disjoint : Pairwise (fun c d ↦ Disjoint (demand c) (demand d))
  retained : ∀ {c d}, c ≠ d → demand c ⊆ enlarged d

namespace LeafRooms
variable (R : LeafRooms X)

theorem flags_for_neighbors [FiniteDimensional ℝ X] (N : LeafColor → Set X)
    (hN : ∀ c, IsCompact (N c)) (hd : Pairwise (fun c d ↦ Disjoint (N c) (N d)))
    (hl : ∀ c, Disjoint (N c) (R.enlarged c)) :
    ∃ F : Flags X, ∀ c x, x ∈ R.demand c ∪ N c → F.val =ᶠ[𝓝 x] fun _ ↦ c.bits := by
  apply Flags.exists_colored (fun c ↦ R.demand c ∪ N c) (fun c ↦ (R.compact c).union (hN c))
  intro c d h
  apply disjoint_union_left.mpr
  exact ⟨disjoint_union_right.mpr ⟨R.disjoint h,(hl d).symm.mono_left (R.retained h)⟩,
    disjoint_union_right.mpr ⟨(hl c).mono_right (R.retained h.symm),hd h⟩⟩
end LeafRooms

structure ColoredPage (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] extends LeafRooms X where
  path : (ℝ × ℝ × ℝ) → X → X
  smooth : ContDiff ℝ ∞ path.uncurry
  injective : ∀ p, Injective (path p)
  endpoint : X → X
  start : ∀ m b x, path (m,b,0) x = x
  finish : ∀ m b x, path (m,b,1) x = endpoint x
  exterior : ∀ x ∉ body, (∀ p, path p x = x) ∨ ∃ c, x ∈ demand c
  fixed_demand : ∀ c p, c.protects p.1 p.2.1 → ∀ x ∈ demand c, path p x = x
  fixed_outside : ∀ c p, c.protects p.1 p.2.1 → ∀ x ∉ enlarged c, path p x = x

namespace ColoredPage
variable (A : ColoredPage X) (F : Flags X)

def choice : Choice X where
  path := A.path
  smooth := A.smooth
  injective := A.injective
  mark := F.mark
  peg := F.peg
  smooth_mark := F.smooth_mark
  smooth_peg := F.smooth_peg
  separated := F.separated

variable (hd : ∀ c x, x ∈ A.demand c → F.val x = c.bits)

include hd in
theorem fixed {x : X} (hx : x ∉ A.body) : (A.choice F).fixedExterior x := by
  rcases A.exterior x hx with h | ⟨c,h⟩
  · exact Or.inl h
  · have hm := congrArg Prod.fst (hd c x h)
    have hp := congrArg Prod.snd (hd c x h)
    cases c with
    | mark => exact Or.inr (Or.inl ⟨hm,fun b t ↦ A.fixed_demand .mark (1,b,t) rfl x h⟩)
    | peg => exact Or.inr (Or.inr (Or.inl ⟨hp,fun m t ↦ A.fixed_demand .peg (m,1,t) rfl x h⟩))
    | tunnel => exact Or.inr (Or.inr (Or.inr ⟨hm,hp,fun b t ↦ A.fixed_demand .tunnel (0,b,t) (Or.inl rfl) x h,
        fun m t ↦ A.fixed_demand .tunnel (m,0,t) (Or.inr rfl) x h⟩))

def page : PairSquare.Page X where
  room := A.body
  F := A.choice F
  endpoint := A.endpoint
  start := A.start
  finish := A.finish
  outside _ := A.fixed F hd

theorem maps_enlarged (c : LeafColor) (p : ℝ × ℝ × ℝ) (h : c.protects p.1 p.2.1) :
    MapsTo (A.path p) (A.enlarged c) (A.enlarged c) := by
  intro x hx
  by_contra hn
  exact hn ((A.injective p (A.fixed_outside c p h _ hn)).symm ▸ hx)

theorem across (c : LeafColor) (B : PairSquare.Page X) (hb : ∀ y ∈ B.room, F.val y = c.bits) :
    (A.page F hd).Across B (A.enlarged c) where
  image t x hx y hy := A.maps_enlarged c ((A.choice F).controls t (x,y))
    (F.protects (hb _ hy) x) (A.inside c hx)
  partner t x y hy z hz := by
    have h := F.controls_congr x ((hb _ hy).trans (hb _ hz).symm)
    exact congrArg (fun q : ℝ × ℝ ↦ A.path (q.1,q.2,t) x) h

end ColoredPage
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice
