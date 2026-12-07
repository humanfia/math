import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.LaneMoves

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

/-- The two endpoint indices that can vary on an isolated horizontal slab.
All other vertices keep their original levels outside the slab. -/
structure EdgeWindow (V : Type*) where
  base : SlicedCycle V
  a : V
  lo : ℕ
  hi : ℕ
  wide : lo<hi
  outside : ∀ x, x≠a → x≠base.next a → base.level x<lo ∨ hi<base.level x

namespace EdgeWindow

variable {V : Type*} (W : EdgeWindow V)

abbrev b := W.base.next W.a

structure Placement where
  u : ℕ
  v : ℕ
  hu : u∈Icc W.lo W.hi
  hv : v∈Icc W.lo W.hi
  ne : u≠v

namespace Placement

variable {W} (p : W.Placement)

theorem ext {p q : W.Placement} (u : p.u=q.u) (v : p.v=q.v) : p=q := by cases p; cases q; congr

def number [DecidableEq V] (x : V) := if x=W.a then p.u else if x=W.b then p.v else W.base.level x

theorem first [DecidableEq V] : p.number W.a=p.u := by simp [number]
theorem second [DecidableEq V] : p.number W.b=p.v := by simp [number,b,UnitFlip.next_ne W.a]
theorem other [DecidableEq V] (x : V) (xa : x≠W.a) (xb : x≠W.b) : p.number x=W.base.level x := by
  simp [number,xa,xb]

def cycle [DecidableEq V] : SlicedCycle V where
  next := W.base.next
  long := W.base.long
  level := p.number
  sloped x := by
    by_cases xa : x=W.a
    · subst x
      change p.number W.b≠p.number W.a
      rw [p.first,p.second]
      exact p.ne.symm
    by_cases xb : x=W.b
    · subst x
      have out := W.outside (W.base.next W.b) (W.base.long W.a) (UnitFlip.next_ne _)
      have bound := p.hv
      rw [p.second,p.other _ (W.base.long W.a) (UnitFlip.next_ne _)]
      rcases bound with ⟨_,_⟩
      dsimp only [b] at out ⊢
      omega
    rw [p.other _ xa xb]
    by_cases hit : W.base.next x=W.a
    · have out := W.outside x xa xb
      obtain ⟨_,_⟩ := p.hu
      rw [hit,p.first]
      omega
    have hb : W.base.next x≠W.b := W.base.next.injective.ne xa
    rw [p.other _ hit hb]
    exact W.base.sloped x

def decrease (q : W.Placement) : Prop := (q.u+1=p.u ∧ q.v=p.v) ∨ (q.v+1=p.v ∧ q.u=p.u)

end Placement

def plus : W.Placement := ⟨W.lo,W.lo+1,⟨le_rfl,W.wide.le⟩,⟨Nat.le_succ _,W.wide⟩,Nat.ne_of_lt (Nat.lt_succ_self _)⟩
def minus : W.Placement := ⟨W.lo+1,W.lo,⟨Nat.le_succ _,W.wide⟩,⟨le_rfl,W.wide.le⟩,(Nat.lt_succ_self _).ne'⟩

/-- Placements of the same order can be compressed by single downward
moves of the endpoints. No intermediate edge has width zero. -/
theorem smaller (p z : W.Placement) (ne : p≠z) (u : z.u≤p.u) (v : z.v≤p.v)
    (orient : (p.u<p.v ↔ z.u<z.v)) : ∃ q : W.Placement,
      p.decrease q ∧ z.u≤q.u ∧ z.v≤q.v ∧ (q.u<q.v ↔ z.u<z.v) ∧ q.u+q.v<p.u+p.v := by
  obtain ⟨ul,uh⟩ := p.hu
  obtain ⟨vl,vh⟩ := p.hv
  obtain ⟨zul,_⟩ := z.hu
  obtain ⟨zvl,_⟩ := z.hv
  have diff := p.ne
  have zd := z.ne
  have diff2 : p.u≠z.u ∨ p.v≠z.v := by by_contra! eq; exact ne (Placement.ext eq.1 eq.2)
  by_cases first : z.u<p.u ∧ p.u-1≠p.v
  · let q : W.Placement := ⟨p.u-1,p.v,⟨by omega,by omega⟩,p.hv,first.2⟩
    exact ⟨q,.inl ⟨by change p.u-1+1=p.u; omega,rfl⟩,by change z.u≤p.u-1; omega,v,
      by change p.u-1<p.v ↔ _; omega,by change p.u-1+p.v<p.u+p.v; omega⟩
  · have can : z.v<p.v ∧ p.v-1≠p.u := by omega
    let q : W.Placement := ⟨p.u,p.v-1,p.hu,⟨by omega,by omega⟩,can.2.symm⟩
    exact ⟨q,.inr ⟨by change p.v-1+1=p.v; omega,rfl⟩,u,by change z.v≤p.v-1; omega,
      by change p.u<p.v-1 ↔ _; omega,by change p.u+(p.v-1)<p.u+p.v; omega⟩

end EdgeWindow

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
