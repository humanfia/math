import Submission.Obl.Piccirillo__leeRankBraidRelation.Relabel

namespace Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

def step {m : ℕ} (j : Fin m) : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def touch {n : ℕ} (g : ℤ) (k : Fin n) : Prop := k.val + 1 = g.natAbs ∨ k.val = g.natAbs

theorem arc_vertical {n : ℕ} {w : List ℤ} (t : Resolution (diag n w)) (j : Fin w.length)
    (k : Fin n) (h : t j = oriented (diag n w) j ∨ ¬ touch w[j] k) :
    circleOf t (j,k) = circleOf t (step j,k) := Quot.sound ⟨j, Or.inl ⟨rfl,rfl,rfl,h⟩⟩

theorem arc_horizontal {n : ℕ} {w : List ℤ} (t : Resolution (diag n w)) (j : Fin w.length)
    (k l : Fin n) (hk : k.val + 1 = w[j].natAbs) (hl : l.val = w[j].natAbs)
    (ht : t j ≠ oriented (diag n w) j) :
    circleOf t (j,k) = circleOf t (j,l) ∧ circleOf t (step j,k) = circleOf t (step j,l) :=
  ⟨Quot.sound ⟨j, Or.inr ⟨ht,hk,hl,Or.inl ⟨rfl,rfl⟩⟩⟩,
   Quot.sound ⟨j, Or.inr ⟨ht,hk,hl,Or.inr ⟨rfl,rfl⟩⟩⟩⟩

variable {n : ℕ} {u v : List ℤ} (e : Fin u.length ≃ Fin v.length)

/-- It is enough to match the top and bottom ports of a crossing on its two
participating strands, and connect successive images on the other strands. -/
def portMap (he : ∀ j, v[e j] = u[j]) (f : Node (diag n u) → Fin v.length)
    (upper : ∀ (t : Resolution (diag n v)) j k, touch u[j] k →
      circleOf t (f (j,k),k) = circleOf t (e j,k))
    (lower : ∀ (t : Resolution (diag n v)) j k, touch u[j] k →
      circleOf t (f (step j,k),k) = circleOf t (step (e j),k))
    (off : ∀ (t : Resolution (diag n v)) j k, ¬ touch u[j] k →
      circleOf t (f (j,k),k) = circleOf t (f (step j,k),k)) : NodeMap (n := n) e where
  node p := (f p,p.2)
  strand _ := rfl
  arcs := by
    rintro s t h ⟨p,k⟩ ⟨q,l⟩ ⟨j, hj⟩
    have hv : t (e j) = oriented (diag n v) (e j) ↔ s j = oriented (diag n u) j := by
      simp only [h, oriented, diag, he]
    rcases hj with ⟨hp,hq,hkl,hs⟩ | ⟨hs,hk,hl,⟨hp,hq⟩ | ⟨hp,hq⟩⟩
    · change p = j at hp
      replace hq : q = step j := Fin.ext hq
      change k = l at hkl
      subst p q l
      by_cases ha : touch u[j] k
      · rw [upper t j k ha, lower t j k ha]
        exact arc_vertical _ _ _ (Or.inl (hv.mpr (hs.resolve_right (not_not_intro ha))))
      exact off t j k ha
    · change p = j at hp
      change q = j at hq
      subst p q
      rw [upper t j k (Or.inl hk), upper t j l (Or.inr hl)]
      exact (arc_horizontal _ _ _ _ ((he j).symm ▸ hk) ((he j).symm ▸ hl) (hs.imp hv.mp)).1
    · replace hp : p = step j := Fin.ext hp
      replace hq : q = step j := Fin.ext hq
      subst p q
      rw [lower t j k (Or.inl hk), lower t j l (Or.inr hl)]
      exact (arc_horizontal _ _ _ _ ((he j).symm ▸ hk) ((he j).symm ▸ hl) (hs.imp hv.mp)).2
  corners := by
    rintro t j ⟨p,k⟩ ⟨hp, hk⟩
    have ha : touch v[e j] k := (he j).symm ▸ hk
    rcases hp with hp | hp
    · change p = j at hp
      subst p
      exact ⟨(e j,k), ⟨Or.inl rfl,ha⟩,upper t j k hk⟩
    · replace hp : p = step j := Fin.ext hp
      subst p
      exact ⟨(step (e j),k), ⟨Or.inr rfl,ha⟩,lower t j k hk⟩

end Submission.Obl.Piccirillo__leeRankBraidRelation
