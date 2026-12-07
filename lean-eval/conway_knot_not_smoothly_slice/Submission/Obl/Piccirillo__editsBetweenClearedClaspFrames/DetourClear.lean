import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Straight

/-! Shared by x0354 from the o146 branch x0354-clear at 09ddb91. -/

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Obl.Piccirillo__pantsOfLongitudeSplice (locus_translate locus_circuit)

/-- The two boundary circles of an embedded translation strip are disjoint. -/
theorem disjoint_translate_of_inj {k : Loop} {v : Point}
    (hinj : InjOn (sweep v) (locus k ×ˢ Icc (0:ℚ) 1)) :
    Disjoint (locus k) (locus (k.map (· + v))) := by
  rw [locus_translate, Set.disjoint_left]
  rintro _ hx ⟨y,hy,rfl⟩
  have eqn : ((y+v,0) : Point × ℚ) = (y,1) :=
    hinj ⟨hx, by simp⟩ ⟨hy, by simp⟩ (by simp [sweep])
  exact zero_ne_one (congrArg Prod.snd eqn)

theorem translated_subset_sweep (k : Loop) (v : Point) :
    locus (k.map (· + v)) ⊆ sweep v '' (locus k ×ˢ Icc (0:ℚ) 1) := by
  rw [locus_translate]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(z,1), ⟨hz, by simp⟩, by simp [sweep]⟩

/-- Every point of the exchanged circuit lies on the old circuit or the far rim. -/
theorem disjoint_after_detour {k r p q : Loop} {x y v : Point} {a b t : Loop}
    (old : locus (circuit x y a t) = locus p)
    (rim : locus (circuit x y a b) = locus (k.map (· + v)))
    (newCuff : locus (circuit x y b t) = locus q)
    (hp : (Diagram.mk r p k).Valid)
    (hk : Disjoint (locus k) (locus (k.map (· + v))))
    (hr : Disjoint (sweep v '' (locus k ×ˢ Icc (0:ℚ) 1)) (locus r)) :
    Disjoint (locus r) (locus q) ∧ Disjoint (locus q) (locus k) := by
  have sub : locus q ⊆ locus p ∪ locus (k.map (· + v)) := by
    rw [← newCuff, ← old, ← rim, locus_circuit, locus_circuit, locus_circuit]
    intro z hz
    exact hz.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inl (Or.inr h))
  have far := translated_subset_sweep k v
  exact ⟨(Set.disjoint_union_right.mpr ⟨hp.2.2.2.1, (hr.mono_left far).symm⟩).mono_right sub,
    (Set.disjoint_union_left.mpr ⟨hp.2.2.2.2.2,hk.symm⟩).mono_left sub⟩

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
