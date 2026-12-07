import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.WordPlot
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Deformation

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set Function LeanEval.KnotTheory Submission.Lib.GridReturnMarks
open Submission.Lib.RibbonPresentation Submission.Lib.BraidCircuits Submission.Lib.BraidBands
open scoped unitInterval

noncomputable section

/-- Remove plateaus in the word clock by continuously changing the sampled
configuration, while the geometric depth keeps a positive scale. Empty words
therefore finish at the unit-depth rectangle. -/
theorem retime_word_front (d : Diagram) (hd : d.Valid) {L : ℝ} (hL : 0 < L)
    (C : ℝ → ℝ) (pC : PL C) (C₀ : C 0 = 0) (C₁ : C L = d.word.length) :
    Relation.EqvGen VertexMotion
      (closedFront (slot (n := d.strands)) 0 L (graph (fun i s => wordFront d i (C s)) id 0 L))
      (closedFront slot 0 ((max 1 d.word.length : ℕ) : ℝ)
        (graph (wordFront d) id 0 ((max 1 d.word.length : ℕ) : ℝ))) := by
  let m : ℝ := (max 1 d.word.length : ℕ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 d.word.length))
  have hlen : (d.word.length:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (le_max_right 1 d.word.length)
  let k := m / L
  have hk : 0 < k := div_pos hm hL
  have hkL : k * L = m := div_mul_cancel₀ _ hL.ne'
  let C' (t : I) (s : ℝ) := blend (C s) (k*s) t
  let D (t : I) (s : ℝ) := blend s (k*s) t
  let F (t : I) (i : Fin d.strands) (s : ℝ) := wordFront d i (C' t s)
  have pc (t : I) : PL (C' t) := pC.interpolate (PL.id.scale k) t
  have pd (t : I) : PL (D t) := PL.id.interpolate (PL.id.scale k) t
  have mono (t : I) : StrictMono (D t) := by
    intro a b hab
    by_cases he : (t:ℝ) = 1
    · simpa [D,he] using mul_lt_mul_of_pos_left hab hk
    exact blend_lt hab (mul_le_mul_of_nonneg_left hab.le hk.le) ⟨t.2.1,lt_of_le_of_ne t.2.2 he⟩
  have ix : Injective (slot (n := d.strands)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel hij))
  have left (t : I) (i : Fin d.strands) : F t i 0 = (slot i,0) := by
    simp [F,wordFront,C',C₀,rowPoint,slot]
  have right (t : I) (i : Fin d.strands) : F t i L = (slot (traversalPerm d hd i),0) := by
    have ht : (d.word.length:ℝ) ≤ C' t L := by
      simpa [C',C₁,hkL] using blend_mono (le_refl (d.word.length:ℝ)) hlen t.2
    simp [F,wordFront,walk_past _ _ ht,rowPoint,slot,endPos_eq_perm hd.1 _ hd.2 i,traversalPerm]
  have pf (t : I) : PlotPL (F t) := fun i =>
    ⟨(walk_pl d.word (i.val+1)).1.comp (pc t),(walk_pl d.word (i.val+1)).2.comp (pc t)⟩
  have cont (i : Fin d.strands) : Continuous (fun z : I × Icc 0 L => F z.1 i z.2) := by
    have c := pC.continuous
    have cp : Continuous (fun z : I × Icc 0 L => C' z.1 z.2) := by
      dsimp only [C',blend]
      fun_prop
    exact ((walk_pl d.word (i.val+1)).1.continuous.prodMk
      (walk_pl d.word (i.val+1)).2.continuous).comp cp
  have inj (v : I) (s : ℝ) : Injective fun i => F v i s := by
    intro i j e
    exact Fin.ext (Nat.add_right_cancel (walk_inj d.word (C' v s) e))
  have mov := graph_deformation hL F D slot (traversalPerm d hd) ix left right pf pd
    (fun t => (mono t).strictMonoOn _) (fun t i s _ => (walk_height _ _ _).2.trans_lt (by norm_num))
    cont (fun t s _ => inj t s)
  have last : graph (fun i s => wordFront d i (k*s)) (fun s => k*s) 0 L =
      graph (wordFront d) id 0 m := by
    ext z
    constructor
    · rintro ⟨i,s,hs,rfl⟩
      exact ⟨i,k*s,⟨mul_nonneg hk.le hs.1,
        (mul_le_mul_of_nonneg_left hs.2 hk.le).trans_eq hkL⟩,rfl⟩
    · rintro ⟨i,s,hs,rfl⟩
      have h : s / k ∈ Icc 0 L :=
        ⟨div_nonneg hs.1 hk.le,(div_le_iff₀ hk).mpr (by rw [mul_comm,hkL]; exact hs.2)⟩
      exact ⟨i,s/k,h,by simp [mul_div_cancel₀ _ hk.ne']⟩
  simpa [F,D,C',hkL,last,m,show (fun s : ℝ => s) = id from rfl] using mov

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
