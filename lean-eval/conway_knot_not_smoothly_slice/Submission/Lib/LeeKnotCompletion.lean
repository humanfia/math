-- Adapted from: here:o025
import Submission.Lib.BraidBands.WordPermutation
import Submission.Lib.BraidBands.KnotTarget
import Submission.Lib.LeeMovieRank

/-! Complete a valid nonempty link diagram to a knot braid by prepending positive
crossings. Any identity inherited by the zero face of a positive crossing can
thus be transported from knot braids to link diagrams. -/

namespace Submission.Lib.LeeKnotCompletion

open Submission.Lib.RibbonPresentation Submission.Lib.BraidBands
open Submission.Lib.BraidLee (KnotBraid)
open Equiv

private def Positive (n : ℕ) (u : List ℤ) : Prop := ∀ g ∈ u, 0 < g ∧ g.natAbs < n

private theorem valid_of_positive {n : ℕ} {u : List ℤ} (hu : Positive n u) : WordValid n u := by
  intro g hg
  obtain ⟨hp,hn⟩ := hu g hg
  exact ⟨Int.natAbs_pos.mpr hp.ne',hn⟩

private theorem positive_word {n : ℕ} (hn : 0 < n) (p : Perm (Fin n)) :
    ∃ u, Positive n u ∧ wordPerm hn u = p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let realized : Submonoid (Perm (Fin (m+1))) :=
    { carrier := {q | ∃ u, Positive (m+1) u ∧ wordPerm hn u = q}
      one_mem' := ⟨[], by simp [Positive], rfl⟩
      mul_mem' := by
        rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        exact ⟨u ++ v, fun g h => (List.mem_append.mp h).elim (hu g) (hv g), wordPerm_append ..⟩ }
  have all : ⊤ ≤ realized := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ m, Submonoid.closure_le]
    rintro _ ⟨i,rfl⟩
    let g : ℤ := ((i.val + 1 : ℕ) : ℤ)
    have hpos : 0 < g := by simp [g]
    have habs : g.natAbs = i.val + 1 := rfl
    have hlt := i.isLt
    refine ⟨[g], ?_, ?_⟩
    · simp [Positive,hpos,habs]
    · rw [wordPerm_cons, wordPerm_nil, mul_one]
      have he : letterEnds hn g = (i.castSucc,i.succ) := by
        apply Prod.ext <;> apply Fin.ext
        · change (g.natAbs - 1) % (m+1) = i.val
          simp [habs, Nat.mod_eq_of_lt (show i.val < m+1 by omega)]
        · exact Nat.mod_eq_of_lt (show i.val+1 < m+1 by omega)
      rw [letterPerm,he]
  exact all (Submonoid.mem_top p)

theorem exists_prefix_knot {n : ℕ} {w : List ℤ} (hd : (Diagram.mk n w).Valid)
    (hw : w ≠ []) : ∃ (u : List ℤ) (b : KnotBraid),
      (∀ g ∈ u, 0 < g ∧ g.natAbs < n) ∧ (⟨b.strands,b.word⟩ : Diagram) = ⟨n,u ++ w⟩ := by
  classical
  obtain ⟨q,hq,_⟩ := Finset.univ.exists_cycleOn (α := Fin n)
  obtain ⟨u,hu,he⟩ := positive_word hd.1 (q * (wordPerm hd.1 w)⁻¹)
  have hv := wordValid_append.mpr ⟨valid_of_positive hu, hd.2⟩
  have hc := (all_sameCycle_iff hd.1 (u ++ w) hv).mp (by
    rw [wordPerm_append, he]
    simpa using fun x y => hq.2 (x := x) (y := y) (Finset.mem_univ _) (Finset.mem_univ _))
  let b : KnotBraid := ⟨n,u ++ w,by simp [hw],hv,hc,three_le_closure hd.1 _⟩
  exact ⟨u,b,hu,rfl⟩

/-- Transfer a property of all knot braids to all nonempty valid links, by
successively taking the oriented face of a positive crossing at the front. -/
theorem of_positive_faces (P : Diagram → Prop) (knot : ∀ b : KnotBraid, P ⟨b.strands,b.word⟩)
    (face : ∀ (n : ℕ) (w : List ℤ) (g : ℤ), (Diagram.mk n w).Valid → w ≠ [] →
      0 < g → g.natAbs < n → P ⟨n,g :: w⟩ → P ⟨n,w⟩)
    (d : Diagram) (hd : d.Valid) (hw : d.word ≠ []) : P d := by
  obtain ⟨n,w⟩ := d
  obtain ⟨u,b,hu,he⟩ := exists_prefix_knot hd hw
  have H : P ⟨n,u ++ w⟩ := he ▸ knot b
  clear b he
  induction u with
  | nil => exact H
  | cons g u ih =>
    have hu' : Positive n u := fun k hk => hu k (List.mem_cons_of_mem _ hk)
    obtain ⟨hg,hn⟩ := hu g List.mem_cons_self
    exact ih hu' (face n (u ++ w) g ⟨hd.1,wordValid_append.mpr ⟨valid_of_positive hu',hd.2⟩⟩
      (by simpa using fun _ => hw) hg hn H)

open Submission.Lib.LeeMovieRank

noncomputable section

local instance (d : Diagram) : Fintype (Enhancement d) := Fintype.ofFinite _

def Square (d : Diagram) : Prop :=
  ∀ a z : Enhancement d, ∑ y : Enhancement d, coefficient y z * coefficient a y = 0

private theorem cannot_decrease {d : Diagram} {j : Crossing d} {x z : Enhancement d}
    (hx : x.1 j = true) (hz : z.1 j = false) : coefficient x z = 0 := by
  classical
  delta coefficient
  apply Finset.sum_eq_zero
  intro i _
  have hn : ¬cubeEdge i x.1 z.1 := by
    intro he
    by_cases hi : j = i
    · subst i
      simpa [hx] using he.1
    simpa [hx,hz] using he.2.2 j hi
  simp [hn]

/-- A signed cube with square-zero differential has a square-zero zero-face.
This transports the result through any entrywise identification of that face. -/
theorem square_zeroFace {d c : Diagram} (j : Crossing d)
    (e : {x : Enhancement d // x.1 j = false} ≃ Enhancement c)
    (h : ∀ x y, coefficient (e x) (e y) = coefficient x.val y.val)
    (hs : Square d) : Square c := by
  classical
  intro a z
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨z,rfl⟩ := e.surjective z
  let P (x : Enhancement d) := x.1 j = false
  rw [← e.sum_comp (fun x => coefficient x (e z) * coefficient (e a) x)]
  simp only [h]
  have H := hs a.val z.val
  rw [← Fintype.sum_subtype_add_sum_subtype P] at H
  have Hz (x : {y : Enhancement d // ¬ P y}) : coefficient x.val z.val = 0 :=
    cannot_decrease (Bool.eq_true_of_not_eq_false x.property) z.property
  simpa only [Hz,zero_mul,Finset.sum_const_zero,add_zero] using H

end
end Submission.Lib.LeeKnotCompletion
