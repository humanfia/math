import Submission.Obl.Piccirillo__braidReadingOfGridMove.Blocks

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov
open Submission.Lib.InteriorStabilization (generator)

private theorem exchange_cut (k : ℕ) (hk : 0 < k) {M N U V : Braid (k+1)}
    (a b : Braid k) (ha : M = addStrand a) (hb : V = addStrand b)
    (e : generator (k+1) k * M = N * generator (k+1) k)
    (f : generator (k+1) k * V = U * generator (k+1) k) :
    Related ⟨⟨k+1,by omega⟩,M*U⟩ ⟨⟨k+1,by omega⟩,N*V⟩ := by
  let m : ℕ+ := ⟨k,hk⟩
  let x : Braid (k+1) := outsideCrossing m
  have xeq : generator (k+1) k = x := by simp [x,m,outsideCrossing,generator,hk]
  rw [xeq] at e f
  have hu : U = x * V * x⁻¹ := (mul_inv_eq_iff_eq_mul.mpr f).symm
  have hn : N = x * M * x⁻¹ := (mul_inv_eq_iff_eq_mul.mpr e).symm
  subst U
  subst N
  subst M
  subst V
  refine .trans _ ⟨⟨k+1,by omega⟩,addStrand a * x⁻¹ * addStrand b * x⟩ _ ?_ ?_
  · rw [← mul_assoc (addStrand a) (x * addStrand b), ← mul_assoc (addStrand a) x]
    exact .rel _ _ (BraidMove.exchange m a b)
  · apply related_conj
    apply isConj_iff.mpr
    refine ⟨x,?_⟩
    change x * (addStrand a * x⁻¹ * addStrand b * x) * x⁻¹ = x * addStrand a * x⁻¹ * addStrand b
    group

theorem top_swap_cut (G : Grid) (i j : G.Slot) (adj : i.val+1 = j.val)
    (top : j.val+1 = G.size.val) (u v : ℕ) (hu : u ≤ v) (hv : v ≤ G.size.val)
    (hP : avoids G i 0 u) (hM : avoids G j u (v-u)) (hS : avoids G i v (G.size.val-v)) :
    Related G.value (rowSwap G i j).value := by
  let H := rowSwap G i j
  let k := G.index-1
  have hG : G.index = k+1 := by dsimp [k]; have := G.index_pos; omega
  have hH : H.index = k+1 := (rowPerm_index G _).trans hG
  let n : ℕ+ := ⟨k+1,Nat.succ_pos _⟩
  let m := G.size.val
  let P (F : Grid) := block F (k+1) 0 u
  let M (F : Grid) := block F (k+1) u (v-u)
  let S (F : Grid) := block F (k+1) v (m-v)
  let d := gauge G i j k
  have sum₁ : u+(v-u) = v := Nat.add_sub_of_le hu
  have sum₂ : v+(m-v) = m := Nat.add_sub_of_le hv
  have ep : d 0 * P H = P G * d u := by
    simpa only [Nat.zero_add] using block_swap_transport G i j k hG adj top 0 u (by omega) hP
  have es : d v * S H = S G * d m := by
    simpa only [sum₂] using block_swap_transport G i j k hG adj top v (m-v) sum₂.le hS
  have em : d u * M G = M H * d v := by
    simpa only [sum₁] using block_transport G i j k hG adj top u (v-u) (sum₁.le.trans hv) hM
  have de : d m = d 0 := by simp [d,gauge,m,active_end]
  have wrap : d v * (S H * P H) = (S G * P G) * d u := by
    rw [← mul_assoc, es, de, mul_assoc, ep, mul_assoc]
  have iu : i ∈ G.active u ↔ i ∈ G.active 0 := by
    simpa only [Nat.zero_add] using constant_active G i 0 u (by omega) hP
  have iv : i ∈ G.active 0 ↔ i ∈ G.active v := by
    simpa only [sum₂,m,active_end] using constant_active G i v (m-v) sum₂.le hS
  have jv : j ∈ G.active v ↔ j ∈ G.active u := by
    simpa only [sum₁] using constant_active G j u (v-u) (sum₁.le.trans hv) hM
  have cycle : d v = d u := by simp [d,gauge,← iv,iu,jv]
  rw [cycle] at wrap em
  refine .trans _ _ _ (related_rotate_blocks G n hG u v hu hv) (.trans _ _ _ ?_
    (.symm _ _ (related_rotate_blocks H n hH u v hu hv)))
  change Related ⟨n,M G*(S G * P G)⟩ ⟨n,M H*(S H * P H)⟩
  by_cases h : i ∈ G.active u ∧ j ∈ G.active u
  · have dk : d u = generator (k+1) k := ite_eq_left h
    rw [dk] at wrap em
    have pos : 0 < k := by
      have hne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
      have hp := Finset.card_pos.mpr ⟨i,Finset.mem_erase.mpr ⟨hne,h.1⟩⟩
      rw [Finset.card_erase_of_mem h.2, G.active_card _ (by omega), hG] at hp
      omega
    apply exchange_cut k pos (block G k u (v-u)) (block H k v (m-v) * block H k 0 u) _ _ em wrap
    · exact block_lift G j top k hG u (v-u) (sum₁.le.trans hv) hM h.2
    · have h₁ := block_lift H j top k hH v (m-v) sum₂.le (avoids_swap G i j _ _ hS)
        ((swap_mem_active ..).mpr (iv.mp (iu.mp h.1)))
      have h₂ := block_lift H j top k hH 0 u (by change 0+u ≤ m; omega) (avoids_swap G i j _ _ hP)
        ((swap_mem_active ..).mpr (iu.mp h.1))
      exact (congrArg₂ (· * ·) h₁ h₂).trans (map_mul _ _ _).symm
  · have done : d u = 1 := ite_eq_right h
    rw [done,one_mul,mul_one] at em wrap
    rw [em,wrap]
    exact .refl _

private theorem avoids_iff (G : Grid) (r : G.Slot) (s l : ℕ) : avoids G r s l ↔
    ((G.oRow.symm r).val < s ∨ s+l ≤ (G.oRow.symm r).val) ∧
    ((G.xRow.symm r).val < s ∨ s+l ≤ (G.xRow.symm r).val) := by
  constructor
  · intro h
    constructor
    · by_contra! bad
      exact (h _ bad.1 bad.2).1 (G.oRow.apply_symm_apply r)
    · by_contra! bad
      exact (h _ bad.1 bad.2).2 (G.xRow.apply_symm_apply r)
  · intro ⟨ho,hx⟩ c hc he
    constructor
    · intro e; have := congrArg Fin.val (G.oRow.eq_symm_apply.mpr e); omega
    · intro e; have := congrArg Fin.val (G.xRow.eq_symm_apply.mpr e); omega

private def beyond (a b x : ℕ) := x < min a b ∨ max a b < x

private theorem inner_cut (G : Grid) (i j : G.Slot) (adj : i.val+1 = j.val)
    (top : j.val+1 = G.size.val)
    (h₁ : beyond (G.xRow.symm i).val (G.oRow.symm i).val (G.xRow.symm j).val)
    (h₂ : beyond (G.xRow.symm i).val (G.oRow.symm i).val (G.oRow.symm j).val) :
    Related G.value (rowSwap G i j).value := by
  apply top_swap_cut G i j adj top (min (G.xRow.symm i).val (G.oRow.symm i).val)
    (max (G.xRow.symm i).val (G.oRow.symm i).val + 1)
  all_goals try apply (avoids_iff ..).mpr
  all_goals unfold beyond at h₁ h₂; omega

theorem top_swap_related (G : Grid) (i j : G.Slot) (adj : i.val+1 = j.val)
    (top : j.val+1 = G.size.val) (ord : noninterleaved (G.xRow.symm i).val (G.oRow.symm i).val
    (G.xRow.symm j).val (G.oRow.symm j).val) : Related G.value (rowSwap G i j).value := by
  let a := (G.xRow.symm i).val
  let b := (G.oRow.symm i).val
  let c := (G.xRow.symm j).val
  let d := (G.oRow.symm j).val
  have sides : (beyond a b c ∧ beyond a b d) ∨ (beyond c d a ∧ beyond c d b) := by
    change noninterleaved a b c d at ord
    unfold noninterleaved at ord
    unfold beyond
    omega
  rcases sides with ⟨fx,fo⟩ | ⟨fx,fo⟩
  · exact inner_cut G i j adj top fx fo
  · let H := rowSwap G i j
    have xi : H.xRow.symm i = G.xRow.symm j := congrArg G.xRow.symm (Equiv.swap_apply_left ..)
    have oi : H.oRow.symm i = G.oRow.symm j := congrArg G.oRow.symm (Equiv.swap_apply_left ..)
    have xj : H.xRow.symm j = G.xRow.symm i := congrArg G.xRow.symm (Equiv.swap_apply_right ..)
    have oj : H.oRow.symm j = G.oRow.symm i := congrArg G.oRow.symm (Equiv.swap_apply_right ..)
    have e := inner_cut H i j adj top (by rw [xi,oi,xj]; exact fx) (by rw [xi,oi,oj]; exact fo)
    change Related (rowSwap G i j).value (rowSwap (rowSwap G i j) i j).value at e
    rw [rowSwap_twice] at e
    exact .symm _ _ e

end Submission.Obl.Piccirillo__braidReadingOfGridMove
