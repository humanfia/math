import Submission.Obl.Piccirillo__braidReadingOfGridMove.Pair

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

def factorAt (G : Grid) (n c : ℕ) : Braid n :=
  if h : c < G.size.val then word n (G.columnWord ⟨c,h⟩) else 1

def block (G : Grid) (n s l : ℕ) : Braid n :=
  (List.ofFn fun i : Fin l => factorAt G n (s+i.val)).prod

theorem block_all (G : Grid) (n : ℕ) : block G n 0 G.size.val = (factors n G).prod := by
  simp [block,factors,factorAt]

theorem block_add (G : Grid) (n s l m : ℕ) :
    block G n s (l+m) = block G n s l * block G n (s+l) m := by
  unfold block
  rw [List.ofFn_add, List.prod_append]
  simp [Nat.add_assoc]

def avoids (G : Grid) (r : G.Slot) (s l : ℕ) :=
  ∀ c : G.Slot, s ≤ c.val → c.val < s+l → G.oRow c ≠ r ∧ G.xRow c ≠ r

theorem avoids_swap (G : Grid) (i j : G.Slot) (s l : ℕ) (h : avoids G i s l) :
    avoids (rowSwap G i j) j s l := by
  intro c hc hc'
  have he (x : G.Slot) (hn : x ≠ i) : Equiv.swap i j x ≠ j :=
    fun e => hn ((Equiv.swap i j).injective (e.trans (Equiv.swap_apply_left ..).symm))
  exact ⟨he _ (h c hc hc').1,he _ (h c hc hc').2⟩

theorem swap_mem_active (G : Grid) (i j : G.Slot) (s : ℕ) :
    j ∈ (rowSwap G i j).active s ↔ i ∈ G.active s := by
  erw [rowPerm_active]
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := Finset.mem_map.mp h
    have er : r = i := (Equiv.swap i j).injective (e.trans (Equiv.swap_apply_left ..).symm)
    exact er ▸ hr
  · intro h
    exact Finset.mem_map.mpr ⟨i,h,Equiv.swap_apply_left ..⟩

theorem constant_active (G : Grid) (r : G.Slot) (s l : ℕ) (he : s+l ≤ G.size.val)
    (h : avoids G r s l) : r ∈ G.active (s+l) ↔ r ∈ G.active s := by
  induction l with
  | zero => rfl
  | succ l ih =>
    let c : G.Slot := ⟨s+l,by omega⟩
    have ⟨ho,hx⟩ := h c (by apply Nat.le_add_right) (by dsimp [c]; omega)
    change r ∈ G.active (c.val+1) ↔ _
    rw [G.active_succ]
    simp only [Finset.mem_insert, Ne.symm hx, false_or, Finset.mem_erase]
    refine (and_iff_right (Ne.symm ho)).trans ?_
    apply ih (by omega)
    intro t a b
    exact h t a (by omega)

theorem block_transport (G : Grid) (i j : G.Slot) (k : ℕ) (hk : G.index = k+1)
    (adj : i.val+1 = j.val) (top : j.val+1 = G.size.val) (s l : ℕ) (he : s+l ≤ G.size.val)
    (h : avoids G j s l) :
    gauge G i j k s * block G (k+1) s l = block (rowSwap G i j) (k+1) s l * gauge G i j k (s+l) := by
  have step (t : Fin l) :
      gauge G i j k (s+t.val) * factorAt G (k+1) (s+t.val) =
        factorAt (rowSwap G i j) (k+1) (s+t.val) * gauge G i j k (s+(t.val+1)) := by
    have hh : s+t.val < G.size.val := by omega
    let c : G.Slot := ⟨s+t.val,hh⟩
    have ⟨ho,hx⟩ := h c (by dsimp [c]; omega) (by dsimp [c]; omega)
    simp only [factorAt, dite_eq_left hh, show (rowSwap G i j).size = G.size from rfl]
    exact top_swap_column G i j k hk adj top c ho hx
  exact product_transport (fun t : Fin l => factorAt G (k+1) (s+t.val))
    (fun t : Fin l => factorAt (rowSwap G i j) (k+1) (s+t.val)) (fun t => gauge G i j k (s+t)) step

theorem block_swap_transport (G : Grid) (i j : G.Slot) (k : ℕ) (hk : G.index = k+1)
    (adj : i.val+1 = j.val) (top : j.val+1 = G.size.val) (s l : ℕ) (he : s+l ≤ G.size.val)
    (h : avoids G i s l) :
    gauge G i j k s * block (rowSwap G i j) (k+1) s l = block G (k+1) s l * gauge G i j k (s+l) := by
  have eqn := block_transport (rowSwap G i j) i j k ((rowPerm_index ..).trans hk) adj top s l he
    (avoids_swap G i j s l h)
  simpa only [rowSwap_twice, gauge_swap] using eqn

theorem block_lift (G : Grid) (j : G.Slot) (top : j.val+1 = G.size.val)
    (k : ℕ) (hk : G.index = k+1) (s l : ℕ) (he : s+l ≤ G.size.val) (h : avoids G j s l)
    (act : j ∈ G.active s) : block G (k+1) s l = addStrand (block G k s l) := by
  unfold block
  rw [← List.prod_hom _ addStrand, List.map_ofFn]
  congr 2
  funext t
  have hh : s+t.val < G.size.val := by omega
  let c : G.Slot := ⟨s+t.val,hh⟩
  have hc : j ∈ G.active c.val := (constant_active G j s t.val (by omega) (by
    intro r h₁ h₂; exact h r h₁ (by omega))).mpr act
  have ho := (h c (Nat.le_add_right ..) (by dsimp [c]; omega)).1
  simp only [Function.comp_apply, factorAt, dite_eq_left hh]
  exact lift_column G j top k hk c (Finset.mem_erase.mpr ⟨Ne.symm ho,hc⟩)

theorem related_rotate_blocks (G : Grid) (n : ℕ+) (h : G.index = n.val)
    (u v : ℕ) (hu : u ≤ v) (hv : v ≤ G.size.val) :
    Related G.value ⟨n, block G n.val u (v-u) * (block G n.val v (G.size.val-v) * block G n.val 0 u)⟩ := by
  rw [grid_value _ n h, ← block_all]
  have e := block_add G n.val 0 u ((v-u)+(G.size.val-v))
  rw [show u+((v-u)+(G.size.val-v)) = G.size.val by omega, Nat.zero_add,
    block_add, Nat.add_sub_of_le hu] at e
  rw [e]
  apply related_conj
  apply isConj_iff.mpr
  exact ⟨(block G n.val 0 u)⁻¹,by group⟩

end Submission.Obl.Piccirillo__braidReadingOfGridMove
