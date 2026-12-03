import Submission.Obl.RankRibbonCyclicExtraction.FilteredPorts
import Submission.Lib.RankWordMatching.CyclicPositions

set_option linter.unusedSectionVars false

namespace Submission.Obl.RankCutSeamFirstReturn

open Submission.Obl.RankBigonMatching
open Submission.Obl.RankRibbonCyclicExtraction

variable {D I : Type*} [DecidableEq D]

theorem cycle_chain {σ : Equiv.Perm D} {P : List D} (h : PortCycle σ P) :
    P.IsChain (fun x y => σ x = y) := by
  apply List.isChain_iff_getElem.mpr
  intro j hj
  simpa only [pow_one, Nat.mod_eq_of_lt hj] using h.pow_getElem 1 j (by omega)

theorem cycle_close {σ : Equiv.Perm D} {P : List D} (h : PortCycle σ P)
    (hn : P ≠ []) : σ (P.getLast hn) = P.head hn := by
  have hl := h.positive
  have hj : P.length - 1 < P.length := by omega
  have he : P.length - 1 + 1 = P.length := by omega
  simpa only [pow_one, he, Nat.mod_self, List.getLast_eq_getElem,
    List.head_eq_getElem] using h.pow_getElem 1 (P.length - 1) hj

/-- Consecutive transition equations and the closing equation certify a cyclic
list, including a singleton list. -/
theorem cycle_of_chain {σ : Equiv.Perm D} {P : List D}
    (hn : P.Nodup) (hp : P ≠ [])
    (hc : P.IsChain (fun x y => σ x = y))
    (he : σ (P.getLast hp) = P.head hp) : PortCycle σ P := by
  have hpos := List.length_pos_iff.mpr hp
  refine ⟨hn, hpos, ?_⟩
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.length_rotate] at hj
    simp only [List.getElem_rotate, List.getElem_map]
    by_cases hs : j + 1 < P.length
    · simp only [Nat.mod_eq_of_lt hs]
      exact (List.isChain_iff_getElem.mp hc j hs).symm
    · have hjlast : j = P.length - 1 := by omega
      have heq : j + 1 = P.length := by omega
      simp only [heq, Nat.mod_self]
      simpa only [List.getLast_eq_getElem, List.head_eq_getElem, ← hjlast] using he.symm

/-- If the retained positions form a prefix of a cycle, their first returns
follow the cyclic permutation of that prefix. -/
theorem firstReturn_prefix (σ : Equiv.Perm D) (P G : List D)
    (h : PortCycle σ (P ++ G)) (hp : P ≠ [])
    (mark : D → Bool) (hg : ∀ a ∈ G, mark a = false)
    {a : D} (ha : a ∈ P) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = P.formPerm a ∧
      ∀ t : ℕ, 0 < t → t < m → mark ((σ ^ t) a) = false := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hn : P.Nodup := h.nodup.of_append_left
  have hpos := List.length_pos_iff.mpr hp
  have hfull : j < (P ++ G).length := by simp; omega
  have hget : (P ++ G)[j] = P[j] := List.getElem_append_left hj
  rw [List.formPerm_apply_getElem P hn j hj]
  by_cases hs : j + 1 < P.length
  · refine ⟨1, by omega, ?_, by intro t ht hlt; omega⟩
    have hsfull : j + 1 < (P ++ G).length := by simp; omega
    have hstep := h.pow_getElem 1 j hfull
    simp only [hget, Nat.mod_eq_of_lt hsfull, List.getElem_append_left hs] at hstep
    simpa only [Nat.mod_eq_of_lt hs] using hstep
  · have hlast : j + 1 = P.length := by omega
    have hlen : j + (G.length + 1) = (P ++ G).length := by simp; omega
    refine ⟨G.length + 1, by omega, ?_, ?_⟩
    · have hstep := h.pow_getElem (G.length + 1) j hfull
      simp only [hget, hlen, Nat.mod_self, List.getElem_append_left hpos] at hstep
      simpa only [hlast, Nat.mod_self] using hstep
    · intro t ht hlt
      have hlo : P.length ≤ j + t := by omega
      have hhi : j + t < (P ++ G).length := by simp; omega
      have hstep := h.pow_getElem t j hfull
      simp only [hget, Nat.mod_eq_of_lt hhi, List.getElem_append_right hlo] at hstep
      rw [hstep]
      exact hg _ (List.getElem_mem _)

/-- The head and tail of a nonempty concatenation of nonempty chunks. -/
theorem flatMap_nonempty (L : List I) (c : I → List D)
    (hc : ∀ i, c i ≠ []) (hL : L ≠ []) : L.flatMap c ≠ [] := by
  intro h
  cases L with
  | nil => exact hL rfl
  | cons i L => exact hc i ((List.flatMap_eq_nil_iff.mp h) i (by simp))

theorem head_flatMap (L : List I) (c : I → List D)
    (hc : ∀ i, c i ≠ []) (hL : L ≠ []) :
    (L.flatMap c).head (flatMap_nonempty L c hc hL) =
      (c (L.head hL)).head (hc _) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons i L => simpa only [List.flatMap_cons, List.head_cons] using
      (List.head_append_left (l₁ := c i) (l₂ := L.flatMap c) (hc i))

theorem last_flatMap (L : List I) (c : I → List D)
    (hc : ∀ i, c i ≠ []) (hL : L ≠ []) :
    (L.flatMap c).getLast (flatMap_nonempty L c hc hL) =
      (c (L.getLast hL)).getLast (hc _) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons i L ih =>
    by_cases he : L = []
    · subst L
      simp
    · simpa only [List.flatMap_cons,
        List.getLast_append_right (flatMap_nonempty L c hc he),
        List.getLast_cons he] using ih he

/-- Cutting each chunk's head to its last position compresses the original
cycle to the last positions of the chunks. -/
theorem compress_cycle (σ τ : Equiv.Perm D) (L : List I) (c : I → List D)
    (hc : ∀ i, c i ≠ []) (hL : L ≠ [])
    (hσ : PortCycle σ (L.flatMap c))
    (hτ : ∀ i, τ ((c i).head (hc i)) = (c i).getLast (hc i))
    (hn : (L.map (fun i => (c i).getLast (hc i))).Nodup) :
    PortCycle (τ * σ) (L.map (fun i => (c i).getLast (hc i))) := by
  have hnil : [] ∉ L.map c := by
    simp only [List.mem_map]
    rintro ⟨i, hi, he⟩
    exact hc i he
  have hchain := (List.isChain_flatten hnil).mp (cycle_chain hσ)
  have hsteps : L.IsChain (fun i j =>
      σ ((c i).getLast (hc i)) = (c j).head (hc j)) := by
    rw [List.isChain_map] at hchain
    exact hchain.2.imp (by
      intro i j hij
      exact hij _ (by simp [List.getLast?_eq_some_getLast, hc i]) _
        (by simp [List.head?_eq_some_head, hc j]))
  refine cycle_of_chain hn (by simpa using hL) ?_ ?_
  · rw [List.isChain_map]
    exact hsteps.imp (by intro i j hij; simp only [Equiv.Perm.mul_apply, hij, hτ])
  · simp only [List.getLast_map, List.head_map, Equiv.Perm.mul_apply]
    have he := cycle_close hσ (flatMap_nonempty L c hc hL)
    rw [last_flatMap L c hc hL, head_flatMap L c hc hL] at he
    rw [he, hτ]

/-- The last positions are an order-preserving sublist of the expanded chunks. -/
theorem lasts_sublist (L : List I) (c : I → List D) (hc : ∀ i, c i ≠ []) :
    (L.map (fun i => (c i).getLast (hc i))).Sublist (L.flatMap c) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    exact (List.singleton_sublist.mpr (List.getLast_mem (hc i))).append ih

/-- The uncut outer boundary and the final dart of each spoke form one cycle. -/
theorem outer_cycle (σ τ : Equiv.Perm D) (P : List D) (L : List I)
    (c : I → List D) (hc : ∀ i, c i ≠ []) (hp : P ≠ [])
    (hσ : PortCycle σ (P ++ L.flatMap c))
    (hfix : ∀ a ∈ P, τ a = a)
    (hτ : ∀ i, τ ((c i).head (hc i)) = (c i).getLast (hc i)) :
    PortCycle (τ * σ) (P ++ L.map (fun i => (c i).getLast (hc i))) := by
  let chunks : D ⊕ I → List D := Sum.elim (fun a => [a]) c
  have hchunks : ∀ i, chunks i ≠ [] := by intro i; cases i <;> simp [chunks, hc]
  let index := P.map Sum.inl ++ L.map Sum.inr
  have he : index.flatMap chunks = P ++ L.flatMap c := by
    simp [index, chunks, List.flatMap_map, Function.comp_def]
  have ht : index.map (fun i => (chunks i).getLast (hchunks i)) =
      P ++ L.map (fun i => (c i).getLast (hc i)) := by
    simp [index, chunks, List.map_map, Function.comp_def]
  have hne : index ≠ [] := by simp [index, hp]
  have hcycle : PortCycle σ (index.flatMap chunks) := he.symm ▸ hσ
  have hhead : ∀ i ∈ index,
      τ ((chunks i).head (hchunks i)) = (chunks i).getLast (hchunks i) := by
    intro i hi
    cases i with
    | inl a =>
      have ha : a ∈ P := by simpa [index] using hi
      simpa [chunks] using hfix a ha
    | inr i => simpa [chunks] using hτ i
  -- The compression theorem uses all chunk indices. Restrict them to this list.
  have hall : ∀ i : {i // i ∈ index}, chunks i.val ≠ [] := fun i => hchunks i.val
  have he' : index.attach.flatMap (fun i => chunks i.val) = index.flatMap chunks := by
    rw [← List.flatMap_map, List.attach_map_subtype_val]
  have hσ' : PortCycle σ (index.attach.flatMap (fun i => chunks i.val)) := he'.symm ▸ hcycle
  have hn := hσ'.nodup.sublist (lasts_sublist index.attach (fun i => chunks i.val) hall)
  have hr := compress_cycle σ τ index.attach (fun i => chunks i.val) hall
    (by simpa using hne) hσ' (fun i => hhead i.val i.property) hn
  change PortCycle (τ * σ) (index.attach.map
    (fun i => (fun k => (chunks k).getLast (hchunks k)) i.val)) at hr
  have ht' : index.attach.map (fun i => (fun k => (chunks k).getLast (hchunks k)) i.val) =
      index.map (fun k => (chunks k).getLast (hchunks k)) := by
    exact List.attach_map_val (l := index)
      (f := fun k => (chunks k).getLast (hchunks k))
  rw [ht', ht] at hr
  exact hr

/-- Gluing the two ends of a consecutive span closes its inner boundary. -/
theorem inner_cycle (σ τ : Equiv.Perm D) (a b : D) (P : List D)
    (hn : (a :: P).Nodup)
    (hchain : (a :: P ++ [b]).IsChain (fun x y => σ x = y))
    (hfix : ∀ x ∈ P, τ x = x) (hτ : τ b = a) :
    PortCycle (τ * σ) (P ++ [a]) := by
  have hc : (a :: P).IsChain (fun x y => (τ * σ) x = y) := by
    apply List.IsChain.imp_of_mem_tail_imp (p := hchain.left_of_append)
    intro x y hx hy hxy
    simpa only [List.tail_cons, Equiv.Perm.mul_apply, hxy] using hfix y hy
  have he := hchain.rel_getLast_head_of_append (by simp : a :: P ≠ []) (by simp : [b] ≠ [])
  have hclosed : (τ * σ) ((a :: P).getLast (by simp)) = (a :: P).head (by simp) := by
    simpa only [Equiv.Perm.mul_apply, List.head_cons, he] using hτ
  have hh := cycle_of_chain hn (by simp) hc hclosed
  simpa only [List.rotate_cons_succ, List.rotate_zero] using hh.rotate 1

/-- Finite enumeration transports the standard cycle to the listed darts. -/
theorem ofFn_cycle {n : ℕ} (f : Fin n → D) (hf : Function.Injective f) (hn : 0 < n)
    (σ : Equiv.Perm D) (hσ : ∀ j, σ (f j) = f (finRotate n j)) :
    PortCycle σ (List.ofFn f) := by
  refine ⟨List.nodup_ofFn.mpr hf, by simpa, ?_⟩
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.length_rotate, List.length_ofFn] at hj
    simp only [List.getElem_rotate, List.getElem_map, List.getElem_ofFn]
    rw [hσ]
    congr 1
    apply Fin.ext
    simpa only [pow_one, List.length_ofFn] using
      (Submission.Lib.RankWordMatching.finRotate_pow_val (⟨j, hj⟩ : Fin n) 1).symm

/-- The cyclic permutation of an injective finite enumeration advances its
finite index by one. -/
theorem formPerm_ofFn_apply {n : ℕ} (f : Fin n → D) (hf : Function.Injective f)
    (j : Fin n) :
    (List.ofFn f).formPerm (f j) = f (finRotate n j) := by
  have hj : j.val < (List.ofFn f).length := by simpa using j.isLt
  have he := List.formPerm_apply_getElem (List.ofFn f) (List.nodup_ofFn.mpr hf) j.val hj
  simp only [List.getElem_ofFn] at he
  calc
    (List.ofFn f).formPerm (f j) = f ⟨(j.val + 1) % n, Nat.mod_lt _ j.pos⟩ := by
      simpa only [List.length_ofFn] using he
    _ = f (finRotate n j) := by
      congr 1
      apply Fin.ext
      simpa only [pow_one] using
        (Submission.Lib.RankWordMatching.finRotate_pow_val j 1).symm

end Submission.Obl.RankCutSeamFirstReturn
