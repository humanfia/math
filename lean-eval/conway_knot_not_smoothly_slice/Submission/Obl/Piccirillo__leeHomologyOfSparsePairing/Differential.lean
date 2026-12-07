import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Accumulation
import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Neighbors

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee SparseLeePairing

variable {b : KnotBraid}

private theorem flip_mask (j : Crossing b) (s t : Resolution b) :
    Nat.ofBits s ^^^ 2 ^ j.val = Nat.ofBits t ↔
      t j = !s j ∧ ∀ k ≠ j, s k = t k := by
  let m := Nat.ofBits s ^^^ 2 ^ j.val
  have hm : m < 2 ^ b.word.length :=
    Nat.xor_lt_two_pow (Nat.ofBits_lt_two_pow s) (Nat.pow_lt_pow_right (by decide) j.isLt)
  have hj : bits b m j = !s j := by simp [bits, m, j.isLt]
  have hk (k : Crossing b) (h : k ≠ j) : bits b m k = s k := by
    have hn : j.val ≠ k.val := fun he => h (Fin.ext he.symm)
    simp [bits, m, hn, k.isLt]
  change m = Nat.ofBits t ↔ _
  constructor
  · intro he
    have h := congrArg (bits b) he
    rw [bits_ofBits] at h
    exact ⟨h ▸ hj, fun k hkj => (hk k hkj).symm.trans (congrFun h k)⟩
  · rintro ⟨he,ho⟩
    rw [← ofBits_bits m hm]
    congr 1
    funext k
    by_cases h : k = j
    · subst k; exact hj.trans he.symm
    · exact (hk k h).trans (ho k h)

private theorem edge_iff (j : Crossing b) (d : Bool) (s t : Resolution b) :
    (s j = d ∧ Nat.ofBits s ^^^ 2 ^ j.val = Nat.ofBits t) ↔
      if d then cubeEdge j t s else cubeEdge j s t := by
  rw [flip_mask]
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, cubeEdge] <;> grind

private theorem prefix_congr (j : Crossing b) (s t : Resolution b) (h : ∀ k ≠ j, s k = t k) :
    onesBefore (Nat.ofBits s) j.val = onesBefore (Nat.ofBits t) j.val := by
  rw [onesBefore_crossing, onesBefore_crossing]
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (Crossing b)) _)
  intro k
  change (k < j ∧ s k = true) ↔ (k < j ∧ t k = true)
  by_cases hk : k < j
  · rw [h k hk.ne]
  · simp [hk]

private theorem signed_rat (s : Resolution b) (j : Crossing b) (n : ℤ) :
    (signed (Nat.ofBits s) j.val n : ℚ) = (n : ℚ) * (-1) ^ onesBefore (Nat.ofBits s) j.val := by
  simp only [signed, beq_iff_eq, neg_one_pow_eq_ite, Nat.even_iff]
  split <;> simp [*]

private theorem sumAt_labels (m : ℕ) (ls : List (List Bool)) (n : ℤ) (k : Key)
    (hd : ls.Nodup) :
    sumAt (ls.map fun l => ((m,l),n)) k = if m = k.1 ∧ k.2 ∈ ls then n else 0 := by
  rcases k with ⟨m',l'⟩
  induction ls with
  | nil => simp [sumAt]
  | cons l ls ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
    change (if (m,l) = (m',l') then n else 0) + sumAt _ _ = _
    rw [ih hd]
    by_cases h : m = m' <;> by_cases e : l = l' <;> simp_all [eq_comm]

private def hasEdge (j : Crossing b) (d : Bool) (a z : Enhancement b) : Prop :=
  if d then cubeEdge j z.1 a.1 ∧ saddleLabels j z a else cubeEdge j a.1 z.1 ∧ saddleLabels j a z

open scoped Classical in
private theorem cross_sum {t : Layouts} (j : Crossing b) (d : Bool) (a z : Enhancement b) (n : ℤ)
    (hc : ∀ m ∈ masks b (key a).1, t.getD m default = layout b m) :
    sumAt (crossTerms t d (key a,n) j) (key z) =
      (if hasEdge j d a z then signed (key a).1 j.val n else 0) := by
  classical
  let m := Nat.ofBits a.1 ^^^ 2 ^ j.val
  have hs := hc _ List.mem_cons_self
  have ht := hc m (by simp [masks, m, key, j.isLt])
  let candidates := neighborLabels b j d (shape a.1) (layout b m) (labels a)
  have e : (a.1 j = d ∧ m = (key z).1 ∧ labels z ∈ candidates) ↔ hasEdge j d a z := by
    constructor
    · rintro ⟨hb,hm,hl⟩
      have he := (edge_iff j d a.1 z.1).mp ⟨hb,hm⟩
      dsimp only [candidates] at hl
      rw [hm, key, layout_eq_shape, mem_neighbors] at hl
      cases d <;> exact ⟨he,hl⟩
    · intro he
      have hed : if d then cubeEdge j z.1 a.1 else cubeEdge j a.1 z.1 := by
        cases d <;> exact he.1
      obtain ⟨hb,hm⟩ := (edge_iff j d a.1 z.1).mpr hed
      refine ⟨hb,hm,?_⟩
      dsimp only [candidates, m]
      rw [hm, layout_eq_shape, mem_neighbors]
      cases d <;> exact he.2
  rw [← e]
  unfold crossTerms
  simp only [key, Nat.testBit_ofBits_lt _ _ j.isLt, beq_iff_eq, key] at hs ⊢
  rw [hs, layout_eq_shape]
  by_cases hb : a.1 j = d
  · rw [ite_eq_left hb, sumAt_labels _ _ _ _ (neighbor_nodup ..)]
    simp only [hb, true_and]
    change (if m = _ ∧ _ ∈ neighborLabels b j d _ (t.getD m default) _ then _ else _) = _
    rw [ht]
  · simp [hb, sumAt]

private noncomputable def edgeEntry (j : Crossing b) (a z : Enhancement b) : ℚ := by
  classical
  exact if cubeEdge j a.1 z.1 ∧ saddleLabels j a z then
    (-1) ^ Nat.card {k : Crossing b // k < j ∧ a.1 k = true} else 0

private theorem cross_entry {t : Layouts} (j : Crossing b) (d : Bool) (a z : Enhancement b) (n : ℤ)
    (hc : ∀ m ∈ masks b (key a).1, t.getD m default = layout b m) :
    (sumAt (crossTerms t d (key a,n) j) (key z) : ℚ) =
      n * (if d then edgeEntry j z a else edgeEntry j a z) := by
  classical
  rw [cross_sum j d a z n hc]
  cases d <;> simp only [hasEdge, Bool.false_eq_true, ite_false, ite_true, edgeEntry]
  · split
    · simpa only [key, ← onesBefore_crossing] using signed_rat a.1 j n
    · simp
  · split
    · rename_i he
      rw [← onesBefore_crossing, ← prefix_congr j a.1 z.1 (fun k hk => (he.1.2.2 k hk).symm)]
      exact signed_rat a.1 j n
    · simp

theorem sumAt_flatMap {α : Type*} (f : α → Chain) (v : List α) (k : Key) :
    sumAt (v.flatMap f) k = (v.map fun x => sumAt (f x) k).sum := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [sumAt_append, ih]

/-- Each term's sparse updates give its full signed column, or its full
transposed column in the dual case. -/
theorem terms_coefficient {t : Layouts} (d : Bool) (a z : Enhancement b) (n : ℤ)
    (hc : ∀ m ∈ masks b (key a).1, t.getD m default = layout b m) :
    (sumAt (terms b t d (key a,n)) (key z) : ℚ) =
      n * (if d then coefficient z a else coefficient a z) := by
  rw [terms, sumAt_flatMap, ← Fin.sum_univ_def, Int.cast_sum]
  simp_rw [cross_entry _ d a z n hc]
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum, coefficient,
    edgeEntry]

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
