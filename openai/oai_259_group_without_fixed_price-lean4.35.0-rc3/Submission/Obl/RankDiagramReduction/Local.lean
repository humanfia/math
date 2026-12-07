import Submission.Obl.RankDiagramReduction.Ports

namespace Submission.Obl.RankDiagramReduction

variable {n N d : ℕ}

/-- Selected exterior letters form a literal sublist of the block spelling. -/
theorem port_letters_sublist {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) (P : List D) :
    List.Sublist (P.map l) (portWord l g P) := by
  induction P with
  | nil => simp
  | cons i P ih =>
    simpa only [List.map_cons, portWord_cons, List.singleton_append, List.cons_append, List.nil_append] using
      List.Sublist.cons_cons (l i) (ih.trans (List.sublist_append_right (g i) (portWord l g P)))

/-- A row with distinct columns has no repeated underlying generator, in either orientation. -/
theorem signedRow_fst_nodup (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (hc : Function.Injective (c t)) (b : Bool) :
    ((signedRow c t b).map Prod.fst).Nodup := by
  have hpos : ((rowWord c t).map Prod.fst).Nodup := by
    simpa only [rowWord, List.map_ofFn, Function.comp_def] using List.nodup_ofFn_ofInjective hc
  cases b
  · change ((rowWord c t).reverse.map (fun u => (u.1, !u.2))).map Prod.fst |>.Nodup
    simpa only [List.map_map, Function.comp_def, List.map_reverse] using List.nodup_reverse.mpr hpos
  · exact hpos

section Inner

variable {c : Fin n → Fin 100 → Fin n}
  {r : Fin N → Fin n} {s : Fin N → Bool} {h : Option (Fin N) → ℕ}
  {q : Fin d → Option (Fin N)} {p : Option (Fin N) → List (Fin d)}
  {l : Fin d → Fin n × Bool} {g : Fin d → List (Fin n × Bool)}
  {ρ α : Equiv.Perm (Fin d)}
  (hp : PortCycles q p ρ)
  (hrow : ∀ v, portWord l g (p (some v)) = (signedRow c (r v) (s v)).rotate (h (some v)))

include hp hrow

/-- A port on an inner disk names a generator from that disk's row. -/
theorem inner_letter_mem {v : Fin N} {i : Fin d} (hi : q i = some v) :
    (l i).1 ∈ Finset.univ.image (c (r v)) := by
  apply fst_mem_row_of_mem_signedRow c (r v) (s v)
  apply (List.mem_rotate (n := h (some v))).mp
  rw [← hrow v]
  exact letter_mem_portWord l g ((hp (some v)).2.2.2 i |>.mpr hi)

/-- On one injective row, distinct ports have distinct underlying generators. -/
theorem inner_port_injective {v : Fin N} (hc : Function.Injective (c (r v)))
    {i j : Fin d} (hi : q i = some v) (hj : q j = some v)
    (he : (l i).1 = (l j).1) : i = j := by
  have hnd : ((portWord l g (p (some v))).map Prod.fst).Nodup := by
    rw [hrow, List.map_rotate]
    exact List.nodup_rotate.mpr (signedRow_fst_nodup c (r v) hc (s v))
  have hsub := (port_letters_sublist l g (p (some v))).map Prod.fst
  have hports : ((p (some v)).map (fun i => (l i).1)).Nodup := by
    simpa only [List.map_map, Function.comp_def] using hnd.sublist hsub
  exact List.inj_on_of_nodup_map hports
    ((hp (some v)).2.2.2 i |>.mpr hi) ((hp (some v)).2.2.2 j |>.mpr hj) he

/-- Opposite signs prevent every loop at an inner disk. -/
theorem no_inner_loop
    (hal : ∀ i, l (α i) = ((l i).1, !(l i).2))
    (v : Fin N) (i : Fin d) (hi : q i = some v) : q (α i) ≠ some v := by
  intro hj
  have hs := congrArg Prod.snd (hal i)
  rw [inner_letter_sign hp hrow hj, inner_letter_sign hp hrow hi] at hs
  cases s v <;> simp_all

/-- Overlap of distinct rows permits at most one edge between their disks. -/
theorem different_row_edges_le_one
    (hal : ∀ i, l (α i) = ((l i).1, !(l i).2))
    {v w : Fin N} (hc : Function.Injective (c (r v)))
    (hov : ((Finset.univ.image (c (r v))) ∩ (Finset.univ.image (c (r w)))).card ≤ 1) :
    (Finset.univ.filter (fun i : Fin d => q i = some v ∧ q (α i) = some w)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiv, hiw⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hjv, hjw⟩ := (Finset.mem_filter.mp hj).2
  have hmem {i : Fin d} (hiv : q i = some v) (hiw : q (α i) = some w) :
      (l i).1 ∈ (Finset.univ.image (c (r v))) ∩ (Finset.univ.image (c (r w))) := by
    refine Finset.mem_inter.mpr ⟨inner_letter_mem hp hrow hiv, ?_⟩
    simpa only [hal, Prod.fst] using inner_letter_mem hp hrow hiw
  exact inner_port_injective hp hrow hc hiv hjv
    (Finset.card_le_one.mp hov (l i).1 (hmem hiv hiw) (l j).1 (hmem hjv hjw))

end Inner

end Submission.Obl.RankDiagramReduction
