import Submission.Obl.RankMarkedCut.Tagged

namespace Submission.Obl.RankMarkedCut

variable {D X : Type*}

/-- A cyclic block spelling with `K` distinct ports contains a literal core
of `K-1` ports in `P` after discarding a tail with at most one marked letter. -/
theorem full_orbit_core_infix (E : X → Bool) (l : D → X) (g : D → List X)
    (hl : ∀ a, E (l a) = true) (hg : ∀ a, ∀ x ∈ g a, E x = false)
    (L : List D) (ρ : Equiv.Perm D) (hs : L.rotate 1 = L.map ρ)
    (hn : L.Nodup) (hL : 3 ≤ L.length)
    (P T : List X) (hW : blocks l g L ~r P ++ T)
    (ht : (T.filter E).length ≤ 1) :
    ∃ a ∈ L, core l g (orbit ρ a (L.length - 1)) <:+: P := by
  let lt := tagLetter l
  let gt := tagGap g
  let B := blocks lt gt L
  have hB : B.map Prod.fst ~r P ++ T := by simpa [B, lt, gt] using hW
  obtain ⟨Pt, Tt, hPt, hTt, hrot⟩ := lift_rotation_split Prod.fst B P T hB
  let Et : X × Option D → Bool := fun x => E x.1
  have ht' : (Tt.filter Et).length ≤ 1 := by
    have hh := congrArg (fun U : List X => (U.filter E).length) hTt
    simpa [List.filter_map, Et, Function.comp_def] using hh.le.trans ht
  have hne : ((Pt ++ Tt).filter Et) ≠ [] := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L (by intro hn; simp [hn] at hL)
    have hb : lt a ∈ B := by
      apply List.mem_flatMap.mpr
      exact ⟨a, ha, by simp [lt, blocks]⟩
    have hmark : lt a ∈ (Pt ++ Tt).filter Et :=
      List.mem_filter.mpr ⟨hrot.mem_iff.mp hb, hl a⟩
    intro hn
    rw [hn] at hmark
    simp at hmark
  let zt := ((Pt ++ Tt).filter Et).getLast hne
  have hlast : ((Pt ++ Tt).filter Et).getLast? = some zt :=
    List.getLast?_eq_some_getLast hne
  have hzt := List.mem_filter.mp (List.getLast_mem hne)
  obtain ⟨z, hz, htag⟩ := marked_mem_tagged_blocks E l g hg L
    (hrot.mem_iff.mpr hzt.1) hzt.2
  have ha : ρ z ∈ L := successor_mem L ρ hs hz
  have hmiss : z ∉ orbit ρ (ρ z) (L.length - 1) := by
    obtain ⟨j, hj, ho⟩ := orbit_eq_rotate L ρ hs hz
    have hn' : (orbit ρ z L.length).Nodup := ho ▸ (List.nodup_rotate.mpr hn)
    have heq : orbit ρ z L.length = z :: orbit ρ (ρ z) (L.length - 1) := by
      conv_lhs => rw [show L.length = (L.length - 1) + 1 by omega]
      exact orbit_succ ρ z (L.length - 1)
    rw [heq, List.nodup_cons] at hn'
    exact hn'.1
  let U := core lt gt (orbit ρ (ρ z) (L.length - 1))
  have hU₂ : 2 ≤ U.length := (by omega : 2 ≤ L.length - 1).trans
    (by simpa [U] using length_core lt gt (orbit ρ (ρ z) (L.length - 1)))
  have hmarked : ∀ a, Et (lt a) = true := hl
  have hcyc : ∃ j, U <:+: (Pt ++ Tt).rotate j := cyclic_infix_rotated hrot
    (core_orbit_cyclic lt gt L ρ hs ha (Nat.sub_le _ _))
  have hnot : zt ∉ U := by
    intro hm
    obtain ⟨a, ha, hta⟩ := marked_mem_tagged_core E l g hg _ hm hzt.2
    have hza : z = a := Option.some.inj (congrArg Prod.snd (htag.symm.trans hta))
    exact hmiss (hza ▸ ha)
  have hU : U <:+: Pt := by
    rcases marked_cyclic_infix_or_last_mem Et ht' hU₂
      (fun x hx => core_marked_head Et lt gt hmarked _ hx)
      (fun x hx => core_marked_last Et lt gt hmarked _ hx) hlast hcyc with hp | hm
    · exact hp
    · exact (hnot hm).elim
  refine ⟨ρ z, ha, ?_⟩
  simpa [U, lt, gt, hPt] using hU.map Prod.fst

end Submission.Obl.RankMarkedCut
