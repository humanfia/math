import Submission.Obl.RankGraphSubdivision.Certificate

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α : Type} {v m : ℕ}

theorem Certificate.map {s t : Fin m → Fin v} {w : Fin m → List (α × Bool)}
    {H K : Graph α} {lH : H.E → α × Bool} {lK : K.E → α × Bool}
    {i : Fin v ↪ H.V} {arcs : Fin m → List H.E}
    (fv : H.V ↪ K.V) (fe : H.E ≃ K.E)
    (hs : ∀ e, K.s (fe e) = fv (H.s e))
    (ht : ∀ e, K.t (fe e) = fv (H.t e))
    (hl : ∀ e, lK (fe e) = lH e)
    (h : Certificate s t w H lH i arcs) :
    Certificate s t w K lK (i.trans fv) (fun e => (arcs e).map fe) := by
  have hflat : (List.ofFn (fun e => (arcs e).map fe)).flatten =
      ((List.ofFn arcs).flatten).map fe := by
    rw [List.map_flatten, List.map_ofFn]
    rfl
  have hint (e : Fin m) : (((arcs e).map fe).dropLast).map K.t =
      (((arcs e).dropLast).map H.t).map fv := by
    rw [← List.map_dropLast, List.map_map, List.map_map]
    congr 1
    funext a
    exact ht a
  refine ⟨?_, ?_, ?_⟩
  · rw [hflat]
    exact h.1.map fe.injective
  · intro e
    obtain ⟨e,rfl⟩ := fe.surjective e
    rw [hflat]
    exact List.mem_map.mpr ⟨e,h.2.1 e,rfl⟩
  · intro e
    have he := h.2.2 e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have htrace := trace_map (H := H) (K := K) fv fe hs ht he.1
      simpa only [List.map_map, Function.comp_def, Function.Embedding.trans_apply]
        using htrace
    · rw [List.map_map]
      calc
        (arcs e).map (lK ∘ fe) = (arcs e).map lH := by
          congr 1
          exact funext hl
        _ = w e := he.2.1
    · rw [hint]
      exact he.2.2.1.map fv.injective
    · rw [hint]
      intro z hz u hzu
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact he.2.2.2.1 a ha u (fv.injective hzu)
    · intro f hef z hz hzf
      rw [hint] at hz hzf
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      obtain ⟨b,hb,hab⟩ := List.mem_map.mp hzf
      have hab' : b = a := fv.injective hab
      subst b
      exact he.2.2.2.2 f hef a ha hb

end
end Submission.Obl.RankGraphSubdivision
