import Submission.Obl.RankGraphSubdivision.Construction

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α : Type} {v m : ℕ}

theorem ofFn_dropLast {β : Type} {N : ℕ} (f : Fin N → β) :
    (List.ofFn f).dropLast =
      List.ofFn (fun j : Fin (N - 1) => f ⟨j.val, by omega⟩) := by
  cases N with
  | zero => simp
  | succ N =>
    simp only [Nat.add_sub_cancel]
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.dropLast_concat]
    rfl

theorem arc_mem (w : Fin m → List (α × Bool)) (e : Fin m) (f : Edge w) :
    f ∈ arc w e ↔ f.1 = e := by
  simp only [arc, List.mem_ofFn]
  constructor
  · rintro ⟨j, h⟩
    exact (congrArg Sigma.fst h).symm
  · rcases f with ⟨f,j⟩
    intro h
    change f = e at h
    subst f
    exact ⟨j, rfl⟩

theorem arcs_partition (w : Fin m → List (α × Bool)) :
    ((List.ofFn (arc w)).flatten).Nodup ∧
      ∀ f : Edge w, f ∈ (List.ofFn (arc w)).flatten := by
  constructor
  · apply List.nodup_flatten.mpr
    constructor
    · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      intro e
      apply List.nodup_ofFn.mpr
      intro i j hij
      exact Sigma.mk.inj_iff.mp hij |>.2 |> eq_of_heq
    · apply List.pairwise_ofFn.mpr
      intro e f hef
      apply List.disjoint_left.mpr
      intro z hze hzf
      have he := (arc_mem w e z).mp hze
      have hf := (arc_mem w f z).mp hzf
      exact (ne_of_lt hef) (he.symm.trans hf)
  · intro f
    apply List.mem_flatten.mpr
    refine ⟨arc w f.1, ?_, (arc_mem w f.1 f).mpr rfl⟩
    exact List.mem_ofFn.mpr ⟨f.1, rfl⟩

theorem arc_interiors (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) (e : Fin m) :
    ((arc w e).dropLast).map (unitGraph s t w p).t =
      List.ofFn (fun j : Fin ((w e).length - 1) =>
        (Sum.inr ⟨e,j⟩ : Vertex v w)) := by
  rw [arc, ofFn_dropLast, List.map_ofFn]
  congr 1
  funext j
  exact node_interior s t w e j

theorem arc_interiors_nodup (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) (e : Fin m) :
    (((arc w e).dropLast).map (unitGraph s t w p).t).Nodup := by
  rw [arc_interiors]
  apply List.nodup_ofFn.mpr
  intro i j hij
  have h := Sum.inr.inj hij
  exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq

theorem arc_interiors_fresh (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) (e : Fin m)
    (z : Vertex v w) (hz : z ∈ ((arc w e).dropLast).map (unitGraph s t w p).t)
    (u : Fin v) : z ≠ Sum.inl u := by
  rw [arc_interiors] at hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  intro h
  cases h

theorem arc_interiors_disjoint (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) (e f : Fin m) (hef : e ≠ f)
    (z : Vertex v w) (hz : z ∈ ((arc w e).dropLast).map (unitGraph s t w p).t) :
    z ∉ ((arc w f).dropLast).map (unitGraph s t w p).t := by
  rw [arc_interiors] at hz ⊢
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  intro hf
  obtain ⟨j, hij⟩ := List.mem_ofFn.mp hf
  exact hef (congrArg Sigma.fst (Sum.inr.inj hij)).symm

end
end Submission.Obl.RankGraphSubdivision
