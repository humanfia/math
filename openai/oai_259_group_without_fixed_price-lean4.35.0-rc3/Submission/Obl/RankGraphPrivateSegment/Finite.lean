import Submission.Obl.RankGraphPrivateSegment.Continuation

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core

 theorem subdivision_of_partition {v m v₁ m₁ : ℕ}
    {s t : Fin m → Fin v} {s₁ t₁ : Fin m₁ → Fin v₁}
    {i : Fin v ↪ Fin v₁} {arcs : Fin m → List (Fin m₁)}
    (hne : ∀ e, arcs e ≠ [])
    (hn : (List.ofFn arcs).flatten.Nodup)
    (hc : ∀ f, f ∈ (List.ofFn arcs).flatten)
    (hw : ∀ e, Walk s₁ t₁ (positive (arcs e)) (i (s e)) (i (t e)))
    (hvn : ∀ e, ((arcs e).dropLast.map t₁).Nodup)
    (hvo : ∀ e z, z ∈ (arcs e).dropLast.map t₁ → ∀ u, z ≠ i u)
    (hvd : ∀ e f, e ≠ f → ∀ z ∈ (arcs e).dropLast.map t₁,
      z ∉ (arcs f).dropLast.map t₁) :
    Subdivision s₁ t₁ i arcs s t where
  nonempty := hne
  cover f := by
    obtain ⟨L,hL,hf⟩ := List.mem_flatten.mp (hc f)
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hL
    exact ⟨e,hf⟩
  edges_nodup e := (List.nodup_flatten.mp hn).1 _ (List.mem_ofFn.mpr ⟨e,rfl⟩)
  edges_disjoint e f hef z hz hz' := by
    have hp := List.pairwise_ofFn.mp (List.nodup_flatten.mp hn).2
    rcases lt_or_gt_of_ne hef with h | h
    · exact List.disjoint_left.mp (hp h) hz hz'
    · exact List.disjoint_left.mp (hp h) hz' hz
  walk := hw
  interior_nodup := hvn
  interior_old := hvo
  interior_disjoint := hvd

 theorem expansion_of_certificate {v m v₁ m₁ : ℕ}
    (s t : Fin m → Fin v) (s₁ t₁ : Fin m₁ → Fin v₁)
    (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)) (p : Fin v)
    (hne : ∀ e, arcs e ≠ [])
    (hcert : (List.ofFn arcs).flatten.Nodup ∧
      (∀ f, f ∈ (List.ofFn arcs).flatten) ∧
      ∀ e, Submission.Obl.RankGraphFoldReduction.isWalk s₁ t₁
        (positive (arcs e)) (i (s e)) (i (t e)) ∧
      ((arcs e).dropLast.map t₁).Nodup ∧
      (∀ z ∈ (arcs e).dropLast.map t₁, ∀ u, z ≠ i u) ∧
      ∀ f, e ≠ f → ∀ z ∈ (arcs e).dropLast.map t₁,
        z ∉ (arcs f).dropLast.map t₁)
    (P : Word (Fin m₁))
    (hw : Submission.Obl.RankGraphFoldReduction.isWalk s₁ t₁ P (i p) (i p))
    (hr : Reduced P) :
    ∃ C : Word (Fin m), P = (C.map (fun d => if d.2 then
      (arcs d.1).map (fun f => (f,true)) else
      (arcs d.1).reverse.map (fun f => (f,false)))).flatten := by
  let S := subdivision_of_partition hne hcert.1 hcert.2.1
    (fun e => (Submission.Obl.RankGraphFoldReduction.isWalk_iff_core ..).mp (hcert.2.2 e).1)
    (fun e => (hcert.2.2 e).2.1) (fun e => (hcert.2.2 e).2.2.1)
    (fun e => (hcert.2.2 e).2.2.2)
  obtain ⟨C,-,hC⟩ := S.decompose i.injective
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core ..).mp hw) hr
  refine ⟨C, ?_⟩
  rw [← hC]
  unfold readWalk
  congr 2
  funext d
  rcases d with ⟨e,c⟩
  cases c <;> simp [orientedWord, inverseWord, Function.comp_def,
    Submission.Obl.RankGraphFoldReduction.Core.flip, List.map_reverse]

end Submission.Obl.RankGraphPrivateSegment
