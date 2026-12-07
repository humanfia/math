import Submission.Obl.RankGraphPrivateSegment.Privacy

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core

 theorem private_of_certificate {v m v₁ m₁ : ℕ}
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
    (d : Letter (Fin m)) (I : Word (Fin m₁)) (a b : Fin v₁)
    (hI : I <:+: if d.2 then (arcs d.1).map (fun f => (f,true))
      else (arcs d.1).reverse.map (fun f => (f,false)))
    (hIne : I ≠ [])
    (hIw : Submission.Obl.RankGraphFoldReduction.isWalk s₁ t₁ I a b) :
    (I.map (fun d => d.1)).Nodup ∧
    (I.dropLast.map (fun d => if d.2 then t₁ d.1 else s₁ d.1)).Nodup ∧
    (∀ z ∈ I.dropLast.map (fun d => if d.2 then t₁ d.1 else s₁ d.1),
      z ≠ a ∧ z ≠ b ∧ z ≠ i p) ∧
    ∀ e, s₁ e ∈ I.dropLast.map (fun d => if d.2 then t₁ d.1 else s₁ d.1) ∨
      t₁ e ∈ I.dropLast.map (fun d => if d.2 then t₁ d.1 else s₁ d.1) →
      e ∈ I.map (fun d => d.1) := by
  let S := subdivision_of_partition hne hcert.1 hcert.2.1
    (fun e => (Submission.Obl.RankGraphFoldReduction.isWalk_iff_core ..).mp (hcert.2.2 e).1)
    (fun e => (hcert.2.2 e).2.1) (fun e => (hcert.2.2 e).2.2.1)
    (fun e => (hcert.2.2 e).2.2.2)
  have hI' : I <:+: orientedWord (fun e => positive (arcs e)) d := by
    have heq : orientedWord (fun e => positive (arcs e)) d =
        if d.2 then (arcs d.1).map (fun f => (f,true))
          else (arcs d.1).reverse.map (fun f => (f,false)) := by
      rcases d with ⟨e,c⟩
      cases c <;> simp [orientedWord, inverseWord, Function.comp_def,
        Submission.Obl.RankGraphFoldReduction.Core.flip, List.map_reverse]
    rw [heq]
    exact hI
  exact S.private_oriented p hI' hIne
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core ..).mp hIw)

end Submission.Obl.RankGraphPrivateSegment
