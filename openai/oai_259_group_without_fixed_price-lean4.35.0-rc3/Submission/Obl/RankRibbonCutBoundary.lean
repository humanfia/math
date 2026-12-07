import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonCutBoundary.Algebra
import Submission.Obl.RankRibbonCutBoundary.Enumeration
import Submission.Obl.RankRibbonCutBoundary.SeamOrder
import Submission.Obl.RankCutSeamFirstReturn
set_option linter.unusedVariables false

/-!
# Cut words and conjugating seams

Spell each conjugator by a nonempty word and concatenate the conjugated inner
boundaries in reverse order after the outer boundary. Tagged occurrences provide
all boundary ports and the seam involution. The nested seams are noncrossing, and
their gluing has precisely the original boundaries as its first-return cycles.
-/

open Submission.Obl.RankRibbonCutBoundary

theorem Submission.RankRibbonCutBoundary : ∀ (n K : ℕ) (B : Option (Fin K) → List (Fin n × Bool)) (a : Fin K → FreeGroup (Fin n)), (∀ v, B v ≠ []) → (List.ofFn (fun i => a i * (FreeGroup.mk (B (some i)))⁻¹ * (a i)⁻¹)).prod = FreeGroup.mk (B none) → ∃ (W : List (Fin n × Bool)) (d : ℕ) (h : Option (Fin K) → ℕ) (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d)) (l : Fin d → Fin n × Bool) (ρ : Equiv.Perm (Fin d)) (e : Fin d ↪ Fin W.length) (τ : Equiv.Perm (Fin W.length)), FreeGroup.mk W = 1 ∧ (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧ (∀ v, (p v).map l = (B v).rotate (h v)) ∧ (∀ i, W.get (e i) = l i) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x : Fin W.length, τ x = x ↔ ∃ i : Fin d, e i = x) ∧ (∀ x, τ x ≠ x → W.get (τ x) = ((W.get x).1, !(W.get x).2)) ∧ (∀ i j : Fin W.length, ¬ (i < j ∧ j < τ i ∧ τ i < τ j)) ∧ (∀ i : Fin d, ∃ m : ℕ, 0 < m ∧ ((τ * finRotate W.length) ^ m) (e i) = e (ρ i) ∧ ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j : Fin d, e j = ((τ * finRotate W.length) ^ t) (e i)) := by
  classical
  intro n K B a hne heq
  obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (hne none)
  choose C hCne hCval using fun i => exists_nonempty_spelling z (a i)
  let b : Option (Fin K) → ℕ := fun v => (B v).length
  let c : Fin K → ℕ := fun i => (C i).length
  have hb : ∀ v, 0 < b v := fun v => List.length_pos_iff.mpr (hne v)
  have hc : ∀ i, 0 < c i := fun i => List.length_pos_iff.mpr (hCne i)
  obtain ⟨W, d, u, r, q, p, ρ, hW, horder, hports, hp, hρ, hget⟩ :=
    taggedPorts K b c (Fin n × Bool) (labels B C) hb
  change W = (tagList K b c).map (labels B C) at hW
  have hnull : FreeGroup.mk W = 1 := by
    rw [hW, tagList_map_labels]
    exact cutWord_null B C a hCval heq
  let l : Fin d → Fin n × Bool := fun i => labels B C (Sum.inl (r.symm i))
  let e : Fin d ↪ Fin W.length :=
    { toFun := fun i => u (Sum.inl (r.symm i))
      inj' := by
        intro i j hij
        exact r.symm.injective (Sum.inl.inj (u.injective hij)) }
  let τ : Equiv.Perm (Fin W.length) :=
    u.symm.trans ((@seamFlip_involutive K b c).toPerm.trans u)
  have htau : ∀ t : Tag K b c, τ (u t) = u (seamFlip t) := by
    intro t
    change u (seamFlip (u.symm (u t))) = u (seamFlip t)
    rw [u.symm_apply_apply]
  have hinv : ∀ x, τ (τ x) = x := by
    intro x
    obtain ⟨t, rfl⟩ := u.surjective x
    rw [htau, htau, seamFlip_involutive]
  have hfixed : ∀ x, τ x = x ↔ ∃ i : Fin d, e i = x := by
    intro x
    obtain ⟨t, rfl⟩ := u.surjective x
    constructor
    · intro h
      have hs : seamFlip t = t := u.injective ((htau t).symm.trans h)
      obtain ⟨z, rfl⟩ := (seamFlip_fixed t).mp hs
      refine ⟨r z, ?_⟩
      change u (Sum.inl (r.symm (r z))) = u (Sum.inl z)
      rw [r.symm_apply_apply]
    · rintro ⟨i, hi⟩
      have ht : t = Sum.inl (r.symm i) := (u.injective hi).symm
      rw [ht, htau]
      rfl
  have hreverse : ∀ x, τ x ≠ x →
      W.get (τ x) = ((W.get x).1, !(W.get x).2) := by
    intro x hx
    obtain ⟨t, rfl⟩ := u.surjective x
    rw [htau, hget, hget]
    apply labels_seamFlip B C t
    intro hs
    apply hx
    rw [htau, hs]
  have hnc := seam_noncrossing K b c W.length u τ horder htau
  have hreturns := Submission.RankCutSeamFirstReturn K b c hb hc
    W.length u τ horder htau
  refine ⟨W, d, fun _ => 0, q, p, l, ρ, e, τ,
    hnull, hports, ?_, ?_, hinv, hfixed, hreverse, hnc, ?_⟩
  · intro v
    simp only [List.rotate_zero]
    rw [hp, List.map_ofFn]
    calc
      _ = List.ofFn (B v).get := by
        apply congrArg List.ofFn
        funext j
        change labels B C (Sum.inl (r.symm (r ⟨v, j⟩))) = (B v).get j
        rw [r.symm_apply_apply]
        rfl
      _ = B v := List.ofFn_get (B v)
  · intro i
    exact hget (Sum.inl (r.symm i))
  · intro i
    obtain ⟨z, rfl⟩ := r.surjective i
    rcases z with ⟨v, j⟩
    obtain ⟨m, hm, hr, havoid⟩ := hreturns v j
    refine ⟨m, hm, ?_, ?_⟩
    · change ((τ * finRotate W.length) ^ m) (u (Sum.inl (r.symm (r ⟨v, j⟩)))) =
        u (Sum.inl (r.symm (ρ (r ⟨v, j⟩))))
      rw [hρ, r.symm_apply_apply, r.symm_apply_apply]
      exact hr
    · intro t ht htm hvisit
      obtain ⟨k, hk⟩ := hvisit
      apply havoid t ht htm
      refine ⟨(r.symm k).1, (r.symm k).2, ?_⟩
      change u (Sum.inl (r.symm k)) =
        ((τ * finRotate W.length) ^ t) (u (Sum.inl (r.symm (r ⟨v, j⟩)))) at hk
      rw [r.symm_apply_apply] at hk
      exact hk
