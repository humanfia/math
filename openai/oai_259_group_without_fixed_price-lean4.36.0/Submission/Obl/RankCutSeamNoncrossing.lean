import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.RankCutSeamNoncrossing`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankCutSeamNoncrossing`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankCutSeamNoncrossing/`
belong to this obligation.
-/

theorem Submission.RankCutSeamNoncrossing : ∀ (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) (N : ℕ) (u : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)) ≃ Fin N) (τ : Equiv.Perm (Fin N)), List.ofFn u.symm = (List.ofFn (fun j : Fin (b none) => (Sum.inl ⟨none, j⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ (List.finRange K).reverse.flatMap (fun i => List.ofFn (fun j : Fin (c i) => (Sum.inr ⟨i, (j, false)⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ List.ofFn (fun j : Fin (b (some i)) => (Sum.inl ⟨some i, j⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)))) ++ (List.ofFn (fun j : Fin (c i) => (Sum.inr ⟨i, (j, true)⟩ : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool))))).reverse)) → (∀ z : ((Σ v : Option (Fin K), Fin (b v)) ⊕ (Σ i : Fin K, Fin (c i) × Bool)), τ (u z) = u (match z with | Sum.inl t => Sum.inl t | Sum.inr t => Sum.inr ⟨t.1, (t.2.1, !t.2.2)⟩)) → ∀ i j : Fin N, ¬ (i < j ∧ j < τ i ∧ τ i < τ j) := by
  intro K b c N u τ hu hτ i j h
  let T := ((Σ v : Option (Fin K), Fin (b v)) ⊕
    (Σ v : Fin K, Fin (c v) × Bool))
  let side (v : Fin K) (k : Fin (c v)) (s : Bool) : T := Sum.inr ⟨v, (k, s)⟩
  let block (v : Fin K) : List T :=
    List.ofFn (fun k => side v k false) ++
    List.ofFn (fun k : Fin (b (some v)) => Sum.inl ⟨some v, k⟩) ++
    (List.ofFn (fun k => side v k true)).reverse
  have hword : (List.ofFn u.symm).Pairwise (fun x y => u x < u y) := by
    apply List.pairwise_ofFn.mpr
    intro a d had
    simpa only [Equiv.apply_symm_apply] using had
  rw [hu] at hword
  have htail : ((List.finRange K).reverse.flatMap block).Pairwise
      (fun x y => u x < u y) := (List.pairwise_append.mp hword).2.1
  obtain ⟨hwithin, hbetween⟩ := List.pairwise_flatMap.mp htail
  have hblock (v : Fin K) : (block v).Pairwise (fun x y => u x < u y) :=
    hwithin v (by simp)
  have hmem (v : Fin K) (k : Fin (c v)) (s : Bool) : side v k s ∈ block v := by
    cases s <;> simp [block, side]
  have hbefore (v : Fin K) (k l : Fin (c v)) :
      u (side v k false) < u (side v l true) := by
    exact (List.pairwise_append.mp (hblock v)).2.2 _
      (by simp [side]) _ (by simp [side])
  have hleft (v : Fin K) : StrictMono (fun k => u (side v k false)) := by
    intro k l hkl
    exact List.pairwise_ofFn.mp
      (List.pairwise_append.mp (List.pairwise_append.mp (hblock v)).1).1 hkl
  have hright (v : Fin K) : StrictAnti (fun k => u (side v k true)) := by
    exact List.pairwise_ofFn.mp (List.pairwise_reverse.mp
      (List.pairwise_append.mp (hblock v)).2.1)
  have hseparate : ∀ {v w : Fin K}, v < w →
      ∀ x ∈ block w, ∀ y ∈ block v, u x < u y := by
    intro v w hvw
    exact (List.pairwise_ofFn.mp (List.pairwise_reverse.mp hbetween)) hvw
  have hforward (a : T) (ha : u a < τ (u a)) :
      ∃ (v : Fin K) (k : Fin (c v)), a = side v k false := by
    rcases a with a | ⟨v, k, s⟩
    · simp only [hτ, lt_self_iff_false] at ha
    · cases s with
      | false => exact ⟨v, k, rfl⟩
      | true =>
        have hb := hbefore v k k
        have hc : u (side v k true) < u (side v k false) := by
          simpa only [hτ, Bool.not_true] using ha
        exact (lt_asymm hb hc).elim
  obtain ⟨a, rfl⟩ := u.surjective i
  obtain ⟨d, rfl⟩ := u.surjective j
  obtain ⟨v, k, rfl⟩ := hforward a (lt_trans h.1 h.2.1)
  obtain ⟨w, l, rfl⟩ := hforward d (lt_trans h.2.1 h.2.2)
  have hpair (v : Fin K) (k : Fin (c v)) :
      τ (u (side v k false)) = u (side v k true) := hτ _
  simp only [hpair] at h
  rcases lt_trichotomy v w with hvw | rfl | hwv
  · exact lt_asymm h.1
      (hseparate hvw _ (hmem w l false) _ (hmem v k false))
  · have hkl : k < l := (hleft v).lt_iff_lt.mp h.1
    exact lt_asymm h.2.2 (hright v hkl)
  · exact lt_asymm h.2.1
      (hseparate hwv _ (hmem v k true) _ (hmem w l false))
