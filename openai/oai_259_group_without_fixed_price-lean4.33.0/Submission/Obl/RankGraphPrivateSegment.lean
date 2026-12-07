import Mathlib
import ChallengeDeps
import Submission.Obl.RankGraphFoldReduction
import Submission.Obl.RankGraphPrivateSegment.Certificate
import Submission.Obl.RankGraphPrivateSegment.Finite
import Submission.Obl.RankGraphPrivateSegment.ArcSelection
import Submission.Obl.RankGraphPrivateSegment.Isolation

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Obl.RankGraphPrivateSegment

abbrev walk {v m : ℕ} (s t : Fin m → Fin v) (P : List (Fin m × Bool))
    (a b : Fin v) : Prop := (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(a, a)] ++ (P).map (fun d => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(b, b)]))

abbrev subdivision {v m v₁ m₁ : ℕ} (s t : Fin m → Fin v)
    (s₁ t₁ : Fin m₁ → Fin v₁) (i : Fin v ↪ Fin v₁)
    (arcs : Fin m → List (Fin m₁)) : Prop := (((List.ofFn arcs).flatten).Nodup ∧ (∀ e : Fin m₁, e ∈ (List.ofFn arcs).flatten) ∧ ∀ e : Fin m, (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(i (s e), i (s e))] ++ ((arcs e).map (fun f => (f, true))).map (fun d => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(i (t e), i (t e))])) ∧ (((arcs e).dropLast).map t₁).Nodup ∧ (∀ z ∈ ((arcs e).dropLast).map t₁, ∀ u : Fin v, z ≠ i u) ∧ ∀ f : Fin m, e ≠ f → ∀ z : Fin v₁, z ∈ ((arcs e).dropLast).map t₁ → z ∉ ((arcs f).dropLast).map t₁)

abbrev read {n m : ℕ} (l : Fin m → Fin n × Bool)
    (P : List (Fin m × Bool)) : List (Fin n × Bool) := (((P).map (fun d : Fin m × Bool => if d.2 then [(l) d.1] else ([(l) d.1].reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)

theorem walk_iff_core {v m : ℕ} (s t : Fin m → Fin v)
    (P : List (Fin m × Bool)) (a b : Fin v) :
    walk s t P a b ↔ Submission.Obl.RankGraphFoldReduction.Core.Walk s t P a b :=
  Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t P a b

theorem walk_append_iff {v m : ℕ} (s t : Fin m → Fin v)
    (P Q : List (Fin m × Bool)) (a b : Fin v) :
    walk s t (P ++ Q) a b ↔ ∃ c, walk s t P a c ∧ walk s t Q c b := by
  simp only [walk_iff_core]
  exact Submission.Obl.RankGraphFoldReduction.Core.walk_append_iff s t P Q a b

theorem walk_infix {v m : ℕ} {s t : Fin m → Fin v}
    {P T : List (Fin m × Bool)} {a b : Fin v}
    (hP : walk s t P a b) (hT : T <:+: P) :
    ∃ c d, walk s t T c d := by
  rcases hT with ⟨pre, post, rfl⟩
  obtain ⟨d, hpreT, _⟩ := (walk_append_iff s t (pre ++ T) post a b).mp hP
  obtain ⟨c, _, hT⟩ := (walk_append_iff s t pre T a d).mp hpreT
  exact ⟨c, d, hT⟩

end Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphPrivateSegment in
theorem Submission.RankGraphPrivateSegment : ∀ (n v m v₁ m₁ : ℕ) (s t : Fin m → Fin v) (w : Fin m → List (Fin n × Bool)) (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Fin n × Bool) (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)) (p : Fin v) (A : Finset (Fin n)), (∀ e : Fin m, w e ≠ []) → (((List.ofFn arcs).flatten).Nodup ∧ (∀ e : Fin m₁, e ∈ (List.ofFn arcs).flatten) ∧ ∀ e : Fin m, (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(i (s e), i (s e))] ++ ((arcs e).map (fun f : Fin m₁ => (f, true))).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(i (t e), i (t e))])) ∧ (arcs e).map l = w e ∧ ((((arcs e).dropLast).map t₁)).Nodup ∧ (∀ z ∈ (((arcs e).dropLast).map t₁), ∀ u : Fin v, z ≠ i u) ∧ ∀ f : Fin m, e ≠ f → ∀ z : Fin v₁, z ∈ (((arcs e).dropLast).map t₁) → z ∉ (((arcs f).dropLast).map t₁)) → (∀ e : Fin m, (((w e).map (fun d : Fin n × Bool => d.1)).toFinset \ A).card ≤ 30 → ((w e).map (fun d : Fin n × Bool => d.1)).toFinset ⊆ A) → ∀ P : List (Fin m₁ × Bool), (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(i p, i p)] ++ (P).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(i p, i p)])) → (List.IsChain (fun d e : Fin m₁ × Bool => d ≠ (e.1, !e.2)) (P)) → ((((((P).map (fun d : Fin m₁ × Bool => if d.2 then (fun e : Fin m₁ => [l e]) d.1 else (((fun e : Fin m₁ => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).filter (fun d : Fin n × Bool => decide (d.1 ∉ A))).length ≠ 1 ∧ ∀ pre Q post : List (Fin n × Bool), (((P).map (fun d : Fin m₁ × Bool => if d.2 then (fun e : Fin m₁ => [l e]) d.1 else (((fun e : Fin m₁ => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten) = pre ++ Q ++ post → 88 ≤ ((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A))).length → (((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A))).map (fun d : Fin n × Bool => d.1)).Nodup → (∀ d : Fin n × Bool, Q.head? = some d → d.1 ∉ A) → (∀ d : Fin n × Bool, Q.getLast? = some d → d.1 ∉ A) → ∃ (a b q₀ q₁ : Fin v₁) (R₁ I R₂ : List (Fin m₁ × Bool)), (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(q₀, q₀)] ++ (R₁).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(a, a)])) ∧ ((List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(a, a)] ++ (I).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(b, b)])) ∧ ((I).map (fun d : Fin m₁ × Bool => d.1)).Nodup ∧ ((((I).dropLast).map (fun d : Fin m₁ × Bool => if d.2 then t₁ d.1 else s₁ d.1))).Nodup ∧ (∀ z ∈ (((I).dropLast).map (fun d : Fin m₁ × Bool => if d.2 then t₁ d.1 else s₁ d.1)), z ≠ a ∧ z ≠ b ∧ z ≠ i p) ∧ ∀ e : Fin m₁, s₁ e ∈ (((I).dropLast).map (fun d : Fin m₁ × Bool => if d.2 then t₁ d.1 else s₁ d.1)) ∨ t₁ e ∈ (((I).dropLast).map (fun d : Fin m₁ × Bool => if d.2 then t₁ d.1 else s₁ d.1)) → e ∈ (I).map (fun d : Fin m₁ × Bool => d.1)) ∧ (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(b, b)] ++ (R₂).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(q₁, q₁)])) ∧ 31 ≤ I.length ∧ (∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map (fun e : Fin m₁ × Bool => e.1)) ∧ (((R₁ ++ I ++ R₂).map (fun d : Fin m₁ × Bool => if d.2 then (fun e : Fin m₁ => [l e]) d.1 else (((fun e : Fin m₁ => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten) = Q) := by
  intro n v m v₁ m₁ s t w s₁ t₁ l i arcs p A hw hcert hsat P hP hnb
  have hne (e : Fin m) : arcs e ≠ [] := by
    intro he
    apply hw e
    rw [← (hcert.2.2 e).2.1, he, List.map_nil]
  have hgraph : subdivision s t s₁ t₁ i arcs :=
    ⟨hcert.1, hcert.2.1, fun e => ⟨(hcert.2.2 e).1, (hcert.2.2 e).2.2⟩⟩
  have hsat' : ∀ e : Fin m,
      (((arcs e).map (fun f => (l f).1)).toFinset \ A).card ≤ 30 →
      ((arcs e).map (fun f => (l f).1)).toFinset ⊆ A := by
    intro e he
    have heq : (arcs e).map (fun f => (l f).1) = (w e).map (fun d => d.1) := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (fun d : Fin n × Bool => d.1)) (hcert.2.2 e).2.1
    rw [heq] at he ⊢
    exact hsat e he
  obtain ⟨C, hC⟩ := expansion_of_certificate
    s t s₁ t₁ i arcs p hne hgraph P hP hnb
  have hblocks := block_selection_of_saturation arcs l A hsat' C P hC
  refine ⟨hblocks.1, ?_⟩
  intro pre Q post hread hcount hnodup hhead hlast
  obtain ⟨R₁, I, R₂, d, hT, hreadT, hI, hlen, hendsI⟩ :=
    hblocks.2 pre Q post hread hcount
  obtain ⟨q₀, q₁, hTwalk⟩ := walk_infix hP hT
  obtain ⟨b, hR₁I, hR₂⟩ :=
    (walk_append_iff s₁ t₁ (R₁ ++ I) R₂ q₀ q₁).mp hTwalk
  obtain ⟨a, hR₁, hIwalk⟩ :=
    (walk_append_iff s₁ t₁ R₁ I q₀ b).mp hR₁I
  have hIne : I ≠ [] := by
    intro he
    simp [he] at hlen
  have hprivate := private_of_certificate
    s t s₁ t₁ i arcs p hne hgraph d I a b hI hIne hIwalk
  have hnodupT : (((read l (R₁ ++ I ++ R₂)).filter
      (fun d : Fin n × Bool => decide (d.1 ∉ A))).map (fun d => d.1)).Nodup := by
    rw [show read l (R₁ ++ I ++ R₂) = Q from hreadT]
    exact hnodup
  have hendsT :
      (∀ d : Fin n × Bool, (read l (R₁ ++ I ++ R₂)).head? = some d → d.1 ∉ A) ∧
      (∀ d : Fin n × Bool, (read l (R₁ ++ I ++ R₂)).getLast? = some d → d.1 ∉ A) := by
    rw [show read l (R₁ ++ I ++ R₂) = Q from hreadT]
    exact ⟨hhead, hlast⟩
  have havoid := isolation_of_certificate
    s₁ t₁ l A (i p) q₀ a b q₁ R₁ I R₂
    hR₁ hIwalk hR₂ hprivate hIne hnodupT hendsT hendsI
  exact ⟨a, b, q₀, q₁, R₁, I, R₂, hR₁, ⟨hIwalk, hprivate⟩,
    hR₂, hlen, havoid, hreadT⟩
