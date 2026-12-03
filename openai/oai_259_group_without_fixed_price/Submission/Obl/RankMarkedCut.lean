import Mathlib
import ChallengeDeps
import Submission.Obl.RankMarkedCut.RowPorts
import Submission.Obl.RankMarkedCut.FullCut
import Submission.Obl.RankMarkedCut.Extraction
import Submission.Obl.RankMarkedCut.CoreValues
import Submission.Obl.RankMarkedCut.Rebase
set_option linter.unusedVariables false

/-!
# `Submission.RankMarkedCut`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankMarkedCut`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankMarkedCut/`
belong to this obligation.
-/

open Submission.Obl.RankMarkedCut Submission.Obl.RankMinimalGraph
  Submission.Obl.RankLinearSegment in
theorem Submission.RankMarkedCut : ∀ (n:ℕ) (c:Fin n → Fin 100 → Fin n) (A:Finset (Fin n)) (G:Type) (_:Group G) (x:Fin n → G) (P tail:List (Fin n × Bool)) (N d:ℕ) (r:Fin N → Fin n) (s:Fin N → Bool) (h:Option (Fin N) → ℕ) (q:Fin d → Option (Fin N)) (p:Option (Fin N) → List (Fin d)) (l:Fin d → Fin n × Bool) (g:Fin d → List (Fin n × Bool)) (ρ:Equiv.Perm (Fin d)),(fun (V:List (Fin n × Bool) → G) => (fun (R:Fin n → List (Fin n × Bool)) => (fun (S:Fin n → Bool → List (Fin n × Bool)) => (fun (B:Option (Fin N) → List (Fin n × Bool)) => (fun (M:Fin N → Fin d → Fin d → ℕ → Prop) => (∀ t,V (R t) = 1) → (∀ t:Fin n,¬ (Finset.univ.image (c t)) ⊆ A → Function.Injective (c t) ∧ 91 ≤ ((Finset.univ.image (c t)) \ A).card) → ((∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) ∧ (∀ i,(l i).1 ∉ A ∧ ∀ u ∈ g i,u.1 ∈ A) ∧ (∀ v,¬ (Finset.univ.image (c (r v))) ⊆ A) ∧ B none = (P ++ tail).rotate (h none) ∧ ∀ v,B (some v) = (S (r v) (s v)).rotate (h (some v))) → ((∃ (v:Fin N) (a b:Fin d),q a = none ∧ q b = some v ∧ (p none).length = (p (some v)).length ∧ ∀ j:ℕ,j < (p none).length → l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1,!(l ((ρ⁻¹ ^ j) b)).2) ∧ V (g ((ρ ^ j) a)) = (V (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹) ∨ ∃ (v w:Fin N) (a b a₂ b₂:Fin d) (k l:ℕ),v ≠ w ∧ M v a b k ∧ M w a₂ b₂ l ∧ ∀ i j:ℕ,i < k → j < l → (ρ ^ i) a ≠ (ρ ^ j) a₂) → (tail.filter (fun u => decide (u.1 ∉ A))).length ≤ 1 → (∃ u₀ Q u₁ z:List (Fin n × Bool),P = u₀ ++ Q ++ u₁ ∧ 88 ≤ (Q.filter (fun u => decide (u.1 ∉ A))).length ∧ ((Q.filter (fun u => decide (u.1 ∉ A))).map (fun u => u.1)).Nodup ∧ (∀ u,Q.head? = some u → u.1 ∉ A) ∧ (∀ u,Q.getLast? = some u → u.1 ∉ A) ∧ 1 ≤ z.length ∧ z.length ≤ 12 ∧ V z = V Q)) (fun v a b k => q a = none ∧ q b = some v ∧ 0 < k ∧ k ≤ (p none).length ∧ k ≤ (p (some v)).length ∧ (p (some v)).length ≤ k + 3 ∧ (∀ j:ℕ,j < k → l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1,!(l ((ρ⁻¹ ^ j) b)).2)) ∧ ∀ j:ℕ,j + 1 < k → V (g ((ρ ^ j) a)) = (V (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹)) (fun v => (p v).flatMap (fun i => [l i] ++ g i))) (fun t b => (if b then R t else (R t).reverse.map (fun u => (u.1,!u.2))))) (fun t => (List.ofFn (fun i:Fin 100 => (c t i,true))))) (fun Z => (Z.map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod) := by
  intro n c A G inst x P tail N d r s h q p l g ρ hrel hrows hdata hmatching htail
  change ∀ t, wordValue x (row (c t)) = 1 at hrel
  rcases hdata with ⟨hp, hlabels, hmixed, houter, hinner⟩
  change blocks l g (p none) = (P ++ tail).rotate (h none) at houter
  change ∀ v, blocks l g (p (some v)) = (signedRow (c (r v)) (s v)).rotate (h (some v)) at hinner
  change Segment x A P
  let E : Fin n × Bool → Bool := fun u => decide (u.1 ∉ A)
  have hl : ∀ i, E (l i) = true := by intro i; simpa [E] using (hlabels i).1
  have hg : ∀ i, ∀ u ∈ g i, E u = false := by
    intro i u hu
    simp [E, (hlabels i).2 u hu]
  have houterRot : blocks l g (p none) ~r P ++ tail := by
    rw [houter]
    exact List.IsRotated.forall _ _
  have hfacts : ∀ v, 91 ≤ (p (some v)).length ∧
      (blocks l g (p (some v))).length = 100 ∧
      wordValue x (blocks l g (p (some v))) = 1 ∧
      ((blocks l g (p (some v))).map Prod.fst).Nodup := by
    intro v
    apply row_port_facts x A (c (r v)) (s v) l g (p (some v))
      (fun i => (hlabels i).1) (fun i => (hlabels i).2)
    · rw [hinner v]
      exact List.IsRotated.forall _ _
    · exact (hrows (r v) (hmixed v)).1
    · exact (hrows (r v) (hmixed v)).2
    · exact hrel (r v)
  have hgood : ∀ (v : Fin N) (a b : Fin d) (k : ℕ), q b = some v →
      k ≤ (p (some v)).length → 88 ≤ k →
      (∀ j < k, l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2)) →
      (∀ j, j + 1 < k → wordValue x (g ((ρ ^ j) a)) =
        (wordValue x (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹) →
      Segment x A (core l g (orbit ρ a k)) := by
    intro v a b k hqb hk hk88 hll hgg
    let R := blocks l g (p (some v))
    let l' : Fin d → Fin n × Bool := fun i => ((l i).1, !(l i).2)
    let g' : Fin d → List (Fin n × Bool) := fun i => inverseWord (g (ρ⁻¹ i))
    let T := core l' g' (orbit ρ⁻¹ b k)
    have hl' : ∀ i, E (l' i) = true := hl
    have hg' : ∀ i, ∀ u ∈ g' i, E u = false := by
      intro i u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact hg _ w (List.mem_reverse.mp hw)
    have hcount : 88 ≤ ((core l g (orbit ρ a k)).filter E).length := by
      rw [filter_core E l g _ (fun i _ => hl i) (fun i _ => hg i)]
      simpa using hk88
    have hletters : ((core l g (orbit ρ a k)).filter E) = T.filter E := by
      rw [filter_core E l g _ (fun i _ => hl i) (fun i _ => hg i)]
      rw [filter_core E l' g' _ (fun i _ => hl' i) (fun i _ => hg' i)]
      exact orbit_letters_match l ρ a b k hll
    have hcyc : ∃ j, T <:+: (inverseWord R).rotate j :=
      inverse_core_cyclic l g _ ρ (hp (some v)).2.2.1
        ((hp (some v)).2.2.2 b |>.mpr hqb) hk
    apply segment_of_row_match x A (core l g (orbit ρ a k)) (inverseWord R) T hcount
    · intro u hu
      simpa [E] using core_marked_head E l g hl _ hu
    · intro u hu
      simpa [E] using core_marked_last E l g hl _ hu
    · simp only [wordValue_inverseWord, R, (hfacts v).2.2.1, inv_one]
    · simp only [length_inverseWord, R, (hfacts v).2.1, le_refl]
    · rw [indices_inverseWord]
      exact List.nodup_reverse.mpr (hfacts v).2.2.2
    · exact hcyc
    · exact hletters
    · exact core_value_match x l g ρ a b k hll hgg
  rcases hmatching with hfull | htwo
  · rcases hfull with ⟨v, a, b, hqa, hqb, hlen, hmatch⟩
    change ∀ j, j < (p none).length →
      l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2) ∧
      wordValue x (g ((ρ ^ j) a)) = (wordValue x (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹ at hmatch
    have hK : 91 ≤ (p none).length := by rw [hlen]; exact (hfacts v).1
    obtain ⟨a', ha', hQ⟩ := full_orbit_core_infix E l g hl hg (p none) ρ
      (hp none).2.2.1 (hp none).1 (by omega) P tail houterRot htail
    have ha : a ∈ p none := (hp none).2.2.2 a |>.mpr hqa
    have hb : b ∈ p (some v) := (hp (some v)).2.2.2 b |>.mpr hqb
    obtain ⟨j, hj, horbit⟩ := orbit_eq_rotate (p none) ρ (hp none).2.2.1 ha
    have haorbit : a' ∈ orbit ρ a (p none).length := by
      rw [horbit]
      exact List.mem_rotate.mpr ha'
    obtain ⟨t, ht, hat⟩ := List.mem_map.mp haorbit
    let b' := (ρ⁻¹ ^ t) b
    have hb' : b' ∈ p (some v) := by
      apply List.mem_reverse.mp
      exact pow_mem_ports (p (some v)).reverse ρ⁻¹
        (reverse_successor _ ρ (hp (some v)).2.2.1) (List.mem_reverse.mpr hb) t
    have hpa : (ρ ^ (p none).length) a = a :=
      port_period _ ρ (hp none).2.2.1 ha
    have hpb : (ρ⁻¹ ^ (p none).length) b = b := by
      simpa only [List.length_reverse, ← hlen] using
        port_period (p (some v)).reverse ρ⁻¹
          (reverse_successor _ ρ (hp (some v)).2.2.1) (List.mem_reverse.mpr hb)
    have hreb := rebase_full_match ρ ρ⁻¹ a b (p none).length (by omega) hpa hpb
      l (fun i => ((l i).1, !(l i).2))
      (fun i => wordValue x (g i)) (fun i => (wordValue x (g i))⁻¹) hmatch t
    apply segment_of_infix hQ
    apply hgood v a' b' ((p none).length - 1)
      ((hp (some v)).2.2.2 b' |>.mp hb') (by omega) (by omega)
    · intro j hj
      simpa only [hat] using (hreb j).1
    · intro j hj
      simpa only [hat] using (hreb j).2
  · rcases htwo with ⟨v, w, a, b, a₂, b₂, k, m, hvw, hM, hM₂, hdis⟩
    rcases hM with ⟨hqa, hqb, hk0, hkout, hkin, hkcomp, hll, hgg⟩
    rcases hM₂ with ⟨hqa₂, hqb₂, hm0, hmout, hmin, hmcomp, hll₂, hgg₂⟩
    have hk88 : 88 ≤ k := by have := (hfacts v).1; omega
    have hm88 : 88 ≤ m := by have := (hfacts w).1; omega
    have ha : a ∈ p none := (hp none).2.2.2 a |>.mpr hqa
    have ha₂ : a₂ ∈ p none := (hp none).2.2.2 a₂ |>.mpr hqa₂
    rcases two_orbit_cores_infix E l g hl hg (p none) ρ (hp none).2.2.1
        P tail houterRot htail ha ha₂ hkout hmout (by omega) (by omega) hdis with hQ | hQ
    · exact segment_of_infix hQ (hgood v a b k hqb hkin hk88 hll hgg)
    · exact segment_of_infix hQ (hgood w a₂ b₂ m hqb₂ hmin hm88 hll₂ hgg₂)
