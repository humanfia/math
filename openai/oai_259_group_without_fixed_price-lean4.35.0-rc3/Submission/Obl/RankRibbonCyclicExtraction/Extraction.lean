import Submission.Obl.RankRibbonCyclicExtraction.GenericErasure

namespace Submission.Obl.RankRibbonCyclicExtraction

open Submission.Obl.RankBigonMatching

theorem rawExtraction : ∀ (n N M d:ℕ) (A:Finset (Fin n)) (B:Option (Fin (N + M)) → List (Fin n × Bool)) (h:Option (Fin (N + M)) → ℕ) (q:Fin d → Option (Fin (N + M))) (p:Option (Fin (N + M)) → List (Fin d)) (l:Fin d → Fin n × Bool) (ρ α:Equiv.Perm (Fin d)), (∀ v:Option (Fin N),0 < ((B (v.map (Fin.castAdd M))).filter (fun u => decide (u.1 ∉ A))).length) → (∀ j:Fin M,∀ u ∈ B (some (j.natAdd N)),u.1 ∈ A) → (∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) → (∀ v,(p v).map l = (B v).rotate (h v)) → ((∀ i,α (α i) = i) ∧ ∀ i,l (α i) = ((l i).1,!(l i).2)) → ∃ (d':ℕ) (h':Option (Fin N) → ℕ) (q':Fin d' → Option (Fin N)) (p':Option (Fin N) → List (Fin d')) (l':Fin d' → Fin n × Bool) (g':Fin d' → List (Fin n × Bool)) (ρ' α':Equiv.Perm (Fin d')) (e:Fin d' ↪ Fin d) (k:Fin d' → ℕ), (∀ v,(p' v).Nodup ∧ 0 < (p' v).length ∧ (p' v).rotate 1 = (p' v).map ρ' ∧ ∀ i,i ∈ p' v ↔ q' i = v) ∧ ((∀ i,(l' i).1 ∉ A ∧ ∀ u ∈ g' i,u.1 ∈ A) ∧ ∀ v,(p' v).flatMap (fun i => [l' i] ++ g' i) = (B (v.map (Fin.castAdd M))).rotate (h' v)) ∧ ((∀ i,α' (α' i) = i) ∧ ∀ i,l' (α' i) = ((l' i).1,!(l' i).2)) ∧ (∀ i,l' i = l (e i)) ∧ (∀ z:Fin d,z ∈ Set.range e ↔ (l z).1 ∉ A) ∧ (∀ i,e (α' i) = α (e i)) ∧ (∀ i,e (ρ' i) = (ρ ^ (k i + 1)) (e i) ∧ k i < Function.minimalPeriod ρ (e i) ∧ ∀ j:ℕ,j < k i → (ρ ^ (j + 1)) (e i) ∉ Set.range e) ∧ (∀ i,g' i = (List.range (k i)).map (fun j => l ((ρ ^ (j + 1)) (e i)))) := by
  classical
  intro n N M d A B h q p l ρ α hmixed hextra hports hspell hpair
  let ext : (Fin n × Bool) → Bool := fun u => decide (u.1 ∉ A)
  let P : Fin d → Bool := fun a => ext (l a)
  let T := {a : Fin d // P a = true}
  let lift : Option (Fin N) → Option (Fin (N + M)) := fun v => v.map (Fin.castAdd M)
  have hlift : Function.Injective lift := Option.map_injective (Fin.castAdd_injective N M)
  have hc : ∀ v, PortCycle ρ (p v) := fun v =>
    ⟨(hports v).1, (hports v).2.1, (hports v).2.2.1⟩
  have hm : ∀ v i, i ∈ p v ↔ q i = v := fun v => (hports v).2.2.2
  have hnonempty (v : Option (Fin N)) : (p (lift v)).filter P ≠ [] := by
    have he : ((p (lift v)).filter P).length = ((B (lift v)).filter ext).length := by
      calc
        ((p (lift v)).filter P).length = (((p (lift v)).map l).filter ext).length := by
          rw [List.filter_map, List.length_map]
          rfl
        _ = (((B (lift v)).rotate (h (lift v))).filter ext).length := by rw [hspell]
        _ = ((B (lift v)).filter ext).length :=
          ((List.rotate_perm _ _).filter ext).length_eq
    have hpos : 0 < ((p (lift v)).filter P).length := by
      rw [he]
      exact hmixed v
    exact List.length_pos_iff.mp hpos
  have hsource (a : T) : ∃ v : Option (Fin N), lift v = q a.val := by
    have ha : a.val ∈ p (q a.val) := (hm _ _).mpr rfl
    cases hqa : q a.val with
    | none => exact ⟨none, rfl⟩
    | some j =>
      rw [hqa] at ha
      revert ha
      refine Fin.addCases (motive := fun j => a.val ∈ p (some j) →
        ∃ v : Option (Fin N), lift v = some j) ?_ ?_ j
      · intro i _
        exact ⟨some i, rfl⟩
      · intro j ha
        have hb : l a.val ∈ B (some (j.natAdd N)) := by
          apply (List.mem_rotate (n := h (some (j.natAdd N)))).mp
          rw [← hspell]
          exact List.mem_map.mpr ⟨a.val, ha, rfl⟩
        have hA : (l a.val).1 ∈ A := hextra j _ hb
        have hnA : (l a.val).1 ∉ A := of_decide_eq_true a.property
        exact (hnA hA).elim
  let qT : T → Option (Fin N) := fun a => Classical.choose (hsource a)
  have hqT (a : T) : lift (qT a) = q a.val := Classical.choose_spec (hsource a)
  obtain ⟨h0, gaps, r, hrports, hrgaps⟩ := exists_marked_erasure P q p ρ hc hm
  let pT : Option (Fin N) → List T := fun v => markedPorts P (p (lift v))
  have hpc (v : Option (Fin N)) : PortCycle r (pT v) :=
    (hrports (lift v) (hnonempty v)).1
  have hpm (v : Option (Fin N)) (a : T) : a ∈ pT v ↔ qT a = v := by
    rw [mem_markedPorts, hm, ← hqT]
    exact hlift.eq_iff
  have hPa (a : Fin d) : P (α a) = P a := by
    simp only [P, ext, hpair.2 a]
  let aT : Equiv.Perm T := α.subtypePerm (fun a => by rw [hPa])
  have haT (a : T) : (aT a).val = α a.val := rfl
  let d' := Fintype.card T
  let b : Fin d' ≃ T := (Fintype.equivFin T).symm
  let e : Fin d' ↪ Fin d := b.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let p' : Option (Fin N) → List (Fin d') := fun v => (pT v).map b.symm
  let q' : Fin d' → Option (Fin N) := fun i => qT (b i)
  let l' : Fin d' → Fin n × Bool := fun i => l (e i)
  let g' : Fin d' → List (Fin n × Bool) := fun i => (gaps (b i)).map l
  let ρ' : Equiv.Perm (Fin d') := b.symm.permCongr r
  let α' : Equiv.Perm (Fin d') := b.symm.permCongr aT
  let k : Fin d' → ℕ := fun i => (gaps (b i)).length
  have he (i : Fin d') : e i = (b i).val := rfl
  have hρ' (i : Fin d') : b (ρ' i) = r (b i) := by simp [ρ']
  have hα' (i : Fin d') : b (α' i) = aT (b i) := by simp [α']
  have herange (z : Fin d) : z ∈ Set.range e ↔ (l z).1 ∉ A := by
    constructor
    · rintro ⟨i, rfl⟩
      exact of_decide_eq_true (b i).property
    · intro hz
      let a : T := ⟨z, by exact decide_eq_true hz⟩
      exact ⟨b.symm a, by simp [e, a]⟩
  refine ⟨d', (fun v => h (lift v) + h0 (lift v)), q', p', l', g', ρ', α', e, k,
    ?_, ?_, ?_, ?_, herange, ?_, ?_, ?_⟩
  · intro v
    refine ⟨(hpc v).nodup.map b.symm.injective, ?_, ?_, ?_⟩
    · simpa [p'] using (hpc v).positive
    · change ((pT v).map b.symm).rotate 1 = ((pT v).map b.symm).map ρ'
      rw [← List.map_rotate, (hpc v).rotate_one, List.map_map, List.map_map]
      apply List.map_congr_left
      intro a ha
      simp [ρ']
    · intro i
      change i ∈ (pT v).map b.symm ↔ qT (b i) = v
      rw [← hpm v (b i)]
      constructor
      · intro hi
        obtain ⟨a, ha, heq⟩ := List.mem_map.mp hi
        have hb : a = b i := by simpa using congrArg b heq
        exact hb ▸ ha
      · intro hi
        exact List.mem_map.mpr ⟨b i, hi, by simp⟩
  · constructor
    · intro i
      refine ⟨of_decide_eq_true (b i).property, ?_⟩
      intro u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      have hp := (hrgaps (b i)).1 a ha
      simpa [P, ext] using hp
    · intro v
      change ((pT v).map b.symm).flatMap
        (fun i => [l (e i)] ++ (gaps (b i)).map l) = _
      rw [List.flatMap_map]
      have hs : (markedPorts P (p (lift v))).flatMap (fun a => a.val :: gaps a) =
          (p (lift v)).rotate (h0 (lift v)) := (hrports _ (hnonempty v)).2
      calc
        (pT v).flatMap (fun a => [l (e (b.symm a))] ++ (gaps (b (b.symm a))).map l) =
            ((pT v).flatMap (fun a => a.val :: gaps a)).map l := by
          simp only [List.map_flatMap, List.map_cons, Equiv.apply_symm_apply,
            e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, List.singleton_append]
          rfl
        _ = ((p (lift v)).rotate (h0 (lift v))).map l := by rw [hs]
        _ = (B (lift v)).rotate (h (lift v) + h0 (lift v)) := by
          rw [List.map_rotate, hspell, List.rotate_rotate]
  · constructor
    · intro i
      apply b.injective
      rw [hα', hα']
      apply Subtype.ext
      exact hpair.1 _
    · intro i
      change l ((b (α' i)).val) = ((l (e i)).1, !(l (e i)).2)
      rw [hα']
      exact hpair.2 (e i)
  · intro i
    rfl
  · intro i
    rw [he, hα']
    rfl
  · intro i
    refine ⟨?_, (hrgaps (b i)).2.2.1, ?_⟩
    · rw [he, hρ']
      exact (hrgaps (b i)).2.1.symm
    · intro j hj hz
      have hp : P ((ρ ^ (j + 1)) (e i)) = false := by
        apply (hrgaps (b i)).1
        rw [(hrgaps (b i)).2.2.2]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hnA := (herange _).mp hz
      have hp' : P ((ρ ^ (j + 1)) (e i)) = true := decide_eq_true hnA
      rw [hp'] at hp
      contradiction
  · intro i
    change (gaps (b i)).map l = _
    rw [(hrgaps (b i)).2.2.2, List.map_map]
    rfl

end Submission.Obl.RankRibbonCyclicExtraction
