import Submission.Obl.RankGraphPrivateSegment.ArcSelection

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core
local notation "flip" => Submission.Obl.RankGraphFoldReduction.Core.flip

variable {E V α : Type*}

/-- The sources along a nonempty walk consist of its initial vertex and interior vertices. -/
theorem walk_sources {s t : E → V} {P : Word E} {a b : V}
    (h : Walk s t P a b) (hne : P ≠ []) :
    P.map (source s t) = a :: P.dropLast.map (target s t) := by
  induction P generalizing a with
  | nil => contradiction
  | cons e P ih =>
      cases P with
      | nil => simpa only [List.map_cons, List.map_nil, List.dropLast_singleton] using
          congrArg (fun x => [x]) h.1.symm
      | cons f P =>
          have hrec := ih h.2 (by simp)
          simpa only [List.map_cons, List.dropLast_cons_cons, h.1] using
            congrArg (List.cons (source s t e)) hrec

/-- An unmarked edge of a path with marked ends has both endpoints in its interior. -/
theorem unmarked_edge_endpoints {s t : E → V} {I : Word E} {a b : V}
    (hw : Walk s t I a b) (p : E → Bool)
    (hhead : ∀ d, I.head? = some d → p d.1 = true)
    (hlast : ∀ d, I.getLast? = some d → p d.1 = true)
    {e : E} (he : e ∈ I.map Prod.fst) (hp : p e ≠ true) :
    s e ∈ I.dropLast.map (target s t) ∧ t e ∈ I.dropLast.map (target s t) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  have hne : I ≠ [] := List.ne_nil_of_mem hd
  have htail : d ∈ I.tail := by
    cases I with
    | nil => contradiction
    | cons f I =>
        rcases List.mem_cons.mp hd with hdf | hd
        · subst d
          exact False.elim (hp (hhead f rfl))
        · exact hd
  have hdrop : d ∈ I.dropLast :=
    List.mem_dropLast_of_mem_of_ne_getLast? hd (fun h => hp (hlast d h.symm))
  have ht : target s t d ∈ I.dropLast.map (target s t) := List.mem_map.mpr ⟨d, hdrop, rfl⟩
  have hs : source s t d ∈ I.dropLast.map (target s t) := by
    have hs' := congrArg List.tail (walk_sources hw hne)
    simp only [← List.map_tail, List.tail_cons] at hs'
    exact hs' ▸ List.mem_map.mpr ⟨d, htail, rfl⟩
  rcases d with ⟨e, bit⟩
  cases bit
  · exact ⟨ht, hs⟩
  · exact ⟨hs, ht⟩

/-- Incidence closure prevents an unmarked path from entering a private interval. -/
theorem walk_avoids_of_outside_start {s t : E → V} (p : E → Bool)
    (J : List E) (X : Set V)
    (hinc : ∀ e, s e ∈ X ∨ t e ∈ X → e ∈ J)
    (hboth : ∀ e ∈ J, p e ≠ true → s e ∈ X ∧ t e ∈ X)
    {R : Word E} {a b : V} (hw : Walk s t R a b) (ha : a ∉ X)
    (hmark : ∀ d ∈ R, p d.1 = true → d.1 ∉ J) :
    ∀ d ∈ R, d.1 ∉ J := by
  induction R generalizing a with
  | nil => simp
  | cons d R ih =>
      have hd : d.1 ∉ J := by
        intro hm
        have hp : p d.1 ≠ true := fun hp => hmark d (by simp) hp hm
        have hs := hboth d.1 hm hp
        apply ha
        rw [hw.1]
        rcases d with ⟨e, bit⟩
        cases bit
        · exact hs.2
        · exact hs.1
      have ht : target s t d ∉ X := by
        intro ht
        apply hd
        rcases d with ⟨e, bit⟩
        cases bit
        · exact hinc e (Or.inl ht)
        · exact hinc e (Or.inr ht)
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ih hw.2 ht (fun e he => hmark e (by simp [he])) e he

/-- A marked initial edge starts the same incidence-closure propagation. -/
theorem walk_avoids_of_marked_head {s t : E → V} (p : E → Bool)
    (J : List E) (X : Set V)
    (hinc : ∀ e, s e ∈ X ∨ t e ∈ X → e ∈ J)
    (hboth : ∀ e ∈ J, p e ≠ true → s e ∈ X ∧ t e ∈ X)
    {R : Word E} {a b : V} (hw : Walk s t R a b)
    (hhead : ∀ d, R.head? = some d → p d.1 = true)
    (hmark : ∀ d ∈ R, p d.1 = true → d.1 ∉ J) :
    ∀ d ∈ R, d.1 ∉ J := by
  cases R with
  | nil => simp
  | cons d R =>
      have hd := hmark d (by simp) (hhead d rfl)
      have ht : target s t d ∉ X := by
        intro ht
        apply hd
        rcases d with ⟨e, bit⟩
        cases bit
        · exact hinc e (Or.inl ht)
        · exact hinc e (Or.inr ht)
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact walk_avoids_of_outside_start p J X hinc hboth hw.2 ht
          (fun e he => hmark e (by simp [he])) e he

/-- Apply the same propagation from the final edge by reversing the flank. -/
theorem walk_avoids_of_marked_last {s t : E → V} (p : E → Bool)
    (J : List E) (X : Set V)
    (hinc : ∀ e, s e ∈ X ∨ t e ∈ X → e ∈ J)
    (hboth : ∀ e ∈ J, p e ≠ true → s e ∈ X ∧ t e ∈ X)
    {R : Word E} {a b : V} (hw : Walk s t R a b)
    (hlast : ∀ d, R.getLast? = some d → p d.1 = true)
    (hmark : ∀ d ∈ R, p d.1 = true → d.1 ∉ J) :
    ∀ d ∈ R, d.1 ∉ J := by
  have hhead' : ∀ d, (inverseWord R).head? = some d → p d.1 = true := by
    intro d hd
    simp only [inverseWord, List.head?_map, List.head?_reverse,
      Option.map_eq_some_iff] at hd
    obtain ⟨e, he, rfl⟩ := hd
    exact hlast e he
  have hmark' : ∀ d ∈ inverseWord R, p d.1 = true → d.1 ∉ J := by
    intro d hd hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact hmark e (List.mem_reverse.mp he) hp
  have hav := walk_avoids_of_marked_head p J X hinc hboth hw.reverse hhead' hmark'
  intro d hd
  exact hav (flip d) (List.mem_map.mpr ⟨d, List.mem_reverse.mpr hd, rfl⟩)

/-- Exterior-index uniqueness prevents a marked flank edge from belonging to the interval. -/
theorem marked_flanks_disjoint (p : E → Bool) (key : E → α)
    (R₁ I R₂ : Word E)
    (hnd : (((R₁ ++ I ++ R₂).filter (fun d => p d.1)).map
      (fun d => key d.1)).Nodup) :
    ∀ d ∈ R₁ ++ R₂, p d.1 = true → d.1 ∉ I.map Prod.fst := by
  have hn : (((R₁.filter (fun d => p d.1)).map (fun d => key d.1) ++
      (I.filter (fun d => p d.1)).map (fun d => key d.1)) ++
      (R₂.filter (fun d => p d.1)).map (fun d => key d.1)).Nodup := by
    simpa only [List.filter_append, List.map_append] using hnd
  have hleft := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2
  have hright := (List.nodup_append.mp hn).2.2
  intro d hd hp hm
  obtain ⟨e, he, hed⟩ := List.mem_map.mp hm
  have hmI : key d.1 ∈ (I.filter (fun d => p d.1)).map (fun d => key d.1) :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa only [hed] using hp⟩,
      congrArg key hed⟩
  rcases List.mem_append.mp hd with hd | hd
  · have hmR : key d.1 ∈ (R₁.filter (fun d => p d.1)).map (fun d => key d.1) :=
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, hp⟩, rfl⟩
    exact hleft _ hmR _ hmI rfl
  · have hmR : key d.1 ∈ (R₂.filter (fun d => p d.1)).map (fun d => key d.1) :=
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, hp⟩, rfl⟩
    exact hright _ (List.mem_append.mpr (Or.inr hmI)) _ hmR rfl

/-- The graph propagation and uniqueness arguments together isolate both flanks. -/
theorem isolate_marked_interval {s t : E → V} (p : E → Bool) (key : E → α)
    {R₁ I R₂ : Word E} {q₀ a b q₁ : V}
    (hR₁ : Walk s t R₁ q₀ a) (hI : Walk s t I a b) (hR₂ : Walk s t R₂ b q₁)
    (hinc : ∀ e, s e ∈ I.dropLast.map (target s t) ∨
      t e ∈ I.dropLast.map (target s t) → e ∈ I.map Prod.fst)
    (hnd : (((R₁ ++ I ++ R₂).filter (fun d => p d.1)).map
      (fun d => key d.1)).Nodup)
    (hheadT : ∀ d, (R₁ ++ I ++ R₂).head? = some d → p d.1 = true)
    (hlastT : ∀ d, (R₁ ++ I ++ R₂).getLast? = some d → p d.1 = true)
    (hheadI : ∀ d, I.head? = some d → p d.1 = true)
    (hlastI : ∀ d, I.getLast? = some d → p d.1 = true) :
    ∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map Prod.fst := by
  let X : Set V := {z | z ∈ I.dropLast.map (target s t)}
  have hboth : ∀ e ∈ I.map Prod.fst, p e ≠ true → s e ∈ X ∧ t e ∈ X :=
    fun e he hp => unmarked_edge_endpoints hI p hheadI hlastI he hp
  have hmark := marked_flanks_disjoint p key R₁ I R₂ hnd
  have hheadR : ∀ d, R₁.head? = some d → p d.1 = true := by
    intro d hd
    obtain ⟨R, hR⟩ := List.head?_eq_some_iff.mp hd
    apply hheadT d
    simp only [hR, List.cons_append, List.head?_cons]
  have hlastR : ∀ d, R₂.getLast? = some d → p d.1 = true := by
    intro d hd
    obtain ⟨R, hR⟩ := List.getLast?_eq_some_iff.mp hd
    apply hlastT d
    simp only [hR, List.append_assoc, List.getLast?_append, List.getLast?_singleton,
      Option.some_or]
  have hleft := walk_avoids_of_marked_head p (I.map Prod.fst) X hinc hboth hR₁
    hheadR (fun d hd => hmark d (List.mem_append.mpr (Or.inl hd)))
  have hright := walk_avoids_of_marked_last p (I.map Prod.fst) X hinc hboth hR₂
    hlastR (fun d hd => hmark d (List.mem_append.mpr (Or.inr hd)))
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact hleft d hd
  · exact hright d hd

/-- Labels of an endpoint dart inherit the exterior condition on the read word. -/
theorem exterior_head_dart [DecidableEq α] (l : E → Letter α) (A : Finset α)
    (P : Word E) (h : ∀ d, (readWalk (fun e => [l e]) P).head? = some d → d.1 ∉ A) :
    ∀ d, P.head? = some d → decide ((l d.1).1 ∉ A) = true := by
  intro d hd
  have hl : (readWalk (fun e => [l e]) P).head? = some (orientedLetter l d) := by
    simp only [readWalk_unit, List.head?_map, hd, Option.map_some]
  simpa only [orientedLetter_fst, decide_eq_true_eq] using h _ hl

/-- The corresponding endpoint fact at the end of a word. -/
theorem exterior_last_dart [DecidableEq α] (l : E → Letter α) (A : Finset α)
    (P : Word E) (h : ∀ d, (readWalk (fun e => [l e]) P).getLast? = some d → d.1 ∉ A) :
    ∀ d, P.getLast? = some d → decide ((l d.1).1 ∉ A) = true := by
  intro d hd
  have hl : (readWalk (fun e => [l e]) P).getLast? = some (orientedLetter l d) := by
    simp only [readWalk_unit, List.getLast?_map, hd, Option.map_some]
  simpa only [orientedLetter_fst, decide_eq_true_eq] using h _ hl

/-- Exact singleton-labelled flank isolation from the private incidence condition. -/
theorem labelled_interval_isolation [DecidableEq α] {s t : E → V}
    (l : E → Letter α) (A : Finset α)
    {R₁ I R₂ : Word E} {q₀ a b q₁ : V}
    (hR₁ : Walk s t R₁ q₀ a) (hI : Walk s t I a b) (hR₂ : Walk s t R₂ b q₁)
    (hinc : ∀ e, s e ∈ I.dropLast.map (target s t) ∨
      t e ∈ I.dropLast.map (target s t) → e ∈ I.map Prod.fst)
    (hnd : (((readWalk (fun e => [l e]) (R₁ ++ I ++ R₂)).filter
      (fun d => decide (d.1 ∉ A))).map Prod.fst).Nodup)
    (hheadT : ∀ d, (readWalk (fun e => [l e]) (R₁ ++ I ++ R₂)).head? = some d → d.1 ∉ A)
    (hlastT : ∀ d, (readWalk (fun e => [l e]) (R₁ ++ I ++ R₂)).getLast? = some d → d.1 ∉ A)
    (hheadI : ∀ d, (readWalk (fun e => [l e]) I).head? = some d → d.1 ∉ A)
    (hlastI : ∀ d, (readWalk (fun e => [l e]) I).getLast? = some d → d.1 ∉ A) :
    ∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map Prod.fst := by
  have hnd' : (((R₁ ++ I ++ R₂).filter (fun d => decide ((l d.1).1 ∉ A))).map
      (fun d => (l d.1).1)).Nodup := by
    simpa only [readWalk_unit, List.filter_map, List.map_map, Function.comp_def,
      orientedLetter_fst] using hnd
  exact isolate_marked_interval (fun e => decide ((l e).1 ∉ A)) (fun e => (l e).1)
    hR₁ hI hR₂ hinc hnd'
    (exterior_head_dart l A _ hheadT) (exterior_last_dart l A _ hlastT)
    (exterior_head_dart l A _ hheadI) (exterior_last_dart l A _ hlastI)

/-- Adapter matching the fully expanded graph-isolation certificate. -/
theorem isolation_of_certificate {n v m : ℕ}
    (s t : Fin m → Fin v) (l : Fin m → Letter (Fin n)) (A : Finset (Fin n))
    (p q₀ a b q₁ : Fin v) (R₁ I R₂ : Word (Fin m))
    (hR₁ : Submission.Obl.RankGraphFoldReduction.isWalk s t R₁ q₀ a)
    (hI : Submission.Obl.RankGraphFoldReduction.isWalk s t I a b)
    (hR₂ : Submission.Obl.RankGraphFoldReduction.isWalk s t R₂ b q₁)
    (hprivate : (I.map Prod.fst).Nodup ∧ (I.dropLast.map (target s t)).Nodup ∧
      (∀ z ∈ I.dropLast.map (target s t), z ≠ a ∧ z ≠ b ∧ z ≠ p) ∧
      ∀ e, s e ∈ I.dropLast.map (target s t) ∨ t e ∈ I.dropLast.map (target s t) →
        e ∈ I.map Prod.fst)
    (_hne : I ≠ [])
    (hnd : (((readWalk (fun e => [l e]) (R₁ ++ I ++ R₂)).filter
      (fun d => decide (d.1 ∉ A))).map Prod.fst).Nodup)
    (hendsT : (∀ d, (readWalk (fun e => [l e]) (R₁ ++ I ++ R₂)).head? = some d → d.1 ∉ A) ∧
      (∀ d, (readWalk (fun e => [l e]) (R₁ ++ I ++ R₂)).getLast? = some d → d.1 ∉ A))
    (hendsI : (∀ d, (readWalk (fun e => [l e]) I).head? = some d → d.1 ∉ A) ∧
      (∀ d, (readWalk (fun e => [l e]) I).getLast? = some d → d.1 ∉ A)) :
    ∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map Prod.fst :=
  labelled_interval_isolation l A
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t R₁ q₀ a).mp hR₁)
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t I a b).mp hI)
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t R₂ b q₁).mp hR₂)
    hprivate.2.2.2 hnd hendsT.1 hendsT.2 hendsI.1 hendsI.2

end Submission.Obl.RankGraphPrivateSegment
