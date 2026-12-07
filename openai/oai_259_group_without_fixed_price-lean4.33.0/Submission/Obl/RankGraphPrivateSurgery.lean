import Mathlib
import ChallengeDeps
import Submission.Obl.RankGraphFoldReduction

/-!
# Private-path surgery

Original proof developed for o009 in x0042, offered for its exact surgery
child o022. Vertex potentials compress the private path into its last edge,
retaining the other edges with empty labels; arc replacement then inserts z.
-/


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery.Surgery

open Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

/-- Vertex potentials telescope along a path. -/
theorem evaluate_gauge {x : α → G} {s t : E → V} {w w' : E → Word α}
    (ρ : V → G)
    (hw : ∀ e : E, evaluate x (w' e) = ρ (s e) * evaluate x (w e) * (ρ (t e))⁻¹)
    {P : Word E} {a b : V} (hP : Walk s t P a b) :
    evaluate x (readWalk w' P) = ρ a * evaluate x (readWalk w P) * (ρ b)⁻¹ := by
  induction P generalizing a with
  | nil => subst b; simp
  | cons d P ih =>
      rcases hP with ⟨rfl, hP⟩
      have hd : evaluate x (orientedWord w' d) =
          ρ (source s t d) * evaluate x (orientedWord w d) * (ρ (target s t d))⁻¹ := by
        rcases d with ⟨e, c⟩
        cases c
        · simp only [orientedWord, Bool.false_eq_true, if_false, evaluate_inverseWord,
            source, target]
          rw [hw]
          simp [mul_assoc]
        · exact hw e
      simp only [readWalk_cons, evaluate_append, hd, ih hP]
      group

theorem Admissible.relabel_gauge [Fintype V] [Fintype E]
    {x : α → G} {k : ℕ} {s t : E → V} {w w' : E → Word α} {p : V}
    (h : Admissible x k s t w p) (ρ : V → G)
    (hw : ∀ e : E, evaluate x (w' e) = ρ (s e) * evaluate x (w e) * (ρ (t e))⁻¹) :
    Admissible x k s t w' p := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro g
  obtain ⟨P, hP, hval⟩ := h.2.2 ((ρ p)⁻¹ * g * ρ p)
  refine ⟨P, hP, ?_⟩
  rw [evaluate_gauge ρ hw hP, hval]
  group

theorem Walk.first_source {s t : E → V} {P : Word E} {a b : V}
    (hP : Walk s t P a b) (hne : P ≠ []) :
    source s t (P.head hne) = a := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons d P => exact hP.1.symm

theorem Walk.last_target {s t : E → V} {P : Word E} {a b : V}
    (hP : Walk s t P a b) (hne : P ≠ []) :
    target s t (P.getLast hne) = b := by
  induction P generalizing a with
  | nil => exact (hne rfl).elim
  | cons d P ih =>
      cases P with
      | nil => exact hP.2
      | cons f P => simpa using ih hP.2 (by simp)

theorem Walk.adjacent {s t : E → V} {P : Word E} {a b : V}
    (hP : Walk s t P a b) (j : ℕ) (hj : j + 1 < P.length) :
    target s t (P[j]'(by omega)) = source s t P[j + 1] := by
  induction P generalizing a j with
  | nil => simp at hj
  | cons d P ih =>
      cases j with
      | zero =>
          cases P with
          | nil => simp at hj
          | cons f P => exact hP.2.1
      | succ j =>
          exact ih hP.2 j (by simpa using hj)

end Submission.Obl.RankGraphPrivateSurgery.Surgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery.Surgery

open Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

def interiorVertices (s t : E → V) (I : Word E) : List V :=
  I.dropLast.map (target s t)

noncomputable def pathPotential (x : α → G) (s t : E → V)
    (w : E → Word α) (I : Word E) : V → G :=
  Function.extend (interiorVertices s t I).get
    (fun j => evaluate x (readWalk w (I.take (j.val + 1)))) (fun _ => 1)

theorem pathPotential_outside (x : α → G) (s t : E → V)
    (w : E → Word α) (I : Word E) (v : V) (hv : v ∉ interiorVertices s t I) :
    pathPotential x s t w I v = 1 := by
  apply Function.extend_apply'
  rintro ⟨j, hj⟩
  apply hv
  rw [← hj]
  exact List.get_mem _ _

theorem pathPotential_interior (x : α → G) (s t : E → V)
    (w : E → Word α) (I : Word E) (hnd : (interiorVertices s t I).Nodup)
    (j : Fin (interiorVertices s t I).length) :
    pathPotential x s t w I ((interiorVertices s t I).get j) =
      evaluate x (readWalk w (I.take (j.val + 1))) :=
  hnd.injective_get.extend_apply _ _ j

theorem pathPotential_target (x : α → G) (s t : E → V)
    (w : E → Word α) (I : Word E) (hnd : (interiorVertices s t I).Nodup)
    (j : Fin I.length) (hj : j.val + 1 < I.length) :
    pathPotential x s t w I (target s t I[j]) =
      evaluate x (readWalk w (I.take (j.val + 1))) := by
  let i : Fin (interiorVertices s t I).length := ⟨j.val, by
    simp only [interiorVertices, List.length_map, List.length_dropLast]
    omega⟩
  have hi := pathPotential_interior x s t w I hnd i
  simpa [interiorVertices, List.get_eq_getElem, i] using hi

theorem pathPotential_source (x : α → G) {s t : E → V}
    (w : E → Word α) {I : Word E} {a b : V} (hI : Walk s t I a b)
    (hnd : (interiorVertices s t I).Nodup) (ha : a ∉ interiorVertices s t I)
    (j : Fin I.length) :
    pathPotential x s t w I (source s t I[j]) =
      evaluate x (readWalk w (I.take j.val)) := by
  by_cases hj : j.val = 0
  · have hs : source s t I[j] = a := by
      cases I with
      | nil => exact (Nat.not_lt_zero _ j.isLt).elim
      | cons d I => simpa [hj] using hI.1.symm
    rw [hs, pathPotential_outside x s t w I a ha]
    simp [hj]
  · let i : Fin I.length := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 < I.length := by dsimp [i]; omega
    have hs : target s t I[i] = source s t I[j] := by
      simpa [i, Nat.sub_add_cancel (show 1 ≤ j.val by omega)] using Walk.adjacent hI i.val hi
    rw [← hs, pathPotential_target x s t w I hnd i hi]
    congr 3
    dsimp [i]
    omega

theorem pathPotential_edge (x : α → G) {s t : E → V}
    (w : E → Word α) {I : Word E} {a b : V} (hI : Walk s t I a b)
    (hnd : (interiorVertices s t I).Nodup) (ha : a ∉ interiorVertices s t I)
    (hb : b ∉ interiorVertices s t I) (j : Fin I.length) :
    pathPotential x s t w I (source s t I[j]) * evaluate x (orientedWord w I[j]) *
      (pathPotential x s t w I (target s t I[j]))⁻¹ =
        if j.val + 1 = I.length then evaluate x (readWalk w I) else 1 := by
  rw [pathPotential_source x w hI hnd ha j]
  have hv : evaluate x (readWalk w (I.take (j.val + 1))) =
      evaluate x (readWalk w (I.take j.val)) * evaluate x (orientedWord w I[j]) := by
    rw [List.take_succ_eq_append_getElem j.isLt]
    simp only [readWalk_append, evaluate_append, readWalk_cons, readWalk_nil,
      List.append_nil, Fin.getElem_fin]
  by_cases hj : j.val + 1 = I.length
  · have hne : I ≠ [] := by
      intro h
      have hlt := j.isLt
      simp [h] at hlt
    have he : I[j] = I.getLast hne := by
      rw [List.getLast_eq_getElem]
      have hjindex : j.val = I.length - 1 := by omega
      change I[j.val] = I[I.length - 1]
      simp only [hjindex]
    have ht : target s t I[j] = b := by rw [he]; exact Walk.last_target hI hne
    rw [if_pos hj, ht, pathPotential_outside x s t w I b hb, inv_one, mul_one,
      ← hv, hj, List.take_length]
  · have hi : j.val + 1 < I.length := by omega
    rw [if_neg hj, pathPotential_target x s t w I hnd j hi, ← hv, mul_inv_cancel]

end Submission.Obl.RankGraphPrivateSurgery.Surgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery.Surgery

open Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

theorem path_edges_injective {I : Word E} (hnd : (I.map Prod.fst).Nodup) :
    Function.Injective (fun j : Fin I.length => (I[j]).1) := by
  intro i j hij
  apply Fin.ext
  apply (hnd.getElem_inj_iff (i := i.val) (j := j.val)
    (hi := by simpa using i.isLt) (hj := by simpa using j.isLt)).mp
  simpa only [List.getElem_map, Fin.getElem_fin] using hij

theorem dart_eq_last {I : Word E} (hne : I ≠ []) (j : Fin I.length)
    (hj : j.val + 1 = I.length) : I[j] = I.getLast hne := by
  have hi : j.val = I.length - 1 := by omega
  simp only [Fin.getElem_fin, List.getLast_eq_getElem, hi]

theorem last_edge_iff {I : Word E} (hne : I ≠ []) (hnd : (I.map Prod.fst).Nodup)
    (j : Fin I.length) : (I[j]).1 = (I.getLast hne).1 ↔ j.val + 1 = I.length := by
  constructor
  · intro hj
    have hp : 0 < I.length := by
      cases I with
      | nil => exact (hne rfl).elim
      | cons d I => simp
    let q : Fin I.length := ⟨I.length - 1, by omega⟩
    have hq : I[q] = I.getLast hne := dart_eq_last hne q (by dsimp [q]; omega)
    have h := path_edges_injective hnd (show (I[j]).1 = (I[q]).1 by rw [hq]; exact hj)
    have hv := congrArg Fin.val h
    dsimp [q] at hv
    omega
  · intro hj
    rw [dart_eq_last hne j hj]

/-- Empty all but the last arc of a private path, retaining its entire word on
the last arc. All vertices and edges of the graph are retained. -/
def compressedWords [DecidableEq E] (w : E → Word α) (I : Word E) (d : Letter E)
    (e : E) : Word α :=
  if e = d.1 then
    if d.2 then readWalk w I else inverseWord (readWalk w I)
  else if e ∈ I.map Prod.fst then [] else w e

theorem compressed_oriented_at [DecidableEq E] (w : E → Word α)
    {I : Word E} (hne : I ≠ []) (hnd : (I.map Prod.fst).Nodup) (j : Fin I.length) :
    orientedWord (compressedWords w I (I.getLast hne)) I[j] =
      if j.val + 1 = I.length then readWalk w I else [] := by
  by_cases hj : j.val + 1 = I.length
  · rw [if_pos hj, dart_eq_last hne j hj]
    cases hc : (I.getLast hne).2 <;> simp [compressedWords, orientedWord, hc]
  · have he : (I[j]).1 ≠ (I.getLast hne).1 := fun h => hj ((last_edge_iff hne hnd j).mp h)
    have hm : (I[j]).1 ∈ I.map Prod.fst :=
      List.mem_map.mpr ⟨I[j], List.getElem_mem j.isLt, rfl⟩
    have hw : compressedWords w I (I.getLast hne) (I[j]).1 = [] := by
      rw [compressedWords, if_neg he, if_pos hm]
    rw [if_neg hj]
    unfold orientedWord
    rw [hw]
    cases (I[j]).2 <;> rfl

theorem compressed_gauge [DecidableEq E] (x : α → G) {s t : E → V}
    (w : E → Word α) {I : Word E} {a b : V} (hI : Walk s t I a b) (hne : I ≠ [])
    (hEdges : (I.map Prod.fst).Nodup) (hnd : (interiorVertices s t I).Nodup)
    (ha : a ∉ interiorVertices s t I) (hb : b ∉ interiorVertices s t I)
    (hprivate : ∀ e : E, s e ∈ interiorVertices s t I ∨ t e ∈ interiorVertices s t I →
      e ∈ I.map Prod.fst) (e : E) :
    evaluate x (compressedWords w I (I.getLast hne) e) =
      pathPotential x s t w I (s e) * evaluate x (w e) *
        (pathPotential x s t w I (t e))⁻¹ := by
  by_cases he : e ∈ I.map Prod.fst
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
    have hsigned : evaluate x (orientedWord (compressedWords w I (I.getLast hne)) I[j]) =
        pathPotential x s t w I (source s t I[j]) * evaluate x (orientedWord w I[j]) *
          (pathPotential x s t w I (target s t I[j]))⁻¹ := by
      rw [compressed_oriented_at w hne hEdges j]
      have hh := pathPotential_edge x w hI hnd ha hb j
      by_cases h : j.val + 1 = I.length
      · rw [if_pos h] at hh ⊢
        exact hh.symm
      · rw [if_neg h] at hh ⊢
        exact hh.symm
    change evaluate x (compressedWords w I (I.getLast hne) (I[j]).1) = _
    simp only [Fin.getElem_fin] at hsigned ⊢
    cases hc : (I[j.val]).2
    · have hh := congrArg (fun g : G => g⁻¹) hsigned
      simpa [orientedWord, source, target, hc, mul_assoc] using hh
    · simpa [orientedWord, source, target, hc] using hsigned
  · have hlast : (I.getLast hne).1 ∈ I.map Prod.fst :=
      List.mem_map.mpr ⟨I.getLast hne, List.getLast_mem hne, rfl⟩
    have hneq : e ≠ (I.getLast hne).1 := by rintro rfl; exact he hlast
    have hs : s e ∉ interiorVertices s t I := fun hs => he (hprivate e (Or.inl hs))
    have ht : t e ∉ interiorVertices s t I := fun ht => he (hprivate e (Or.inr ht))
    rw [compressedWords, if_neg hneq, if_neg he,
      pathPotential_outside x s t w I (s e) hs,
      pathPotential_outside x s t w I (t e) ht]
    simp

theorem compressed_admissible [Fintype V] [Fintype E] [DecidableEq E]
    {x : α → G} {k : ℕ} {s t : E → V} {w : E → Word α} {p : V}
    (h : Admissible x k s t w p) {I : Word E} {a b : V} (hI : Walk s t I a b)
    (hne : I ≠ []) (hEdges : (I.map Prod.fst).Nodup)
    (hnd : (interiorVertices s t I).Nodup) (ha : a ∉ interiorVertices s t I)
    (hb : b ∉ interiorVertices s t I)
    (hprivate : ∀ e : E, s e ∈ interiorVertices s t I ∨ t e ∈ interiorVertices s t I →
      e ∈ I.map Prod.fst) :
    Admissible x k s t (compressedWords w I (I.getLast hne)) p :=
  Admissible.relabel_gauge h (pathPotential x s t w I)
    (compressed_gauge x w hI hne hEdges hnd ha hb hprivate)

end Submission.Obl.RankGraphPrivateSurgery.Surgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery.Surgery

open Submission.Obl.RankGraphFoldReduction.Core

variable {α E : Type*} [Fintype E] [DecidableEq E]

theorem compressed_cost_unit (lab : E → Letter α) {I : Word E} (hne : I ≠ [])
    (hEdges : (I.map Prod.fst).Nodup) :
    cost (compressedWords (fun e => [lab e]) I (I.getLast hne)) = Fintype.card E := by
  classical
  let D := (I.map Prod.fst).toFinset
  let d := I.getLast hne
  let w' := compressedWords (fun e => [lab e]) I d
  have hlast : d.1 ∈ D := List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨d, List.getLast_mem hne, rfl⟩)
  have hlen : (w' d.1).length = I.length := by
    cases hc : d.2 <;> simp [w', compressedWords, hc]
  have hper : ∀ e : E, (w' e).length + (if e ∈ D then 1 else 0) =
      1 + (if e = d.1 then I.length else 0) := by
    intro e
    by_cases hd : e = d.1
    · subst e
      simp [hlen, hlast, Nat.add_comm]
    · by_cases he : e ∈ D
      · have he' : e ∈ I.map Prod.fst := List.mem_toFinset.mp he
        simp [w', compressedWords, hd, he, he']
      · have he' : e ∉ I.map Prod.fst := fun h => he (List.mem_toFinset.mpr h)
        simp [w', compressedWords, hd, he, he']
  have hDsum : (∑ e : E, if e ∈ D then (1 : ℕ) else 0) = D.card := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun e : E => e ∈ D) = D := by ext e; simp
    rw [heq]
    simp
  have hc : cost w' + D.card = Fintype.card E + I.length := by
    calc
      cost w' + D.card = ∑ e : E, ((w' e).length + if e ∈ D then 1 else 0) := by
        rw [Finset.sum_add_distrib, hDsum]
        rfl
      _ = ∑ e : E, (1 + if e = d.1 then I.length else 0) :=
        Finset.sum_congr rfl (fun e _ => hper e)
      _ = Fintype.card E + I.length := by simp [Finset.sum_add_distrib]
  have hDcard : D.card = I.length := by
    rw [List.toFinset_card_of_nodup hEdges, List.length_map]
  rw [hDcard] at hc
  exact Nat.add_right_cancel hc

end Submission.Obl.RankGraphPrivateSurgery.Surgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery.Surgery

open Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

theorem replace_oriented [Fintype V] [Fintype E] [DecidableEq E]
    {x : α → G} {k : ℕ} {s t : E → V} {w : E → Word α} {p : V}
    (h : Admissible x k s t w p) (d : Letter E) (a b : V) (P R : Word E) (z : Word α)
    (hP : Walk s t P a (source s t d)) (hR : Walk s t R (target s t d) b)
    (haP : Avoids d.1 P) (haR : Avoids d.1 R)
    (hz : evaluate x z = evaluate x (readWalk w P) * evaluate x (orientedWord w d) *
      evaluate x (readWalk w R)) :
    ∃ (s' t' : E → V) (w' : E → Word α), Admissible x k s' t' w' p ∧
      cost w' + (w d.1).length = cost w + z.length := by
  rcases d with ⟨e, c⟩
  cases c
  · have hz' : evaluate x (inverseWord z) =
        evaluate x (readWalk w (inverseWord R)) * evaluate x (w e) *
          evaluate x (readWalk w (inverseWord P)) := by
      rw [evaluate_inverseWord, hz]
      simp [orientedWord, mul_assoc]
    refine ⟨Function.update s e b, Function.update t e a,
      Function.update w e (inverseWord z), ?_, ?_⟩
    · exact replacement_admissible h e b a (inverseWord R) (inverseWord P)
        (inverseWord z) hR.reverse hP.reverse
        ((avoids_inverseWord e R).mpr haR) ((avoids_inverseWord e P).mpr haP) hz'
    · simpa using cost_update w e (inverseWord z)
  · exact ⟨Function.update s e a, Function.update t e b, Function.update w e z,
      replacement_admissible h e a b P R z hP hR haP haR hz, cost_update w e z⟩

theorem readWalk_congr_of_mem (w w' : E → Word α) (P : Word E)
    (hw : ∀ d ∈ P, w d.1 = w' d.1) : readWalk w P = readWalk w' P := by
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d hd
  simp only [orientedWord, hw d hd]

theorem readWalk_compressed_avoiding [DecidableEq E] (w : E → Word α)
    {I : Word E} (hne : I ≠ []) (P : Word E)
    (havoid : ∀ d ∈ P, d.1 ∉ I.map Prod.fst) :
    readWalk (compressedWords w I (I.getLast hne)) P = readWalk w P := by
  apply readWalk_congr_of_mem
  intro d hd
  have hm := havoid d hd
  have hneq : d.1 ≠ (I.getLast hne).1 := by
    intro he
    apply hm
    exact List.mem_map.mpr ⟨I.getLast hne, List.getLast_mem hne, he.symm⟩
  simp only [compressedWords, if_neg hneq, if_neg hm]

theorem avoids_last_dropLast {I : Word E} (hne : I ≠ [])
    (hEdges : (I.map Prod.fst).Nodup) : Avoids (I.getLast hne).1 I.dropLast := by
  have hn : (I.dropLast.map Prod.fst ++ [(I.getLast hne).1]).Nodup := by
    have heq : I.dropLast.map Prod.fst ++ [(I.getLast hne).1] = I.map Prod.fst := by
      simpa only [List.map_append, List.map_singleton] using
        congrArg (List.map Prod.fst) (List.dropLast_concat_getLast hne)
    rw [heq]
    exact hEdges
  have hdis := List.disjoint_of_nodup_append hn
  intro d hd he
  exact List.disjoint_left.mp hdis (List.mem_map.mpr ⟨d, hd, rfl⟩) (by simp [he])

theorem walk_dropLast {s t : E → V} {I : Word E} {a b : V}
    (hI : Walk s t I a b) (hne : I ≠ []) :
    Walk s t I.dropLast a (source s t (I.getLast hne)) := by
  have h : Walk s t (I.dropLast ++ [I.getLast hne]) a b := by
    simpa only [List.dropLast_concat_getLast hne] using hI
  obtain ⟨c, hpre, hlast⟩ := (walk_append_iff s t _ _ a b).mp h
  rcases hlast with ⟨rfl, _⟩
  exact hpre

theorem readWalk_compressed_dropLast [DecidableEq E] (w : E → Word α)
    {I : Word E} (hne : I ≠ []) (hEdges : (I.map Prod.fst).Nodup) :
    readWalk (compressedWords w I (I.getLast hne)) I.dropLast = [] := by
  have havoid := avoids_last_dropLast hne hEdges
  have hw : ∀ d ∈ I.dropLast, compressedWords w I (I.getLast hne) d.1 = [] := by
    intro d hd
    have hneq := havoid d hd
    have hm : d.1 ∈ I.map Prod.fst :=
      List.mem_map.mpr ⟨d, (List.dropLast_sublist I).subset hd, rfl⟩
    simp only [compressedWords, if_neg hneq, if_pos hm]
  rw [readWalk_congr_of_mem _ (fun _ => []) _ hw]
  suffices ∀ P : Word E, readWalk (fun _ : E => ([] : Word α)) P = [] from this _
  intro P
  induction P with
  | nil => rfl
  | cons d P ih =>
      simp only [readWalk_cons, orientedWord, inverseWord_nil, ite_self,
        List.nil_append, ih]

end Submission.Obl.RankGraphPrivateSurgery.Surgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery.Surgery

open Submission.Obl.RankGraphFoldReduction.Core

variable {α V E G : Type*} [Group G]

/-- Private-path surgery with empty labelled arcs retaining all original vertices
and arcs. The exact cost change is the same as deleting and inserting paths. -/
theorem private_surgery [Fintype V] [Fintype E] [DecidableEq E]
    {x : α → G} {k : ℕ} {s t : E → V} (lab : E → Letter α) {p : V}
    (hadm : Admissible x k s t (fun e => [lab e]) p)
    (q₀ a b q₁ : V) (R₁ I R₂ : Word E) (z : Word α)
    (hR₁ : Walk s t R₁ q₀ a) (hI : Walk s t I a b) (hne : I ≠ [])
    (hEdges : (I.map Prod.fst).Nodup) (hnd : (interiorVertices s t I).Nodup)
    (ha : a ∉ interiorVertices s t I) (hb : b ∉ interiorVertices s t I)
    (hprivate : ∀ e : E, s e ∈ interiorVertices s t I ∨ t e ∈ interiorVertices s t I →
      e ∈ I.map Prod.fst) (hR₂ : Walk s t R₂ b q₁)
    (havoid : ∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map Prod.fst)
    (hz : evaluate x z = evaluate x (readWalk (fun e => [lab e]) (R₁ ++ I ++ R₂))) :
    ∃ (s' t' : E → V) (w' : E → Word α), Admissible x k s' t' w' p ∧
      cost w' + I.length = Fintype.card E + z.length := by
  let w : E → Word α := fun e => [lab e]
  let d := I.getLast hne
  let wc := compressedWords w I d
  have hadmc : Admissible x k s t wc p :=
    compressed_admissible hadm hI hne hEdges hnd ha hb hprivate
  have hcost : cost wc = Fintype.card E := compressed_cost_unit lab hne hEdges
  have hlen : (wc d.1).length = I.length := by
    change (compressedWords w I d d.1).length = I.length
    cases hc : d.2 <;> simp [compressedWords, hc, w]
  have hlabel : orientedWord wc d = readWalk w I := by
    change orientedWord (compressedWords w I d) d = readWalk w I
    cases hc : d.2 <;> simp [orientedWord, compressedWords, hc]
  have h₁ : ∀ f ∈ R₁, f.1 ∉ I.map Prod.fst :=
    fun f hf => havoid f (List.mem_append_left R₂ hf)
  have h₂ : ∀ f ∈ R₂, f.1 ∉ I.map Prod.fst :=
    fun f hf => havoid f (List.mem_append_right R₁ hf)
  have hlastmem : d.1 ∈ I.map Prod.fst :=
    List.mem_map.mpr ⟨d, List.getLast_mem hne, rfl⟩
  have ha₁ : Avoids d.1 R₁ := by
    intro f hf he
    exact h₁ f hf (he.symm ▸ hlastmem)
  have ha₂ : Avoids d.1 R₂ := by
    intro f hf he
    exact h₂ f hf (he.symm ▸ hlastmem)
  have hpre : Walk s t (R₁ ++ I.dropLast) q₀ (source s t d) :=
    hR₁.append (walk_dropLast hI hne)
  have hpost : Walk s t R₂ (target s t d) q₁ := by
    rw [Walk.last_target hI hne]
    exact hR₂
  have hreadpre : readWalk wc (R₁ ++ I.dropLast) = readWalk w R₁ := by
    rw [readWalk_append, readWalk_compressed_avoiding w hne R₁ h₁,
      readWalk_compressed_dropLast w hne hEdges, List.append_nil]
  have hreadpost : readWalk wc R₂ = readWalk w R₂ :=
    readWalk_compressed_avoiding w hne R₂ h₂
  have hz' : evaluate x z = evaluate x (readWalk wc (R₁ ++ I.dropLast)) *
      evaluate x (orientedWord wc d) * evaluate x (readWalk wc R₂) := by
    rw [hreadpre, hlabel, hreadpost]
    simpa only [readWalk_append, evaluate_append] using hz
  obtain ⟨s', t', w', hnew, hc⟩ := replace_oriented hadmc d q₀ q₁ (R₁ ++ I.dropLast)
    R₂ z hpre hpost ((avoids_append d.1 R₁ I.dropLast).mpr
      ⟨ha₁, avoids_last_dropLast hne hEdges⟩) ha₂ hz'
  refine ⟨s', t', w', hnew, ?_⟩
  simpa only [hlen, hcost] using hc

end Submission.Obl.RankGraphPrivateSurgery.Surgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)
abbrev Dart (m : ℕ) := Fin m × Bool

def evaluate {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (W : Word n) : G :=
  (W.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

def inverseWord {n : ℕ} (W : Word n) : Word n :=
  W.reverse.map (fun d => (d.1, !d.2))

def exterior {n : ℕ} (A : Finset (Fin n)) (W : Word n) : Word n :=
  W.filter (fun d => decide (d.1 ∉ A))

def isWalk {v m : ℕ} (s t : Fin m → Fin v) (P : List (Dart m))
    (a b : Fin v) : Prop :=
  List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1)
    ([(a, a)] ++ P.map (fun d => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++
      [(b, b)])

def readWalk {n m : ℕ} (w : Fin m → Word n) (P : List (Dart m)) : Word n :=
  (P.map (fun d => if d.2 then w d.1 else inverseWord (w d.1))).flatten

def readLetters {n m : ℕ} (l : Fin m → Letter n) (P : List (Dart m)) : Word n :=
  readWalk (fun e => [l e]) P

def graphConnected {v m : ℕ} (s t : Fin m → Fin v) : Prop :=
  ∀ a b : Fin v,
    Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b

def graphCost {n m : ℕ} (w : Fin m → Word n) : ℕ :=
  (List.ofFn (fun e => (w e).length)).sum

def admissible {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ) {v m : ℕ}
    (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v) : Prop :=
  graphConnected s t ∧ m + 1 ≤ v + k ∧
    ∀ g : G, ∃ P : List (Dart m), isWalk s t P p p ∧ evaluate x (readWalk w P) = g

def minimumGraph {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ)
    {m : ℕ} (w : Fin m → Word n) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissible x k s₂ t₂ w₂ p₂ → graphCost w ≤ graphCost w₂

def unitAdmissible {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k : ℕ)
    {v m : ℕ} (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v) : Prop :=
  admissible x k s t (fun e => [l e]) p

def minimumCost {n : ℕ} {G : Type} [Group G] (x : Fin n → G) (k c : ℕ) : Prop :=
  ∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
    admissible x k s₂ t₂ w₂ p₂ → c ≤ graphCost w₂

def linearlyReduced {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (A : Finset (Fin n)) (W : Word n) : Prop :=
  ∀ (before inside after : Word n) (u : Fin n) (b : Bool),
    W = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A →
      (∀ d ∈ inside, d.1 ∈ A) → evaluate x inside ≠ 1

def nonbacktracking {m : ℕ} (P : List (Dart m)) : Prop :=
  List.IsChain (fun d e : Dart m => d ≠ (e.1, !e.2)) P

def saturated {n m : ℕ} (A : Finset (Fin n)) (w : Fin m → Word n) : Prop :=
  ∀ e : Fin m, (((w e).map (fun d => d.1)).toFinset \ A).card ≤ 30 →
    ((w e).map (fun d => d.1)).toFinset ⊆ A

def shortSegmentProperty {n : ℕ} {G : Type} [Group G] (x : Fin n → G)
    (A : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, j ∉ A → ∀ W : Word n,
    evaluate x W = x j → linearlyReduced x A W → (exterior A W).length ≠ 1 →
      ∃ pre Q post z : Word n, W = pre ++ Q ++ post ∧
        88 ≤ (exterior A Q).length ∧ ((exterior A Q).map (fun d => d.1)).Nodup ∧
        (∀ d : Letter n, Q.head? = some d → d.1 ∉ A) ∧
        (∀ d : Letter n, Q.getLast? = some d → d.1 ∉ A) ∧
        1 ≤ z.length ∧ z.length ≤ 12 ∧ evaluate x z = evaluate x Q

def arcInterior {v m : ℕ} (t : Fin m → Fin v) (a : List (Fin m)) : List (Fin v) :=
  a.dropLast.map t

/-- Positive arc paths partition the edges; their interior vertices are fresh and disjoint. -/
def subdivisionCertificate {n v m v₁ m₁ : ℕ} (s t : Fin m → Fin v)
    (w : Fin m → Word n) (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Letter n)
    (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)) : Prop :=
  (List.ofFn arcs).flatten.Nodup ∧
  (∀ e : Fin m₁, e ∈ (List.ofFn arcs).flatten) ∧
  ∀ e : Fin m,
    isWalk s₁ t₁ ((arcs e).map (fun f => (f, true))) (i (s e)) (i (t e)) ∧
    (arcs e).map l = w e ∧
    (arcInterior t₁ (arcs e)).Nodup ∧
    (∀ z ∈ arcInterior t₁ (arcs e), ∀ u : Fin v, z ≠ i u) ∧
    ∀ f : Fin m, e ≠ f → ∀ z : Fin v₁,
      z ∈ arcInterior t₁ (arcs e) → z ∉ arcInterior t₁ (arcs f)

def pathInterior {v m : ℕ} (s t : Fin m → Fin v) (I : List (Dart m)) : List (Fin v) :=
  I.dropLast.map (fun d => if d.2 then t d.1 else s d.1)

/-- A private interval may have coincident endpoints, but has no repeated interior vertex. -/
def privateInterval {v m : ℕ} (s t : Fin m → Fin v) (p a b : Fin v)
    (I : List (Dart m)) : Prop :=
  isWalk s t I a b ∧
  (I.map (fun d => d.1)).Nodup ∧
  (pathInterior s t I).Nodup ∧
  (∀ z ∈ pathInterior s t I, z ≠ a ∧ z ≠ b ∧ z ≠ p) ∧
  ∀ e : Fin m, s e ∈ pathInterior s t I ∨ t e ∈ pathInterior s t I →
    e ∈ I.map (fun d => d.1)

def subdivisionContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v),
    (∀ e : Fin m, w e ≠ []) → admissible x k s t w p →
    ∃ (v₁ m₁ : ℕ) (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Letter n)
      (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)),
      unitAdmissible x k s₁ t₁ l (i p) ∧ m₁ = graphCost w ∧
      subdivisionCertificate s t w s₁ t₁ l i arcs

def foldReductionContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v)
    (A : Finset (Fin n)) (g : G),
    unitAdmissible x k s t l p → minimumCost x k m →
    ∃ P : List (Dart m), isWalk s t P p p ∧ evaluate x (readLetters l P) = g ∧
      nonbacktracking P ∧ linearlyReduced x A (readLetters l P)

def privateSegmentContract : Prop :=
  ∀ (n v m v₁ m₁ : ℕ) (s t : Fin m → Fin v) (w : Fin m → Word n)
    (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Letter n)
    (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)) (p : Fin v)
    (A : Finset (Fin n)),
    (∀ e : Fin m, w e ≠ []) → subdivisionCertificate s t w s₁ t₁ l i arcs →
    saturated A w → ∀ P : List (Dart m₁),
    isWalk s₁ t₁ P (i p) (i p) → nonbacktracking P →
    (exterior A (readLetters l P)).length ≠ 1 ∧
    ∀ pre Q post : Word n, readLetters l P = pre ++ Q ++ post →
      88 ≤ (exterior A Q).length → ((exterior A Q).map (fun d => d.1)).Nodup →
      (∀ d : Letter n, Q.head? = some d → d.1 ∉ A) →
      (∀ d : Letter n, Q.getLast? = some d → d.1 ∉ A) →
      ∃ (a b q₀ q₁ : Fin v₁) (R₁ I R₂ : List (Dart m₁)),
        isWalk s₁ t₁ R₁ q₀ a ∧ privateInterval s₁ t₁ (i p) a b I ∧
        isWalk s₁ t₁ R₂ b q₁ ∧ 31 ≤ I.length ∧
        (∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map (fun e => e.1)) ∧
        readLetters l (R₁ ++ I ++ R₂) = Q

def privateSurgeryContract : Prop :=
  ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
    (s t : Fin m → Fin v) (l : Fin m → Letter n) (p : Fin v),
    unitAdmissible x k s t l p →
    ∀ (q₀ a b q₁ : Fin v) (R₁ I R₂ : List (Dart m)) (z : Word n),
    isWalk s t R₁ q₀ a → privateInterval s t p a b I → isWalk s t R₂ b q₁ →
    (∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map (fun e => e.1)) →
    1 ≤ z.length → z.length < I.length →
    evaluate x z = evaluate x (readLetters l (R₁ ++ I ++ R₂)) →
    ∃ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → Word n) (p₂ : Fin v₂),
      admissible x k s₂ t₂ w₂ p₂ ∧ graphCost w₂ < m ∧
      graphCost w₂ + I.length = m + z.length

end Submission.Obl.RankGraphPrivateSurgery


set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSurgery

/-- The exact private-path surgery contract, using empty labelled retained arcs. -/
theorem privateSurgery_proved : privateSurgeryContract := by
  intro n G instG x k v m s t l p hadm q₀ a b q₁ R₁ I R₂ z hR₁ hI hR₂ havoid
    hzpos hzshort hz
  have hne : I ≠ [] := by intro he; simp [he] at hzshort
  have ha : a ∉ Surgery.interiorVertices s t I := by
    intro h
    exact (hI.2.2.2.1 a h).1 rfl
  have hb : b ∉ Surgery.interiorVertices s t I := by
    intro h
    exact (hI.2.2.2.1 b h).2.1 rfl
  obtain ⟨s', t', w', hnew, hcost⟩ := Surgery.private_surgery l
    ((Submission.Obl.RankGraphFoldReduction.admissible_iff_core x k s t _ p).mp hadm)
    q₀ a b q₁ R₁ I R₂ z
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t R₁ q₀ a).mp hR₁)
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t I a b).mp hI.1)
    hne hI.2.1 hI.2.2.1 ha hb hI.2.2.2.2
    ((Submission.Obl.RankGraphFoldReduction.isWalk_iff_core s t R₂ b q₁).mp hR₂)
    havoid hz
  have hc : graphCost w' + I.length = m + z.length := by
    rw [show graphCost w' = Submission.Obl.RankGraphFoldReduction.Core.cost w' from
      Submission.Obl.RankGraphFoldReduction.graphCost_eq_core w']
    simpa only [Fintype.card_fin] using hcost
  refine ⟨v, m, s', t', w', p,
    (Submission.Obl.RankGraphFoldReduction.admissible_iff_core x k s' t' w' p).mpr hnew,
    ?_, hc⟩
  omega

end Submission.Obl.RankGraphPrivateSurgery

theorem Submission.RankGraphPrivateSurgery : ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ) (s t : Fin m → Fin v) (l : Fin m → Fin n × Bool) (p : Fin v), ((∀ a b : Fin v, Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b) ∧ m + 1 ≤ v + k ∧ (∀ g : G, ∃ P : List (Fin m × Bool), (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(p, p)] ++ (P).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)])) ∧ ((((((P).map (fun d : Fin m × Bool => if d.2 then (fun e : Fin m => [l e]) d.1 else (((fun e : Fin m => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g)) → ∀ (q₀ a b q₁ : Fin v) (R₁ I R₂ : List (Fin m × Bool)) (z : List (Fin n × Bool)), (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(q₀, q₀)] ++ (R₁).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(a, a)])) → ((List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(a, a)] ++ (I).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(b, b)])) ∧ ((I).map (fun d : Fin m × Bool => d.1)).Nodup ∧ ((((I).dropLast).map (fun d : Fin m × Bool => if d.2 then t d.1 else s d.1))).Nodup ∧ (∀ z ∈ (((I).dropLast).map (fun d : Fin m × Bool => if d.2 then t d.1 else s d.1)), z ≠ a ∧ z ≠ b ∧ z ≠ p) ∧ ∀ e : Fin m, s e ∈ (((I).dropLast).map (fun d : Fin m × Bool => if d.2 then t d.1 else s d.1)) ∨ t e ∈ (((I).dropLast).map (fun d : Fin m × Bool => if d.2 then t d.1 else s d.1)) → e ∈ (I).map (fun d : Fin m × Bool => d.1)) → (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(b, b)] ++ (R₂).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(q₁, q₁)])) → (∀ d ∈ R₁ ++ R₂, d.1 ∉ I.map (fun e : Fin m × Bool => e.1)) → 1 ≤ z.length → z.length < I.length → (((z).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = ((((((R₁ ++ I ++ R₂).map (fun d : Fin m × Bool => if d.2 then (fun e : Fin m => [l e]) d.1 else (((fun e : Fin m => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) → ∃ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → List (Fin n × Bool)) (p₂ : Fin v₂), ((∀ a b : Fin v₂, Relation.EqvGen (fun u z : Fin v₂ => ∃ e : Fin m₂, s₂ e = u ∧ t₂ e = z) a b) ∧ m₂ + 1 ≤ v₂ + k ∧ (∀ g : G, ∃ P : List (Fin m₂ × Bool), (List.IsChain (fun u z : Fin v₂ × Fin v₂ => u.2 = z.1) ([(p₂, p₂)] ++ (P).map (fun d : Fin m₂ × Bool => if d.2 then (s₂ d.1, t₂ d.1) else (t₂ d.1, s₂ d.1)) ++ [(p₂, p₂)])) ∧ ((((((P).map (fun d : Fin m₂ × Bool => if d.2 then (w₂) d.1 else (((w₂) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g)) ∧ ((List.ofFn (fun e : Fin m₂ => ((w₂) e).length)).sum) < m ∧ ((List.ofFn (fun e : Fin m₂ => ((w₂) e).length)).sum) + I.length = m + z.length := by
  exact Submission.Obl.RankGraphPrivateSurgery.privateSurgery_proved
