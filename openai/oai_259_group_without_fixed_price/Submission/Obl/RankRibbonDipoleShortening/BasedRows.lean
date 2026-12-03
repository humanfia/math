import Mathlib
import Submission.Lib.RankWordMatching.RowWords
import Submission.Obl.RankMarkedCut.InversePorts

/-! Based inverse boundary identities for dipole cancellation. -/

namespace Submission.Obl.RankRibbonDipoleShortening

open Submission.Lib.RankWordMatching

variable {X Y : Type*}

/-- A cyclic spelling with distinct labels has a unique cut at any chosen label. -/
theorem eq_of_isRotated_head (f : X → Y) (a b : X) (U V : List X)
    (hnd : ((a :: U).map f).Nodup)
    (hr : List.IsRotated (a :: U) (b :: V)) (hab : f a = f b) :
    a :: U = b :: V := by
  obtain ⟨k, hk⟩ := hr
  have hpos : 0 < (a :: U).length := by simp
  have hkm : k % (a :: U).length < (a :: U).length := Nat.mod_lt _ hpos
  have hm : k % (a :: U).length < ((a :: U).map f).length := by simpa using hkm
  have hz : 0 < ((a :: U).map f).length := by simp
  have hhead : ((a :: U).map f)[k % (a :: U).length] = f a := by
    have hh := congrArg List.head? (congrArg (List.map f) hk)
    rw [List.map_rotate, ← List.rotate_mod, List.length_map,
      List.head?_rotate hm, List.getElem?_eq_getElem hm] at hh
    have he : ((a :: U).map f)[k % (a :: U).length] = f b := by
      simpa only [List.map_cons, List.head?_cons, Option.some.injEq] using hh
    exact he.trans hab.symm
  have hzero : k % (a :: U).length = 0 := by
    exact (hnd.getElem_inj_iff (hi := hm) (hj := hz)).mp (by simpa using hhead)
  rw [← hk, ← List.rotate_mod, hzero, List.rotate_zero]

/-- The cyclic inverse of a based word, cut at its inverse initial letter. -/
theorem based_inverse_of_isRotated {V : Type*} (a : V × Bool)
    (U V' : Word V) (hnd : ((inverseLetter a :: inverseWord U).map Prod.fst).Nodup)
    (hr : List.IsRotated (inverseWord (a :: U)) (inverseLetter a :: V')) :
    inverseLetter a :: V' = inverseLetter a :: inverseWord U := by
  have hcut : List.IsRotated (inverseLetter a :: inverseWord U)
      (inverseWord (a :: U)) := by
    simpa [inverseWord] using
      (List.IsRotated.cons_append_singleton (a := inverseLetter a)
        (l := inverseWord U))
  exact (eq_of_isRotated_head Prod.fst _ _ _ _ hnd (hcut.trans hr) rfl).symm

variable {n : ℕ}

/-- All occurrences of an oriented positive row have its chosen sign. -/
theorem orientedRow_sign (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (b : Bool) (k : ℕ) {a : Fin n × Bool} (ha : a ∈ orientedRow c t b k) :
    a.2 = b := by
  cases b <;>
    simp only [orientedRow, Bool.false_eq_true, if_false, if_true, List.mem_rotate,
      inverseWord, List.mem_map, List.mem_reverse, rowWord, List.mem_ofFn,
      inverseLetter] at ha <;> aesop

/-- Two opposite occurrences in the same injective row determine inverse based spellings. -/
theorem based_same_row_inverse (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (hc : Function.Injective (c t)) (b b' : Bool) (k k' : ℕ)
    (a : Fin n × Bool) (U V : Word (Fin n))
    (hU : a :: U = orientedRow c t b k)
    (hV : inverseLetter a :: V = orientedRow c t b' k') :
    inverseLetter a :: V = inverseLetter a :: inverseWord U := by
  have hb : a.2 = b := orientedRow_sign c t b k (by rw [← hU]; simp)
  have hb' : (inverseLetter a).2 = b' :=
    orientedRow_sign c t b' k' (by rw [← hV]; simp)
  have hsign : b' = !b := by simpa only [inverseLetter, hb] using hb'.symm
  have hbase : orientedRow c t b' 0 = inverseWord (orientedRow c t b 0) := by
    rw [hsign]
    cases b <;> simp [orientedRow]
  have hu : List.IsRotated (orientedRow c t b 0) (a :: U) := by
    rw [hU]
    exact ⟨k, by simp [orientedRow]⟩
  have hv : List.IsRotated (inverseWord (orientedRow c t b 0)) (inverseLetter a :: V) := by
    rw [← hbase, hV]
    exact ⟨k', by simp [orientedRow]⟩
  have hr : List.IsRotated (inverseWord (a :: U)) (inverseLetter a :: V) :=
    (hu.reverse.map inverseLetter).symm.trans hv
  have hcut : List.IsRotated (inverseLetter a :: inverseWord U) (inverseWord (a :: U)) := by
    simpa [inverseWord] using
      (List.IsRotated.cons_append_singleton (a := inverseLetter a) (l := inverseWord U))
  have hn : ((a :: U).map Prod.fst).Nodup := by
    rw [hU]
    exact nodup_orientedRow_indices c t hc b k
  have hni := nodup_inverseWord_indices (a :: U) hn
  exact based_inverse_of_isRotated a U V ((hcut.map Prod.fst).nodup_iff.mpr hni) hr

/-- The full inverse boundary has the required based conjugacy in any group. -/
theorem based_same_row_value {L : Type*} [Group L]
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (y : Fin n → L)
    (hc : Function.Injective (c t)) (b b' : Bool) (k k' : ℕ)
    (a : Fin n × Bool) (U V : Word (Fin n))
    (hU : a :: U = orientedRow c t b k)
    (hV : inverseLetter a :: V = orientedRow c t b' k') :
    value y (inverseLetter a :: V) =
      (letterValue y a)⁻¹ * (value y (a :: U))⁻¹ * letterValue y a := by
  rw [based_same_row_inverse c t hc b b' k k' a U V hU hV]
  simp only [value_cons, letterValue_inverseLetter, value_inverseWord]
  group

/-- Changing the cut of a port list changes only the starting point of its row. -/
theorem rebased_ports_orientedRow {D : Type*}
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (b : Bool) (k : ℕ)
    (l : D → Fin n × Bool) (g : D → Word (Fin n)) (P Q : List D)
    (hP : P.flatMap (fun i => [l i] ++ g i) = orientedRow c t b k)
    (hr : List.IsRotated P Q) :
    ∃ k', Q.flatMap (fun i => [l i] ++ g i) = orientedRow c t b k' := by
  have hbase : List.IsRotated (orientedRow c t b 0)
      (P.flatMap (fun i => [l i] ++ g i)) := by
    rw [hP]
    exact ⟨k, by simp [orientedRow]⟩
  obtain ⟨k', hk'⟩ := hbase.trans
    (Submission.Obl.RankMarkedCut.flatMap_isRotated _ hr)
  exact ⟨k', by simpa [orientedRow] using hk'.symm⟩

/-- Based boundary values at paired same-row ports have inverse conjugacy. -/
theorem based_port_row_value {D L : Type*} [Group L]
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (y : Fin n → L)
    (hc : Function.Injective (c t)) (b b' : Bool) (k k' : ℕ)
    (l : D → Fin n × Bool) (g : D → Word (Fin n)) (P Q : List D)
    (i j : D) (U V : List D)
    (hP : P.flatMap (fun a => [l a] ++ g a) = orientedRow c t b k)
    (hQ : Q.flatMap (fun a => [l a] ++ g a) = orientedRow c t b' k')
    (hU : List.IsRotated P (i :: U)) (hV : List.IsRotated Q (j :: V))
    (hij : l j = inverseLetter (l i)) :
    value y ((j :: V).flatMap (fun a => [l a] ++ g a)) =
      (letterValue y (l i))⁻¹ *
        (value y ((i :: U).flatMap (fun a => [l a] ++ g a)))⁻¹ * letterValue y (l i) := by
  obtain ⟨m, hm⟩ := rebased_ports_orientedRow c t b k l g P (i :: U) hP hU
  obtain ⟨m', hm'⟩ := rebased_ports_orientedRow c t b' k' l g Q (j :: V) hQ hV
  simpa only [List.flatMap_cons, List.singleton_append, List.cons_append, List.nil_append, hij] using
    based_same_row_value c t y hc b b' m m' (l i)
      (g i ++ U.flatMap (fun a => [l a] ++ g a))
      (g j ++ V.flatMap (fun a => [l a] ++ g a)) hm (by
        simpa only [List.flatMap_cons, List.singleton_append, List.cons_append, List.nil_append, hij] using hm')

end Submission.Obl.RankRibbonDipoleShortening
