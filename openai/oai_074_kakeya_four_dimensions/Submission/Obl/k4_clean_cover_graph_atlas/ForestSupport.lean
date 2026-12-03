-- Adapted from this LOT tree, o173, session x0598, commit 73bbfb73,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/ForestSupport.lean (namespace renamed).

import Submission.Obl.k4_finite_forest_width_selection.ForestCombinatorics
import Mathlib

namespace Submission.Obl.k4_clean_cover_graph_atlas

open Set MeasureTheory
open Submission.Obl.k4_finite_forest_width_selection

/-- A reflexive transitive parent relation holds from a packet to each of its ancestors. -/
theorem forest_ancestor_relation {C : ℕ} (lev : Fin C → ℕ) (par : Fin C → Fin C)
    (hpar : ∀ b, 0 < lev b → lev (par b) + 1 = lev b)
    (R : Fin C → Fin C → Prop) (hrefl : ∀ b, R b b)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ b, 0 < lev b → R b (par b)) (b : Fin C) (i : ℕ) (hi : i ≤ lev b) :
    R b (forestAncestor lev par b i) := by
  have hiter : ∀ n b, n ≤ lev b → R b (par^[n] b) := by
    intro n
    induction n with
    | zero => intro b _; simpa using hrefl b
    | succ n ih =>
      intro b hn
      have hb : 0 < lev b := by omega
      have hp := hpar b hb
      rw [Function.iterate_succ_apply]
      exact htrans _ _ _ (hstep b hb) (ih (par b) (by omega))
  exact hiter _ b (Nat.sub_le _ _)

/-- A terminal incidence belongs to an ancestor at each earlier actual level, with
its original world and its original witness measure unchanged. -/
theorem exists_incidence_ancestor {C : ℕ} {Γ X : Type*}
    (lev : Fin C → ℕ) (par : Fin C → Fin C) (γ : Fin C → Γ) (F : Fin C → Set X)
    (hpar : ∀ b, 0 < lev b → lev (par b) + 1 = lev b)
    (hγ : ∀ b, 0 < lev b → γ (par b) = γ b)
    (hF : ∀ b, 0 < lev b → F b ⊆ F (par b))
    (b : Fin C) (i : ℕ) (hi : i ≤ lev b) :
    ∃ a, lev a = i ∧ γ a = γ b ∧ F b ⊆ F a := by
  have hrel := forest_ancestor_relation lev par hpar
    (fun a b => γ a = γ b ∧ F a ⊆ F b)
    (fun _ => ⟨rfl, Subset.rfl⟩)
    (fun _ _ _ hab hbc => ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩)
    (fun b hb => ⟨(hγ b hb).symm, hF b hb⟩) b i hi
  exact ⟨forestAncestor lev par b i, forestAncestor_level hpar b i hi, hrel.1.symm, hrel.2⟩

/-- An interior point of one dyadic block can belong to the closed block of another
index at the same scale only when the two indices agree. -/
theorem block_index_eq_of_interior {q t : ℝ} (hq : 0 < q) (a b : ℕ)
    (ha : t ∈ Ioo ((a : ℝ) / q) (((a : ℝ) + 1) / q))
    (hb : t ∈ Icc ((b : ℝ) / q) (((b : ℝ) + 1) / q)) : a = b := by
  have ha1 := (div_lt_iff₀ hq).mp ha.1
  have ha2 := (lt_div_iff₀ hq).mp ha.2
  have hb1 := (div_le_iff₀ hq).mp hb.1
  have hb2 := (le_div_iff₀ hq).mp hb.2
  rcases lt_trichotomy a b with hab | hab | hab
  · have hcast : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
    exfalso; nlinarith
  · exact hab
  · have hcast : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hab
    exfalso; nlinarith

/-- Away from block endpoints, the terminal witness and the current trajectory
assignment identify the same old packet. -/
theorem terminal_mem_old_packet {C : ℕ} {Γ X : Type*}
    (lev : Fin C → ℕ) (par : Fin C → Fin C) (γ : Fin C → Γ)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (A : Fin C → Set X) (F : Fin C → Set (X × ℝ))
    (hpar : ∀ b, 0 < lev b → lev (par b) + 1 = lev b)
    (hγ : ∀ b, 0 < lev b → γ (par b) = γ b)
    (hF : ∀ b, 0 < lev b → F b ⊆ F (par b))
    (hcover : ∀ b p, p ∈ F b → p.1 ∈ A b ∧
      p.2 ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b)) (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)))
    (hdisj : ∀ a b, a ≠ b → lev a = lev b → γ a = γ b → j a = j b → Disjoint (A a) (A b))
    (old terminal : Fin C) (hi : lev old ≤ lev terminal) (hworld : γ terminal = γ old)
    (p : X × ℝ) (hp : p ∈ F terminal) (hA : p.1 ∈ A old)
    (ht : p.2 ∈ Ioo ((j old : ℝ) / (2 : ℝ) ^ T (lev old))
      (((j old : ℝ) + 1) / (2 : ℝ) ^ T (lev old))) : p ∈ F old := by
  obtain ⟨a, hlev, hγa, hFa⟩ := exists_incidence_ancestor lev par γ F hpar hγ hF terminal (lev old) hi
  have hpa := hFa hp
  obtain ⟨hpA, hpt⟩ := hcover a p hpa
  rw [hlev] at hpt
  have hj : j old = j a := block_index_eq_of_interior (by positivity) _ _ ht hpt
  have hworld' : γ old = γ a := (hγa.trans hworld).symm
  have he : old = a := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj old a hne hlev.symm hworld' hj) hA hpA
  rw [he]
  exact hpa

/-- The endpoint exception in the terminal-to-old packet identification has zero
mass under the original unnormalized product law. -/
theorem old_packet_support_of_terminal {C : ℕ} {Γ X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν]
    (lev : Fin C → ℕ) (par : Fin C → Fin C) (γ : Fin C → Γ)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (A : Fin C → Set X) (F : Fin C → Set (X × ℝ))
    (hpar : ∀ b, 0 < lev b → lev (par b) + 1 = lev b)
    (hγ : ∀ b, 0 < lev b → γ (par b) = γ b)
    (hF : ∀ b, 0 < lev b → F b ⊆ F (par b))
    (hcover : ∀ b p, p ∈ F b → p.1 ∈ A b ∧
      p.2 ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b)) (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)))
    (hdisj : ∀ a b, a ≠ b → lev a = lev b → γ a = γ b → j a = j b → Disjoint (A a) (A b))
    (old : Fin C) (hFm : MeasurableSet (F old)) (V : Set (X × ℝ))
    (hV : ∀ p ∈ V, p.1 ∈ A old ∧
      p.2 ∈ Icc ((j old : ℝ) / (2 : ℝ) ^ T (lev old))
        (((j old : ℝ) + 1) / (2 : ℝ) ^ T (lev old)) ∧
      ∃ terminal, lev old ≤ lev terminal ∧ γ terminal = γ old ∧ p ∈ F terminal) :
    ((ν.prod volume).restrict V) (F old)ᶜ = 0 := by
  let ta := (j old : ℝ) / (2 : ℝ) ^ T (lev old)
  let tb := ((j old : ℝ) + 1) / (2 : ℝ) ^ T (lev old)
  have hnull : (ν.prod volume) (univ ×ˢ ({ta, tb} : Set ℝ)) = 0 := by
    have hpair : volume ({ta, tb} : Set ℝ) = 0 := by
      have he : ({ta, tb} : Set ℝ) = {ta} ∪ {tb} := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] <;> tauto
      rw [he]
      apply le_antisymm
      · exact (measure_union_le _ _).trans (by simp)
      · exact zero_le
    rw [Measure.prod_prod, hpair, mul_zero]
  rw [Measure.restrict_apply hFm.compl]
  apply measure_mono_null (t := univ ×ˢ ({ta, tb} : Set ℝ)) _ hnull
  intro p hp
  obtain ⟨hA, ht, terminal, hlev, hworld, hmem⟩ := hV p hp.2
  refine ⟨mem_univ _, ?_⟩
  by_cases hta : p.2 = ta
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inl hta
  by_cases htb : p.2 = tb
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr htb
  have hinterior : p.2 ∈ Ioo ta tb :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
  exact False.elim (hp.1 (terminal_mem_old_packet lev par γ T j A F hpar hγ hF hcover hdisj
    old terminal hlev hworld p hmem hA hinterior))

end Submission.Obl.k4_clean_cover_graph_atlas
