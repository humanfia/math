import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Common

namespace Submission.Obl.DeploymentSubdivision

variable {Γ : Type} [Group Γ]

/-- Factor words exist from the stated subgroup-generation hypothesis. -/
theorem exists_factor_word (L B : Subgroup Γ)
    (hgen : Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) = ⊤) (g : Γ) :
    ∃ w : List Γ, w.prod = g ∧ ∀ a ∈ w, a ∈ L ∨ a ∈ B := by
  have hg : g ∈ Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact ⟨[g], by simp, by simpa using hg⟩
  | one => exact ⟨[], rfl, by simp⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨w, hw, hwl⟩ := ihg
    obtain ⟨v, hv, hvl⟩ := ihh
    refine ⟨w ++ v, by simp [hw, hv], ?_⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hwl a) (hvl a)
  | inv g _ ih =>
    obtain ⟨w, hw, hwl⟩ := ih
    refine ⟨(w.map Inv.inv).reverse, by rw [← List.prod_inv_reverse, hw], ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact (hwl b hb).elim (fun h => Or.inl (L.inv_mem h))
      (fun h => Or.inr (B.inv_mem h))

/-- All prefixes, including the empty prefix, serve as the internal sheets of a word. -/
abbrev Nodes {A : Type} (w : A → List Γ) := Σ i : A, Fin ((w i).length + 1)

abbrev Vertices {A : Type} (w : A → List Γ) := Option (Nodes w)

def potential {A : Type} (w : A → List Γ) : Vertices w → Γ
  | none => 1
  | some ⟨i, j⟩ => ((w i).take j).prod⁻¹

def parent {A : Type} (w : A → List Γ) (v : Nodes w) : Vertices w :=
  if h : v.2.val = 0 then none else some ⟨v.1, ⟨v.2.val - 1, by omega⟩⟩

@[simp] theorem potential_none {A : Type} (w : A → List Γ) : potential w none = 1 := rfl

@[simp] theorem potential_last {A : Type} (w : A → List Γ) (i : A) :
    potential w (some ⟨i, Fin.last (w i).length⟩) = (w i).prod⁻¹ := by
  simp [potential]

theorem potential_parent_step {A : Type} (w : A → List Γ) (L B : Subgroup Γ)
    (hw : ∀ i a, a ∈ w i → a ∈ L ∨ a ∈ B) (v : Nodes w) :
    potential w (some v) * (potential w (parent w v))⁻¹ ∈ L ∨
      potential w (some v) * (potential w (parent w v))⁻¹ ∈ B := by
  obtain ⟨i, ⟨j, hj⟩⟩ := v
  by_cases hz : j = 0
  · subst j
    simp [potential, parent]
  · have hj' : j - 1 < (w i).length := by omega
    have he : j = (j - 1) + 1 := by omega
    have ha := hw i ((w i)[j - 1]) (List.getElem_mem hj')
    have hid : potential w (some ⟨i, ⟨j, hj⟩⟩) *
        (potential w (parent w ⟨i, ⟨j, hj⟩⟩))⁻¹ = ((w i)[j - 1])⁻¹ := by
      simp only [potential, parent, hz, ↓reduceDIte, inv_inv]
      have hh := List.prod_take_succ (w i) (j - 1) hj'
      rw [← he] at hh
      rw [hh, mul_inv_rev, inv_mul_cancel_right]
    rw [hid]
    exact ha.elim (fun h => Or.inl (L.inv_mem h)) (fun h => Or.inr (B.inv_mem h))

end Submission.Obl.DeploymentSubdivision
