import ChallengeDeps
import Submission.Helpers
import Submission.Obl.Root.BaseEdges
import Submission.Obl.p3__max_neighbors
import Submission.Obl.p3__deletion
import Submission.Obl.p3__edge_dihedral

open Imo2022P3
open scoped Finset
open Fin.NatCast

namespace Submission.Obl.Root

/-- A cyclic arrangement of `S` in which every two neighbours have a product of the form
`x ^ 2 + x + k` for some natural number `x` (possibly `0`). -/
def Good (k : ℕ) (S : Finset ℕ) (p : Fin S.card ≃ ↥S) : Prop :=
  ∀ i : Fin S.card, ∃ x : ℕ, (p i : ℕ) * (p (finRotate S.card i) : ℕ) = x ^ 2 + x + k

lemma condition_imp_good {k : ℕ} {S : Finset ℕ} {p : Fin S.card ≃ ↥S}
    (h : Condition k S p) : Good k S p := by
  intro i
  obtain ⟨x, -, hx⟩ := h i
  refine ⟨x, ?_⟩
  have hidx := finRotate_apply (n := S.card) i
  rw [hidx]
  exact hx

/-- Two valid arrangements of the same finite set of odd primes have the same set of
unordered adjacent pairs.  Proved by strong induction on the number of elements: delete
the largest prime `x`, join its two neighbours, apply the induction hypothesis to the
reduced arrangements, and restore the two edges through `x`. -/
theorem same_edges_aux : ∀ (n : ℕ) (k : ℕ) (S : Finset ℕ), S.card = n →
    (∀ q ∈ S, Odd q ∧ Nat.Prime q) →
    ∀ (p₁ p₂ : Fin S.card ≃ ↥S), Good k S p₁ → Good k S p₂ →
      (Finset.univ.image (fun j : Fin S.card =>
        ({((p₁ j : ℕ)), ((p₁ (finRotate S.card j) : ℕ))} : Finset ℕ)))
      = (Finset.univ.image (fun j : Fin S.card =>
        ({((p₂ j : ℕ)), ((p₂ (finRotate S.card j) : ℕ))} : Finset ℕ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k S hcard hS p₁ p₂ g₁ g₂
    by_cases hn : n ≤ 3
    · exact base_edges S p₁ p₂ (by omega)
    · have hn4 : 4 ≤ n := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let x : ℕ := S.max' hne
      have hxS : x ∈ S := by dsimp only [x]; exact S.max'_mem hne
      have hxle : ∀ a ∈ S, a ≤ x := by
        intro a ha; dsimp only [x]; exact S.le_max' a ha
      let i₁ : Fin S.card := p₁.symm ⟨x, hxS⟩
      let i₂ : Fin S.card := p₂.symm ⟨x, hxS⟩
      have hi₁ : (p₁ i₁ : ℕ) = x := by simp [i₁]
      have hi₂ : (p₂ i₂ : ℕ) = x := by simp [i₂]
      have hmax₁ : ∀ j, (p₁ j : ℕ) ≤ (p₁ i₁ : ℕ) := fun j => by
        simpa [hi₁] using hxle _ (p₁ j).2
      have hmax₂ : ∀ j, (p₂ j : ℕ) ≤ (p₂ i₂ : ℕ) := fun j => by
        simpa [hi₂] using hxle _ (p₂ j).2
      have hprime : Nat.Prime x := (hS x hxS).2
      have hnb := Submission.p3.max_neighbors k S (by omega) hS p₁ p₂ g₁ g₂ i₁ i₂ hmax₁ hmax₂
      obtain ⟨q₁, hq₁g, hq₁f, hq₁i⟩ :=
        Submission.p3.deletion k S p₁ i₁ x (by omega)
          (fun j => by simpa [hi₁] using hxle _ (p₁ j).2) hi₁ hprime g₁
      obtain ⟨q₂, hq₂g, hq₂f, hq₂i⟩ :=
        Submission.p3.deletion k S p₂ i₂ x (by omega)
          (fun j => by simpa [hi₂] using hxle _ (p₂ j).2) hi₂ hprime g₂
      have hcard' : (S.erase x).card = n - 1 := by
        rw [Finset.card_erase_of_mem hxS, hcard]
      have hS' : ∀ q ∈ S.erase x, Odd q ∧ Nat.Prime q :=
        fun q hq => hS q (Finset.mem_of_mem_erase hq)
      have hIH := ih (n - 1) (by omega) k (S.erase x) hcard' hS' q₁ q₂ hq₁g hq₂g
      have hJ : ({((p₁ (finRotate S.card i₁) : ℕ)), ((p₁ ((finRotate S.card).symm i₁) : ℕ))} : Finset ℕ)
              = ({((p₂ (finRotate S.card i₂) : ℕ)), ((p₂ ((finRotate S.card).symm i₂) : ℕ))} : Finset ℕ) :=
        hnb
      have hK : ({({x, ((p₁ (finRotate S.card i₁) : ℕ))} : Finset ℕ),
                  ({x, ((p₁ ((finRotate S.card).symm i₁) : ℕ))} : Finset ℕ)} : Finset (Finset ℕ))
              = ({({x, ((p₂ (finRotate S.card i₂) : ℕ))} : Finset ℕ),
                  ({x, ((p₂ ((finRotate S.card).symm i₂) : ℕ))} : Finset ℕ)} : Finset (Finset ℕ)) := by
        have himg := congrArg (Finset.image (fun z : ℕ => ({x, z} : Finset ℕ))) hnb
        simpa using himg
      rw [hq₁i, hIH, hJ, hK, hq₂i]

end Submission.Obl.Root

namespace Submission

theorem imo2023_p3
    {k : ℕ} (_hk : 0 < k) (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, Odd p ∧ Nat.Prime p)
    {p₁ p₂ : Fin #S ≃ S} (hp₁ : Condition k S p₁) (hp₂ : Condition k S p₂) :
    (∃ i, ∀ j, p₂ j = p₁ (j + i)) ∨ ∃ i, ∀ j, p₂ j = p₁ (Fin.rev j + i) := by
  have g₁ : Obl.Root.Good k S p₁ := Obl.Root.condition_imp_good hp₁
  have g₂ : Obl.Root.Good k S p₂ := Obl.Root.condition_imp_good hp₂
  have hES := Obl.Root.same_edges_aux S.card k S rfl hS p₁ p₂ g₁ g₂
  exact Submission.p3.edge_dihedral S p₁ p₂ hES hne

end Submission
