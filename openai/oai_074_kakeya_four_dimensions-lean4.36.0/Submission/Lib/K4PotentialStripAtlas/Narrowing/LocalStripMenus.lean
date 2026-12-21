/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/Narrowing/LocalStripMenus.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripLists

namespace Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4PotentialPlaneMenus

open scoped BigOperators

/-- A separate finite plane menu for each old parent replaces the ambient
number of possible strips in the count of actual refined labels. -/
theorem strip_refined_label_count_with_menus {P I ι : Type}
    [DecidableEq P] [DecidableEq I] [Fintype ι]
    (parent : ι → P) (strip : ι → I) (bin : ι → ℤ)
    (hcode : Function.Injective
      (fun a => (⟨parent a, ⟨strip a, bin a⟩⟩ : Σ _b : P, Σ _i : I, ℤ)))
    (parents : Finset P) (planes : P → Finset I) (bins : P → I → Finset ℤ)
    (Good : ι → Prop) [DecidablePred Good] (Q J : ℕ)
    (hplanes : ∀ b ∈ parents, (planes b).card ≤ Q)
    (hbins : ∀ b ∈ parents, ∀ i ∈ planes b, (bins b i).card ≤ J)
    (hgood : ∀ a, Good a → parent a ∈ parents ∧ strip a ∈ planes (parent a) ∧
      bin a ∈ bins (parent a) (strip a)) :
    (Finset.univ.filter Good).card ≤ parents.card * (Q * J) := by
  let menu := parents.sigma (fun b => (planes b).sigma (bins b))
  have hmenu : menu.card ≤ parents.card * (Q * J) := by
    simp only [menu, Finset.card_sigma]
    calc
      _ ≤ ∑ b ∈ parents, Q * J := by
        apply Finset.sum_le_sum
        intro b hb
        calc
          (∑ i ∈ planes b, (bins b i).card) ≤ (planes b).card * J := by
            calc
              _ ≤ ∑ _i ∈ planes b, J := Finset.sum_le_sum (fun i hi => hbins b hb i hi)
              _ = _ := by simp
          _ ≤ Q * J := Nat.mul_le_mul_right J (hplanes b hb)
      _ = _ := by simp
  apply (Finset.card_le_card_of_injOn
    (fun a => (⟨parent a, ⟨strip a, bin a⟩⟩ : Σ _b : P, Σ _i : I, ℤ))
    (t := menu) ?_ ?_).trans hmenu
  · intro a ha
    obtain ⟨hp, hs, hb⟩ := hgood a (Finset.mem_filter.mp ha).2
    exact Finset.mem_sigma.mpr ⟨hp, Finset.mem_sigma.mpr ⟨hs, hb⟩⟩
  · exact fun _ _ _ _ h => hcode h

end Submission.Lib.K4PotentialStripAtlas.Narrowing
