import Mathlib

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing

open Set

noncomputable section

/-- A comparison list gives a relation on original native indices by forgetting
its auxiliary cell codes and retaining the requested whole-domain property. -/
def pairedFromLists {H I J C : Type*} (L : H × J → Finset (I × C))
    (block : I → J) (comparison : H → I → Prop) (h : H) (i : I) : Prop :=
  (∃ e ∈ L (h, block i), e.1 = i) ∧ comparison h i

theorem pairedFromLists_ncard {H I J C : Type*} [DecidableEq I]
    (L : H × J → Finset (I × C)) (block : I → J) (comparison : H → I → Prop)
    (h : H) (j : J) :
    ({i | pairedFromLists L block comparison h i ∧ block i = j}.ncard : ℝ) ≤
      ((L (h, j)).card : ℝ) := by
  classical
  have hsub : {i | pairedFromLists L block comparison h i ∧ block i = j} ⊆
      ↑((L (h, j)).image Prod.fst) := by
    intro i hi
    obtain ⟨⟨e, he, hei⟩, _⟩ := hi.1
    rw [hi.2] at he
    exact Finset.mem_image.mpr ⟨e, he, hei⟩
  have hn := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  simp only [Set.ncard_coe_finset] at hn
  have himage := (L (h, j)).card_image_le (f := Prod.fst)
  have hnat : {i | pairedFromLists L block comparison h i ∧ block i = j}.ncard ≤
      (L (h, j)).card := by
    exact hn.trans himage
  exact_mod_cast hnat

end

end Submission.Obl.k4_subcritical_endpoint_native_pairing
