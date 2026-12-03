import Submission.Obl.hs304_semialgebraic_regular_thick_closure.ConstantFrames
import Submission.Lib.HS304SheafCharacters.SheafStalkEpi

/-! Finitely many stalk lifts and identities hold on a common neighbourhood. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

variable {X : TopCat.{0}} {ι : Type} [Fintype ι]

/-- A finite family of zero germs vanishes on one common neighbourhood. -/
theorem finite_sections_vanish_near (F : RealSheaf X) (W : Opens X)
    (x : X) (hx : x ∈ W) (s : ι → F.presheaf.obj (op W))
    (hs : ∀ i, germL F W x hx (s i) = 0) :
    ∃ (N : Opens X) (hNW : N ≤ W), x ∈ N ∧ ∀ i, resL F hNW (s i) = 0 := by
  classical
  choose N hNW hxN hN using fun i => exists_res_eq_zero F x hx (s i) (hs i)
  let V := W ⊓ Finset.univ.inf N
  have hVW : V ≤ W := inf_le_left
  have hVN (i : ι) : V ≤ N i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    rw [Opens.coe_finset_inf]
    simpa using hxN
  refine ⟨V, hVW, hxV, ?_⟩
  intro i
  have hres : resL F hVW (s i) = resL F (hVN i) (resL F (hNW i) (s i)) := by
    change _ = (F.presheaf.map (homOfLE (hNW i)).op ≫
      F.presheaf.map (homOfLE (hVN i)).op).hom (s i)
    rw [← Functor.map_comp]
    rfl
  rw [hres, hN, map_zero]

/-- Surjectivity on one stalk lifts any finite list of sections, after a common
shrinking; the lifted sections satisfy actual identities on that neighbourhood. -/
theorem finite_sections_lift_near {F G : RealSheaf X} (p : F ⟶ G)
    (W : Opens X) (x : X) (hx : x ∈ W)
    (hp : Function.Surjective (stalkL p x)) (s : ι → G.presheaf.obj (op W)) :
    ∃ (N : Opens X) (hNW : N ≤ W) (_hxN : x ∈ N)
      (t : ι → F.presheaf.obj (op N)),
      ∀ i, appL p N (t i) = resL G hNW (s i) := by
  classical
  have hlift (i : ι) : ∃ (N : Opens X) (hNW : N ≤ W) (_hxN : x ∈ N)
      (t : F.presheaf.obj (op N)), appL p N t = resL G hNW (s i) := by
    obtain ⟨v, hv⟩ := hp (germL G W x hx (s i))
    obtain ⟨N₁, hN₁W, hx₁, t, ht⟩ := exists_germ_eq_le F x hx v
    have hzero : germL G N₁ x hx₁ (appL p N₁ t - resL G hN₁W (s i)) = 0 := by
      rw [map_sub, ← stalkL_germ, ht, hv, germL_resL, sub_self]
    obtain ⟨N₂, hN₂N₁, hx₂, hz⟩ := exists_res_eq_zero G x hx₁ _ hzero
    refine ⟨N₂, hN₂N₁.trans hN₁W, hx₂, resL F hN₂N₁ t, ?_⟩
    rw [map_sub, sub_eq_zero] at hz
    rw [appL_resL, hz]
    change (G.presheaf.map (homOfLE hN₁W).op ≫
      G.presheaf.map (homOfLE hN₂N₁).op).hom (s i) = _
    rw [← Functor.map_comp]
    rfl
  choose N hNW hxN t ht using hlift
  let V := W ⊓ Finset.univ.inf N
  have hVW : V ≤ W := inf_le_left
  have hVN (i : ι) : V ≤ N i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    rw [Opens.coe_finset_inf]
    simpa using hxN
  refine ⟨V, hVW, hxV, fun i => resL F (hVN i) (t i), ?_⟩
  intro i
  rw [appL_resL, ht]
  change (G.presheaf.map (homOfLE (hNW i)).op ≫
    G.presheaf.map (homOfLE (hVN i)).op).hom (s i) = _
  rw [← Functor.map_comp]
  rfl

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
