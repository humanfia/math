import Submission.P2M.Context_a13c02adcad842b196a8a2323977df3e
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card
                                            
                            

open Topology Filter Set

set_option autoImplicit false

theorem _root_.P2M_Sol_bffccd470e2d43adb4c8e62b828a78f6.solution {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    (f : E → X) (hopen : IsOpenMap f) (hfinite : ∀ y : X, (f ⁻¹' {y}).Finite) :
    ∀ y : X, ∀ᶠ z in 𝓝 y, (f ⁻¹' {y}).ncard ≤ (f ⁻¹' {z}).ncard := by
  classical
  intro y
  let F := f ⁻¹' {y}
  letI : Finite F := (hfinite y).to_subtype
  obtain ⟨U, hU, hdisj⟩ := (hfinite y).t2_separation
  let V : Set X := ⋂ a : F, f '' U a.1
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun a => hopen _ (hU a.1).2
  have hyV : y ∈ V := by
    apply mem_iInter.mpr
    intro a
    exact ⟨a.1, (hU a.1).1, a.2⟩
  filter_upwards [hVopen.mem_nhds hyV] with z hz
  have hpre : ∀ a : F, ∃ b : E, b ∈ U a.1 ∧ f b = z := by
    intro a
    exact mem_iInter.mp hz a
  choose g hgU hgf using hpre
  let G : F → f ⁻¹' {z} := fun a => ⟨g a, hgf a⟩
  have hGinj : Function.Injective G := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hg : g a = g b := congrArg Subtype.val hab
    exact (Set.disjoint_left.mp (hdisj a.2 b.2 hne))
      (hgU a) (hg ▸ hgU b)
  letI : Finite (f ⁻¹' {z}) := (hfinite z).to_subtype
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective G hGinj

