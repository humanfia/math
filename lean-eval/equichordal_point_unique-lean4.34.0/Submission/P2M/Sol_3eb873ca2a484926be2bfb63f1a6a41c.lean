import Submission.P2M.Context_98d3f708032a45da98f78681947e09e4
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card
                                            
                            

open Topology Filter Set

set_option autoImplicit false

theorem _root_.P2M_Sol_3eb873ca2a484926be2bfb63f1a6a41c.solution {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    (f : E → X) (hf : Continuous f) (hopen : IsOpenMap f)
    (hfinite : ∀ y : X, (f ⁻¹' {y}).Finite) (y : X)
    (hmax : ∀ᶠ z in 𝓝 y, (f ⁻¹' {z}).ncard ≤ (f ⁻¹' {y}).ncard) :
    ∀ x ∈ f ⁻¹' {y}, ∃ U ∈ 𝓝 x, InjOn f U := by
  classical
  let F := f ⁻¹' {y}
  let : Finite F := (hfinite y).to_subtype
  obtain ⟨U, hU, hdisj⟩ := (hfinite y).t2_separation
  let V : Set X := ⋂ a : F, f '' U a.1
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun a => hopen _ (hU a.1).2
  have hyV : y ∈ V := by
    apply mem_iInter.mpr
    intro a
    exact ⟨a.1, (hU a.1).1, a.2⟩
  obtain ⟨W, hW, hWopen, hyW⟩ := eventually_nhds_iff.mp hmax
  intro x hx
  have hfx : f x = y := hx
  refine ⟨U x ∩ f ⁻¹' (V ∩ W), ?_, ?_⟩
  · exact inter_mem ((hU x).2.mem_nhds (hU x).1)
      (hf.continuousAt.preimage_mem_nhds (by
        simpa only [hfx] using (hVopen.inter hWopen).mem_nhds ⟨hyV, hyW⟩))
  intro p hp q hq hpq
  have hpre : ∀ a : F, ∃ b : E, b ∈ U a.1 ∧ f b = f p := by
    intro a
    exact mem_iInter.mp hp.2.1 a
  choose g hgU hgf using hpre
  let G : F → f ⁻¹' {f p} := fun a => ⟨g a, hgf a⟩
  have hGinj : Function.Injective G := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hg : g a = g b := congrArg Subtype.val hab
    exact (Set.disjoint_left.mp (hdisj a.2 b.2 hne)) (hgU a) (hg ▸ hgU b)
  let : Finite (f ⁻¹' {f p}) := (hfinite (f p)).to_subtype
  have hGsurj : Function.Surjective G := (hGinj.bijective_of_nat_card_le (by
    simpa only [Nat.card_coe_set_eq] using hW _ hp.2.2)).2
  obtain ⟨a, ha⟩ := hGsurj ⟨p, rfl⟩
  obtain ⟨b, hb⟩ := hGsurj ⟨q, hpq.symm⟩
  have hga : g a = p := congrArg Subtype.val ha
  have hgb : g b = q := congrArg Subtype.val hb
  have haeq : a.1 = x := by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj a.2 hx hne))
      (hgU a) (hga.symm ▸ hp.1)
  have hbeq : b.1 = x := by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj b.2 hx hne))
      (hgU b) (hgb.symm ▸ hq.1)
  have hab : a = b := Subtype.ext (haeq.trans hbeq.symm)
  exact hga.symm.trans ((congrArg g hab).trans hgb)

