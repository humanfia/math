import Submission.P2M.Context_aecb87fbba4f4924a95541723cf4edcb
import Mathlib.Topology.Covering.Quotient
import Mathlib.Tactic
                                         
                     

open Topology Set Filter

theorem _root_.P2M_Sol_c3763b0ec9f34094aa50c61bbbee2e61.solution {X Y A B G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B]
    [AddGroup G] [AddAction G X] [AddAction G Y]
    (p : X → A) (hp : IsAddQuotientCoveringMap p G)
    (q : Y → B) (hq : IsAddQuotientCoveringMap q G)
    (f : X → Y) (hf : Continuous f)
    (hequiv : ∀ (g : G) (x : X), f (g +ᵥ x) = g +ᵥ f x) :
    ∃ F : A → B, Continuous F ∧ (∀ x, F (p x) = q (f x)) ∧
      (∀ F' : A → B, (∀ x, F' (p x) = q (f x)) → F' = F) ∧
      ∃ e : X ≃ₜ {v : A × Y // F v.1 = q v.2},
        ∀ x, (e x).1 = (p x, f x) := by
  classical
  let l : A → X := hp.surjective.hasRightInverse.choose
  have hl : Function.RightInverse l p := hp.surjective.hasRightInverse.choose_spec
  let F : A → B := fun a => q (f (l a))
  have hF (x : X) : F (p x) = q (f x) := by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hl (p x))
    change g +ᵥ x = l (p x) at hg
    change q (f (l (p x))) = q (f x)
    rw [← hg, hequiv, hq.map_vadd]
  have hFc : Continuous F := hp.toIsQuotientMap.continuous_iff.mpr (by
    simpa only [Function.comp_def, hF] using hq.continuous.comp hf)
  refine ⟨F, hFc, hF, ?_, ?_⟩
  · intro F' hF'
    funext a
    obtain ⟨x, rfl⟩ := hp.surjective a
    exact (hF' x).trans (hF x).symm
  let Z := {v : A × Y // F v.1 = q v.2}
  let H : X → Z := fun x => ⟨(p x, f x), hF x⟩
  have hHc : Continuous H := (hp.continuous.prodMk hf).subtype_mk _
  have hHi : Function.Injective H := by
    intro x x' he
    have he1 : p x = p x' := congrArg (fun z : Z => z.1.1) he
    have he2 : f x = f x' := congrArg (fun z : Z => z.1.2) he
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp he1
    change g +ᵥ x' = x at hg
    have : IsCancelVAdd G Y := hq.isCancelVAdd
    have hg0 : g = 0 := by
      apply IsCancelVAdd.right_cancel _ _ (f x')
      rw [← hequiv, hg, he2, zero_vadd]
    simpa only [hg0, zero_vadd] using hg.symm
  have hHs : Function.Surjective H := by
    rintro ⟨⟨a, y⟩, ha⟩
    obtain ⟨x, rfl⟩ := hp.surjective a
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp ((hF x).symm.trans ha)
    change g +ᵥ y = f x at hg
    refine ⟨(-g) +ᵥ x, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hp.map_vadd _
    · change f ((-g) +ᵥ x) = y
      rw [hequiv, ← hg, neg_vadd_vadd]
  have hHo : IsOpenMap H := by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨e, he, hqe⟩ := hq.isCoveringMap.isLocalHomeomorph (f x)
    let W : Set X := U ∩ f ⁻¹' e.source
    have hW : IsOpen W := hU.inter (e.open_source.preimage hf)
    have hV : IsOpen (p '' W) := hp.isCoveringMap.isOpenMap _ hW
    have hn1 : (fun z : Z => z.1.1) ⁻¹' (p '' W) ∈ 𝓝 (H x) :=
      (hV.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        ⟨x, ⟨hx, he⟩, rfl⟩
    have hn2 : (fun z : Z => z.1.2) ⁻¹' e.source ∈ 𝓝 (H x) :=
      (e.open_source.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds he
    apply mem_of_superset (inter_mem hn1 hn2)
    rintro ⟨⟨a, y⟩, ha⟩ ⟨⟨x', hx', hp'⟩, hy⟩
    refine ⟨x', hx'.1, ?_⟩
    apply Subtype.ext
    apply Prod.ext hp'
    apply e.injOn hx'.2 hy
    rw [← hqe, ← hF, hp', ha]
  exact ⟨(Equiv.ofBijective H ⟨hHi, hHs⟩).toHomeomorphOfContinuousOpen
    hHc hHo, fun _ => rfl⟩

