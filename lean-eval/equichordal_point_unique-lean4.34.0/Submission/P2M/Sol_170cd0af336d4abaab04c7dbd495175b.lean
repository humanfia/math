import Submission.P2M.Context_d95c3c755cf84789a1ef22bf1a47fab2
import Submission.Theorems.Thm_Geometry_Equichordal_proper_finite_curve_biholomorphic_extension
import Mathlib.Data.Set.Finite.Lattice
                                                                                    
                                      

open Geometry.Equichordal Set Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution {M N A B C D : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    (p : M → A × B) (q : N → C × D)
    (hp : IsProperMap p) (hq : IsProperMap q)
    (hpf : ∀ y, (p ⁻¹' {y}).Finite) (hqf : ∀ y, (q ⁻¹' {y}).Finite)
    (f : A → C) (g : D → B) (hf : IsProperMap f) (hg : IsProperMap g)
    (hff : ∀ y, (f ⁻¹' {y}).Finite) (hgf : ∀ y, (g ⁻¹' {y}).Finite)
    (e : OpenPartialHomeomorph M N)
    (hsource : IsDiscrete e.sourceᶜ) (htarget : IsDiscrete e.targetᶜ)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source)
    (hrecip : ∀ x ∈ e.source,
      (q (e x)).1 = f (p x).1 ∧ g (q (e x)).2 = (p x).2) :
    ∃! E : M ≃ₜ N,
      EqOn E e e.source ∧ EqOn E.symm e.symm e.target ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm ∧
      (∀ x, (q (E x)).1 = f (p x).1 ∧ g (q (E x)).2 = (p x).2) ∧
      E '' e.sourceᶜ = e.targetᶜ := by
  let p' : M → C × B := fun x => (f (p x).1, (p x).2)
  let q' : N → C × B := fun y => ((q y).1, g (q y).2)
  have hp' : IsProperMap p' := (hf.prodMap isProperMap_id).comp hp
  have hq' : IsProperMap q' := (isProperMap_id.prodMap hg).comp hq
  have hpf' (y : C × B) : (p' ⁻¹' {y}).Finite := by
    apply (((hff y.1).prod (finite_singleton y.2)).preimage'
      (fun z _ => hpf z)).subset
    intro x hx
    have hx' : p' x = y := hx
    exact ⟨congrArg Prod.fst hx', congrArg Prod.snd hx'⟩
  have hqf' (y : C × B) : (q' ⁻¹' {y}).Finite := by
    apply (((finite_singleton y.1).prod (hgf y.2)).preimage'
      (fun z _ => hqf z)).subset
    intro x hx
    have hx' : q' x = y := hx
    exact ⟨congrArg Prod.fst hx', congrArg Prod.snd hx'⟩
  have hcomm : EqOn (q' ∘ e) ((Homeomorph.refl (C × B)) ∘ p') e.source := by
    intro x hx
    exact Prod.ext (hrecip x hx).1 (hrecip x hx).2
  obtain ⟨E, hE, huniq⟩ := proper_finite_curve_biholomorphic_extension
    p' q' hp' hq' (Homeomorph.refl (C × B)) e hsource htarget he hcomm
    (fun x _ => hqf' (p' x)) (fun y _ => hpf' (q' y))
  refine ⟨E, ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, ?_, hE.2.2.2.2.2⟩, ?_⟩
  · intro x
    have hx := congrFun hE.2.2.2.2.1 x
    exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · intro E' hE'
    apply huniq E'
    refine ⟨hE'.1, hE'.2.1, hE'.2.2.1, hE'.2.2.2.1, ?_, hE'.2.2.2.2.2⟩
    funext x
    exact Prod.ext (hE'.2.2.2.2.1 x).1 (hE'.2.2.2.2.1 x).2

