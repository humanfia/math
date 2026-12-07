import Mathlib

noncomputable section

namespace Submission.Lib.ChartMotion

open Filter Set Topology

/-- Transport a compactly supported homeomorphism through a chart that contains its
support. The transported map acts by conjugation over the entire chart. -/
theorem transport_compact_support {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (e : OpenPartialHomeomorph X Y) (a : X ≃ₜ X) (K : Set X)
    (hK : IsCompact K) (hsub : K ⊆ e.source) (hfix : EqOn a id Kᶜ) :
    ∃ b : Y ≃ₜ Y, (∀ x ∈ e.source, b (e x) = e (a x)) ∧ EqOn b id (e '' K)ᶜ := by
  classical
  let f (u : X ≃ₜ X) (y : Y) := if y ∈ e.target then e (u (e.symm y)) else y
  have hi : EqOn a.symm id Kᶜ := fun x hx => a.symm_apply_eq.mpr (hfix hx).symm
  have maps (u : X ≃ₜ X) (hu : EqOn u id Kᶜ) : MapsTo u e.source e.source := by
    intro x hx
    by_contra h
    have h' : u x ∉ K := fun hk => h (hsub hk)
    have he : u (u x) = u x := hu h'
    exact h (by rwa [u.injective he])
  have rel (u : X ≃ₜ X) (x : X) (hx : x ∈ e.source) : f u (e x) = e (u x) := by
    simp [f, e.map_source hx, e.left_inv hx]
  have fix (u : X ≃ₜ X) (hu : EqOn u id Kᶜ) : EqOn (f u) id (e '' K)ᶜ := by
    intro y hy
    by_cases h : y ∈ e.target
    · have hk : e.symm y ∉ K := fun hh => hy ⟨_, hh, e.right_inv h⟩
      simp only [f, ite_eq_left h, hu hk, id_eq, e.right_inv h]
    · simp [f, h]
  have hc (u : X ≃ₜ X) (hu : EqOn u id Kᶜ) : Continuous (f u) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ e.target
    · have h₁ : ContinuousAt (⇑u ∘ ⇑e.symm) y :=
        u.continuous.continuousAt.comp (e.symm.continuousAt hy)
      have h : ContinuousAt (⇑e ∘ (⇑u ∘ ⇑e.symm)) y :=
        (e.continuousAt (maps u hu (e.map_target hy))).comp (f := ⇑u ∘ ⇑e.symm) h₁
      apply h.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact ite_eq_left hz
    · apply continuousAt_id.congr_of_eventuallyEq
      have ho := (hK.image_of_continuousOn (e.continuousOn.mono hsub)).isClosed.isOpen_compl
      have hnot : y ∉ e '' K := by
        rintro ⟨x,hx,rfl⟩
        exact hy (e.map_source (hsub hx))
      filter_upwards [ho.mem_nhds hnot] with z hz
      exact fix u hu hz
  have inv (u : X ≃ₜ X) (hu : EqOn u id Kᶜ) : Function.LeftInverse (f u.symm) (f u) := by
    intro y
    by_cases hy : y ∈ e.target
    · have hr := e.right_inv hy
      calc
        f u.symm (f u y) = f u.symm (f u (e (e.symm y))) := congrArg (fun z => f u.symm (f u z)) hr.symm
        _ = y := by rw [rel u _ (e.map_target hy), rel u.symm _ (maps u hu (e.map_target hy)),
                        u.symm_apply_apply, hr]
    · simp [f, hy]
  exact ⟨⟨⟨f a, f a.symm, inv a hfix, inv a.symm hi⟩, hc a hfix, hc a.symm hi⟩,
    rel a, fix a hfix⟩

end Submission.Lib.ChartMotion
