import Submission.Obl.hs304_as_nullhomotopy_exact.Local
import Submission.Obl.hs304_as_nullhomotopy_exact.Parameters

namespace Submission.Obl.hs304_as_nullhomotopy_exact

open Set

/-- Local exactness of a cocycle pullback is constant in a connected family with compact source. -/
theorem locally_exact_all_slices {T X Y : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {d : ℕ} (c : (Fin (d + 1) → Y) → ℚ) (hc : LocallyZero (delta c))
    (H : T × X → Y) (hH : Continuous H)
    (hex : ∃ t : T, LocallyExact (fun v => c ((fun x => H (t, x)) ∘ v))) :
    ∀ t : T, LocallyExact (fun v => c ((fun x => H (t, x)) ∘ v)) := by
  let S : Set T := {t | LocallyExact (fun v => c ((fun x => H (t, x)) ∘ v))}
  have hlocal : ∀ t : T, ∃ V : Set T, IsOpen V ∧ t ∈ V ∧
      ∀ s ∈ V, (t ∈ S ↔ s ∈ S) := by
    intro t
    obtain ⟨V, hVo, htV, hV⟩ := nearby_slices H hH
      (fun W => ∀ w : Fin (d + 2) → Y, (∀ i, w i ∈ W) → delta c w = 0) hc t
    refine ⟨V, hVo, htV, ?_⟩
    intro s hs
    constructor
    · exact locally_exact_of_close c (fun x => H (t, x)) (fun x => H (s, x)) (hV s hs)
    · apply locally_exact_of_close c (fun x => H (s, x)) (fun x => H (t, x))
      intro x
      obtain ⟨U, W, hUo, hxU, hW, hfg⟩ := hV s hs x
      exact ⟨U, W, hUo, hxU, hW, fun y hy => (hfg y hy).symm⟩
  have hSo : IsOpen S := isOpen_iff_mem_nhds.mpr (by
    intro t ht
    obtain ⟨V, hVo, htV, hV⟩ := hlocal t
    exact Filter.mem_of_superset (hVo.mem_nhds htV) (fun s hs => (hV s hs).mp ht))
  have hSco : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (by
    intro t ht
    obtain ⟨V, hVo, htV, hV⟩ := hlocal t
    exact Filter.mem_of_superset (hVo.mem_nhds htV) (fun s hs h => ht ((hV s hs).mpr h)))
  have hS : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSco, hSo⟩ hex
  intro t
  show t ∈ S
  rw [hS]
  exact mem_univ t

/-- Nullhomotopic maps from a compact space annihilate local cocycles, in the augmented complex. -/
theorem nullhomotopy_exact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {d : ℕ} (c : (Fin (d + 1) → Y) → ℚ)
    (hc : LocallyZero (delta c)) (f : C(X, Y)) (hf : f.Nullhomotopic) :
    LocallyExact (fun v => c (f ∘ v)) := by
  obtain ⟨z, ⟨H⟩⟩ := hf
  have h1 : LocallyExact (fun v => c ((fun x => H (1, x)) ∘ v)) := by
    simpa only [Function.comp_def, H.apply_one, ContinuousMap.const_apply] using
      (locally_exact_const (X := X) c hc z)
  have h0 := locally_exact_all_slices c hc H H.continuous ⟨1, h1⟩ 0
  simpa only [Function.comp_def, H.apply_zero] using h0

end Submission.Obl.hs304_as_nullhomotopy_exact
