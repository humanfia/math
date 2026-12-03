import Submission.Obl.hs304_as_padic_orbit_injective.OrderedChains

namespace Submission.Obl.hs304_as_padic_orbit_injective

noncomputable section

def vertexChains {Y : Type*} (v : List Y) (n : ℕ) : Submodule ℚ (OrderedChain Y) :=
  chainsWith (fun w => w.length = n ∧ ∀ y ∈ w, y ∈ v)

theorem vertexChains_mono {Y : Type*} {v w : List Y} (h : w.Sublist v) (n : ℕ) :
    vertexChains w n ≤ vertexChains v n :=
  chainsWith_mono fun _ hw => ⟨hw.1, fun y hy => h.subset (hw.2 y hy)⟩

theorem simplex_mem_vertexChains {Y : Type*} (v : List Y) :
    simplex v ∈ vertexChains v v.length :=
  simplex_mem_chainsWith ⟨rfl, fun _ h => h⟩

theorem cone_mem_vertexChains {Y : Type*} {v : List Y} {y : Y} (hy : y ∈ v)
    {n : ℕ} {c : OrderedChain Y} (hc : c ∈ vertexChains v n) :
    cone y c ∈ vertexChains v (n + 1) := by
  apply cone_mem_chainsWith y (c := c) (P := fun w =>
    w.length = n ∧ ∀ z ∈ w, z ∈ v) _ hc
  intro w hw
  refine ⟨by simpa only [List.length_cons, hw.1], fun z hz => ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hy
  · exact hw.2 z hz

def CarriedHomotopy {Y : Type*} (P : List Y → Prop) (N : ℕ)
    (F H : OrderedChain Y →ₗ[ℚ] OrderedChain Y) : Prop :=
  H (simplex []) = 0 ∧ ∀ v, P v → v.length ≤ N →
    H (simplex v) ∈ vertexChains v (v.length + 1) ∧
      boundary (H (simplex v)) + H (boundary (simplex v)) = F (simplex v) - simplex v

/-- A chain map carried by each input simplex is homotopic to the identity,
with the homotopy carried by the same vertices. Only a finite range of arities
and a subcomplex of small simplices are required. -/
theorem exists_carriedHomotopy {Y : Type*} (P : List Y → Prop)
    (hP : ∀ {v w}, w.Sublist v → P v → P w) (N : ℕ)
    (F : OrderedChain Y →ₗ[ℚ] OrderedChain Y)
    (hF0 : F (simplex []) = simplex [])
    (hFs : ∀ v, P v → v.length ≤ N → F (simplex v) ∈ vertexChains v v.length)
    (hFd : ∀ v, P v → v.length ≤ N →
      boundary (F (simplex v)) = F (boundary (simplex v))) :
    ∃ H : OrderedChain Y →ₗ[ℚ] OrderedChain Y, CarriedHomotopy P N F H := by
  classical
  induction N with
  | zero =>
    refine ⟨0, by simp, fun v hv hlen => ?_⟩
    have heq : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    exact ⟨(vertexChains [] 1).zero_mem, by simp [hF0]⟩
  | succ N ih =>
    obtain ⟨H, hH⟩ := ih (fun v hv hlen => hFs v hv (by omega))
      (fun v hv hlen => hFd v hv (by omega))
    have hfill (v : List Y) (hv : v.length = N + 1 ∧ P v) :
        ∃ b ∈ vertexChains v (v.length + 1),
          boundary b = F (simplex v) - simplex v - H (boundary (simplex v)) := by
      have hHb : H (boundary (simplex v)) ∈ vertexChains v v.length := by
        apply linearMap_mem_of_support
        intro w hw
        have hsub := boundary_simplex_support hw
        have hm := (hH.2 w (hP hsub.1 hv.2) (by omega)).1
        rw [← hsub.2]
        exact vertexChains_mono hsub.1 (w.length + 1) hm
      have hmem : F (simplex v) - simplex v - H (boundary (simplex v)) ∈
          vertexChains v v.length :=
        (vertexChains v v.length).sub_mem
          ((vertexChains v v.length).sub_mem (hFs v hv.2 (by omega))
            (simplex_mem_vertexChains v)) hHb
      have hDH : boundary (H (boundary (simplex v))) =
          F (boundary (simplex v)) - boundary (simplex v) := by
        have heq := linearMap_eq_on_support
          ((boundary : OrderedChain Y →ₗ[ℚ] OrderedChain Y).comp H)
          (F - LinearMap.id - H.comp boundary) (c := boundary (simplex v)) (fun w hw => by
            have hsub := boundary_simplex_support hw
            have hh := (hH.2 w (hP hsub.1 hv.2) (by omega)).2
            change boundary (H (simplex w)) =
              F (simplex w) - simplex w - H (boundary (simplex w))
            exact eq_sub_iff_add_eq.mpr hh)
        simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          boundary_boundary, map_zero, sub_zero] using heq
      have hcycle : boundary (F (simplex v) - simplex v - H (boundary (simplex v))) = 0 := by
        simp only [map_sub, hFd v hv.2 (by omega), hDH, sub_self]
      cases v with
      | nil => simp at hv
      | cons y v =>
        refine ⟨cone y (F (simplex (y :: v)) - simplex (y :: v) -
          H (boundary (simplex (y :: v)))), cone_mem_vertexChains (by simp) hmem, ?_⟩
        rw [boundary_cone, hcycle, map_zero, sub_zero]
    let t (v : List Y) : OrderedChain Y :=
      if hv : v.length = N + 1 ∧ P v then Classical.choose (hfill v hv)
      else H (simplex v)
    let H' : OrderedChain Y →ₗ[ℚ] OrderedChain Y := Finsupp.linearCombination ℚ t
    have hgen (v : List Y) : H' (simplex v) = t v := by simp [H', simplex]
    have hshort (v : List Y) (hv : v.length ≤ N) : H' (simplex v) = H (simplex v) := by
      rw [hgen]
      simp only [t, dif_neg (by omega : ¬ (v.length = N + 1 ∧ P v))]
    have hboundary (v : List Y) (hv : v.length ≤ N + 1) :
        H' (boundary (simplex v)) = H (boundary (simplex v)) := by
      apply linearMap_eq_on_support
      intro w hw
      have hsub := boundary_simplex_support hw
      exact hshort w (by omega)
    refine ⟨H', ?_, fun v hv hlen => ?_⟩
    · rw [hshort [] (by simp)]
      exact hH.1
    · by_cases heq : v.length = N + 1
      · have hcond : v.length = N + 1 ∧ P v := ⟨heq, hv⟩
        refine ⟨?_, ?_⟩
        · rw [hgen]
          simpa only [t, dif_pos hcond] using (Classical.choose_spec (hfill v hcond)).1
        · rw [hboundary v hlen, hgen]
          simp only [t, dif_pos hcond]
          rw [(Classical.choose_spec (hfill v hcond)).2, sub_add_cancel]
      · rw [hshort v (by omega), hboundary v hlen]
        exact hH.2 v hv (by omega)

end

end Submission.Obl.hs304_as_padic_orbit_injective
