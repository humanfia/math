import Submission.Obl.hs304_as_padic_orbit_injective.OrderedChains

namespace Submission.Obl.hs304_as_padic_orbit_injective

noncomputable section

/-- The data needed to extend a transfer from vertices and edges to higher
ordered simplices. All conditions concern a prescribed subcomplex of small lists. -/
structure TransferCarrier (X Y : Type*) where
  small : List Y → Prop
  small_sublist : ∀ {v w}, w.Sublist v → small v → small w
  carrier : List Y → ℕ → Submodule ℚ (OrderedChain X)
  carrier_mono : ∀ {v w} (h : w.Sublist v) (n : ℕ), carrier w n ≤ carrier v n
  carrier_degree : ∀ v n, carrier v n ≤ chainsWith (fun w => w.length = n)
  initial : OrderedChain Y →ₗ[ℚ] OrderedChain X
  initial_empty : initial (simplex []) = simplex []
  initial_mem : ∀ v, small v → v.length ≤ 2 → initial (simplex v) ∈ carrier v v.length
  initial_commute : ∀ v, small v → 0 < v.length → v.length ≤ 2 →
    boundary (initial (simplex v)) = initial (boundary (simplex v))
  fill : ∀ v, small v → 3 ≤ v.length → ∀ c : OrderedChain X,
    c ∈ carrier v (v.length - 1) → boundary c = 0 →
      ∃ b ∈ carrier v v.length, boundary b = c

def ControlledMap {X Y : Type*} (D : TransferCarrier X Y) (N : ℕ)
    (T : OrderedChain Y →ₗ[ℚ] OrderedChain X) : Prop :=
  T (simplex []) = simplex [] ∧
  (∀ v, D.small v → v.length ≤ N → T (simplex v) ∈ D.carrier v v.length) ∧
  (∀ v, D.small v → 0 < v.length → v.length ≤ N →
    boundary (T (simplex v)) = T (boundary (simplex v)))

theorem extend_controlledMap {X Y : Type*} (D : TransferCarrier X Y) {N : ℕ}
    (hN : 2 ≤ N) {T : OrderedChain Y →ₗ[ℚ] OrderedChain X}
    (hT : ControlledMap D N T) :
    ∃ T' : OrderedChain Y →ₗ[ℚ] OrderedChain X, ControlledMap D (N + 1) T' := by
  classical
  have hfill (v : List Y) (hv : v.length = N + 1 ∧ D.small v) :
      ∃ b ∈ D.carrier v v.length, boundary b = T (boundary (simplex v)) := by
    have hmem : T (boundary (simplex v)) ∈ D.carrier v (v.length - 1) := by
      apply linearMap_mem_of_support
      intro w hw
      have hsub := boundary_simplex_support hw
      have hlen : w.length ≤ N := by omega
      have hwmem := hT.2.1 w (D.small_sublist hsub.1 hv.2) hlen
      have hwlen : w.length = v.length - 1 := by omega
      rw [← hwlen]
      exact D.carrier_mono hsub.1 w.length hwmem
    have hcycle : boundary (T (boundary (simplex v))) = 0 := by
      have heq := linearMap_eq_on_support
        ((boundary : OrderedChain X →ₗ[ℚ] OrderedChain X).comp T)
        (T.comp boundary) (c := boundary (simplex v)) (fun w hw => by
          have hsub := boundary_simplex_support hw
          exact hT.2.2 w (D.small_sublist hsub.1 hv.2) (by omega) (by omega))
      simpa only [LinearMap.comp_apply, boundary_boundary, map_zero] using heq
    exact D.fill v hv.2 (by omega) _ hmem hcycle
  let t (v : List Y) : OrderedChain X :=
    if hv : v.length = N + 1 ∧ D.small v then Classical.choose (hfill v hv)
    else T (simplex v)
  let T' : OrderedChain Y →ₗ[ℚ] OrderedChain X := Finsupp.linearCombination ℚ t
  have hgen (v : List Y) : T' (simplex v) = t v := by simp [T', simplex]
  have hshort (v : List Y) (hv : v.length ≤ N) : T' (simplex v) = T (simplex v) := by
    rw [hgen]
    simp only [t, dite_eq_right (by omega : ¬ (v.length = N + 1 ∧ D.small v))]
  have hboundary (v : List Y) (hv : v.length ≤ N + 1) :
      T' (boundary (simplex v)) = T (boundary (simplex v)) := by
    apply linearMap_eq_on_support
    intro w hw
    have hsub := boundary_simplex_support hw
    exact hshort w (by omega)
  refine ⟨T', ?_, ?_, ?_⟩
  · rw [hshort [] (by simp)]
    exact hT.1
  · intro v hv hlen
    by_cases heq : v.length = N + 1
    · rw [hgen]
      have hcond : v.length = N + 1 ∧ D.small v := ⟨heq, hv⟩
      exact (by simpa only [t, dif_pos hcond] using
        (Classical.choose_spec (hfill v ⟨heq, hv⟩)).1)
    · rw [hshort v (by omega)]
      exact hT.2.1 v hv (by omega)
  · intro v hv hpos hlen
    rw [hboundary v hlen]
    by_cases heq : v.length = N + 1
    · rw [hgen]
      have hcond : v.length = N + 1 ∧ D.small v := ⟨heq, hv⟩
      exact (by simpa only [t, dif_pos hcond] using
        (Classical.choose_spec (hfill v ⟨heq, hv⟩)).2)
    · rw [hshort v (by omega)]
      exact hT.2.2 v hv hpos (by omega)

theorem exists_controlledMap {X Y : Type*} (D : TransferCarrier X Y) (N : ℕ) :
    ∃ T : OrderedChain Y →ₗ[ℚ] OrderedChain X, ControlledMap D N T := by
  have h : ∀ n : ℕ, ∃ T : OrderedChain Y →ₗ[ℚ] OrderedChain X,
      ControlledMap D (n + 2) T := by
    intro n
    induction n with
    | zero =>
      exact ⟨D.initial, D.initial_empty, D.initial_mem, D.initial_commute⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      exact extend_controlledMap D (by omega) hT
  obtain ⟨T, hT⟩ := h N
  exact ⟨T, hT.1, fun v hv hlen => hT.2.1 v hv (by omega),
    fun v hv hpos hlen => hT.2.2 v hv hpos (by omega)⟩

end

end Submission.Obl.hs304_as_padic_orbit_injective
