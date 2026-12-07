import Mathlib
import Submission.FlatConfigurationAssembly
import Submission.MorseLedgerPermutation
import Submission.MorseLedgerNormalization

/-!
# Frame ledgers of spatially separated juxtapositions

The signed configuration calculus assembles standard circle models by the
juxtaposition operator of `MorseLedgerCobordism`.  This file computes the
positive (and negative) frame ledger of a juxtaposition: it is, up to the
unavoidable `List.Perm` of the classical component enumeration, the
concatenation of the two constituent ledgers.

The geometric content is an exact orbit analysis of the juxtaposed
presentation:

* every flow orbit of any tamed field on the juxtaposition lies entirely in
  one of the two constituent fibers (connectedness and the separated balls);
* on the constituent containing an orbit, the juxtaposed defining map agrees
  with the constituent's defining map on an open neighbourhood, so flows,
  periods, frame loops, and hence stable frame classes literally coincide
  with those of any tamed field of the constituent.

`List.Perm` is the strongest form available: `selectedFrameLedger` enumerates
components through `Fintype.equivFin`, a classical choice with no
computational content, so literal `List` equality of a two-sided assembly is
not provable (see the audit in `MorseLedgerNormalization`).  All downstream
consumers (`MorseLedger.delta`, `MorseLedgerTrace` via its `perm` step) are
`Perm`-invariant.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

open Set Function Metric

variable {n : ℕ}

/-! ## The enumerated ledger as a multiset -/

namespace TamedField

open Classical in
/-- The arbitrarily enumerated selected ledger, viewed as a multiset, is the
multiset of frame classes of the selected components. -/
theorem selectedFrameLedger_coe {X : FramedLevelSet n} (V : TamedField X)
    (A : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ((V.selectedFrameLedger A : List (ZMod 2)) : Multiset (ZMod 2)) =
      Multiset.map (fun O : V.SelectedOrbitIndex A => V.orbitFrameClass O.1)
        Finset.univ.val := by
  classical
  unfold TamedField.selectedFrameLedger
  rw [← Fin.univ_val_map]
  have huniv :
      Multiset.map (⇑(Fintype.equivFin (V.SelectedOrbitIndex A)).symm)
        Finset.univ.val = Finset.univ.val := by
    have h := congrArg Finset.val
      (Finset.map_univ_equiv (Fintype.equivFin (V.SelectedOrbitIndex A)).symm)
    simp only [Finset.map_val, Equiv.coe_toEmbedding] at h
    exact h
  calc
    Multiset.map (fun i : Fin (Fintype.card (V.SelectedOrbitIndex A)) =>
        V.orbitFrameClass
          ((Fintype.equivFin (V.SelectedOrbitIndex A)).symm i).1)
      Finset.univ.val =
        Multiset.map ((fun O : V.SelectedOrbitIndex A => V.orbitFrameClass O.1)
          ∘ ⇑(Fintype.equivFin (V.SelectedOrbitIndex A)).symm)
          Finset.univ.val := rfl
    _ = Multiset.map (fun O : V.SelectedOrbitIndex A => V.orbitFrameClass O.1)
          (Multiset.map (⇑(Fintype.equivFin (V.SelectedOrbitIndex A)).symm)
            Finset.univ.val) := (Multiset.map_map _ _ _).symm
    _ = _ := by rw [huniv]

/-- A frame-class-preserving equivalence of the selected components with a
disjoint sum splits the enumerated ledger as a concatenation, up to
permutation. -/
theorem selectedFrameLedger_perm_append_of_sumEquiv
    {X X₁ X₂ : FramedLevelSet n}
    (V : TamedField X) (V₁ : TamedField X₁) (V₂ : TamedField X₂)
    (A A₁ A₂ : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (e : V.SelectedOrbitIndex A ≃
      (V₁.SelectedOrbitIndex A₁ ⊕ V₂.SelectedOrbitIndex A₂))
    (hclass : ∀ O : V.SelectedOrbitIndex A,
      V.orbitFrameClass O.1 =
        Sum.elim
          (fun P : V₁.SelectedOrbitIndex A₁ => V₁.orbitFrameClass P.1)
          (fun P : V₂.SelectedOrbitIndex A₂ => V₂.orbitFrameClass P.1)
          (e O)) :
    (V.selectedFrameLedger A).Perm
      (V₁.selectedFrameLedger A₁ ++ V₂.selectedFrameLedger A₂) := by
  classical
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add,
    selectedFrameLedger_coe, selectedFrameLedger_coe, selectedFrameLedger_coe]
  have huniv : Multiset.map (⇑e) Finset.univ.val = Finset.univ.val := by
    have h := congrArg Finset.val (Finset.map_univ_equiv e)
    simp only [Finset.map_val, Equiv.coe_toEmbedding] at h
    exact h
  have hsum : (Finset.univ.val :
      Multiset (V₁.SelectedOrbitIndex A₁ ⊕ V₂.SelectedOrbitIndex A₂)) =
      Multiset.map Sum.inl Finset.univ.val +
        Multiset.map Sum.inr Finset.univ.val := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum]
    rfl
  calc
    Multiset.map (fun O : V.SelectedOrbitIndex A => V.orbitFrameClass O.1)
        Finset.univ.val =
        Multiset.map
          ((Sum.elim
            (fun P : V₁.SelectedOrbitIndex A₁ => V₁.orbitFrameClass P.1)
            (fun P : V₂.SelectedOrbitIndex A₂ => V₂.orbitFrameClass P.1))
            ∘ ⇑e) Finset.univ.val :=
      Multiset.map_congr rfl fun O _ => hclass O
    _ = Multiset.map
          (Sum.elim
            (fun P : V₁.SelectedOrbitIndex A₁ => V₁.orbitFrameClass P.1)
            (fun P : V₂.SelectedOrbitIndex A₂ => V₂.orbitFrameClass P.1))
          (Multiset.map (⇑e) Finset.univ.val) := (Multiset.map_map _ _ _).symm
    _ = Multiset.map
          (Sum.elim
            (fun P : V₁.SelectedOrbitIndex A₁ => V₁.orbitFrameClass P.1)
            (fun P : V₂.SelectedOrbitIndex A₂ => V₂.orbitFrameClass P.1))
          (Multiset.map Sum.inl Finset.univ.val +
            Multiset.map Sum.inr Finset.univ.val) := by rw [huniv, hsum]
    _ = _ := by
        rw [Multiset.map_add, Multiset.map_map, Multiset.map_map,
          Sum.elim_comp_inl, Sum.elim_comp_inr]

end TamedField

/-- Nested subtype extensionality for selected orbit components. -/
theorem selected_ext {X : FramedLevelSet n} {V : TamedField X}
    {A : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))}
    {O P : V.SelectedOrbitIndex A}
    (h : (O.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) = P.1.1) : O = P :=
  Subtype.ext (Subtype.ext h)

/-! ## Field independence of the enumerated positive ledger -/

namespace FiberSign

/-- The positive frame ledger is independent of the auxiliary tamed field, up
to permutation of the classical enumeration. -/
theorem positiveFrameLedger_perm_of_tamedField {X : FramedLevelSet n}
    (S : FiberSign X) (V U : TamedField X) :
    (S.positiveFrameLedger V).Perm (S.positiveFrameLedger U) := by
  apply TamedField.SelectedDeltaTransport.selectedFrameLedger_perm V U
  exact TamedField.SelectedDeltaTransport.ofDeltaTransport
    (V.deltaTransportOfTamedField U) fun O => Iff.rfl

end FiberSign

/-! ## Pointwise frame data depends only on the derivative -/

section FrameCongr

variable {F : Type*}

theorem gradVec_eq_of_fderiv_eq
    {g h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hfd : fderiv ℝ g x = fderiv ℝ h y) (i : Fin n) :
    gradVec g i x = gradVec h i y := by
  unfold gradVec
  rw [hfd]

theorem tauField_eq_of_fderiv_eq
    {g h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hfd : fderiv ℝ g x = fderiv ℝ h y) :
    tauField g x = tauField h y := by
  have hgrad : (fun i : Fin n => gradVec g i x) =
      fun i : Fin n => gradVec h i y :=
    funext fun i => gradVec_eq_of_fderiv_eq hfd i
  unfold tauField kerCross
  rw [hgrad]

theorem frameAt_eq_of_fderiv_eq
    {X Y : FramedLevelSet n} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hfd : fderiv ℝ X.g x = fderiv ℝ Y.g y) :
    frameAt X x = frameAt Y y := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [frameAt, Fin.cons_zero]
    exact tauField_eq_of_fderiv_eq hfd
  · simp only [frameAt, Fin.cons_succ]
    exact gradVec_eq_of_fderiv_eq hfd i

theorem fderiv_eq_of_eqOn_open
    {g h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (heq : Set.EqOn g h U) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ U) :
    fderiv ℝ g x = fderiv ℝ h x :=
  Filter.EventuallyEq.fderiv_eq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq)

end FrameCongr

/-! ## Orbit analysis of a juxtaposition -/

section Juxtaposition

variable {c : EuclideanSpace ℝ (Fin n)}
variable {p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))} {R₁ R₂ : ℝ}
variable {X₁ X₂ : FramedLevelSet n}

/-- The two separated certificate balls are disjoint. -/
theorem juxtapose_balls_disjoint (hsep : R₁ + R₂ < dist p₁ p₂) :
    Disjoint (Metric.ball p₁ R₁) (Metric.ball p₂ R₂) := by
  rw [Set.disjoint_left]
  intro v h1 h2
  rw [Metric.mem_ball] at h1 h2
  have htri := dist_triangle p₁ v p₂
  rw [dist_comm p₁ v] at htri
  linarith

/-- On the far side of the second ball the juxtaposed derivative is the first
derivative. -/
theorem juxtapose_fderiv_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : R₂ < dist v p₂) :
    fderiv ℝ (X₁.juxtapose X₂ hc h₁ h₂ hsep).g v = fderiv ℝ X₁.g v := by
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin (n + 1)) |
      R₂ < dist w p₂} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  exact fderiv_eq_of_eqOn_open hopen
    (fun w hw => FramedLevelSet.juxtMap_eq_left X₁ X₂ h₂ (le_of_lt hw)) hv

/-- On the far side of the first ball the juxtaposed derivative is the second
derivative. -/
theorem juxtapose_fderiv_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : R₁ < dist v p₁) :
    fderiv ℝ (X₁.juxtapose X₂ hc h₁ h₂ hsep).g v = fderiv ℝ X₂.g v := by
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin (n + 1)) |
      R₁ < dist w p₁} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  exact fderiv_eq_of_eqOn_open hopen
    (fun w hw => FramedLevelSet.juxtMap_eq_right X₁ X₂ h₁ (le_of_lt hw)) hv

/-- Points of the first fiber are far from the second center. -/
theorem juxtapose_fiber_left_far (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ∈ X₁.fiber) :
    R₂ < dist v p₂ :=
  sep_dist_right hsep (le_of_lt (Metric.mem_ball.mp
    (h₁.fiber_subset_ball hc hv)))

/-- Points of the second fiber are far from the first center. -/
theorem juxtapose_fiber_right_far (hc : c ≠ 0)
    (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ∈ X₂.fiber) :
    R₁ < dist v p₁ :=
  sep_dist_left hsep (le_of_lt (Metric.mem_ball.mp
    (h₂.fiber_subset_ball hc hv)))

/-- Every tamed flow orbit of the juxtaposition lies in exactly one of the two
constituent fibers. -/
theorem juxtapose_orbit_left_or_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep))
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber) :
    W.orbit p ⊆ X₁.fiber ∨ W.orbit p ⊆ X₂.fiber := by
  have hsub : W.orbit p ⊆ X₁.fiber ∪ X₂.fiber := by
    rw [← FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
    exact W.orbit_subset_fiber hp
  have hballs : W.orbit p ⊆ Metric.ball p₁ R₁ ∪ Metric.ball p₂ R₂ :=
    hsub.trans (Set.union_subset_union (h₁.fiber_subset_ball hc)
      (h₂.fiber_subset_ball hc))
  have hconn : IsPreconnected (W.orbit p) :=
    isPreconnected_range (W.continuous_flow p)
  have hdisj := juxtapose_balls_disjoint (p₁ := p₁) (p₂ := p₂) hsep
  rcases hconn.subset_or_subset Metric.isOpen_ball Metric.isOpen_ball
      hdisj hballs with hL | hR
  · left
    intro x hx
    rcases hsub hx with hx1 | hx2
    · exact hx1
    · exact absurd ((h₂.fiber_subset_ball hc) hx2)
        (Set.disjoint_left.mp hdisj (hL hx))
  · right
    intro x hx
    rcases hsub hx with hx1 | hx2
    · exact absurd (hR hx)
        (Set.disjoint_left.mp hdisj ((h₁.fiber_subset_ball hc) hx1))
    · exact hx2

/-- A tamed flow of the juxtaposition through a point of the first fiber is a
tamed flow of the first constituent. -/
theorem juxtapose_flow_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₁.fiber) :
    W.flow p = V₁.flow p := by
  have hpj : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber := by
    rw [FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
    exact Or.inl hp
  have horb : ∀ t, W.flow p t ∈ X₁.fiber := by
    rcases juxtapose_orbit_left_or_right hc h₁ h₂ hsep W hpj with hL | hR
    · exact fun t => hL (W.flow_mem_orbit p t)
    · exfalso
      have hp2 : p ∈ X₂.fiber := hR (W.mem_orbit_self p)
      exact Set.disjoint_left.mp (juxtapose_balls_disjoint hsep)
        ((h₁.fiber_subset_ball hc) hp) ((h₂.fiber_subset_ball hc) hp2)
  apply V₁.solution_unique (t₀ := 0)
  · intro t
    have hder := W.hasDerivAt_flow p t
    have hx1 : W.flow p t ∈ X₁.fiber := horb t
    have hxj : W.flow p t ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber := by
      rw [FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
      exact Or.inl hx1
    have hval : W.v (W.flow p t) = V₁.v (W.flow p t) := by
      rw [W.v_eq_tau_of_mem_fiber hxj, V₁.v_eq_tau_of_mem_fiber hx1]
      exact tauField_eq_of_fderiv_eq
        (juxtapose_fderiv_left hc h₁ h₂ hsep
          (juxtapose_fiber_left_far hc h₁ hsep hx1))
    rwa [hval] at hder
  · exact V₁.hasDerivAt_flow p
  · rw [W.flow_zero, V₁.flow_zero]

/-- A tamed flow of the juxtaposition through a point of the second fiber is a
tamed flow of the second constituent. -/
theorem juxtapose_flow_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₂.fiber) :
    W.flow p = V₂.flow p := by
  have hpj : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber := by
    rw [FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
    exact Or.inr hp
  have horb : ∀ t, W.flow p t ∈ X₂.fiber := by
    rcases juxtapose_orbit_left_or_right hc h₁ h₂ hsep W hpj with hL | hR
    · exfalso
      have hp1 : p ∈ X₁.fiber := hL (W.mem_orbit_self p)
      exact Set.disjoint_left.mp (juxtapose_balls_disjoint hsep)
        ((h₁.fiber_subset_ball hc) hp1) ((h₂.fiber_subset_ball hc) hp)
    · exact fun t => hR (W.flow_mem_orbit p t)
  apply V₂.solution_unique (t₀ := 0)
  · intro t
    have hder := W.hasDerivAt_flow p t
    have hx2 : W.flow p t ∈ X₂.fiber := horb t
    have hxj : W.flow p t ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber := by
      rw [FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
      exact Or.inr hx2
    have hval : W.v (W.flow p t) = V₂.v (W.flow p t) := by
      rw [W.v_eq_tau_of_mem_fiber hxj, V₂.v_eq_tau_of_mem_fiber hx2]
      exact tauField_eq_of_fderiv_eq
        (juxtapose_fderiv_right hc h₁ h₂ hsep
          (juxtapose_fiber_right_far hc h₂ hsep hx2))
    rwa [hval] at hder
  · exact V₂.hasDerivAt_flow p
  · rw [W.flow_zero, V₂.flow_zero]

/-- Orbits through the first fiber coincide with first-constituent orbits. -/
theorem juxtapose_orbit_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₁.fiber) :
    W.orbit p = V₁.orbit p := by
  unfold TamedField.orbit
  rw [juxtapose_flow_left hc h₁ h₂ hsep W V₁ hp]

/-- Orbits through the second fiber coincide with second-constituent orbits. -/
theorem juxtapose_orbit_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₂.fiber) :
    W.orbit p = V₂.orbit p := by
  unfold TamedField.orbit
  rw [juxtapose_flow_right hc h₁ h₂ hsep W V₂ hp]

/-- The fundamental period of the juxtaposed flow is the constituent period,
on the first fiber. -/
theorem juxtapose_fundamentalPeriod_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₁.fiber)
    (hpj : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber) :
    W.fundamentalPeriod hpj = V₁.fundamentalPeriod hp := by
  have hflow : W.flow p = V₁.flow p :=
    juxtapose_flow_left hc h₁ h₂ hsep W V₁ hp
  apply le_antisymm
  · apply W.fundamentalPeriod_le_period hpj (V₁.fundamentalPeriod_pos hp)
    rw [hflow]
    exact V₁.fundamentalPeriod_periodic hp
  · apply V₁.fundamentalPeriod_le_period hp (W.fundamentalPeriod_pos hpj)
    rw [← hflow]
    exact W.fundamentalPeriod_periodic hpj

/-- The fundamental period of the juxtaposed flow is the constituent period,
on the second fiber. -/
theorem juxtapose_fundamentalPeriod_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₂.fiber)
    (hpj : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber) :
    W.fundamentalPeriod hpj = V₂.fundamentalPeriod hp := by
  have hflow : W.flow p = V₂.flow p :=
    juxtapose_flow_right hc h₁ h₂ hsep W V₂ hp
  apply le_antisymm
  · apply W.fundamentalPeriod_le_period hpj (V₂.fundamentalPeriod_pos hp)
    rw [hflow]
    exact V₂.fundamentalPeriod_periodic hp
  · apply V₂.fundamentalPeriod_le_period hp (W.fundamentalPeriod_pos hpj)
    rw [← hflow]
    exact W.fundamentalPeriod_periodic hpj

/-- The intrinsic frame class of the juxtaposition at a first-fiber point is
the constituent frame class. -/
theorem juxtapose_fundamentalFrameClass_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₁.fiber)
    (hpj : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber) :
    W.fundamentalFrameClass hpj = V₁.fundamentalFrameClass hp := by
  have hflow : W.flow p = V₁.flow p :=
    juxtapose_flow_left hc h₁ h₂ hsep W V₁ hp
  have hper : W.fundamentalPeriod hpj = V₁.fundamentalPeriod hp :=
    juxtapose_fundamentalPeriod_left hc h₁ h₂ hsep W V₁ hp hpj
  apply loopClassZ2_congr_fun (W.fundamentalFrameLoop_closed hpj)
    (V₁.fundamentalFrameLoop_closed hp)
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  change frameLoop (X₁.juxtapose X₂ hc h₁ h₂ hsep) (W.flow p)
      ((u : ℝ) * W.fundamentalPeriod hpj) =
    frameLoop X₁ (V₁.flow p) ((u : ℝ) * V₁.fundamentalPeriod hp)
  rw [hflow, hper]
  unfold frameLoop
  rw [frameAt_eq_of_fderiv_eq
    (juxtapose_fderiv_left hc h₁ h₂ hsep
      (juxtapose_fiber_left_far hc h₁ hsep
        (V₁.flow_mem_fiber hp ((u : ℝ) * V₁.fundamentalPeriod hp))))]

/-- The intrinsic frame class of the juxtaposition at a second-fiber point is
the constituent frame class. -/
theorem juxtapose_fundamentalFrameClass_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X₂.fiber)
    (hpj : p ∈ (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber) :
    W.fundamentalFrameClass hpj = V₂.fundamentalFrameClass hp := by
  have hflow : W.flow p = V₂.flow p :=
    juxtapose_flow_right hc h₁ h₂ hsep W V₂ hp
  have hper : W.fundamentalPeriod hpj = V₂.fundamentalPeriod hp :=
    juxtapose_fundamentalPeriod_right hc h₁ h₂ hsep W V₂ hp hpj
  apply loopClassZ2_congr_fun (W.fundamentalFrameLoop_closed hpj)
    (V₂.fundamentalFrameLoop_closed hp)
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  change frameLoop (X₁.juxtapose X₂ hc h₁ h₂ hsep) (W.flow p)
      ((u : ℝ) * W.fundamentalPeriod hpj) =
    frameLoop X₂ (V₂.flow p) ((u : ℝ) * V₂.fundamentalPeriod hp)
  rw [hflow, hper]
  unfold frameLoop
  rw [frameAt_eq_of_fderiv_eq
    (juxtapose_fderiv_right hc h₁ h₂ hsep
      (juxtapose_fiber_right_far hc h₂ hsep
        (V₂.flow_mem_fiber hp ((u : ℝ) * V₂.fundamentalPeriod hp))))]

/-! ### Component bookkeeping -/

/-- Each juxtaposed orbit component lies in one of the two constituent
fibers. -/
theorem juxtapose_orbitIndex_subset (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (O : W.OrbitIndex) :
    (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₁.fiber ∨
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₂.fiber := by
  obtain ⟨p, hpj, hOr⟩ := W.mem_orbitFinset.mp O.2
  rw [hOr]
  exact juxtapose_orbit_left_or_right hc h₁ h₂ hsep W hpj

/-- Juxtaposed components inside the first fiber are first-constituent
components. -/
theorem juxtapose_mem_orbitFinset_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hO : O ∈ W.orbitFinset) (hsub : O ⊆ X₁.fiber) :
    O ∈ V₁.orbitFinset := by
  obtain ⟨p, hpj, rfl⟩ := W.mem_orbitFinset.mp hO
  have hp1 : p ∈ X₁.fiber := hsub (W.mem_orbit_self p)
  rw [V₁.mem_orbitFinset]
  exact ⟨p, hp1, juxtapose_orbit_left hc h₁ h₂ hsep W V₁ hp1⟩

/-- Juxtaposed components inside the second fiber are second-constituent
components. -/
theorem juxtapose_mem_orbitFinset_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hO : O ∈ W.orbitFinset) (hsub : O ⊆ X₂.fiber) :
    O ∈ V₂.orbitFinset := by
  obtain ⟨p, hpj, rfl⟩ := W.mem_orbitFinset.mp hO
  have hp2 : p ∈ X₂.fiber := hsub (W.mem_orbit_self p)
  rw [V₂.mem_orbitFinset]
  exact ⟨p, hp2, juxtapose_orbit_right hc h₁ h₂ hsep W V₂ hp2⟩

/-- First-constituent components are juxtaposed components inside the first
fiber. -/
theorem juxtapose_mem_orbitFinset_of_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hO : O ∈ V₁.orbitFinset) :
    O ∈ W.orbitFinset ∧ O ⊆ X₁.fiber := by
  obtain ⟨p, hp1, rfl⟩ := V₁.mem_orbitFinset.mp hO
  refine ⟨?_, V₁.orbit_subset_fiber hp1⟩
  rw [W.mem_orbitFinset]
  refine ⟨p, ?_, (juxtapose_orbit_left hc h₁ h₂ hsep W V₁ hp1).symm⟩
  rw [FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
  exact Or.inl hp1

/-- Second-constituent components are juxtaposed components inside the second
fiber. -/
theorem juxtapose_mem_orbitFinset_of_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hO : O ∈ V₂.orbitFinset) :
    O ∈ W.orbitFinset ∧ O ⊆ X₂.fiber := by
  obtain ⟨p, hp2, rfl⟩ := V₂.mem_orbitFinset.mp hO
  refine ⟨?_, V₂.orbit_subset_fiber hp2⟩
  rw [W.mem_orbitFinset]
  refine ⟨p, ?_, (juxtapose_orbit_right hc h₁ h₂ hsep W V₂ hp2).symm⟩
  rw [FramedLevelSet.fiber_juxtapose X₁ X₂ hc h₁ h₂ hsep]
  exact Or.inr hp2

/-- A second-constituent component is not contained in the first fiber. -/
theorem juxtapose_not_subset_left_of_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂) {V₂ : TamedField X₂}
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hO : O ∈ V₂.orbitFinset) :
    ¬O ⊆ X₁.fiber := by
  intro hsub
  obtain ⟨p, hp2, rfl⟩ := V₂.mem_orbitFinset.mp hO
  have hp1 : p ∈ X₁.fiber := hsub (V₂.mem_orbit_self p)
  have hp2' : p ∈ X₂.fiber := V₂.orbit_subset_fiber hp2 (V₂.mem_orbit_self p)
  exact Set.disjoint_left.mp (juxtapose_balls_disjoint hsep)
    ((h₁.fiber_subset_ball hc) hp1) ((h₂.fiber_subset_ball hc) hp2')

/-- Frame class transfer for components inside the first fiber. -/
theorem juxtapose_orbitFrameClass_left (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    (O : W.OrbitIndex)
    (_hsub : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₁.fiber)
    (hmem : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈ V₁.orbitFinset) :
    W.orbitFrameClass O = V₁.orbitFrameClass ⟨O.1, hmem⟩ := by
  have hq1 : V₁.orbitPoint ⟨O.1, hmem⟩ ∈ X₁.fiber :=
    V₁.orbitPoint_mem_fiber ⟨O.1, hmem⟩
  have hqO : V₁.orbitPoint ⟨O.1, hmem⟩ ∈
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have h := V₁.orbitPoint_orbit ⟨O.1, hmem⟩
    change (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V₁.orbit (V₁.orbitPoint ⟨O.1, hmem⟩) at h
    exact h.symm.subset (V₁.mem_orbit_self _)
  have hp := W.orbitPoint_mem_fiber O
  have hqW : V₁.orbitPoint ⟨O.1, hmem⟩ ∈ W.orbit (W.orbitPoint O) := by
    rw [← W.orbitPoint_orbit O]
    exact hqO
  have hqj : V₁.orbitPoint ⟨O.1, hmem⟩ ∈
      (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber :=
    W.orbit_subset_fiber hp hqW
  calc
    W.orbitFrameClass O = W.fundamentalFrameClass hp := rfl
    _ = W.fundamentalFrameClass (W.orbit_subset_fiber hp hqW) :=
      (W.fundamentalFrameClass_eq_of_mem_orbit hp hqW).symm
    _ = V₁.fundamentalFrameClass hq1 :=
      juxtapose_fundamentalFrameClass_left hc h₁ h₂ hsep W V₁ hq1 hqj
    _ = V₁.orbitFrameClass ⟨O.1, hmem⟩ := rfl

/-- Frame class transfer for components inside the second fiber. -/
theorem juxtapose_orbitFrameClass_right (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    (O : W.OrbitIndex)
    (_hsub : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₂.fiber)
    (hmem : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈ V₂.orbitFinset) :
    W.orbitFrameClass O = V₂.orbitFrameClass ⟨O.1, hmem⟩ := by
  have hq2 : V₂.orbitPoint ⟨O.1, hmem⟩ ∈ X₂.fiber :=
    V₂.orbitPoint_mem_fiber ⟨O.1, hmem⟩
  have hqO : V₂.orbitPoint ⟨O.1, hmem⟩ ∈
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have h := V₂.orbitPoint_orbit ⟨O.1, hmem⟩
    change (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V₂.orbit (V₂.orbitPoint ⟨O.1, hmem⟩) at h
    exact h.symm.subset (V₂.mem_orbit_self _)
  have hp := W.orbitPoint_mem_fiber O
  have hqW : V₂.orbitPoint ⟨O.1, hmem⟩ ∈ W.orbit (W.orbitPoint O) := by
    rw [← W.orbitPoint_orbit O]
    exact hqO
  have hqj : V₂.orbitPoint ⟨O.1, hmem⟩ ∈
      (X₁.juxtapose X₂ hc h₁ h₂ hsep).fiber :=
    W.orbit_subset_fiber hp hqW
  calc
    W.orbitFrameClass O = W.fundamentalFrameClass hp := rfl
    _ = W.fundamentalFrameClass (W.orbit_subset_fiber hp hqW) :=
      (W.fundamentalFrameClass_eq_of_mem_orbit hp hqW).symm
    _ = V₂.fundamentalFrameClass hq2 :=
      juxtapose_fundamentalFrameClass_right hc h₁ h₂ hsep W V₂ hq2 hqj
    _ = V₂.orbitFrameClass ⟨O.1, hmem⟩ := rfl

/-! ### Sign bookkeeping -/

/-- Positive-collection membership transfers to the first constituent for
components inside the first fiber. -/
theorem juxtapose_positive_mem_left (S₁ : FiberSign X₁) (S₂ : FiberSign X₂)
    (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₁ : TamedField X₁)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : O ⊆ X₁.fiber) :
    O ∈ (S₁.juxtapose S₂ hc h₁ h₂ hsep).positiveOrbitCollection W ↔
      O ∈ S₁.positiveOrbitCollection V₁ := by
  change O ⊆ (S₁.juxtapose S₂ hc h₁ h₂ hsep).positivePart ↔
    O ⊆ S₁.positivePart
  rw [FiberSign.positivePart_juxtapose S₁ S₂ hc h₁ h₂ hsep]
  constructor
  · intro h x hx
    rcases h hx with hx1 | hx2
    · exact hx1
    · exfalso
      exact Set.disjoint_left.mp (juxtapose_balls_disjoint hsep)
        ((h₁.fiber_subset_ball hc) (hsub hx))
        ((h₂.fiber_subset_ball hc) (S₂.positivePart_subset_fiber hx2))
  · intro h
    exact h.trans Set.subset_union_left

/-- Positive-collection membership transfers to the second constituent for
components inside the second fiber. -/
theorem juxtapose_positive_mem_right (S₁ : FiberSign X₁) (S₂ : FiberSign X₂)
    (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep)) (V₂ : TamedField X₂)
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : O ⊆ X₂.fiber) :
    O ∈ (S₁.juxtapose S₂ hc h₁ h₂ hsep).positiveOrbitCollection W ↔
      O ∈ S₂.positiveOrbitCollection V₂ := by
  change O ⊆ (S₁.juxtapose S₂ hc h₁ h₂ hsep).positivePart ↔
    O ⊆ S₂.positivePart
  rw [FiberSign.positivePart_juxtapose S₁ S₂ hc h₁ h₂ hsep]
  constructor
  · intro h x hx
    rcases h hx with hx1 | hx2
    · exfalso
      exact Set.disjoint_left.mp (juxtapose_balls_disjoint hsep)
        ((h₁.fiber_subset_ball hc) (S₁.positivePart_subset_fiber hx1))
        ((h₂.fiber_subset_ball hc) (hsub hx))
    · exact hx2
  · intro h
    exact h.trans Set.subset_union_right

/-! ### The selected component equivalence and the ledger splitting -/

open Classical in
/-- The selected positive components of a juxtaposition split as the disjoint
sum of the selected positive components of the constituents. -/
def juxtaposeSelectedOrbitEquiv (S₁ : FiberSign X₁) (S₂ : FiberSign X₂)
    (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep))
    (V₁ : TamedField X₁) (V₂ : TamedField X₂) :
    W.SelectedOrbitIndex
        ((S₁.juxtapose S₂ hc h₁ h₂ hsep).positiveOrbitCollection W) ≃
      (V₁.SelectedOrbitIndex (S₁.positiveOrbitCollection V₁) ⊕
        V₂.SelectedOrbitIndex (S₂.positiveOrbitCollection V₂)) where
  toFun O :=
    if hsub : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₁.fiber then
      Sum.inl ⟨⟨O.1.1,
          juxtapose_mem_orbitFinset_left hc h₁ h₂ hsep W V₁ O.1.2 hsub⟩,
        (juxtapose_positive_mem_left S₁ S₂ hc h₁ h₂ hsep W V₁ hsub).mp O.2⟩
    else
      Sum.inr ⟨⟨O.1.1,
          juxtapose_mem_orbitFinset_right hc h₁ h₂ hsep W V₂ O.1.2
            ((juxtapose_orbitIndex_subset hc h₁ h₂ hsep W O.1).resolve_left
              hsub)⟩,
        (juxtapose_positive_mem_right S₁ S₂ hc h₁ h₂ hsep W V₂
          ((juxtapose_orbitIndex_subset hc h₁ h₂ hsep W O.1).resolve_left
            hsub)).mp O.2⟩
  invFun P :=
    Sum.elim
      (fun P => ⟨⟨P.1.1,
          (juxtapose_mem_orbitFinset_of_left hc h₁ h₂ hsep W V₁ P.1.2).1⟩,
        (juxtapose_positive_mem_left S₁ S₂ hc h₁ h₂ hsep W V₁
          (juxtapose_mem_orbitFinset_of_left hc h₁ h₂ hsep W V₁
            P.1.2).2).mpr P.2⟩)
      (fun P => ⟨⟨P.1.1,
          (juxtapose_mem_orbitFinset_of_right hc h₁ h₂ hsep W V₂ P.1.2).1⟩,
        (juxtapose_positive_mem_right S₁ S₂ hc h₁ h₂ hsep W V₂
          (juxtapose_mem_orbitFinset_of_right hc h₁ h₂ hsep W V₂
            P.1.2).2).mpr P.2⟩) P
  left_inv O := by
    dsimp only
    by_cases hsub : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₁.fiber
    · rw [dite_eq_left hsub]
      exact selected_ext rfl
    · rw [dite_eq_right hsub]
      exact selected_ext rfl
  right_inv P := by
    rcases P with P | P
    · have hsub : (P.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
          X₁.fiber :=
        (juxtapose_mem_orbitFinset_of_left hc h₁ h₂ hsep W V₁ P.1.2).2
      dsimp only
      split
      · rfl
      · next h => exact absurd hsub h
    · have hnot : ¬(P.1.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
          X₁.fiber :=
        juxtapose_not_subset_left_of_right hc h₁ h₂ hsep P.1.2
      dsimp only
      split
      · next h => exact absurd h hnot
      · rfl

/-- The selected equivalence preserves every frame class. -/
theorem juxtaposeSelectedOrbitEquiv_frameClass (S₁ : FiberSign X₁)
    (S₂ : FiberSign X₂) (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep))
    (V₁ : TamedField X₁) (V₂ : TamedField X₂)
    (O : W.SelectedOrbitIndex
      ((S₁.juxtapose S₂ hc h₁ h₂ hsep).positiveOrbitCollection W)) :
    W.orbitFrameClass O.1 =
      Sum.elim
        (fun P : V₁.SelectedOrbitIndex (S₁.positiveOrbitCollection V₁) =>
          V₁.orbitFrameClass P.1)
        (fun P : V₂.SelectedOrbitIndex (S₂.positiveOrbitCollection V₂) =>
          V₂.orbitFrameClass P.1)
        (juxtaposeSelectedOrbitEquiv S₁ S₂ hc h₁ h₂ hsep W V₁ V₂ O) := by
  classical
  by_cases hsub : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₁.fiber
  · have hgoal :
        juxtaposeSelectedOrbitEquiv S₁ S₂ hc h₁ h₂ hsep W V₁ V₂ O =
        Sum.inl ⟨⟨O.1.1,
            juxtapose_mem_orbitFinset_left hc h₁ h₂ hsep W V₁ O.1.2 hsub⟩,
          (juxtapose_positive_mem_left S₁ S₂ hc h₁ h₂ hsep W V₁ hsub).mp
            O.2⟩ := by
      change (if hsub' : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
          X₁.fiber then _ else _) = _
      rw [dite_eq_left hsub]
    rw [hgoal, Sum.elim_inl]
    exact juxtapose_orbitFrameClass_left hc h₁ h₂ hsep W V₁ O.1 hsub _
  · have hsub₂ : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ X₂.fiber :=
      (juxtapose_orbitIndex_subset hc h₁ h₂ hsep W O.1).resolve_left hsub
    have hgoal :
        juxtaposeSelectedOrbitEquiv S₁ S₂ hc h₁ h₂ hsep W V₁ V₂ O =
        Sum.inr ⟨⟨O.1.1,
            juxtapose_mem_orbitFinset_right hc h₁ h₂ hsep W V₂ O.1.2
              ((juxtapose_orbitIndex_subset hc h₁ h₂ hsep W O.1).resolve_left
                hsub)⟩,
          (juxtapose_positive_mem_right S₁ S₂ hc h₁ h₂ hsep W V₂
            ((juxtapose_orbitIndex_subset hc h₁ h₂ hsep W O.1).resolve_left
              hsub)).mp O.2⟩ := by
      change (if hsub' : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
          X₁.fiber then _ else _) = _
      rw [dite_eq_right hsub]
    rw [hgoal, Sum.elim_inr]
    exact juxtapose_orbitFrameClass_right hc h₁ h₂ hsep W V₂ O.1 hsub₂ _

namespace FiberSign

/-- **Ledger juxtaposition, positive sheet.**  The positive frame ledger of a
spatially separated juxtaposition of framed level sets is, up to permutation
of the classical component enumeration, the concatenation of the two
constituent positive ledgers.  All tamed fields are arbitrary. -/
theorem positiveFrameLedger_juxtapose (S₁ : FiberSign X₁) (S₂ : FiberSign X₂)
    (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep))
    (V₁ : TamedField X₁) (V₂ : TamedField X₂) :
    ((S₁.juxtapose S₂ hc h₁ h₂ hsep).positiveFrameLedger W).Perm
      (S₁.positiveFrameLedger V₁ ++ S₂.positiveFrameLedger V₂) :=
  TamedField.selectedFrameLedger_perm_append_of_sumEquiv W V₁ V₂ _ _ _
    (juxtaposeSelectedOrbitEquiv S₁ S₂ hc h₁ h₂ hsep W V₁ V₂)
    (juxtaposeSelectedOrbitEquiv_frameClass S₁ S₂ hc h₁ h₂ hsep W V₁ V₂)

/-- Negation commutes with juxtaposition of sign labels. -/
theorem neg_juxtapose (S₁ : FiberSign X₁) (S₂ : FiberSign X₂) (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂) :
    (S₁.juxtapose S₂ hc h₁ h₂ hsep).neg =
      S₁.neg.juxtapose S₂.neg hc h₁ h₂ hsep := by
  apply FiberSign.eq_of_toFun_eq
  funext v
  show -(sepWeight p₁ p₂ R₁ R₂ v * S₁ v +
      (1 - sepWeight p₁ p₂ R₁ R₂ v) * S₂ v) =
    sepWeight p₁ p₂ R₁ R₂ v * (-S₁ v) +
      (1 - sepWeight p₁ p₂ R₁ R₂ v) * (-S₂ v)
  ring

/-- **Ledger juxtaposition, negative sheet.**  The negative frame ledger of a
juxtaposition is the concatenation of the two constituent negative ledgers,
up to permutation. -/
theorem negativeFrameLedger_juxtapose (S₁ : FiberSign X₁) (S₂ : FiberSign X₂)
    (hc : c ≠ 0)
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (W : TamedField (X₁.juxtapose X₂ hc h₁ h₂ hsep))
    (V₁ : TamedField X₁) (V₂ : TamedField X₂) :
    ((S₁.juxtapose S₂ hc h₁ h₂ hsep).neg.positiveFrameLedger W).Perm
      (S₁.neg.positiveFrameLedger V₁ ++ S₂.neg.positiveFrameLedger V₂) := by
  rw [neg_juxtapose S₁ S₂ hc h₁ h₂ hsep]
  exact positiveFrameLedger_juxtapose S₁.neg S₂.neg hc h₁ h₂ hsep W V₁ V₂

end FiberSign

end Juxtaposition

/-! ## Empty sheets have empty ledgers -/

namespace FiberSign

/-- A sign whose positive part is empty has empty positive frame ledger, for
every tamed field. -/
theorem positiveFrameLedger_eq_nil_of_positivePart_eq_empty
    {X : FramedLevelSet n} (S : FiberSign X) (V : TamedField X)
    (h : S.positivePart = ∅) :
    S.positiveFrameLedger V = [] := by
  classical
  have hempty : IsEmpty
      (V.SelectedOrbitIndex (S.positiveOrbitCollection V)) := by
    constructor
    intro O
    have hsub : (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        S.positivePart := O.2
    obtain ⟨p, hp, hOr⟩ := V.mem_orbitFinset.mp O.1.2
    have hpO : p ∈ (O.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [hOr]
      exact V.mem_orbit_self p
    have := hsub hpO
    rw [h] at this
    exact this
  have hlen : (S.positiveFrameLedger V).length = 0 := by
    unfold FiberSign.positiveFrameLedger TamedField.selectedFrameLedger
    rw [List.length_ofFn]
    exact Fintype.card_eq_zero
  exact List.eq_nil_of_length_eq_zero hlen

end FiberSign

end Submission
