import Mathlib

/-!
# Rational Alexander--Spanier cochain language

These definitions describe germs near the diagonal using open neighborhoods.
They assert no comparison, continuity, or transfer theorem. An arity `m`
cochain has cohomological degree `m - 1`. The augmented degree-zero
convention is immaterial for the positive degrees used by the local tests.
-/

namespace Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier

/-- Rational cochains, indexed by the number of arguments. -/
abbrev Cochain (X : Type*) (m : ℕ) := (Fin m → X) → ℚ

/-- Coordinatewise pullback of a cochain. -/
def pullback {X Y : Type*} {m : ℕ} (f : X → Y) (c : Cochain Y m) :
    Cochain X m := fun v => c (f ∘ v)

/-- Alternating deletion of one coordinate. -/
def differential {X : Type*} {m : ℕ} (c : Cochain X m) : Cochain X (m + 1) :=
  fun v => ∑ i : Fin (m + 1), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)

/-- Vanishing on an open neighborhood of the diagonal. -/
def LocallyZero {X : Type*} [TopologicalSpace X] {m : ℕ} (c : Cochain X m) :
    Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ v : Fin m → X, (∀ i, v i ∈ U) → c v = 0

/-- A degree-`d` cocycle in the quotient by locally zero cochains. -/
def IsCocycle {X : Type*} [TopologicalSpace X] {d : ℕ}
    (c : Cochain X (d + 1)) : Prop := LocallyZero (differential c)

/-- A degree-`d` cochain admitting a primitive as a germ near the diagonal. -/
def IsExact {X : Type*} [TopologicalSpace X] {d : ℕ}
    (c : Cochain X (d + 1)) : Prop :=
  ∃ b : Cochain X d, LocallyZero (c - differential b)

theorem pullback_comp {X Y Z : Type*} {m : ℕ} (f : X → Y) (g : Y → Z)
    (c : Cochain Z m) :
    pullback (g ∘ f) c = pullback f (pullback g c) := rfl

theorem pullback_differential {X Y : Type*} {m : ℕ} (f : X → Y)
    (c : Cochain Y m) :
    pullback f (differential c) = differential (pullback f c) := rfl

theorem locallyZero_pullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {m : ℕ} {c : Cochain Y m} {f : X → Y}
    (hf : Continuous f) (hc : LocallyZero c) : LocallyZero (pullback f c) := by
  intro x
  obtain ⟨U, hU, hx, hzero⟩ := hc (f x)
  exact ⟨f ⁻¹' U, hU.preimage hf, hx, fun v hv => hzero (f ∘ v) hv⟩

theorem isCocycle_pullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} {c : Cochain Y (d + 1)} {f : X → Y}
    (hf : Continuous f) (hc : IsCocycle c) : IsCocycle (pullback f c) := by
  change LocallyZero (differential (pullback f c))
  rw [← pullback_differential]
  exact locallyZero_pullback hf hc

theorem isExact_pullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {d : ℕ} {c : Cochain Y (d + 1)} {f : X → Y}
    (hf : Continuous f) (hc : IsExact c) : IsExact (pullback f c) := by
  obtain ⟨b, hb⟩ := hc
  exact ⟨pullback f b, locallyZero_pullback hf hb⟩

end Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier
