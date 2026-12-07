import Submission.Unknot

open LeanEval.KnotTheory
open Submission.Invariant

namespace Submission.CompactInvariant

noncomputable section

/-- The knot complement inside the one-point compactification of the ambient `R3`. -/
abbrev AmbientKnotComplement (K : Knot) :=
  {p : OnePoint R3 // p ∉ Set.range (fun t => (K.curve t : OnePoint R3))}

/-- The number of `D₃` representations of the compactified ambient complement group. -/
def ambientRepCount (K : Knot) (x : AmbientKnotComplement K) : ℕ :=
  Nat.card (FundamentalGroup (AmbientKnotComplement K) x →* DihedralGroup 3)

theorem ambientRepCount_eq_of_mulEquiv {K₁ K₂ : Knot}
    {x : AmbientKnotComplement K₁} {y : AmbientKnotComplement K₂}
    (e : FundamentalGroup (AmbientKnotComplement K₁) x ≃*
      FundamentalGroup (AmbientKnotComplement K₂) y) :
    ambientRepCount K₁ x = ambientRepCount K₂ y := by
  exact Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e)

def ambientEndpointHomeomorph (Φ : AmbientIsotopy) : OnePoint R3 ≃ₜ OnePoint R3 :=
  (endpointHomeomorph Φ).onePointCongr

theorem ambient_endpoint_image_range_eq {K₁ K₂ : Knot} (Φ : AmbientIsotopy)
    (σ : CircleReparam)
    (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t)) :
    ambientEndpointHomeomorph Φ ''
        Set.range (fun t => (K₁.curve t : OnePoint R3)) =
      Set.range (fun t => (K₂.curve t : OnePoint R3)) := by
  ext p
  constructor
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    refine ⟨σ.f t, ?_⟩
    change (K₂.curve (σ.f t) : OnePoint R3) = Φ.H 1 (K₁.curve t)
    exact congrArg ((↑) : R3 → OnePoint R3) (hcurve t).symm
  · rintro ⟨t, rfl⟩
    refine ⟨(K₁.curve (σ.finv t) : OnePoint R3), ⟨σ.finv t, rfl⟩, ?_⟩
    change (Φ.H 1 (K₁.curve (σ.finv t)) : OnePoint R3) = K₂.curve t
    rw [hcurve, σ.right_inv]

def ambientComplementHomeomorph {K₁ K₂ : Knot} (Φ : AmbientIsotopy)
    (σ : CircleReparam)
    (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t)) :
    AmbientKnotComplement K₁ ≃ₜ AmbientKnotComplement K₂ :=
  (ambientEndpointHomeomorph Φ).subtype fun p => by
    rw [← ambient_endpoint_image_range_eq Φ σ hcurve]
    constructor
    · intro hp himage
      rcases himage with ⟨q, hq, heq⟩
      have hqp : q = p := (ambientEndpointHomeomorph Φ).injective heq
      exact hp (hqp ▸ hq)
    · intro hp hprange
      exact hp ⟨p, hprange, rfl⟩

theorem ambientRepCount_eq_of_isotopy_at {K₁ K₂ : Knot} (Φ : AmbientIsotopy)
    (σ : CircleReparam) (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t))
    (x : AmbientKnotComplement K₁) :
    ambientRepCount K₁ x =
      ambientRepCount K₂ (ambientComplementHomeomorph Φ σ hcurve x) := by
  exact ambientRepCount_eq_of_mulEquiv
    (fundamentalGroupMulEquivOfHomeomorph
      (ambientComplementHomeomorph Φ σ hcurve) x)

def ambientCoe (K : Knot) : KnotComplement K → AmbientKnotComplement K := fun p =>
  ⟨((p : R3) : OnePoint R3), by
    rintro ⟨t, ht⟩
    exact p.property ⟨t, OnePoint.coe_injective ht⟩⟩

theorem continuous_ambientCoe (K : Knot) : Continuous (ambientCoe K) := by
  apply Continuous.subtype_mk
  exact OnePoint.continuous_coe.comp continuous_subtype_val

theorem ambientRepCount_finite_basepoint_independent (K : Knot)
    [PathConnectedSpace (KnotComplement K)] (x y : KnotComplement K) :
    ambientRepCount K (ambientCoe K x) = ambientRepCount K (ambientCoe K y) := by
  let p : Path (ambientCoe K x) (ambientCoe K y) :=
    (PathConnectedSpace.somePath x y).map (continuous_ambientCoe K)
  exact ambientRepCount_eq_of_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p)

end

end Submission.CompactInvariant
