import Submission.Helpers

open LeanEval.KnotTheory

namespace Submission.Invariant

noncomputable section

/-- The complement of the image of a knot. -/
abbrev KnotComplement (K : Knot) := {p : R3 // p ∉ Set.range K.curve}

/-- The number of representations of a based knot-complement group into `D₃`. -/
def repCount (K : Knot) (x : KnotComplement K) : ℕ :=
  Nat.card (FundamentalGroup (KnotComplement K) x →* DihedralGroup 3)

theorem repCount_eq_of_mulEquiv {K₁ K₂ : Knot} {x : KnotComplement K₁}
    {y : KnotComplement K₂}
    (e : FundamentalGroup (KnotComplement K₁) x ≃*
      FundamentalGroup (KnotComplement K₂) y) :
    repCount K₁ x = repCount K₂ y := by
  exact Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv e)

/-- The time-one homeomorphism underlying an ambient isotopy. -/
def endpointHomeomorph (Φ : AmbientIsotopy) : R3 ≃ₜ R3 :=
  Homeomorph.mk
    { toFun := Φ.H 1
      invFun := Φ.Hinv 1
      left_inv := Φ.inv_left 1
      right_inv := Φ.inv_right 1 }
    (Φ.smooth.continuous.comp (continuous_const.prodMk continuous_id))
    (Φ.smooth_inv.continuous.comp (continuous_const.prodMk continuous_id))

theorem endpoint_image_range_eq {K₁ K₂ : Knot} (Φ : AmbientIsotopy) (σ : CircleReparam)
    (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t)) :
    endpointHomeomorph Φ '' Set.range K₁.curve = Set.range K₂.curve := by
  ext p
  constructor
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    exact ⟨σ.f t, (hcurve t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨K₁.curve (σ.finv t), ⟨σ.finv t, rfl⟩, ?_⟩
    change Φ.H 1 (K₁.curve (σ.finv t)) = K₂.curve t
    rw [hcurve, σ.right_inv]

/-- The endpoint of an isotopy, restricted to the two knot complements. -/
def complementHomeomorph {K₁ K₂ : Knot} (Φ : AmbientIsotopy) (σ : CircleReparam)
    (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t)) :
    KnotComplement K₁ ≃ₜ KnotComplement K₂ :=
  (endpointHomeomorph Φ).subtype fun p => by
    rw [← endpoint_image_range_eq Φ σ hcurve]
    constructor
    · intro hp himage
      rcases himage with ⟨q, hq, heq⟩
      have hqp : q = p := (endpointHomeomorph Φ).injective heq
      exact hp (hqp ▸ hq)
    · intro hp hprange
      exact hp ⟨p, hprange, rfl⟩

noncomputable def fundamentalGroupMulEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let ef : C(X, Y) := ⟨e, e.continuous⟩
  let eg : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  let f := FundamentalGroup.map ef x
  let g := FundamentalGroup.mapOfEq eg (e.symm_apply_apply x)
  apply MonoidHom.toMulEquiv f g
  · ext p
    rcases Path.Homotopic.Quotient.mk_surjective p with ⟨p, rfl⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, g, f,
      FundamentalGroup.mapOfEq_apply]
    apply congr_arg Quotient.mk''
    ext t
    change e.symm (e (p t)) = p t
    exact e.symm_apply_apply _
  · ext p
    rcases Path.Homotopic.Quotient.mk_surjective p with ⟨p, rfl⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, g, f,
      FundamentalGroup.mapOfEq_apply]
    apply congr_arg Quotient.mk''
    ext t
    change e (e.symm (p t)) = p t
    exact e.apply_symm_apply _

theorem repCount_eq_of_isotopy_at {K₁ K₂ : Knot} (Φ : AmbientIsotopy)
    (σ : CircleReparam) (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t))
    (x : KnotComplement K₁) :
    repCount K₁ x = repCount K₂ (complementHomeomorph Φ σ hcurve x) := by
  exact repCount_eq_of_mulEquiv
    (fundamentalGroupMulEquivOfHomeomorph (complementHomeomorph Φ σ hcurve) x)

end

end Submission.Invariant
