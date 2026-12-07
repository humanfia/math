import Mathlib

/-! # Pointwise second variation of energy in coordinates

The pairing and velocity derivative helpers are adapted from this tree's
o133/x0288 commit4062fb7. The coordinate curvature calculation follows the local workspace work of o122/x0283,
with arbitrary smooth variation curves in place of its quadratic curve model.
-/

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def curvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (x u v w : E) : E :=
  fderiv ℝ Γ x u v w - fderiv ℝ Γ x v u w + Γ x u (Γ x v w) - Γ x v (Γ x u w)

noncomputable def covVelocity (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (y y₁ q q₁ : ℝ → E) (s : ℝ) : E := q₁ s + Γ (y s) (y₁ s) (q s)

noncomputable def energyOne (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (y y₁ q q₁ : ℝ → E) (s : ℝ) : ℝ :=
  2 * G (y s) (covVelocity Γ y y₁ q q₁ s) (q s)

/-- Differentiation of a metric pairing along a curve, written using the connection. -/
theorem pairing_hasDerivAt
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {y u v : ℝ → E} {y' u' v' : E} {s : ℝ}
    (hG : DifferentiableAt ℝ G (y s))
    (hcompat : ∀ a b c, fderiv ℝ G (y s) a b c =
      G (y s) (Γ (y s) a b) c + G (y s) b (Γ (y s) a c))
    (hy : HasDerivAt y y' s) (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => G (y t) (u t) (v t))
      (G (y s) (u' + Γ (y s) y' (u s)) (v s) +
        G (y s) (u s) (v' + Γ (y s) y' (v s))) s := by
  have hg : HasDerivAt (fun t : ℝ => G (y t)) (fderiv ℝ G (y s) y') s :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (l := G) (f := y) s hG.hasFDerivAt hy
  convert (hg.clm_apply hu).clm_apply hv using 1
  simp only [add_apply, map_add, hcompat]
  ring

theorem energy_hasDerivAt
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {y y₁ q q₁ : ℝ → E} {s : ℝ}
    (hG : DifferentiableAt ℝ G (y s))
    (hcompat : ∀ a b c, fderiv ℝ G (y s) a b c =
      G (y s) (Γ (y s) a b) c + G (y s) b (Γ (y s) a c))
    (hsymm : ∀ a b, G (y s) a b = G (y s) b a)
    (hy : HasDerivAt y (y₁ s) s) (hq : HasDerivAt q (q₁ s) s) :
    HasDerivAt (fun t => G (y t) (q t) (q t)) (energyOne G Γ y y₁ q q₁ s) s := by
  have h := pairing_hasDerivAt hG hcompat hy hq hq
  convert h using 1
  simp only [energyOne, covVelocity]
  rw [hsymm (q s)]
  ring

theorem covVelocity_hasDerivAt
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {y y₁ q q₁ : ℝ → E} {y₂ q₂ : E} {s : ℝ}
    (hΓ : DifferentiableAt ℝ Γ (y s))
    (hy : HasDerivAt y (y₁ s) s) (hy₁ : HasDerivAt y₁ y₂ s)
    (hq : HasDerivAt q (q₁ s) s) (hq₁ : HasDerivAt q₁ q₂ s) :
    HasDerivAt (covVelocity Γ y y₁ q q₁)
      (q₂ + (fderiv ℝ Γ (y s) (y₁ s) (y₁ s) (q s) +
        Γ (y s) y₂ (q s) + Γ (y s) (y₁ s) (q₁ s))) s := by
  have hg : HasDerivAt (fun t : ℝ => Γ (y t)) (fderiv ℝ Γ (y s) (y₁ s)) s :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := E →L[ℝ] E →L[ℝ] E)
      (l := Γ) (f := y) s hΓ.hasFDerivAt hy
  have hgamma := (hg.clm_apply hy₁).clm_apply hq
  convert hq₁.add hgamma using 1 <;> rfl

/-- For a general boundary normal, the second covariant variation of the
boundary tangent is the negative curvature term. -/
theorem covVelocity_second_eq_curvature
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (x T V V' : E)
    (hsymm : ∀ a b, Γ x a b = Γ x b a)
    (hdSymm : ∀ a b c, fderiv ℝ Γ x a b c = fderiv ℝ Γ x a c b) :
    -(fderiv ℝ Γ x T V V + (2 : ℝ) • Γ x V' V) +
        (fderiv ℝ Γ x V V T + Γ x (-Γ x V V) T + Γ x V V') +
        Γ x V (V' + Γ x V T) = -curvature Γ x T V V := by
  rw [hdSymm V V T]
  simp only [curvature, map_neg, neg_apply, map_add]
  rw [hsymm (Γ x V V) T, hsymm V' V, hsymm V T]
  module

/-- The second energy variation for an arbitrary normal field and a geodesic
variation two-jet. -/
theorem energyOne_hasDerivAt
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {y y₁ q q₁ : ℝ → E} {s : ℝ}
    (hG : DifferentiableAt ℝ G (y s)) (hΓ : DifferentiableAt ℝ Γ (y s))
    (hcompat : ∀ a b c, fderiv ℝ G (y s) a b c =
      G (y s) (Γ (y s) a b) c + G (y s) b (Γ (y s) a c))
    (hsymm : ∀ a b, Γ (y s) a b = Γ (y s) b a)
    (hdSymm : ∀ a b c, fderiv ℝ Γ (y s) a b c = fderiv ℝ Γ (y s) a c b)
    (hy : HasDerivAt y (y₁ s) s)
    (hy₁ : HasDerivAt y₁ (-Γ (y s) (y₁ s) (y₁ s)) s)
    (hq : HasDerivAt q (q₁ s) s)
    (hq₁ : HasDerivAt q₁
      (-(fderiv ℝ Γ (y s) (q s) (y₁ s) (y₁ s) + (2 : ℝ) • Γ (y s) (q₁ s) (y₁ s))) s) :
    HasDerivAt (energyOne G Γ y y₁ q q₁)
      (2 * (G (y s) (covVelocity Γ y y₁ q q₁ s) (covVelocity Γ y y₁ q q₁ s) -
        G (y s) (curvature Γ (y s) (q s) (y₁ s) (y₁ s)) (q s))) s := by
  have hc := covVelocity_hasDerivAt hΓ hy hy₁ hq hq₁
  have he := (pairing_hasDerivAt hG hcompat hy hc hq).const_mul 2
  apply he.congr_deriv
  simp only [covVelocity]
  rw [covVelocity_second_eq_curvature Γ (y s) (q s) (y₁ s) (q₁ s) hsymm hdSymm]
  simp only [map_neg, neg_apply]
  change 2 * (-G (y s) (curvature Γ (y s) (q s) (y₁ s) (y₁ s)) (q s) +
    G (y s) (covVelocity Γ y y₁ q q₁ s) (covVelocity Γ y y₁ q q₁ s)) = _
  dsimp only [covVelocity]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.Variation
