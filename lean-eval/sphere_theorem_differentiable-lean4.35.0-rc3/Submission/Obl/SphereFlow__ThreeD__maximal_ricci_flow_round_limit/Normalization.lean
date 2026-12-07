import Mathlib

/-!
# Elementary normalization of the three-dimensional Ricci-flow equation

These lemmas isolate scalar calculus from the curvature estimates. They do not
assert any estimate for a Ricci flow.
-/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

/-- The derivative of a pairing divided by the round extinction factor. -/
theorem hasDerivWithinAt_normalized_pairing
    {q : ℝ → ℝ} {r T t : ℝ} {s : Set ℝ}
    (hq : HasDerivWithinAt q (-2 * r) s t) (ht : t ≠ T) :
    HasDerivWithinAt (fun τ => (4 * (T - τ))⁻¹ * q τ)
      ((q t - 2 * (T - t) * r) / (4 * (T - t) ^ 2)) s t := by
  have hne : 4 * (T - t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr ht.symm)
  have hd := (((hasDerivWithinAt_id t s).const_sub T).const_mul 4).inv hne
  convert hd.mul hq using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- The normalized evolution vanishes precisely at the Einstein relation
`Ric = 2 h`, where `h = g / (4 (T-t))`. -/
theorem normalized_pairing_derivative_eq
    {q r T t : ℝ} (ht : t ≠ T) :
    (q - 2 * (T - t) * r) / (4 * (T - t) ^ 2) =
      -(r - 2 * ((4 * (T - t))⁻¹ * q)) / (2 * (T - t)) := by
  have hne : T - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp
  ring

/-- Limits from the left of a positive extinction time only see positive times. -/
theorem extinction_filter_eq (T : ℝ) (hT : 0 < T) :
    nhdsWithin T (Ioo 0 T) = nhdsWithin T (Iio T) :=
  nhdsWithin_Ioo_eq_nhdsLT hT

section Polarization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mixed pairings of a symmetric bilinear form are determined by its diagonal. -/
theorem pairing_polarization (b : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ u v, b u v = b v u) (u v : E) :
    b u v = (b (u + v) (u + v) - b u u - b v v) / 2 := by
  simp only [map_add, add_apply]
  rw [hsymm v u]
  ring

/-- An equation for all diagonal pairings determines the time derivative of every
mixed pairing, without requiring a separate differentiability hypothesis. -/
theorem hasDerivWithinAt_pairing_of_diagonal
    (b : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ τ u v, b τ u v = b τ v u)
    {r : E → ℝ} {s : Set ℝ} {t : ℝ}
    (hdiag : ∀ u, HasDerivWithinAt (fun τ => b τ u u) (-2 * r u) s t)
    (u v : E) :
    HasDerivWithinAt (fun τ => b τ u v) (-(r (u + v) - r u - r v)) s t := by
  have hp : (fun τ => (b τ (u + v) (u + v) - b τ u u - b τ v v) / 2) =
      (fun τ => b τ u v) := by
    funext τ
    exact (pairing_polarization (b τ) (hsymm τ) u v).symm
  have hd := (((hdiag (u + v)).sub (hdiag u)).sub (hdiag v)).div_const 2
  change HasDerivWithinAt (fun τ =>
    (b τ (u + v) (u + v) - b τ u u - b τ v v) / 2) _ s t at hd
  rw [hp] at hd
  convert hd using 1
  ring

/-- Convergence of the diagonal pairings implies convergence of all pairings. -/
theorem tendsto_pairing_of_diagonal
    {α : Type*} {l : Filter α}
    (b : α → E →L[ℝ] E →L[ℝ] ℝ) (bLimit : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ a u v, b a u v = b a v u)
    (hLimitSymm : ∀ u v, bLimit u v = bLimit v u)
    (hdiag : ∀ u, Tendsto (fun a => b a u u) l (𝓝 (bLimit u u)))
    (u v : E) : Tendsto (fun a => b a u v) l (𝓝 (bLimit u v)) := by
  have h := (((hdiag (u + v)).sub (hdiag u)).sub (hdiag v)).div_const 2
  simpa only [← pairing_polarization _ hLimitSymm,
    ← pairing_polarization _ (hsymm _)] using h

end Polarization

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
