import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric compatibility cancels the acceleration in the derivative of the squared speed. -/
theorem energy_hasDerivAt_zero
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {q v : ℝ → E} {t : ℝ}
    (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hg : HasFDerivAt g Dg (q t))
    (hcompat : ∀ a b c, Dg a b c = g (q t) (Γ a b) c + g (q t) b (Γ a c))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (-Γ (v t) (v t)) t) :
    HasDerivAt (fun s => g (q s) (v s) (v s)) 0 t := by
  have hgq : HasDerivAt (fun s => g (q s)) (Dg (v t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := q) (l := g) t hg hq
  have hgv : HasDerivAt (fun s => g (q s) (v s))
      (Dg (v t) (v t) + g (q t) (-Γ (v t) (v t))) t := hgq.clm_apply hv
  have h := hgv.clm_apply hv
  apply h.congr_deriv
  change (Dg (v t) (v t) + g (q t) (-Γ (v t) (v t))) (v t) +
    g (q t) (v t) (-Γ (v t) (v t)) = 0
  simp only [ContinuousLinearMap.add_apply, hcompat, map_neg, neg_apply]
  ring

/-- The derivative of the pairing between geodesic velocity and a variation field. -/
theorem pairing_hasDerivAt
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {q v w : ℝ → E} {t : ℝ} (w' : E)
    (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hg : HasFDerivAt g Dg (q t))
    (hcompat : ∀ a b c, Dg a b c = g (q t) (Γ a b) c + g (q t) b (Γ a c))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (-Γ (v t) (v t)) t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => g (q s) (v s) (w s))
      (g (q t) (v t) (w' + Γ (v t) (w t))) t := by
  have hgq : HasDerivAt (fun s => g (q s)) (Dg (v t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := q) (l := g) t hg hq
  have hgv : HasDerivAt (fun s => g (q s) (v s))
      (Dg (v t) (v t) + g (q t) (-Γ (v t) (v t))) t := hgq.clm_apply hv
  have h := hgv.clm_apply hw
  apply h.congr_deriv
  change (Dg (v t) (v t) + g (q t) (-Γ (v t) (v t))) (w t) +
    g (q t) (v t) w' = g (q t) (v t) (w' + Γ (v t) (w t))
  simp only [ContinuousLinearMap.add_apply, hcompat, map_neg, neg_apply, map_add]
  ring

/-- Polarizing the conserved energy identifies the integrand in Gauss' lemma. -/
theorem gauss_integrand_of_energy_variation
    (g : E →L[ℝ] E →L[ℝ] ℝ) (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hsymm : ∀ a b, g a b = g b a) (hΓ : ∀ a b, Γ a b = Γ b a)
    (hcompat : ∀ a b c, Dg a b c = g (Γ a b) c + g b (Γ a c))
    (v w w' : E) (c : ℝ)
    (henergy : Dg w v v + g w' v + g v w' = 2 * c) :
    g v (w' + Γ v w) = c := by
  rw [hcompat, hΓ w v, hsymm (Γ v w) v, hsymm w' v] at henergy
  rw [map_add]
  linarith

/-- The pairing formula also applies to variation fields differentiated within an interval. -/
theorem pairing_hasDerivWithinAt
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {q v w : ℝ → E} {t : ℝ} {S : Set ℝ} (w' : E)
    (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hg : HasFDerivAt g Dg (q t))
    (hcompat : ∀ a b c, Dg a b c = g (q t) (Γ a b) c + g (q t) b (Γ a c))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (-Γ (v t) (v t)) t)
    (hw : HasDerivWithinAt w w' S t) :
    HasDerivWithinAt (fun s => g (q s) (v s) (w s))
      (g (q t) (v t) (w' + Γ (v t) (w t))) S t := by
  have hgq : HasDerivAt (fun s => g (q s)) (Dg (v t)) t :=
    HasFDerivAt.comp_hasDerivAt (f := q) (l := g) t hg hq
  have hgv : HasDerivAt (fun s => g (q s) (v s))
      (Dg (v t) (v t) + g (q t) (-Γ (v t) (v t))) t := hgq.clm_apply hv
  have h := hgv.hasDerivWithinAt.clm_apply hw
  apply h.congr_deriv
  change (Dg (v t) (v t) + g (q t) (-Γ (v t) (v t))) (w t) +
    g (q t) (v t) w' = g (q t) (v t) (w' + Γ (v t) (w t))
  simp only [ContinuousLinearMap.add_apply, hcompat, map_neg, neg_apply, map_add]
  ring

/-- A zero derivative on an interval makes the energy constant, including endpoints. -/
theorem constant_on_interval {a b : ℝ} {e : ℝ → ℝ}
    (he : ∀ t ∈ Icc a b, HasDerivWithinAt e 0 (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : e s = e t := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) he
    (fun _ _ => by simp) (convex_Icc a b) hs ht
  have hh : e t - e s = 0 := norm_le_zero_iff.mp (by simpa using h)
  exact (sub_eq_zero.mp hh).symm

end CoordinateEnergy
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
