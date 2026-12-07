import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CoordinateEnergy
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Spray

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate geodesics conserve the squared speed on a closed time interval. -/
theorem energy_eq_initial
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E}
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {P : ℝ → E × E} {T : ℝ} (hT : 0 ≤ T)
    (hP : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt P (CoordinateSpray.spray Γ (P t)) t)
    (hU : ∀ t ∈ Icc (0 : ℝ) T, (P t).1 ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    g (P t).1 (P t).2 (P t).2 = g (P 0).1 (P 0).2 (P 0).2 := by
  apply constant_on_interval (s := t) (t := 0) (a := 0) (b := T) _ ht ⟨le_rfl, hT⟩
  intro s hs
  exact (energy_hasDerivAt_zero (g := g) (q := fun r => (P r).1) (v := fun r => (P r).2)
    (fderiv ℝ g (P s).1) (Γ (P s).1)
    (hg (P s).1 (hU s hs)).hasFDerivAt (hcompat (P s).1 (hU s hs))
    (CoordinateSpray.hasDerivAt_fst (hP s hs))
    (CoordinateSpray.hasDerivAt_snd (hP s hs))).hasDerivWithinAt

/-- Gauss' identity follows from conserved energy differentiated in the initial velocity. -/
theorem gauss_of_energy_variation
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {P : ℝ → E × E} {J : ℝ → E × E} {T c : ℝ} (hT : 0 ≤ T)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ g (P t).1)
    (hsymm : ∀ t ∈ Icc (0 : ℝ) T, ∀ a b, g (P t).1 a b = g (P t).1 b a)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) T, ∀ a b, Γ (P t).1 a b = Γ (P t).1 b a)
    (hcompat : ∀ t ∈ Icc (0 : ℝ) T, ∀ a b d,
      fderiv ℝ g (P t).1 a b d =
        g (P t).1 (Γ (P t).1 a b) d + g (P t).1 b (Γ (P t).1 a d))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt P (CoordinateSpray.spray Γ (P t)) t)
    (hJ : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => (J s).1) (J t).2 (Icc (0 : ℝ) T) t)
    (henergy : ∀ t ∈ Icc (0 : ℝ) T,
      fderiv ℝ g (P t).1 (J t).1 (P t).2 (P t).2 +
        g (P t).1 (J t).2 (P t).2 + g (P t).1 (P t).2 (J t).2 = 2 * c)
    (hJ0 : (J 0).1 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    g (P t).1 (P t).2 (J t).1 = t * c := by
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun r => g (P r).1 (P r).2 (J r).1) c (Icc (0 : ℝ) T) s := by
    have h := pairing_hasDerivWithinAt (g := g) (q := fun r => (P r).1)
      (v := fun r => (P r).2) (w := fun r => (J r).1)
      (J s).2 (fderiv ℝ g (P s).1) (Γ (P s).1)
      (hg s hs).hasFDerivAt (hcompat s hs)
      (CoordinateSpray.hasDerivAt_fst (hP s hs))
      (CoordinateSpray.hasDerivAt_snd (hP s hs)) (hJ s hs)
    rw [gauss_integrand_of_energy_variation (g (P s).1) (fderiv ℝ g (P s).1)
      (Γ (P s).1) (hsymm s hs) (hΓ s hs) (hcompat s hs)
      (P s).2 (J s).1 (J s).2 c (henergy s hs)] at h
    exact h
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun r => g (P r).1 (P r).2 (J r).1 - r * c) 0
        (Icc (0 : ℝ) T) s := by
    convert (hp s hs).sub (((hasDerivAt_id s).mul_const c).hasDerivWithinAt) using 1 <;>
      first | rfl | simp
  have hconst := constant_on_interval hz ht (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
  simpa only [hJ0, map_zero, zero_mul, sub_self, sub_eq_zero] using hconst

end CoordinateEnergy
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
