import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ParabolicBootstrap
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.JetComposition

/-!
A time-dependent system bootstrap on an open set of admissible jets. The state
may be a matrix or tensor, and the admissible set may impose positivity.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ParabolicBootstrap

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [FiniteDimensional ℝ E] in
/-- A family constant in the spatial variable inherits the regularity of its
function of time, at every spatial-jet order. -/
lemma good_of_time {n : ℕ} {J : Set ℝ} {S : Set (ℝ × E)}
    (hS : ∀ p ∈ S, p.1 ∈ J) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → G) (hf : ContDiffOn ℝ n f J) : Good n S (fun t _ => f t) := by
  intro m
  cases m with
  | zero =>
    apply (good_zero_iff (fun t (_ : E) => f t)).mpr
    exact hf.comp contDiffOn_fst hS
  | succ m =>
    simpa only [iteratedFDeriv_succ_const, Pi.zero_apply] using
      (contDiffOn_const : ContDiffOn ℝ n
        (fun _ : ℝ × E => (0 : E [×(m + 1)]→L[ℝ] G)) S)

set_option maxHeartbeats 1000000 in
/-- Continuous spatial jets and a smooth second-order integral equation imply
joint smoothness of all spatial jets and the classical time equation. The
nonlinearity may depend on time and need be smooth only at admissible jets. -/
theorem smooth_system_on_open_jets
    {U : Set E} (hU : IsOpen U) {T : ℝ} (w : ℝ → E → V)
    (Ω : Set (E × ℝ × V × (E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V)))
    (hΩ : IsOpen Ω)
    (Φ : E → ℝ → V → (E →L[ℝ] V) → (E →L[ℝ] E →L[ℝ] V) → V)
    (hΦ : ContDiffOn ℝ ∞
      (fun p : E × ℝ × V × (E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) =>
        Φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) Ω)
    (hw : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2) (Icc 0 T ×ˢ U))
    (hmap : ∀ t ∈ Icc 0 T, ∀ x ∈ U,
      (x, t, w t x, fderiv ℝ (w t) x, fderiv ℝ (fderiv ℝ (w t)) x) ∈ Ω)
    (heq : ∀ t ∈ Icc 0 T, ∀ x ∈ U, w t x = w 0 x +
      ∫ s in (0 : ℝ)..t,
        Φ x s (w s x) (fderiv ℝ (w s) x) (fderiv ℝ (fderiv ℝ (w s)) x)) :
    (∀ m : ℕ, ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2) (Icc 0 T ×ˢ U)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ U, HasDerivWithinAt (fun s => w s x)
      (Φ x t (w t x) (fderiv ℝ (w t) x) (fderiv ℝ (fderiv ℝ (w t)) x))
      (Icc 0 T) t) := by
  have hwd (t : ℝ) (ht : t ∈ Icc 0 T) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hw t ht)).2
  have hwdd (t : ℝ) (ht : t ∈ Icc 0 T) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hwd t ht)).2
  let J (t : ℝ) (x : E) :=
    (t, w t x, fderiv ℝ (w t) x, fderiv ℝ (fderiv ℝ (w t)) x)
  let F (t : ℝ) (x : E) := Φ x t (w t x) (fderiv ℝ (w t) x)
    (fderiv ℝ (fderiv ℝ (w t)) x)
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (J t) U :=
    contDiffOn_const.prodMk ((hw t ht).prodMk ((hwd t ht).prodMk (hwdd t ht)))
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (F t) U :=
    hΦ.comp (contDiffOn_id.prodMk (hJ t ht)) (hmap t ht)
  have hclosed (n : ℕ) (h : Good n (Icc 0 T ×ˢ U) w) : Good n (Icc 0 T ×ˢ U) F := by
    have hd := ((good_iff w).mp h).2
    have hdd := ((good_iff _).mp hd).2
    have htime : Good n (Icc 0 T ×ˢ U) (fun t (_ : E) => t) :=
      good_of_time (fun p (hp : p ∈ Icc 0 T ×ˢ U) => hp.1) id contDiffOn_id
    have hj : Good n (Icc 0 T ×ˢ U) J :=
      good_prod hU subset_rfl (fun _ _ => contDiffOn_const)
        (fun t ht => (hw t ht).prodMk ((hwd t ht).prodMk (hwdd t ht))) htime
        (good_prod hU subset_rfl hw (fun t ht => (hwd t ht).prodMk (hwdd t ht)) h
          (good_prod hU subset_rfl hwd hwdd hd hdd))
    exact good_comp_open_all (E := E)
      (G := ℝ × V × (E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V)) (H := V)
      (n := n) (J := Icc 0 T) (U := U) (S := Icc 0 T ×ˢ U) (Ω := Ω)
      hU subset_rfl hΩ
      (fun p : E × ℝ × V × (E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) =>
        Φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) J hΦ hJ hmap hj
  refine ⟨smooth_jets_of_integral hU w F hw hF hc hclosed heq, ?_⟩
  have hF0 := hclosed 0 (fun m => contDiffOn_zero.mpr (hc m))
  have hFc := ((good_zero_iff F).mp (hF0 0)).continuousOn
  intro t ht x hx
  apply hasDerivWithinAt_of_integral_rep (fun s => w s x) (fun s => F s x) _
    (fun s hs => heq s hs x hx) ht
  exact hFc.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)

end ParabolicBootstrap
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
