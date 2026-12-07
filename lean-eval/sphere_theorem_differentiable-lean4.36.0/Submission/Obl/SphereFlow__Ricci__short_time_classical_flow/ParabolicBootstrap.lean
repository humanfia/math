import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Bootstrap

/-!
Regularity through the initial time for systems. The scalar surface proof supplies
spatial differentiation under the integral sign and joint differentiation from
continuous partial derivatives. Here these are used for Banach-valued evolutions,
including tensor-valued second-order systems in any finite spatial dimension.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ParabolicBootstrap

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

set_option maxHeartbeats 20000000 in
/-- An integral evolution whose right-hand side preserves joint regularity of all
spatial jets is smooth on the entire closed time slab. This result neither assumes
nor concludes ellipticity; the existence and spatial estimates are separate inputs. -/
theorem smooth_jets_of_integral
    {U : Set E} (hU : IsOpen U) {T : ℝ} (w F : ℝ → E → V)
    (hw : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hF : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (F t) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2) (Icc 0 T ×ˢ U))
    (hpreserve : ∀ n : ℕ, Good n (Icc 0 T ×ˢ U) w → Good n (Icc 0 T ×ˢ U) F)
    (heq : ∀ t ∈ Icc 0 T, ∀ x ∈ U,
      w t x = w 0 x + ∫ s in (0 : ℝ)..t, F s x) :
    ∀ m : ℕ, ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2) (Icc 0 T ×ˢ U) := by
  have hw0 : Good 0 (Icc 0 T ×ˢ U) w := fun m => contDiffOn_zero.mpr (hc m)
  have hF0 := hpreserve 0 hw0
  have hrep := integral_rep_iter hU w F hw hF hF0 heq
  have htime (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) (hx : x ∈ U) :
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ m (w s) x)
        (iteratedFDeriv ℝ m (F t) x) (Icc 0 T) t := by
    apply hasDerivWithinAt_of_integral_rep
      (fun s => iteratedFDeriv ℝ m (w s) x)
      (fun s => iteratedFDeriv ℝ m (F s) x) _ (fun s hs => hrep m s hs x hx) ht
    exact (hF0 m).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)
  let D (m : ℕ) (p : ℝ × E) : ℝ × E →L[ℝ] (E [×m]→L[ℝ] V) :=
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (iteratedFDeriv ℝ m (F p.1) p.2) +
      (fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ E)
  have hD (m : ℕ) (p : ℝ × E) (hp : p ∈ Icc 0 T ×ˢ U) :
      HasFDerivWithinAt (fun q : ℝ × E => iteratedFDeriv ℝ m (w q.1) q.2)
        (D m p) (Icc 0 T ×ˢ U) p := by
    exact hasFDerivWithinAt_of_partials (convex_Icc 0 T) hU
      (fun t x => iteratedFDeriv ℝ m (w t) x)
      (fun t x => iteratedFDeriv ℝ m (F t) x)
      (fun t x => fderiv ℝ (iteratedFDeriv ℝ m (w t)) x)
      (fun t ht x hx => (differentiableAt_iteratedFDeriv hU (hw t ht) m hx).hasFDerivAt)
      (htime m)
      ((contDiff_curryLeft (E := E) (G := V) m (k := 0)).continuous.comp_continuousOn
        (hc (m + 1))) (hF0 m).continuousOn hp.1 hp.2
  have hall (n : ℕ) : Good n (Icc 0 T ×ˢ U) w := by
    induction n with
    | zero => exact hw0
    | succ n ih =>
      intro m
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (natCast_ne_infty n)]
      intro p hp
      refine ⟨Icc 0 T ×ˢ U, ?_, ?_, D m, hD m, ?_⟩
      · rw [insert_eq_of_mem hp]
        exact self_mem_nhdsWithin
      · exact fun h => False.elim ((natCast_ne_omega n) h)
      · have hdspace : ContDiffOn ℝ n
            (fun q : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ m (w q.1)) q.2)
            (Icc 0 T ×ˢ U) :=
          (contDiff_curryLeft (E := E) (G := V) m).comp_contDiffOn (ih (m + 1))
        exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×m]→L[ℝ] V)
          (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn
            (hpreserve n ih m)).add (hdspace.clm_comp contDiffOn_const)
  exact fun m => contDiffOn_infty.mpr (fun n => hall n m)

/-- Banach-valued second-order systems inherit joint smoothness from continuous
spatial jets and the integral equation, including at both time endpoints. -/
theorem smooth_second_order_system
    {U : Set E} (hU : IsOpen U) {T : ℝ} (w : ℝ → E → V)
    (Φ : E → V → (E →L[ℝ] V) → (E →L[ℝ] E →L[ℝ] V) → V)
    (hΦ : ContDiffOn ℝ ∞
      (fun p : E × V × (E →L[ℝ] V) × (E →L[ℝ] E →L[ℝ] V) =>
        Φ p.1 p.2.1 p.2.2.1 p.2.2.2) (U ×ˢ univ))
    (hw : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2) (Icc 0 T ×ˢ U))
    (heq : ∀ t ∈ Icc 0 T, ∀ x ∈ U, w t x = w 0 x +
      ∫ s in (0 : ℝ)..t,
        Φ x (w s x) (fderiv ℝ (w s) x) (fderiv ℝ (fderiv ℝ (w s)) x)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => w p.1 p.2) (Icc 0 T ×ˢ U) := by
  have hwd (t : ℝ) (ht : t ∈ Icc 0 T) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hw t ht)).2
  have hwdd (t : ℝ) (ht : t ∈ Icc 0 T) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hwd t ht)).2
  let J (t : ℝ) (x : E) :=
    (w t x, fderiv ℝ (w t) x, fderiv ℝ (fderiv ℝ (w t)) x)
  let F (t : ℝ) (x : E) := Φ x (J t x).1 (J t x).2.1 (J t x).2.2
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (J t) U :=
    (hw t ht).prodMk ((hwd t ht).prodMk (hwdd t ht))
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (F t) U :=
    hΦ.comp (contDiffOn_id.prodMk (hJ t ht)) (fun x hx => ⟨hx, mem_univ _⟩)
  have hclosed (n : ℕ) (h : Good n (Icc 0 T ×ˢ U) w) : Good n (Icc 0 T ×ˢ U) F := by
    have hd := ((good_iff w).mp h).2
    have hdd := ((good_iff _).mp hd).2
    have hj : Good n (Icc 0 T ×ˢ U) J :=
      good_prod hU subset_rfl hw (fun t ht => (hwd t ht).prodMk (hwdd t ht)) h
        (good_prod hU subset_rfl hwd hwdd hd hdd)
    exact good_comp' hU subset_rfl _ J hΦ hJ hj
  have hm := smooth_jets_of_integral hU w F hw hF hc hclosed heq
  exact (continuousMultilinearCurryFin0 ℝ E V).contDiff.comp_contDiffOn (hm 0)

end ParabolicBootstrap
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
