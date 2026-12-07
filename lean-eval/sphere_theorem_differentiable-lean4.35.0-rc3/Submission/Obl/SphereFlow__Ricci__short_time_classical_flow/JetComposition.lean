import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Bootstrap

/-!
Composition of spatial jets with nonlinearities defined on an open coefficient
domain. Inverse metrics are smooth only on the positive-definite cone, so a
regularity bootstrap must not require a globally smooth nonlinearity on all jets.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ParabolicBootstrap

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_dJet_on
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set (E × G)} (hΩ : IsOpen Ω) {Ψ : E × G → H}
    (hΨ : ContDiffOn ℝ ∞ Ψ Ω) :
    ContDiffOn ℝ ∞ (dJet Ψ)
      ((fun q : E × (G × (E →L[ℝ] G)) => (q.1, q.2.1)) ⁻¹' Ω) := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hΨ).2
  have hbase : ContDiff ℝ ∞
      (fun q : E × (G × (E →L[ℝ] G)) => (q.1, q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hlin : ContDiff ℝ ∞ (fun q : E × (G × (E →L[ℝ] G)) =>
      (ContinuousLinearMap.id ℝ E).prod q.2.2) :=
    by
      change ContDiff ℝ ∞ ((ContinuousLinearMap.prodₗᵢ ℝ) ∘
        (fun q : E × (G × (E →L[ℝ] G)) => (ContinuousLinearMap.id ℝ E, q.2.2)))
      exact (LinearIsometryEquiv.contDiff (𝕜 := ℝ)
        (E := (E →L[ℝ] E) × (E →L[ℝ] G)) (F := E →L[ℝ] E × G)
        (ContinuousLinearMap.prodₗᵢ ℝ)).comp (contDiff_const.prodMk contDiff_snd.snd)
  exact (hd.comp hbase.contDiffOn (fun _ h => h)).clm_comp hlin.contDiffOn

/-- Composition preserves regularity of every spatial derivative even when the
nonlinearity is smooth only on an open set containing the attained states. -/
theorem good_comp_open {n : ℕ} {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {S : Set (ℝ × E)} (hS : S ⊆ J ×ˢ U) (m : ℕ) :
    ∀ {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (Ω : Set (E × G)), IsOpen Ω → ∀ (Ψ : E × G → H) (u : ℝ → E → G),
      ContDiffOn ℝ ∞ Ψ Ω →
      (∀ t ∈ J, ContDiffOn ℝ ∞ (u t) U) →
      (∀ t ∈ J, ∀ x ∈ U, (x, u t x) ∈ Ω) → Good n S u →
      ContDiffOn ℝ n
        (fun p : ℝ × E => iteratedFDeriv ℝ m (fun x => Ψ (x, u p.1 x)) p.2) S := by
  induction m with
  | zero =>
    intro G H _ _ _ _ Ω hΩ Ψ u hΨ hsm hmap hu
    apply (good_zero_iff (fun t x => Ψ (x, u t x))).mpr
    exact (hΨ.of_le (natCast_le_infty n)).comp
      (contDiffOn_snd.prodMk ((good_iff u).mp hu).1)
      (fun p hp => hmap p.1 (hS hp).1 p.2 (hS hp).2)
  | succ m ih =>
    intro G H _ _ _ _ Ω hΩ Ψ u hΨ hsm hmap hu
    let Ω' := (fun q : E × (G × (E →L[ℝ] G)) => (q.1, q.2.1)) ⁻¹' Ω
    have hΩ' : IsOpen Ω' :=
      hΩ.preimage (continuous_fst.prodMk continuous_snd.fst)
    have hd (t : ℝ) (ht : t ∈ J) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hsm t ht)).2
    have hj (t : ℝ) (ht : t ∈ J) := (hsm t ht).prodMk (hd t ht)
    have hjgood := good_prod hU hS hsm hd hu ((good_iff u).mp hu).2
    have hcomp := ih Ω' hΩ' (dJet Ψ)
      (fun t x => (u t x, fderiv ℝ (u t) x)) (smooth_dJet_on hΩ hΨ) hj
      (fun t ht x hx => hmap t ht x hx) hjgood
    rw [good_succ_iff (fun t x => Ψ (x, u t x)) m]
    apply hcomp.congr
    intro p hp
    have hp' := hS hp
    apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    filter_upwards [hU.mem_nhds hp'.2] with x hx
    have hψd := (hΨ.contDiffAt (hΩ.mem_nhds (hmap p.1 hp'.1 x hx))).differentiableAt
      infty_ne_zero'
    have hud := ((hsm p.1 hp'.1).contDiffAt (hU.mem_nhds hx)).differentiableAt
      infty_ne_zero'
    exact (hψd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hud.hasFDerivAt)).fderiv

/-- The bundled form of `good_comp_open`. -/
theorem good_comp_open_all {n : ℕ} {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {S : Set (ℝ × E)} (hS : S ⊆ J ×ˢ U)
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set (E × G)} (hΩ : IsOpen Ω) (Ψ : E × G → H) (u : ℝ → E → G)
    (hΨ : ContDiffOn ℝ ∞ Ψ Ω)
    (hsm : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) U)
    (hmap : ∀ t ∈ J, ∀ x ∈ U, (x, u t x) ∈ Ω) (hu : Good n S u) :
    Good n S (fun t x => Ψ (x, u t x)) :=
  fun m => good_comp_open hU hS m Ω hΩ Ψ u hΨ hsm hmap hu

end ParabolicBootstrap
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
