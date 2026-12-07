import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Bootstrap

/-!
Composition of spatial jets with a time-dependent nonlinearity, including at the
boundary of the time interval. Derivatives in the time direction are taken within
the time domain; no smooth extension to negative time is required.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ParabolicBootstrap

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def timeDJet
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Set ℝ) (Ω : Set (E × G)) (Ψ : ℝ × (E × G) → H)
    (q : ℝ × (E × (G × (E →L[ℝ] G)))) : E →L[ℝ] H :=
  (fderivWithin ℝ Ψ (J ×ˢ Ω) (q.1, q.2.1, q.2.2.1)).comp
    ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod q.2.2.2))

private theorem smooth_timeDJet
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {Ω : Set (E × G)} (hΩ : IsOpen Ω) {Ψ : ℝ × (E × G) → H}
    (hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (timeDJet J Ω Ψ)
      (J ×ˢ ((fun q : E × (G × (E →L[ℝ] G)) => (q.1, q.2.1)) ⁻¹' Ω)) := by
  have hd := ((contDiffOn_infty_iff_fderivWithin (hJ.prod hΩ.uniqueDiffOn)).mp hΨ).2
  have hbase : ContDiff ℝ ∞
      (fun q : ℝ × (E × (G × (E →L[ℝ] G))) => (q.1, q.2.1, q.2.2.1)) := by
    fun_prop
  have hlin : ContDiff ℝ ∞
      (fun q : ℝ × (E × (G × (E →L[ℝ] G))) =>
        (0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod q.2.2.2)) := by
    have hprod : ContDiff ℝ ∞ (fun L : E →L[ℝ] G => (ContinuousLinearMap.id ℝ E).prod L) := by
      change ContDiff ℝ ∞ ((ContinuousLinearMap.prodₗᵢ ℝ) ∘
        (fun L : E →L[ℝ] G => (ContinuousLinearMap.id ℝ E, L)))
      exact (LinearIsometryEquiv.contDiff (𝕜 := ℝ)
        (E := (E →L[ℝ] E) × (E →L[ℝ] G)) (F := E →L[ℝ] E × G)
        (ContinuousLinearMap.prodₗᵢ ℝ)).comp (contDiff_const.prodMk contDiff_id)
    change ContDiff ℝ ∞ ((ContinuousLinearMap.prodₗᵢ ℝ) ∘
      (fun q : ℝ × (E × (G × (E →L[ℝ] G))) =>
        ((0 : E →L[ℝ] ℝ), (ContinuousLinearMap.id ℝ E).prod q.2.2.2)))
    exact (LinearIsometryEquiv.contDiff (𝕜 := ℝ)
      (E := (E →L[ℝ] ℝ) × (E →L[ℝ] E × G)) (F := E →L[ℝ] ℝ × (E × G))
      (ContinuousLinearMap.prodₗᵢ ℝ)).comp
        (contDiff_const.prodMk (hprod.comp contDiff_snd.snd.snd))
  exact (hd.comp hbase.contDiffOn (fun _ h => h)).clm_comp hlin.contDiffOn

/-- Smooth composition on a time cylinder preserves the joint regularity of
spatial jets, using the one-sided derivative at time endpoints. -/
theorem good_comp_time {n : ℕ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)} (hS : S ⊆ J ×ˢ U) (m : ℕ) :
    ∀ {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (Ω : Set (E × G)), IsOpen Ω → ∀ (Ψ : ℝ × (E × G) → H) (u : ℝ → E → G),
      ContDiffOn ℝ ∞ Ψ (J ×ˢ Ω) →
      (∀ t ∈ J, ContDiffOn ℝ ∞ (u t) U) →
      (∀ t ∈ J, ∀ x ∈ U, (x, u t x) ∈ Ω) → Good n S u →
      ContDiffOn ℝ n (fun p : ℝ × E =>
        iteratedFDeriv ℝ m (fun x => Ψ (p.1, x, u p.1 x)) p.2) S := by
  induction m with
  | zero =>
    intro G H _ _ _ _ Ω hΩ Ψ u hΨ hsm hmap hu
    apply (good_zero_iff (fun t x => Ψ (t, x, u t x))).mpr
    exact (hΨ.of_le (natCast_le_infty n)).comp
      (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk ((good_iff u).mp hu).1))
      (fun p hp => ⟨(hS hp).1, hmap p.1 (hS hp).1 p.2 (hS hp).2⟩)
  | succ m ih =>
    intro G H _ _ _ _ Ω hΩ Ψ u hΨ hsm hmap hu
    let Ω' := (fun q : E × (G × (E →L[ℝ] G)) => (q.1, q.2.1)) ⁻¹' Ω
    have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_fst.prodMk continuous_snd.fst)
    have hd (t : ℝ) (ht : t ∈ J) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hsm t ht)).2
    have hj (t : ℝ) (ht : t ∈ J) := (hsm t ht).prodMk (hd t ht)
    have hjgood := good_prod hU hS hsm hd hu ((good_iff u).mp hu).2
    have hcomp := ih Ω' hΩ' (timeDJet J Ω Ψ)
      (fun t x => (u t x, fderiv ℝ (u t) x)) (smooth_timeDJet hJ hΩ hΨ) hj
      (fun t ht x hx => hmap t ht x hx) hjgood
    rw [good_succ_iff (fun t x => Ψ (t, x, u t x)) m]
    apply hcomp.congr
    intro p hp
    have hp' := hS hp
    apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    filter_upwards [hU.mem_nhds hp'.2] with x hx
    have hψd := (hΨ.differentiableOn infty_ne_zero' (p.1, x, u p.1 x)
      ⟨hp'.1, hmap p.1 hp'.1 x hx⟩).hasFDerivWithinAt
    have hud := ((hsm p.1 hp'.1).contDiffAt (hU.mem_nhds hx)).differentiableAt
      infty_ne_zero'
    have harg := (hasFDerivAt_const p.1 x).prodMk
      ((hasFDerivAt_id x).prodMk hud.hasFDerivAt)
    have hmaps : MapsTo (fun y : E => (p.1, y, u p.1 y)) U (J ×ˢ Ω) :=
      fun y hy => ⟨hp'.1, hmap p.1 hp'.1 y hy⟩
    have hchain := hψd.comp x (harg.hasFDerivWithinAt (s := U)) hmaps
    exact (hchain.hasFDerivAt (hU.mem_nhds hx)).fderiv

/-- Bundled composition of all spatial jets on a time cylinder. -/
theorem good_comp_time_all {n : ℕ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)} (hS : S ⊆ J ×ˢ U)
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set (E × G)} (hΩ : IsOpen Ω) (Ψ : ℝ × (E × G) → H) (u : ℝ → E → G)
    (hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ Ω))
    (hsm : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) U)
    (hmap : ∀ t ∈ J, ∀ x ∈ U, (x, u t x) ∈ Ω) (hu : Good n S u) :
    Good n S (fun t x => Ψ (t, x, u t x)) :=
  fun m => good_comp_time hJ hU hS m Ω hΩ Ψ u hΨ hsm hmap hu

/-- Spatial derivatives of a jointly smooth function remain jointly smooth on
an arbitrary time domain with unique derivatives, including a closed interval. -/
theorem spatial_jets_smooth {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {U : Set E} (hU : IsOpen U)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → E → V)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U)) :
    ∀ m : ℕ, ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ m (f p.1) p.2) (J ×ˢ U) := by
  let Ψ (p : ℝ × (E × ℝ)) := f p.1 p.2.1
  have hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ (U ×ˢ (univ : Set ℝ))) :=
    hf.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
      (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hzero (n : ℕ) : Good n (J ×ˢ U) (fun (_ : ℝ) (_ : E) => (0 : ℝ)) := by
    intro m
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using
      (contDiffOn_const : ContDiffOn ℝ n
        (fun _ : ℝ × E => (0 : E [×m]→L[ℝ] ℝ)) (J ×ˢ U))
  intro m
  apply contDiffOn_infty.mpr
  intro n
  exact good_comp_time hJ hU subset_rfl m (U ×ˢ (univ : Set ℝ))
    (hU.prod isOpen_univ) Ψ (fun _ _ => (0 : ℝ)) hΨ
    (fun _ _ => contDiffOn_const) (fun _ _ x hx => ⟨hx, mem_univ _⟩) (hzero n)

end ParabolicBootstrap
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
