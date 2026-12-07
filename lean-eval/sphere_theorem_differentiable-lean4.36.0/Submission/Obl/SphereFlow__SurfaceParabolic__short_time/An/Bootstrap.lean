import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic

/-!
# §3 Smoothness up to the initial time (time-smoothness bootstrap)

Proof of `contDiffOn_of_integral_rep` (interface in `Assumed/Bootstrap.lean`).

Write `V_m(t,z) = D_z^m w(t,z)` and `F(t,z) = Φ(z, w, D_z w, D_z² w)`.

* `Good n S u`: every spatial iterated derivative `(t,z) ↦ D_z^m u(t,z)` is jointly `C^n` on `S`.
  It is stable under continuous linear maps, sums, pairs and (`good_comp`) composition
  `(t,z) ↦ Ψ(z, u(t,z))` with `Ψ` smooth (induction on `m` via the chain rule
  `D_z [Ψ(z,u)] = dJet Ψ (z, (u, D_z u))`).
* `integral_rep_iter`: differentiating the integral equation under the integral sign,
  `V_m(t,z) = V_m(0,z) + ∫₀ᵗ D_z^m F(s,z) ds` for every `m`; hence (FTC)
  `∂_t V_m = D_z^m F`, one-sided on `[0,T]`.
* `hasFDerivWithinAt_of_partials`: jointly continuous partial derivatives give the joint
  derivative within `I ×ˢ U` (mean value inequality in each variable).
* `main_generic`: induction on `n`, `Good n ([0,T) ×ˢ U) w` for all `n`, using
  `contDiffOn_succ_iff_hasFDerivWithinAt`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace BootstrapAux

open scoped Interval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All spatial iterated derivatives of `u` are jointly `C^n` on `S`. -/
def Good (n : ℕ) (S : Set (ℝ × E)) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : ℝ → E → G) : Prop :=
  ∀ m : ℕ, ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ m (u p.1) p.2) S

lemma natCast_le_infty (m : ℕ) : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

lemma infty_ne_zero' : (∞ : ℕ∞ω) ≠ 0 := by simp

lemma natCast_ne_infty (m : ℕ) : (m : ℕ∞ω) ≠ ∞ := by exact_mod_cast ENat.natCast_ne_top m

lemma natCast_ne_omega (m : ℕ) : (m : ℕ∞ω) ≠ ω := by simp

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma contDiff_curryRight {k : ℕ∞ω} (m : ℕ) :
    ContDiff ℝ k (continuousMultilinearCurryRightEquiv' ℝ m E G) :=
  LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E [×(m+1)]→L[ℝ] G)
    (F := E [×m]→L[ℝ] E →L[ℝ] G) _

lemma contDiff_curryRight_symm {k : ℕ∞ω} (m : ℕ) :
    ContDiff ℝ k (continuousMultilinearCurryRightEquiv' ℝ m E G).symm :=
  LinearIsometryEquiv.contDiff (𝕜 := ℝ) (F := E [×(m+1)]→L[ℝ] G)
    (E := E [×m]→L[ℝ] E →L[ℝ] G) _

lemma contDiff_curryLeft {k : ℕ∞ω} (m : ℕ) :
    ContDiff ℝ k (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G) :=
  LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E [×(m+1)]→L[ℝ] G)
    (F := E →L[ℝ] E [×m]→L[ℝ] G) _

lemma contDiff_curryLeft_symm {k : ℕ∞ω} (m : ℕ) :
    ContDiff ℝ k (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).symm :=
  LinearIsometryEquiv.contDiff (𝕜 := ℝ) (F := E [×(m+1)]→L[ℝ] G)
    (E := E →L[ℝ] E [×m]→L[ℝ] G) _

theorem good_zero_iff {n : ℕ} {S : Set (ℝ × E)} (u : ℝ → E → G) :
    ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ 0 (u p.1) p.2) S ↔
      ContDiffOn ℝ n (fun p : ℝ × E => u p.1 p.2) S := by
  constructor
  · intro h
    have := (continuousMultilinearCurryFin0 ℝ E G).contDiff.comp_contDiffOn h
    exact this
  · intro h
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.comp_contDiffOn h

theorem good_succ_iff {n : ℕ} {S : Set (ℝ × E)} (u : ℝ → E → G) (m : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ (m + 1) (u p.1) p.2) S ↔
      ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ m (fun z => fderiv ℝ (u p.1) z) p.2) S := by
  have key : (fun p : ℝ × E => iteratedFDeriv ℝ (m + 1) (u p.1) p.2) =
      fun p => (continuousMultilinearCurryRightEquiv' ℝ m E G).symm
        (iteratedFDeriv ℝ m (fun z => fderiv ℝ (u p.1) z) p.2) := by
    ext1 p; exact iteratedFDeriv_succ_eq_comp_right
  rw [key]
  constructor
  · intro h
    have := (contDiff_curryRight (E := E) (G := G) m).comp_contDiffOn h
    simpa [Function.comp_def] using this
  · intro h
    exact (contDiff_curryRight_symm (E := E) (G := G) m).comp_contDiffOn h

theorem good_iff {n : ℕ} {S : Set (ℝ × E)} (u : ℝ → E → G) :
    Good n S u ↔ ContDiffOn ℝ n (fun p : ℝ × E => u p.1 p.2) S ∧
      Good n S (fun t z => fderiv ℝ (u t) z) := by
  constructor
  · intro h
    exact ⟨(good_zero_iff u).1 (h 0), fun m => (good_succ_iff u m).1 (h (m + 1))⟩
  · rintro ⟨h0, h1⟩ m
    cases m with
    | zero => exact (good_zero_iff u).2 h0
    | succ m => exact (good_succ_iff u m).2 (h1 m)

theorem good_mono {n : ℕ} {S S' : Set (ℝ × E)} {u : ℝ → E → G} (hu : Good n S u)
    (hS : S' ⊆ S) : Good n S' u := fun m => (hu m).mono hS

theorem good_congr {n : ℕ} {I : Set ℝ} {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)}
    (hS : S ⊆ I ×ˢ U) {u v : ℝ → E → G} (huv : ∀ t ∈ I, EqOn (u t) (v t) U)
    (hu : Good n S u) : Good n S v := by
  intro m
  refine (hu m).congr ?_
  intro p hp
  have hp' := hS hp
  have : u p.1 =ᶠ[𝓝 p.2] v p.1 :=
    Filter.eventually_of_mem (hU.mem_nhds hp'.2) (fun z hz => huv p.1 hp'.1 hz)
  exact ((this.iteratedFDeriv ℝ m).eq_of_nhds).symm

theorem good_clm {n : ℕ} {I : Set ℝ} {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)}
    (hS : S ⊆ I ×ˢ U) {u : ℝ → E → G} (hsm : ∀ t ∈ I, ContDiffOn ℝ ∞ (u t) U)
    (L : G →L[ℝ] H) (hu : Good n S u) : Good n S (fun t z => L (u t z)) := by
  intro m
  have h1 : ContDiffOn ℝ n (fun p : ℝ × E =>
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E) G H L
        (iteratedFDeriv ℝ m (u p.1) p.2)) S :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E) G H
      L).contDiff.comp_contDiffOn (hu m)
  refine h1.congr ?_
  intro p hp
  have hp' := hS hp
  have hca : ContDiffAt ℝ ∞ (u p.1) p.2 := (hsm p.1 hp'.1).contDiffAt (hU.mem_nhds hp'.2)
  have := L.iteratedFDeriv_comp_left hca (i := m) (natCast_le_infty m)
  simpa [Function.comp_def] using this

theorem good_add {n : ℕ} {I : Set ℝ} {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)}
    (hS : S ⊆ I ×ˢ U) {u v : ℝ → E → G} (hsmu : ∀ t ∈ I, ContDiffOn ℝ ∞ (u t) U)
    (hsmv : ∀ t ∈ I, ContDiffOn ℝ ∞ (v t) U) (hu : Good n S u) (hv : Good n S v) :
    Good n S (fun t z => u t z + v t z) := by
  intro m
  refine ((hu m).add (hv m)).congr ?_
  intro p hp
  have hp' := hS hp
  have hcu : ContDiffAt ℝ m (u p.1) p.2 :=
    ((hsmu p.1 hp'.1).contDiffAt (hU.mem_nhds hp'.2)).of_le (natCast_le_infty m)
  have hcv : ContDiffAt ℝ m (v p.1) p.2 :=
    ((hsmv p.1 hp'.1).contDiffAt (hU.mem_nhds hp'.2)).of_le (natCast_le_infty m)
  exact iteratedFDeriv_add_apply hcu hcv

theorem good_prod {n : ℕ} {I : Set ℝ} {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)}
    (hS : S ⊆ I ×ˢ U) {u : ℝ → E → G} {v : ℝ → E → H}
    (hsmu : ∀ t ∈ I, ContDiffOn ℝ ∞ (u t) U)
    (hsmv : ∀ t ∈ I, ContDiffOn ℝ ∞ (v t) U) (hu : Good n S u) (hv : Good n S v) :
    Good n S (fun t z => (u t z, v t z)) := by
  have h1 := good_clm hU hS hsmu (ContinuousLinearMap.inl ℝ G H) hu
  have h2 := good_clm hU hS hsmv (ContinuousLinearMap.inr ℝ G H) hv
  have h3 := good_add hU hS
    (fun t ht => (ContinuousLinearMap.inl ℝ G H).contDiff.comp_contDiffOn (hsmu t ht))
    (fun t ht => (ContinuousLinearMap.inr ℝ G H).contDiff.comp_contDiffOn (hsmv t ht)) h1 h2
  have : (fun t z => (u t z, v t z)) =
      (fun t z => ContinuousLinearMap.inl ℝ G H (u t z) +
        ContinuousLinearMap.inr ℝ G H (v t z)) := by
    ext t z <;> simp
  rw [this]
  exact h3

end

/-- The derivative of `z ↦ Ψ (z, g)` in terms of the jet, as a smooth function. -/
noncomputable def dJet {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Ψ : E × G → H) :
    E × (G × (E →L[ℝ] G)) → (E →L[ℝ] H) := fun q =>
  (fderiv ℝ Ψ (q.1, q.2.1)).comp ((ContinuousLinearMap.id ℝ E).prod q.2.2)

theorem contDiffOn_dJet {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set E} (hU : IsOpen U) {Ψ : E × G → H}
    (hΨ : ContDiffOn ℝ ∞ Ψ (U ×ˢ univ)) : ContDiffOn ℝ ∞ (dJet Ψ) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (U ×ˢ univ) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (hU.prod isOpen_univ)).1 hΨ).2
  have h2 : ContDiffOn ℝ ∞ (fun q : E × (G × (E →L[ℝ] G)) => fderiv ℝ Ψ (q.1, q.2.1))
      (U ×ˢ univ) :=
    h1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.fst)) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h3 : ContDiff ℝ ∞ (fun q : E × (G × (E →L[ℝ] G)) =>
      (ContinuousLinearMap.id ℝ E).prod q.2.2) := by
    have e : (fun q : E × (G × (E →L[ℝ] G)) => (ContinuousLinearMap.id ℝ E).prod q.2.2) =
        fun q => ContinuousLinearMap.prodₗᵢ ℝ (ContinuousLinearMap.id ℝ E, q.2.2) := rfl
    rw [e]
    exact (LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := (E →L[ℝ] E) × (E →L[ℝ] G))
      (F := E →L[ℝ] E × G) (ContinuousLinearMap.prodₗᵢ ℝ)).comp
      (contDiff_const.prodMk contDiff_snd.snd)
  exact h2.clm_comp h3.contDiffOn

theorem hasFDerivAt_jet {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set E} (hU : IsOpen U) {Ψ : E × G → H}
    (hΨ : ContDiffOn ℝ ∞ Ψ (U ×ˢ univ)) {g : E → G} (hg : ContDiffOn ℝ ∞ g U) {z : E}
    (hz : z ∈ U) :
    HasFDerivAt (fun z => Ψ (z, g z)) (dJet Ψ (z, (g z, fderiv ℝ g z))) z := by
  have hΨd : DifferentiableAt ℝ Ψ (z, g z) :=
    (hΨ.differentiableOn infty_ne_zero').differentiableAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  have hgd : DifferentiableAt ℝ g z :=
    (hg.differentiableOn infty_ne_zero').differentiableAt (hU.mem_nhds hz)
  exact hΨd.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hgd.hasFDerivAt)

/-- Composition closure: smooth functions of `(z, u)` inherit goodness. -/
theorem good_comp {n : ℕ} {I : Set ℝ} {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)}
    (hS : S ⊆ I ×ˢ U) (m : ℕ) :
    ∀ {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
      [NormedSpace ℝ H] (Ψ : E × G → H) (u : ℝ → E → G), ContDiffOn ℝ ∞ Ψ (U ×ˢ univ) →
      (∀ t ∈ I, ContDiffOn ℝ ∞ (u t) U) → Good n S u →
      ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ m (fun z => Ψ (z, u p.1 z)) p.2) S := by
  induction m with
  | zero =>
    intro G H _ _ _ _ Ψ u hΨ hsm hu
    rw [good_zero_iff (fun t z => Ψ (z, u t z))]
    have hu0 : ContDiffOn ℝ n (fun p : ℝ × E => u p.1 p.2) S := ((good_iff u).1 hu).1
    refine (hΨ.of_le (natCast_le_infty n)).comp (contDiffOn_snd.prodMk hu0) ?_
    intro p hp
    exact ⟨(hS hp).2, mem_univ _⟩
  | succ m ih =>
    intro G H _ _ _ _ Ψ u hΨ hsm hu
    have hsm1 : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (u t) z) U := fun t ht =>
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hsm t ht)).2
    have hsm' : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun z => (u t z, fderiv ℝ (u t) z)) U := fun t ht =>
      (hsm t ht).prodMk (hsm1 t ht)
    have hu' : Good n S (fun t z => (u t z, fderiv ℝ (u t) z)) :=
      good_prod hU hS hsm hsm1 hu ((good_iff u).1 hu).2
    have key := ih (dJet Ψ) (fun t z => (u t z, fderiv ℝ (u t) z)) (contDiffOn_dJet hU hΨ)
      hsm' hu'
    rw [good_succ_iff (fun t z => Ψ (z, u t z))]
    refine key.congr ?_
    intro p hp
    have hp' := hS hp
    apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    filter_upwards [hU.mem_nhds hp'.2] with z hz
    exact (hasFDerivAt_jet hU hΨ (hsm p.1 hp'.1) hz).fderiv

theorem good_comp' {n : ℕ} {I : Set ℝ} {U : Set E} (hU : IsOpen U) {S : Set (ℝ × E)}
    (hS : S ⊆ I ×ˢ U) {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Ψ : E × G → H) (u : ℝ → E → G)
    (hΨ : ContDiffOn ℝ ∞ Ψ (U ×ˢ univ)) (hsm : ∀ t ∈ I, ContDiffOn ℝ ∞ (u t) U)
    (hu : Good n S u) : Good n S (fun t z => Ψ (z, u t z)) :=
  fun m => good_comp hU hS m Ψ u hΨ hsm hu


/-- Differentiation under the integral sign, for a parameter in an open set and a jointly
continuous derivative. -/
theorem hasFDerivAt_integral_param [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {T : ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : ℝ → E → G) (hc : ContinuousOn (fun p : ℝ × E => K p.1 p.2) (Icc 0 T ×ˢ U))
    (hd : ∀ s ∈ Icc 0 T, ∀ z ∈ U, DifferentiableAt ℝ (K s) z)
    (hc' : ContinuousOn (fun p : ℝ × E => fderiv ℝ (K p.1) p.2) (Icc 0 T ×ˢ U))
    {t : ℝ} (ht : t ∈ Icc 0 T) {z₀ : E} (hz₀ : z₀ ∈ U) :
    HasFDerivAt (fun z => ∫ s in (0:ℝ)..t, K s z) (∫ s in (0:ℝ)..t, fderiv ℝ (K s) z₀) z₀ := by
  obtain ⟨ε, εpos, hε⟩ : ∃ ε > 0, Metric.closedBall z₀ ε ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have hcomp : IsCompact (Icc 0 T ×ˢ Metric.closedBall z₀ ε) :=
    isCompact_Icc.prod (isCompact_closedBall z₀ ε)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hc'.mono (prod_mono subset_rfl hε))
  have hsub : Ι (0:ℝ) t ⊆ Icc 0 T := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hsub' : uIcc (0:ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hcz : ∀ z ∈ U, ContinuousOn (fun s => K s z) (Icc 0 T) := fun z hz =>
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hz⟩)
  have hcz' : ∀ z ∈ U, ContinuousOn (fun s => fderiv ℝ (K s) z) (Icc 0 T) := fun z hz =>
    hc'.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hz⟩)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume) (F := fun z s => K s z) (F' := fun z s => fderiv ℝ (K s) z)
    (bound := fun _ => C) (s := Metric.closedBall z₀ ε) (Metric.closedBall_mem_nhds z₀ εpos)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hz₀] with z hz
    exact ((hcz z hz).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact ((hcz z₀ hz₀).mono hsub').intervalIntegrable
  · exact ((hcz' z₀ hz₀).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall (fun s hs z hz => hC (s, z) ⟨hsub hs, hz⟩)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall (fun s hs z hz => ?_)
    exact (hd s (hsub hs) z (hε hz)).hasFDerivAt

/-- Fundamental theorem of calculus, one-sided version on `[0,T]`. -/
theorem hasDerivWithinAt_of_integral_rep {T : ℝ} {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G]
    (V H : ℝ → G) (hH : ContinuousOn H (Icc 0 T))
    (hV : ∀ t ∈ Icc 0 T, V t = V 0 + ∫ s in (0:ℝ)..t, H s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt V (H t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc (0:ℝ) T) := ⟨ht⟩
  have hint : IntervalIntegrable H volume 0 t :=
    (hH.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
  have h1 : HasDerivWithinAt (fun u => ∫ x in (0:ℝ)..u, H x) (H t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hH.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hH t ht)
  exact (h1.const_add (V 0)).congr (fun s hs => hV s hs) (hV t ht)

/-- Joint differentiability from partial derivatives that are jointly continuous. -/
theorem hasFDerivWithinAt_of_partials {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} (hI : Convex ℝ I) {U : Set E} (hU : IsOpen U)
    (V : ℝ → E → G) (H : ℝ → E → G) (V' : ℝ → E → E →L[ℝ] G)
    (hV' : ∀ t ∈ I, ∀ z ∈ U, HasFDerivAt (V t) (V' t z) z)
    (hH : ∀ t ∈ I, ∀ z ∈ U, HasDerivWithinAt (fun s => V s z) (H t z) I t)
    (cV' : ContinuousOn (fun p : ℝ × E => V' p.1 p.2) (I ×ˢ U))
    (cH : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {z : E} (hz : z ∈ U) :
    HasFDerivWithinAt (fun p : ℝ × E => V p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (H t z) +
        (V' t z).comp (ContinuousLinearMap.snd ℝ ℝ E)) (I ×ˢ U) (t, z) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / 2 := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.1 (cV' (t, z) ⟨ht, hz⟩) (c / 2) hε
  have cHz : ContinuousWithinAt (fun s => H s z) I t := by
    have h1 : ContinuousOn (fun s => H s z) I :=
      cH.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hz⟩)
    exact h1 t ht
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousWithinAt_iff.1 cHz (c / 2) hε
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.isOpen_iff.1 hU z hz
  set δ := min (min δ₁ δ₂) δ₃ with hδ_def
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ δ₃ := min_le_right _ _
  have hev : ∀ᶠ χ in 𝓝[I ×ˢ U] (t, z), χ ∈ I ×ˢ U ∧ dist χ (t, z) < δ := by
    have e1 : ∀ᶠ χ in 𝓝[I ×ˢ U] (t, z), χ ∈ I ×ˢ U := self_mem_nhdsWithin
    have e2 : ∀ᶠ χ in 𝓝[I ×ˢ U] (t, z), dist χ (t, z) < δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
    exact e1.and e2
  filter_upwards [hev] with χ hχ
  obtain ⟨⟨hχ1, hχ2⟩, hχd⟩ := hχ
  obtain ⟨s, ζ⟩ := χ
  simp only at hχ1 hχ2
  rw [Prod.dist_eq] at hχd
  have hst : dist s t < δ := lt_of_le_of_lt (le_max_left _ _) hχd
  have hζz : dist ζ z < δ := lt_of_le_of_lt (le_max_right _ _) hχd
  -- Term A
  have hA : ‖V s ζ - V s z - V' t z (ζ - z)‖ ≤ c / 2 * ‖ζ - z‖ := by
    refine (convex_ball z δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := V s)
      (f' := V' s) (φ := V' t z) ?_ ?_ (Metric.mem_ball_self hδ) hζz
    · intro ξ hξ
      exact (hV' s hχ1 ξ (h₃ (Metric.ball_subset_ball hδ3 hξ))).hasFDerivWithinAt
    · intro ξ hξ
      have hξU : ξ ∈ U := h₃ (Metric.ball_subset_ball hδ3 hξ)
      have hd : dist (s, ξ) (t, z) < δ₁ := by
        rw [Prod.dist_eq]
        exact max_lt (hst.trans_le hδ1) ((Metric.mem_ball.1 hξ).trans_le hδ1)
      have := h₁ ⟨hχ1, hξU⟩ hd
      rw [dist_eq_norm] at this
      exact this.le
  -- Term B
  have hB : ‖V s z - V t z - (s - t) • H t z‖ ≤ c / 2 * ‖s - t‖ := by
    have hconv : Convex ℝ (I ∩ Metric.ball t δ) := hI.inter (convex_ball t δ)
    have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun τ => V τ z)
      (f' := fun τ => ContinuousLinearMap.toSpanSingleton ℝ (H τ z))
      (φ := ContinuousLinearMap.toSpanSingleton ℝ (H t z)) (C := c / 2) ?_ ?_
      ⟨ht, Metric.mem_ball_self hδ⟩ ⟨hχ1, hst⟩
    · simpa using this
    · intro τ hτ
      exact ((hH τ hτ.1 z hz).hasFDerivWithinAt).mono inter_subset_left
    · intro τ hτ
      have e : ContinuousLinearMap.toSpanSingleton ℝ (H τ z) -
          ContinuousLinearMap.toSpanSingleton ℝ (H t z) =
          ContinuousLinearMap.toSpanSingleton ℝ (H τ z - H t z) := by
        ext1; simp
      rw [e, ContinuousLinearMap.norm_toSpanSingleton]
      have := h₂ hτ.1 ((Metric.mem_ball.1 hτ.2).trans_le hδ2)
      rw [dist_eq_norm] at this
      exact this.le
  have hn1 : ‖ζ - z‖ ≤ ‖(s, ζ) - (t, z)‖ := by
    rw [Prod.mk_sub_mk]; exact norm_snd_le (s - t, ζ - z)
  have hn2 : ‖s - t‖ ≤ ‖(s, ζ) - (t, z)‖ := by
    rw [Prod.mk_sub_mk]; exact norm_fst_le (s - t, ζ - z)
  calc ‖V s ζ - V t z - ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (H t z) +
        (V' t z).comp (ContinuousLinearMap.snd ℝ ℝ E)) ((s, ζ) - (t, z))‖
      = ‖(V s ζ - V s z - V' t z (ζ - z)) + (V s z - V t z - (s - t) • H t z)‖ := by
        congr 1
        simp only [Prod.mk_sub_mk, add_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
        abel
    _ ≤ c / 2 * ‖ζ - z‖ + c / 2 * ‖s - t‖ := norm_add_le_of_le hA hB
    _ ≤ c / 2 * ‖(s, ζ) - (t, z)‖ + c / 2 * ‖(s, ζ) - (t, z)‖ := by gcongr
    _ = c * ‖(s, ζ) - (t, z)‖ := by ring


theorem differentiableAt_iteratedFDeriv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {f : E → G} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) {z : E}
    (hz : z ∈ U) : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) z := by
  have hca : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)
  have h1 : ((1 : ℕ∞ω) + (m : ℕ∞ω)) ≤ ∞ := by exact_mod_cast le_top
  have := hca.iteratedFDeriv_right (m := 1) (i := m) h1
  exact this.differentiableAt one_ne_zero

lemma lie_intervalIntegral {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : X ≃ₗᵢ[ℝ] Y) (f : ℝ → X) (a b : ℝ) :
    ∫ x in a..b, e (f x) = e (∫ x in a..b, f x) :=
  e.toLinearIsometry.intervalIntegral_comp_comm f

set_option maxHeartbeats 20000000 in
/-- The integral equation passes to all spatial derivatives. -/
theorem integral_rep_iter [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {T : ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (w F : ℝ → E → G)
    (hsmw : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hsmF : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (F t) U)
    (hF : Good 0 (Icc 0 T ×ˢ U) F)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ U, w t z = w 0 z + ∫ s in (0:ℝ)..t, F s z) (m : ℕ) :
    ∀ t ∈ Icc 0 T, ∀ z ∈ U, iteratedFDeriv ℝ m (w t) z =
      iteratedFDeriv ℝ m (w 0) z + ∫ s in (0:ℝ)..t, iteratedFDeriv ℝ m (F s) z := by
  induction m with
  | zero =>
    intro t ht z hz
    have h0 := heq t ht z hz
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    rw [h0, map_add]
    congr 1
    exact (lie_intervalIntegral (X := G) (Y := E [×0]→L[ℝ] G)
      (continuousMultilinearCurryFin0 ℝ E G).symm (fun s => F s z) 0 t).symm
  | succ m ih =>
    intro t ht z hz
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
    have hev : iteratedFDeriv ℝ m (w t) =ᶠ[𝓝 z] fun z' => iteratedFDeriv ℝ m (w 0) z' +
        ∫ s in (0:ℝ)..t, iteratedFDeriv ℝ m (F s) z' :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun z' hz' => ih t ht z' hz')
    have hd1 : HasFDerivAt (iteratedFDeriv ℝ m (w 0))
        (fderiv ℝ (iteratedFDeriv ℝ m (w 0)) z) z :=
      (differentiableAt_iteratedFDeriv hU (hsmw 0 h0) m hz).hasFDerivAt
    have hc' : ContinuousOn (fun p : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ m (F p.1)) p.2)
        (Icc 0 T ×ˢ U) :=
      (contDiff_curryLeft (E := E) (G := G) m (k := 0)).continuous.comp_continuousOn
        (hF (m + 1)).continuousOn
    have hd2 : HasFDerivAt (fun z' => ∫ s in (0:ℝ)..t, iteratedFDeriv ℝ m (F s) z')
        (∫ s in (0:ℝ)..t, fderiv ℝ (iteratedFDeriv ℝ m (F s)) z) z :=
      hasFDerivAt_integral_param hU (fun s z => iteratedFDeriv ℝ m (F s) z)
        (hF m).continuousOn (fun s hs z hz => differentiableAt_iteratedFDeriv hU (hsmF s hs) m hz)
        hc' ht hz
    have hfd : fderiv ℝ (iteratedFDeriv ℝ m (w t)) z = fderiv ℝ (iteratedFDeriv ℝ m (w 0)) z +
        ∫ s in (0:ℝ)..t, fderiv ℝ (iteratedFDeriv ℝ m (F s)) z := by
      rw [hev.fderiv_eq]; exact (hd1.add hd2).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd, map_add]
    congr 1
    exact (lie_intervalIntegral (X := E →L[ℝ] E [×m]→L[ℝ] G) (Y := E [×(m+1)]→L[ℝ] G)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).symm
      (fun s => fderiv ℝ (iteratedFDeriv ℝ m (F s)) z) 0 t).symm


set_option maxHeartbeats 20000000 in
/-- The bootstrap, for a general finite-dimensional space. -/
theorem main_generic [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {T : ℝ}
    (w : ℝ → E → ℝ)
    (Φ : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ ∞
      (fun p : E × ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) => Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (U ×ˢ univ))
    (hsm : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hcont : ∀ m : ℕ, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2)
      (Icc 0 T ×ˢ U))
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ U, w t z = w 0 z +
      ∫ s in (0 : ℝ)..t, Φ z (w s z) (fderiv ℝ (w s) z) (fderiv ℝ (fderiv ℝ (w s)) z)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => w p.1 p.2) (Ico 0 T ×ˢ U) := by
  have hSI : Ico 0 T ×ˢ U ⊆ Icc 0 T ×ˢ U := prod_mono Ico_subset_Icc_self subset_rfl
  have hsm1 : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (w t) z) U := fun t ht =>
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hsm t ht)).2
  have hsm2 : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fderiv ℝ (w t)) z) U :=
    fun t ht => ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hsm1 t ht)).2
  let u : ℝ → E → ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) := fun t z =>
    (w t z, fderiv ℝ (w t) z, fderiv ℝ (fderiv ℝ (w t)) z)
  have hsmu : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (u t) U := fun t ht =>
    (hsm t ht).prodMk ((hsm1 t ht).prodMk (hsm2 t ht))
  let Ψ : E × (ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) → ℝ := fun p =>
    Φ p.1 p.2.1 p.2.2.1 p.2.2.2
  let F : ℝ → E → ℝ := fun t z => Ψ (z, u t z)
  have hsmF : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (F t) U := fun t ht =>
    hΦ.comp (contDiffOn_id.prodMk (hsmu t ht)) (fun z hz => ⟨hz, mem_univ _⟩)
  have goodu : ∀ (n : ℕ) (S' : Set (ℝ × E)), S' ⊆ Icc 0 T ×ˢ U → Good n S' w →
      Good n S' u := by
    intro n S' hS' hw
    have hw1 := ((good_iff w).1 hw).2
    have hw2 := ((good_iff _).1 hw1).2
    exact good_prod hU hS' hsm (fun t ht => (hsm1 t ht).prodMk (hsm2 t ht)) hw
      (good_prod hU hS' hsm1 hsm2 hw1 hw2)
  have goodF : ∀ (n : ℕ) (S' : Set (ℝ × E)), S' ⊆ Icc 0 T ×ˢ U → Good n S' w →
      Good n S' F :=
    fun n S' hS' hw => good_comp' hU hS' Ψ u hΦ hsmu (goodu n S' hS' hw)
  have g0 : Good 0 (Icc 0 T ×ˢ U) w := fun m => contDiffOn_zero.2 (hcont m)
  have gF0 : Good 0 (Icc 0 T ×ˢ U) F := goodF 0 _ subset_rfl g0
  have hrep := integral_rep_iter hU w F hsm hsmF gF0 heq
  have htd : ∀ m : ℕ, ∀ t ∈ Icc (0:ℝ) T, ∀ z ∈ U,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ m (w s) z)
      (iteratedFDeriv ℝ m (F t) z) (Icc 0 T) t := by
    intro m t ht z hz
    refine hasDerivWithinAt_of_integral_rep (fun s => iteratedFDeriv ℝ m (w s) z)
      (fun s => iteratedFDeriv ℝ m (F s) z) ?_ (fun s hs => hrep m s hs z hz) ht
    exact (gF0 m).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, hz⟩)
  have hjd : ∀ m : ℕ, ∀ p ∈ Icc (0:ℝ) T ×ˢ U,
      HasFDerivWithinAt (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (iteratedFDeriv ℝ m (F p.1) p.2) +
        (fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))
      (Icc 0 T ×ˢ U) p := by
    intro m p hp
    exact hasFDerivWithinAt_of_partials (convex_Icc 0 T) hU
      (fun t z => iteratedFDeriv ℝ m (w t) z)
      (fun t z => iteratedFDeriv ℝ m (F t) z) (fun t z => fderiv ℝ (iteratedFDeriv ℝ m (w t)) z)
      (fun t ht z hz => (differentiableAt_iteratedFDeriv hU (hsm t ht) m hz).hasFDerivAt)
      (htd m)
      ((contDiff_curryLeft (E := E) (G := ℝ) m (k := 0)).continuous.comp_continuousOn
        (hcont (m + 1)))
      (gF0 m).continuousOn hp.1 hp.2
  have main : ∀ n : ℕ, Good n (Ico 0 T ×ˢ U) w := by
    intro n
    induction n with
    | zero => exact good_mono g0 hSI
    | succ n ih =>
      intro m
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (natCast_ne_infty n)]
      intro p hp
      refine ⟨Ico 0 T ×ˢ U, ?_, ?_, fun p =>
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (iteratedFDeriv ℝ m (F p.1) p.2) +
        (fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E),
        ?_, ?_⟩
      · rw [insert_eq_of_mem hp]; exact self_mem_nhdsWithin
      · intro h; exact absurd h (natCast_ne_omega n)
      · intro q hq
        exact (hjd m q (hSI hq)).mono hSI
      · have hH : ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ m (F p.1) p.2)
            (Ico 0 T ×ˢ U) := goodF n _ hSI ih m
        have hV' : ContDiffOn ℝ n
            (fun p : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2) (Ico 0 T ×ˢ U) :=
          (contDiff_curryLeft (E := E) (G := ℝ) m).comp_contDiffOn (ih (m + 1))
        exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×m]→L[ℝ] ℝ)
          (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn hH).add
          (hV'.clm_comp contDiffOn_const)
  exact contDiffOn_infty.2 (fun n => ((good_iff w).1 (main n)).1)

end BootstrapAux

/-! ## §3 Smoothness up to the initial time -/

section Bootstrap

/-- If `w t` is smooth in space for every `t ∈ [0,T]`, all spatial derivatives are jointly
continuous on `[0,T] × U`, and `w` satisfies an integral equation whose integrand is a smooth
function of the 2-jet, then `w` is jointly smooth on `[0,T) × U` (one-sided at `t = 0`). -/
theorem contDiffOn_of_integral_rep {U : Set R2} (hU : IsOpen U) {T : ℝ} (hT : 0 < T)
    (w : ℝ → R2 → ℝ)
    (Φ : R2 → ℝ → (R2 →L[ℝ] ℝ) → (R2 →L[ℝ] R2 →L[ℝ] ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ ∞
      (fun p : R2 × ℝ × (R2 →L[ℝ] ℝ) × (R2 →L[ℝ] R2 →L[ℝ] ℝ) => Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (U ×ˢ univ))
    (hsm : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hcont : ∀ m : ℕ, ContinuousOn (fun p : ℝ × R2 => iteratedFDeriv ℝ m (w p.1) p.2)
      (Icc 0 T ×ˢ U))
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ U, w t z = w 0 z +
      ∫ s in (0 : ℝ)..t, Φ z (w s z) (fderiv ℝ (w s) z) (fderiv ℝ (fderiv ℝ (w s)) z)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 => w p.1 p.2) (Ico 0 T ×ˢ U) := by
  have _ := hT
  exact BootstrapAux.main_generic hU w Φ hΦ hsm hcont heq

end Bootstrap

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
