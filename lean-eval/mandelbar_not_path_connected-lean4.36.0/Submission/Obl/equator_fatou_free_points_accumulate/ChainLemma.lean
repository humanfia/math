import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.JordanModel

/-!
# No cyclic chain of touching Jordan domains around a full compact set

Let `K` be closed with connected unbounded complement. A cyclic chain `V 0, …, V (m-1)`
(`m ≥ 2`) of pairwise disjoint Jordan domains with closures in `K` and frontiers in
`closure Kᶜ`, where `V i` and `V (i+1)` have the common frontier point `p i` and the two points
`p (i-1)`, `p i` on each `V i` are distinct, is impossible: the loop made of the images of the
chords from `p (i-1)` to `p i` in the Carathéodory models lies in `K`, so it has winding number
zero around points of `closure Kᶜ`; but its winding number jumps by one across the chord in
`V 0`, while both halves of `V 0` cut by that chord reach boundary arcs of `V 0`, which lie in
`closure Kᶜ` (the argument of o039's `false_of_chord_winding_ne_zero`).
-/

open Set Filter Topology Function Metric

namespace Submission.Obl.equator_fatou_free_points_accumulate

section ChainHelpers

open Submission.Obl.parabolic_basin_jordan_boundary Complex
open scoped Real

/-- The argument change along `f` seen from `y'` close to `y`, read off from the endpoints. -/
private theorem chl_argChange_sub_eventually {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {y : ℂ} (hy : ∀ t ∈ Icc a b, f t ≠ y) :
    ∀ᶠ y' in 𝓝 y, argChange (fun t => f t - y') a b =
      argChange (fun t => f t - y) a b +
        (log ((f b - y') / (f b - y)) - log ((f a - y') / (f a - y))) := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (hf.sub continuousOn_const).norm
  have hε : 0 < ‖f t₀ - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy t₀ ht₀))
  filter_upwards [ball_mem_nhds y hε] with y' hy'
  have hne : ∀ t ∈ Icc a b, f t - y ≠ 0 := fun t ht => sub_ne_zero.2 (hy t ht)
  have hratio : ∀ t ∈ Icc a b, (f t - y') / (f t - y) ∈ slitPlane := by
    intro t ht
    have h1 : (f t - y') / (f t - y) = 1 + (y - y') / (f t - y) := by
      field_simp [hne t ht]
      ring
    rw [h1]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne t ht))]
    calc ‖y - y'‖ = dist y' y := by rw [dist_eq_norm, norm_sub_rev]
      _ < ‖f t₀ - y‖ := hy'
      _ ≤ ‖f t - y‖ := hmin ht
  have hcont : ContinuousOn (fun t => (f t - y') / (f t - y)) (Icc a b) :=
    (hf.sub continuousOn_const).div (hf.sub continuousOn_const) hne
  calc argChange (fun t => f t - y') a b
      = argChange (fun t => (f t - y) * ((f t - y') / (f t - y))) a b := by
        apply argChange_congr hab
        intro t ht
        simp only
        field_simp [hne t ht]
    _ = argChange (fun t => f t - y) a b + argChange (fun t => (f t - y') / (f t - y)) a b :=
        argChange_mul hab (hf.sub continuousOn_const) hne hcont
          (fun t ht => slitPlane_ne_zero (hratio t ht))
    _ = _ := by
        rw [argChange_of_mapsTo_slitPlane hab hcont hratio]

/-- The core of the chain lemma: a closed loop made of the image of the chord
`[u e^{-iα}, u e^{iα}]` under a univalent model map `φ` and of a path `b` avoiding `φ (disc)`,
lying off an unbounded preconnected set `A` whose closure contains `φ (circle)`, and meeting
`φ (circle)` only in a finite set, cannot exist. -/
private theorem chl_core {A : Set ℂ} {φ : ℂ → ℂ}
    (hφc : ContinuousOn φ (closedBall (0:ℂ) 1)) (hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1))
    (hφi : InjOn φ (closedBall (0:ℂ) 1))
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hφA : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∉ A) (hfrA : ∀ z ∈ sphere (0:ℂ) 1, φ z ∈ closure A)
    {u : ℂ} {α : ℝ} (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π)
    {b : ℝ → ℂ} (hbc : ContinuousOn b (Icc 1 2)) (hb1 : b 1 = φ (circlePt u α))
    (hb2 : b 2 = φ (circlePt u (-α))) {F : Set ℂ} (hF : F.Finite)
    (hbA : ∀ t ∈ Icc (1:ℝ) 2, b t ∉ A)
    (hbU : ∀ t ∈ Icc (1:ℝ) 2, ∀ z ∈ ball (0:ℂ) 1, b t ≠ φ z)
    (hbS : ∀ t ∈ Icc (1:ℝ) 2, ∀ z ∈ sphere (0:ℂ) 1, b t = φ z → b t ∈ F) : False := by
  have hπ := Real.pi_pos
  have hcos1 : Real.cos α < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα0
    rwa [Real.cos_zero] at this
  have hcos2 : -1 < Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαπ
    rwa [Real.cos_pi] at this
  have hKD : MapsTo (chordPt u α) (Icc (0:ℝ) 1) (closedBall (0:ℂ) 1) := fun t ht =>
    mem_closedBall_zero_iff.2 (norm_chordPt_le hu hα0 hαπ ht)
  have hED : ∀ θ : ℝ, circlePt u θ ∈ closedBall (0:ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (norm_circlePt hu θ).le
  -- the loop
  set Γ : ℝ → ℂ := fun t => if t ≤ 1 then φ (chordPt u α t) else b t with hΓdef
  have hΓ1 : ∀ t ∈ Icc (0:ℝ) 1, Γ t = φ (chordPt u α t) := fun t ht => ite_eq_left ht.2
  have hΓ2 : ∀ t ∈ Icc (1:ℝ) 2, Γ t = b t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hΓ1 1 ⟨zero_le_one, le_rfl⟩, chordPt_one, hb1]
    · exact ite_eq_right (not_le.2 h)
  have hΓc : ContinuousOn Γ (Icc 0 2) := by
    have h1 : ContinuousOn Γ (Icc 0 1) :=
      (hφc.comp (continuous_chordPt u α).continuousOn hKD).congr hΓ1
    have h2 : ContinuousOn Γ (Icc 1 2) := hbc.congr hΓ2
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc zero_le_one one_le_two] at this
  have hΓcl : Γ 0 = Γ 2 := by
    rw [hΓ1 0 ⟨le_rfl, zero_le_one⟩, hΓ2 2 ⟨one_le_two, le_rfl⟩, chordPt_zero, hb2]
  have hsplit : ∀ t ∈ Icc (0:ℝ) 2, t ∈ Icc (0:ℝ) 1 ∨ t ∈ Icc (1:ℝ) 2 := by
    intro t ht
    rcases le_total t 1 with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2⟩
  have hΓA : ∀ t ∈ Icc (0:ℝ) 2, Γ t ∉ A := by
    intro t ht
    rcases hsplit t ht with h | h
    · rw [hΓ1 t h]
      exact hφA _ (hKD h)
    · rw [hΓ2 t h]
      exact hbA t h
  -- on each side of the chord there is a point around whose image `Γ` does not wind
  have hzero : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ w : ℂ, ‖w‖ < 1 ∧ 0 < σ * chordHeight u α w ∧
      argChange (fun t => Γ t - φ w) 0 2 = 0 := by
    intro σ hσ
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσcos : 0 < 1 - σ * Real.cos α := by rcases hσ with rfl | rfl <;> linarith
    set v : ℂ := (σ : ℂ) * u with hv
    have hv1 : ‖v‖ = 1 := by rw [hv, norm_ofReal_mul hu, hσabs]
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv1
      exact zero_ne_one hv1
    have hσu : 0 < σ * chordHeight u α v := by
      rw [hv, chordHeight_ofReal_mul hu]
      nlinarith
    -- a point of the circle near `v` whose image is not in `F`
    obtain ⟨ξ, hξ1, hξd, hξF⟩ :
        ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ dist ξ v < σ * chordHeight u α v ∧ φ ξ ∉ F := by
      obtain ⟨δ, hδ, hδv⟩ := Metric.continuous_iff.1 (continuous_circlePt v) 0 _ hσu
      have hδ'0 : 0 < min δ π := lt_min hδ hπ
      have hinj : InjOn (fun θ => φ (circlePt v θ)) (Ioo (-min δ π) (min δ π)) := by
        intro θ₁ h₁ θ₂ h₂ he
        have he' : circlePt v θ₁ = circlePt v θ₂ :=
          hφi (mem_closedBall_zero_iff.2 (norm_circlePt hv1 θ₁).le)
            (mem_closedBall_zero_iff.2 (norm_circlePt hv1 θ₂).le) he
        have hexp : exp (θ₁ * I) = exp (θ₂ * I) := mul_left_cancel₀ hv0 he'
        have h1 : exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) = 1 := by
          rw [ofReal_sub, sub_mul, exp_sub, hexp, div_self (exp_ne_zero _)]
        have hmin := min_le_right δ π
        have h2 := eq_zero_of_exp_eq_one_of_norm_lt h1 (by
          rw [norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2])
        have h3 : ((θ₁ - θ₂ : ℝ) : ℂ) = 0 := by
          rcases mul_eq_zero.1 h2 with h | h
          · exact h
          · exact absurd h I_ne_zero
        have : θ₁ - θ₂ = 0 := by exact_mod_cast h3
        linarith
      have hinf := ((Ioo_infinite (by linarith : -min δ π < min δ π)).image hinj).sdiff hF
      obtain ⟨_, ⟨θ, hθ, rfl⟩, hθF⟩ := hinf.nonempty
      refine ⟨circlePt v θ, norm_circlePt hv1 θ, ?_, hθF⟩
      have hmin := min_le_left δ π
      have h := hδv θ (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hθ.1, hθ.2])
      have hv0' : circlePt v 0 = v := by simp [circlePt]
      rwa [hv0'] at h
    have hσξ : 0 < σ * chordHeight u α ξ :=
      sigma_chordHeight_pos_of_near hu hσabs (by rw [← dist_eq_norm]; exact hξd)
    have hyΓ : ∀ t ∈ Icc (0:ℝ) 2, Γ t ≠ φ ξ := by
      intro t ht
      rcases hsplit t ht with h | h
      · rw [hΓ1 t h]
        intro he
        have hct : chordPt u α t = ξ := hφi (hKD h) (mem_closedBall_zero_iff.2 hξ1.le) he
        have h0 := chordHeight_chordPt hu α t
        rw [hct] at h0
        rw [h0, mul_zero] at hσξ
        exact lt_irrefl 0 hσξ
      · rw [hΓ2 t h]
        intro he
        apply hξF
        rw [← he]
        exact hbS t h ξ (mem_sphere_zero_iff_norm.2 hξ1) he
    have hy0 : argChange (fun t => Γ t - φ ξ) 0 2 = 0 :=
      argChange_sub_eq_zero_of_mem_closure hA hAunb zero_le_two hΓc hΓcl hΓA
        (hfrA ξ (mem_sphere_zero_iff_norm.2 hξ1)) hyΓ
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.1 (argChange_sub_eventually_eq zero_le_two hΓc hΓcl hyΓ)
    obtain ⟨δ, hδ, hδφ⟩ :=
      Metric.continuousWithinAt_iff.1 (hφc ξ (mem_closedBall_zero_iff.2 hξ1.le)) ε hε
    set η : ℝ := min (min δ (σ * chordHeight u α ξ)) 1 / 2 with hη
    have hη0 : 0 < η := by
      have : 0 < min (min δ (σ * chordHeight u α ξ)) 1 := lt_min (lt_min hδ hσξ) one_pos
      rw [hη]
      linarith
    have hηδ : η < δ := by
      have := min_le_left δ (σ * chordHeight u α ξ)
      have := min_le_left (min δ (σ * chordHeight u α ξ)) 1
      rw [hη]
      linarith
    have hηh : η < σ * chordHeight u α ξ := by
      have := min_le_right δ (σ * chordHeight u α ξ)
      have := min_le_left (min δ (σ * chordHeight u α ξ)) 1
      rw [hη]
      linarith
    have hη1 : η < 1 := by
      have := min_le_right (min δ (σ * chordHeight u α ξ)) 1
      rw [hη]
      linarith
    set z : ℂ := ((1 - η : ℝ) : ℂ) * ξ with hz
    have hzξ : ‖z - ξ‖ = η := by
      have : z - ξ = ((-η : ℝ) : ℂ) * ξ := by
        rw [hz]
        push_cast
        ring
      rw [this, norm_mul, hξ1, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη0]
    have hz1 : ‖z‖ < 1 := by
      rw [hz, norm_mul, hξ1, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hzσ : 0 < σ * chordHeight u α z :=
      sigma_chordHeight_pos_of_near hu hσabs (by rw [hzξ]; exact hηh)
    have h1 : dist (φ z) (φ ξ) < ε :=
      hδφ (mem_closedBall_zero_iff.2 hz1.le) (by rw [dist_eq_norm, hzξ]; exact hηδ)
    exact ⟨z, hz1, hzσ, (hball h1).trans hy0⟩
  -- transport: the winding number of `Γ` around `φ w` in terms of the chord and the lower arc
  have hdecomp : ∀ w : ℂ, ‖w‖ < 1 → chordHeight u α w ≠ 0 →
      argChange (fun t => Γ t - φ w) 0 2 +
        (argChange (fun θ => φ (circlePt u θ) - φ w) α (2 * π - α) -
          argChange (fun t => b t - φ w) 1 2) =
      argChange (fun t => chordPt u α t - w) 0 1 +
        argChange (fun θ => circlePt u θ - w) α (2 * π - α) := by
    intro w hw hhw
    have hwb : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 hw
    have hq0 : ∀ z ∈ closedBall (0:ℂ) 1, dslope φ w z ≠ 0 := by
      intro z hz
      by_cases hzw : z = w
      · subst hzw
        rw [dslope_same]
        exact deriv_ne_zero_of_inj isOpen_ball hφd (hφi.mono ball_subset_closedBall) hwb
      · rw [dslope_of_ne _ hzw, slope_def_field]
        exact div_ne_zero
          (sub_ne_zero.2 (fun he => hzw (hφi hz (ball_subset_closedBall hwb) he)))
          (sub_ne_zero.2 hzw)
    obtain ⟨Q, hQ⟩ := exists_argChange_comp_sub hφc hφd hwb hq0
    have h1 := hQ (chordPt u α) 0 1 zero_le_one (continuous_chordPt u α).continuousOn hKD
      (fun t _ h => hhw (h ▸ chordHeight_chordPt hu α t))
    have h2 := hQ (circlePt u) α (2 * π - α) (by linarith) (continuous_circlePt u).continuousOn
      (fun θ _ => hED θ) (fun θ _ h => by
        have h' := norm_circlePt hu θ
        rw [h] at h'
        linarith)
    have hΓw : ∀ t ∈ Icc (0:ℝ) 2, Γ t - φ w ≠ 0 := by
      intro t ht
      rw [sub_ne_zero]
      rcases hsplit t ht with h | h
      · rw [hΓ1 t h]
        intro he
        have hct : chordPt u α t = w := hφi (hKD h) (ball_subset_closedBall hwb) he
        exact hhw (hct ▸ chordHeight_chordPt hu α t)
      · rw [hΓ2 t h]
        exact hbU t h w hwb
    have e1 : argChange (fun t => Γ t - φ w) 0 1 =
        argChange (fun t => φ (chordPt u α t) - φ w) 0 1 :=
      argChange_congr zero_le_one (fun t ht => by simp only [hΓ1 t ht])
    have e2 : argChange (fun t => Γ t - φ w) 1 2 = argChange (fun t => b t - φ w) 1 2 :=
      argChange_congr one_le_two (fun t ht => by simp only [hΓ2 t ht])
    rw [argChange_add_interval (f := fun t => Γ t - φ w) zero_le_one one_le_two
      (hΓc.sub continuousOn_const) hΓw, e1, e2,
      h1, h2, chordPt_zero, chordPt_one, circlePt_two_pi_sub]
    ring
  -- the arc-minus-path term is the same for all points of `φ (disc)`
  have hpre : IsPreconnected (φ '' ball (0:ℂ) 1) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image φ (hφc.mono ball_subset_closedBall)
  have hDloc : ∀ y ∈ φ '' ball (0:ℂ) 1, ∀ᶠ y' in 𝓝[φ '' ball (0:ℂ) 1] y,
      (argChange (fun θ => φ (circlePt u θ) - y') α (2 * π - α) -
          argChange (fun t => b t - y') 1 2) =
        (argChange (fun θ => φ (circlePt u θ) - y) α (2 * π - α) -
          argChange (fun t => b t - y) 1 2) := by
    rintro _ ⟨w, hw, rfl⟩
    apply nhdsWithin_le_nhds
    have harc : ∀ θ ∈ Icc α (2 * π - α), φ (circlePt u θ) ≠ φ w := by
      intro θ _ he
      have h := hφi (hED θ) (ball_subset_closedBall hw) he
      have h' := norm_circlePt hu θ
      rw [h] at h'
      rw [mem_ball_zero_iff] at hw
      linarith
    have hbw : ∀ t ∈ Icc (1:ℝ) 2, b t ≠ φ w := fun t ht => hbU t ht w hw
    filter_upwards [chl_argChange_sub_eventually (f := fun θ => φ (circlePt u θ)) (by linarith)
        (hφc.comp (continuous_circlePt u).continuousOn (fun θ _ => hED θ)) harc,
      chl_argChange_sub_eventually one_le_two hbc hbw] with y' h1 h2
    rw [h1, h2, circlePt_two_pi_sub, hb1, hb2]
    ring
  obtain ⟨wP, hwP1, hwPh, hwP0⟩ := hzero 1 (Or.inl rfl)
  obtain ⟨wM, hwM1, hwMh, hwM0⟩ := hzero (-1) (Or.inr rfl)
  rw [one_mul] at hwPh
  have hwMh' : chordHeight u α wM < 0 := by linarith
  have eP := hdecomp wP hwP1 hwPh.ne'
  rw [argChange_chord_add_arc_of_pos hu hα0 hαπ hwPh, hwP0] at eP
  have eM := hdecomp wM hwM1 hwMh'.ne
  rw [argChange_chord_eq_arc_of_neg hu hα0 hαπ hwMh', argChange_arcs_add hu hα0 hαπ hwM1,
    hwM0] at eM
  have hDeq := eq_of_eventually_eq_of_isPreconnected hpre hDloc
    ⟨wP, mem_ball_zero_iff.2 hwP1, rfl⟩ ⟨wM, mem_ball_zero_iff.2 hwM1, rfl⟩
  apply two_pi_I_ne_zero
  linear_combination -eM + eP - hDeq

/-- The chord lemma with the orientation handled: a loop made of the `φ`-image of the chord
between two distinct points `ζ₁, ζ₂` of the circle and of a path `β` from `φ ζ₂` back to `φ ζ₁`
which avoids `A` and `φ (disc)` and meets `φ (circle)` only in a finite set, cannot exist. -/
private theorem chl_chord {A : Set ℂ} {φ : ℂ → ℂ}
    (hφc : ContinuousOn φ (closedBall (0:ℂ) 1)) (hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1))
    (hφi : InjOn φ (closedBall (0:ℂ) 1))
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hφA : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∉ A) (hfrA : ∀ z ∈ sphere (0:ℂ) 1, φ z ∈ closure A)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ sphere (0:ℂ) 1) (hζ₂ : ζ₂ ∈ sphere (0:ℂ) 1) (hne : ζ₁ ≠ ζ₂)
    (β : Path (φ ζ₂) (φ ζ₁)) {F : Set ℂ} (hF : F.Finite)
    (hβA : ∀ t, β t ∉ A) (hβU : ∀ t, ∀ z ∈ ball (0:ℂ) 1, β t ≠ φ z)
    (hβS : ∀ t, ∀ z ∈ sphere (0:ℂ) 1, β t = φ z → β t ∈ F) : False := by
  have hext : ∀ s, ∃ t, β.extend s = β t := by
    intro s
    have h : β.extend s ∈ range β := by
      rw [← Path.extend_range]
      exact mem_range_self s
    obtain ⟨t, ht⟩ := h
    exact ⟨t, ht.symm⟩
  have hζ₁1 : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₁
  have hζ₂1 : ‖ζ₂‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₂
  have key : ∀ (u : ℂ) (α : ℝ), ‖u‖ = 1 → 0 < α → α < π → ∀ b : ℝ → ℂ,
      ContinuousOn b (Icc 1 2) → b 1 = φ (circlePt u α) → b 2 = φ (circlePt u (-α)) →
      (∀ s, ∃ t, b s = β t) → False := by
    intro u α hu hα0 hαπ b hbc hb1 hb2 hb
    refine chl_core hφc hφd hφi hA hAunb hφA hfrA hu hα0 hαπ hbc hb1 hb2 hF ?_ ?_ ?_
    · intro s _
      obtain ⟨t, ht⟩ := hb s
      rw [ht]
      exact hβA t
    · intro s _
      obtain ⟨t, ht⟩ := hb s
      rw [ht]
      exact hβU t
    · intro s _
      obtain ⟨t, ht⟩ := hb s
      rw [ht]
      exact hβS t
  have harg : arg ζ₁ ≠ arg ζ₂ := by
    intro h
    apply hne
    have e1 : exp (arg ζ₁ * I) = ζ₁ := by
      have := norm_mul_exp_arg_mul_I ζ₁
      rwa [hζ₁1, ofReal_one, one_mul] at this
    have e2 : exp (arg ζ₂ * I) = ζ₂ := by
      have := norm_mul_exp_arg_mul_I ζ₂
      rwa [hζ₂1, ofReal_one, one_mul] at this
    calc ζ₁ = exp (arg ζ₁ * I) := e1.symm
      _ = exp (arg ζ₂ * I) := by rw [h]
      _ = ζ₂ := e2
  rcases lt_or_gt_of_ne harg with h | h
  · obtain ⟨u, α, hu, hα0, hαπ, hu1, hu2⟩ := exists_circlePt_eq hζ₁1 hζ₂1 h
    refine key u α hu hα0 hαπ (fun t => β.extend (t - 1))
      (β.continuous_extend.comp (continuous_sub_right 1)).continuousOn ?_ ?_ (fun s => hext _)
    · show β.extend (1 - 1) = _
      rw [sub_self, Path.extend_zero, hu2]
    · show β.extend (2 - 1) = _
      rw [show (2:ℝ) - 1 = 1 by norm_num, Path.extend_one, hu1]
  · obtain ⟨u, α, hu, hα0, hαπ, hu1, hu2⟩ := exists_circlePt_eq hζ₂1 hζ₁1 h
    refine key u α hu hα0 hαπ (fun t => β.extend (2 - t))
      (β.continuous_extend.comp (continuous_const.sub continuous_id)).continuousOn ?_ ?_
      (fun s => hext _)
    · show β.extend (2 - 1) = _
      rw [show (2:ℝ) - 1 = 1 by norm_num, Path.extend_one, hu2]
    · show β.extend (2 - 2) = _
      rw [sub_self, Path.extend_zero, hu1]

end ChainHelpers

theorem jordan_chain_false {K : Set ℂ} (hKc : IsClosed K)
    (hA : IsPreconnected Kᶜ) (hAunb : ¬ Bornology.IsBounded Kᶜ)
    {m : ℕ} (hm : 2 ≤ m) (V : ℕ → Set ℂ) (M : ∀ i, JordanModel (V i))
    (hVK : ∀ i, closure (V i) ⊆ K) (hfrA : ∀ i, frontier (V i) ⊆ closure Kᶜ)
    (hdisj : ∀ i j, i < m → j < m → i ≠ j → Disjoint (V i) (V j))
    (p : ℕ → ℂ)
    (hp : ∀ i, i < m → p i ∈ frontier (V i) ∧ p i ∈ frontier (V ((i + 1) % m)))
    (hdist : ∀ i, i < m → p ((i + m - 1) % m) ≠ p i) : False := by
  have _ := hKc -- (closedness of `K` is not needed)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  -- the domains are open: a model is injective on the closed disc
  have hVfr : ∀ i, Disjoint (V i) (frontier (V i)) := by
    intro i
    rw [Set.disjoint_left]
    intro x hx hfx
    rw [← (M i).ball_eq] at hx
    rw [← (M i).sphere_eq] at hfx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨c, hc, hca⟩ := hfx
    have hac := (M i).inj (sphere_subset_closedBall hc) (ball_subset_closedBall ha) hca
    rw [mem_sphere_zero_iff_norm, hac] at hc
    rw [mem_ball_zero_iff, hc] at ha
    exact lt_irrefl _ ha
  have hVo : ∀ i, IsOpen (V i) := fun i => disjoint_frontier_iff_isOpen.1 (hVfr i).symm
  have hVb : ∀ i, ∀ z ∈ ball (0:ℂ) 1, (M i).φ z ∈ V i := by
    intro i z hz
    have h := mem_image_of_mem (M i).φ hz
    rwa [(M i).ball_eq] at h
  have hVs : ∀ i, ∀ z ∈ sphere (0:ℂ) 1, (M i).φ z ∈ frontier (V i) := by
    intro i z hz
    have h := mem_image_of_mem (M i).φ hz
    rwa [(M i).sphere_eq] at h
  have hcl : ∀ i, ∀ z ∈ closedBall (0:ℂ) 1, (M i).φ z ∈ closure (V i) := by
    intro i z hz
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact subset_closure (hVb i z (mem_ball_zero_iff.2 h))
    · exact frontier_subset_closure (hVs i z (mem_sphere_zero_iff_norm.2 h))
  -- the finite set of contact points and the region where the rest of the loop runs
  have hF : (p '' Iio (n + 2)).Finite := (finite_Iio _).image p
  set S : Set ℂ := {z | z ∈ K ∧ z ∉ V 0 ∧ (z ∈ closure (V 0) → z ∈ p '' Iio (n + 2))}
    with hSdef
  -- the chord of `V (j + 1)` from `p j` to `p (j + 1)`
  have hseg : ∀ j, j + 1 < n + 2 → ∃ γ : Path (p j) (p (j + 1)), range γ ⊆ S := by
    intro j hj
    have hjm : j < n + 2 := by omega
    have hmod1 : (j + 1) % (n + 2) = j + 1 := Nat.mod_eq_of_lt hj
    have hmod2 : (j + 1 + (n + 2) - 1) % (n + 2) = j := by
      rw [show j + 1 + (n + 2) - 1 = j + (n + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hjm]
    obtain ⟨ζ₁, hζ₁, hφ₁⟩ : ∃ ζ ∈ sphere (0:ℂ) 1, (M (j + 1)).φ ζ = p j := by
      have h := (hp j hjm).2
      rw [hmod1, ← (M (j + 1)).sphere_eq] at h
      exact h
    obtain ⟨ζ₂, hζ₂, hφ₂⟩ : ∃ ζ ∈ sphere (0:ℂ) 1, (M (j + 1)).φ ζ = p (j + 1) := by
      have h := (hp (j + 1) hj).1
      rw [← (M (j + 1)).sphere_eq] at h
      exact h
    have hne : ζ₁ ≠ ζ₂ := by
      intro h
      have := hdist (j + 1) hj
      rw [hmod2, ← hφ₁, ← hφ₂, h] at this
      exact this rfl
    have hcD : ∀ t ∈ Icc (0:ℝ) 1, (1 - t) • ζ₁ + t • ζ₂ ∈ closedBall (0:ℂ) 1 := fun t ht =>
      (convex_closedBall (0:ℂ) 1) (sphere_subset_closedBall hζ₁) (sphere_subset_closedBall hζ₂)
        (by linarith [ht.2]) ht.1 (by ring)
    have hcB : ∀ t ∈ Ioo (0:ℝ) 1, (1 - t) • ζ₁ + t • ζ₂ ∈ ball (0:ℂ) 1 := fun t ht => by
      rw [mem_ball_zero_iff]
      exact norm_combo_lt_of_ne (mem_closedBall_zero_iff.1 (sphere_subset_closedBall hζ₁))
        (mem_closedBall_zero_iff.1 (sphere_subset_closedBall hζ₂)) hne (by linarith [ht.2])
        ht.1 (by ring)
    have hdj0 : Disjoint (V 0) (closure (V (j + 1))) :=
      (hdisj 0 (j + 1) (by omega) hj (by omega)).closure_right (hVo 0)
    have hdj1 : Disjoint (V (j + 1)) (closure (V 0)) :=
      (hdisj (j + 1) 0 hj (by omega) (by omega)).closure_right (hVo (j + 1))
    refine ⟨⟨⟨fun t => (M (j + 1)).φ ((1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂), ?_⟩, ?_, ?_⟩, ?_⟩
    · exact (M (j + 1)).cont.comp_continuous
        (f := fun t : unitInterval => (1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂) (by fun_prop)
        (fun t => hcD t t.2)
    · simp [hφ₁]
    · simp [hφ₂]
    · rintro _ ⟨t, rfl⟩
      have hz : (M (j + 1)).φ ((1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂) ∈ closure (V (j + 1)) :=
        hcl _ _ (hcD t t.2)
      refine ⟨hVK _ hz, fun h0 => hdj0.ne_of_mem h0 hz rfl, fun h0 => ?_⟩
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · have : (1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂ = ζ₁ := by simp [← ht0]
        show (M (j + 1)).φ ((1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂) ∈ p '' Iio (n + 2)
        rw [this, hφ₁]
        exact mem_image_of_mem p hjm
      rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · have : (1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂ = ζ₂ := by simp [ht1]
        show (M (j + 1)).φ ((1 - (t:ℝ)) • ζ₁ + (t:ℝ) • ζ₂) ∈ p '' Iio (n + 2)
        rw [this, hφ₂]
        exact mem_image_of_mem p hj
      · exact absurd rfl (hdj1.ne_of_mem (hVb _ _ (hcB t ⟨ht0, ht1⟩)) h0)
  -- the rest of the loop, from `p 0` to `p (n + 1)` through `V 1, …, V (n + 1)`
  have hrest : ∀ k, k + 1 < n + 2 → ∃ β : Path (p 0) (p (k + 1)), range β ⊆ S := by
    intro k
    induction k with
    | zero => exact fun h => hseg 0 h
    | succ k ih =>
      intro h
      obtain ⟨β, hβ⟩ := ih (by omega)
      obtain ⟨γ, hγ⟩ := hseg (k + 1) h
      exact ⟨β.trans γ, by rw [Path.trans_range]; exact union_subset hβ hγ⟩
  obtain ⟨β, hβ⟩ := hrest n (by omega)
  -- the chord of `V 0` from `p (n + 1)` to `p 0` closes the loop
  have hmod0 : (0 + (n + 2) - 1) % (n + 2) = n + 1 := by
    rw [show 0 + (n + 2) - 1 = n + 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ζm, hζm, hφm⟩ : ∃ ζ ∈ sphere (0:ℂ) 1, (M 0).φ ζ = p (n + 1) := by
    have h := (hp (n + 1) (by omega)).2
    rw [show (n + 1 + 1) % (n + 2) = 0 by rw [show n + 1 + 1 = n + 2 by omega, Nat.mod_self],
      ← (M 0).sphere_eq] at h
    exact h
  obtain ⟨ζp, hζp, hφp⟩ : ∃ ζ ∈ sphere (0:ℂ) 1, (M 0).φ ζ = p 0 := by
    have h := (hp 0 (by omega)).1
    rw [← (M 0).sphere_eq] at h
    exact h
  have hne : ζm ≠ ζp := by
    intro h
    apply hdist 0 (by omega)
    rw [hmod0, ← hφm, ← hφp, h]
  refine chl_chord (A := Kᶜ) (M 0).cont (M 0).diff (M 0).inj hA hAunb ?_ ?_ hζm hζp hne
    (β.cast hφp hφm) hF ?_ ?_ ?_
  · intro z hz h
    exact h (hVK 0 (hcl 0 z hz))
  · intro z hz
    exact hfrA 0 (hVs 0 z hz)
  · intro t h
    exact h (hβ (mem_range_self t)).1
  · intro t z hz he
    apply (hβ (mem_range_self t)).2.1
    show (β.cast hφp hφm) t ∈ V 0
    rw [he]
    exact hVb 0 z hz
  · intro t z hz he
    apply (hβ (mem_range_self t)).2.2
    show (β.cast hφp hφm) t ∈ closure (V 0)
    rw [he]
    exact frontier_subset_closure (hVs 0 z hz)

end Submission.Obl.equator_fatou_free_points_accumulate
