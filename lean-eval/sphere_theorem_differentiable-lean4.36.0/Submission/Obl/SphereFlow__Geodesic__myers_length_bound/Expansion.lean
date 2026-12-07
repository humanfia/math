import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Calculus

open Set Filter Topology Metric
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data of a coordinate variation at one parameter value: the point `x`, the variation
field `V`, and the coefficients `q₀ + u q₁ + u² q₂` of the velocity of the varied curve. -/
structure VarPt (E : Type*) where
  x : E
  V : E
  q₀ : E
  q₁ : E
  q₂ : E

namespace VarPt

variable (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) (d : VarPt E)

/-- The second order coefficient `-(1/2) Γ(x)(V,V)` of the variation. -/
noncomputable def W : E := -(1 / 2 : ℝ) • Γ d.x d.V d.V
/-- The varied point `x + u V + u² W`. -/
noncomputable def y (u : ℝ) : E := d.x + u • d.V + u ^ 2 • d.W Γ
noncomputable def y1 (u : ℝ) : E := d.V + (2 * u) • d.W Γ
/-- The velocity of the varied curve, `q₀ + u q₁ + u² q₂`. -/
def T (u : ℝ) : E := d.q₀ + u • d.q₁ + u ^ 2 • d.q₂
def T1 (u : ℝ) : E := d.q₁ + (2 * u) • d.q₂
/-- The covariant `u`-derivative of the velocity. -/
noncomputable def D1 (u : ℝ) : E := d.T1 u + Γ (d.y Γ u) (d.y1 Γ u) (d.T u)
noncomputable def D1d (u : ℝ) : E := (2 : ℝ) • d.q₂ +
  (fderiv ℝ Γ (d.y Γ u) (d.y1 Γ u) (d.y1 Γ u) (d.T u) +
    Γ (d.y Γ u) ((2 : ℝ) • d.W Γ) (d.T u) + Γ (d.y Γ u) (d.y1 Γ u) (d.T1 u))
noncomputable def D2 (u : ℝ) : E := d.D1d Γ u + Γ (d.y Γ u) (d.y1 Γ u) (d.D1 Γ u)
/-- The energy density of the varied curve and its first two `u`-derivatives. -/
noncomputable def F0 (u : ℝ) : ℝ := G (d.y Γ u) (d.T u) (d.T u)
noncomputable def F1 (u : ℝ) : ℝ := 2 * G (d.y Γ u) (d.D1 Γ u) (d.T u)
noncomputable def F2 (u : ℝ) : ℝ :=
  2 * G (d.y Γ u) (d.D2 Γ u) (d.T u) + 2 * G (d.y Γ u) (d.D1 Γ u) (d.D1 Γ u)

variable {G Γ}

theorem hasDerivAt_y (u : ℝ) : HasDerivAt (d.y Γ) (d.y1 Γ u) u :=
  hasDerivAt_quad _ _ _ u

theorem hasDerivAt_y1 (u : ℝ) : HasDerivAt (d.y1 Γ) ((2 : ℝ) • d.W Γ) u :=
  hasDerivAt_lin2 _ _ u

theorem hasDerivAt_T (u : ℝ) : HasDerivAt d.T (d.T1 u) u :=
  hasDerivAt_quad _ _ _ u

theorem hasDerivAt_T1 (u : ℝ) : HasDerivAt d.T1 ((2 : ℝ) • d.q₂) u :=
  hasDerivAt_lin2 _ _ u

variable {U : Set E}

theorem hasDerivAt_D1 (hd : CoordData U G Γ) {u : ℝ} (hu : d.y Γ u ∈ U) :
    HasDerivAt (d.D1 Γ) (d.D1d Γ u) u := by
  have h := hasDerivAt_gamma_along (hd.diffΓ hu) (d.hasDerivAt_y (Γ := Γ) u) (d.hasDerivAt_y1 (Γ := Γ) u)
    (d.hasDerivAt_T u)
  exact (d.hasDerivAt_T1 u).add h

theorem hasDerivAt_F0 (hd : CoordData U G Γ) {u : ℝ} (hu : d.y Γ u ∈ U) :
    HasDerivAt (d.F0 G Γ) (d.F1 G Γ u) u := by
  have h := hasDerivAt_metric_along (Γ := Γ) (hd.diffG hu) (hd.compat _ hu) (d.hasDerivAt_y (Γ := Γ) u)
    (d.hasDerivAt_T u) (d.hasDerivAt_T u)
  apply h.congr_deriv
  unfold F1 D1
  rw [hd.symmG _ hu (d.T u)]
  ring

theorem hasDerivAt_F1 (hd : CoordData U G Γ) {u : ℝ} (hu : d.y Γ u ∈ U) :
    HasDerivAt (d.F1 G Γ) (d.F2 G Γ u) u := by
  have h := hasDerivAt_metric_along (Γ := Γ) (hd.diffG hu) (hd.compat _ hu) (d.hasDerivAt_y (Γ := Γ) u)
    (d.hasDerivAt_D1 hd hu) (d.hasDerivAt_T u)
  have h2 := h.const_mul 2
  apply h2.congr_deriv
  unfold F2 D2 D1
  ring

theorem y_zero : d.y Γ 0 = d.x := by simp [y]
theorem y1_zero : d.y1 Γ 0 = d.V := by simp [y1]
theorem T_zero : d.T 0 = d.q₀ := by simp [T]
theorem T1_zero : d.T1 0 = d.q₁ := by simp [T1]

end VarPt

section Expansion

variable {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}

/-- The family of variation data along a parameter interval. -/
def varPt (x V q₀ q₁ q₂ : ℝ → E) (t : ℝ) : VarPt E := ⟨x t, V t, q₀ t, q₁ t, q₂ t⟩

set_option maxHeartbeats 20000000 in
/-- Uniform second order expansion of the energy density of a coordinate variation. -/
theorem energy_expansion (hd : CoordData U G Γ) {K : Set ℝ} (hK : IsCompact K)
    {x V q₀ q₁ q₂ : ℝ → E} (hx : ContinuousOn x K) (hV : ContinuousOn V K)
    (hq₀ : ContinuousOn q₀ K) (hq₁ : ContinuousOn q₁ K) (hq₂ : ContinuousOn q₂ K)
    (hxU : ∀ t ∈ K, x t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → ∀ t ∈ K, (varPt x V q₀ q₁ q₂ t).y Γ s ∈ U ∧
      |(varPt x V q₀ q₁ q₂ t).F0 G Γ s - (varPt x V q₀ q₁ q₂ t).F0 G Γ 0
        - s * (varPt x V q₀ q₁ q₂ t).F1 G Γ 0
        - s ^ 2 / 2 * (varPt x V q₀ q₁ q₂ t).F2 G Γ 0| ≤ ε * s ^ 2 := by
  set P := varPt x V q₀ q₁ q₂ with hP
  have hΓc : ContinuousOn Γ U := hd.contDiffΓ.continuousOn
  have hGc : ContinuousOn G U := hd.contDiffG.continuousOn
  have hΓx : ContinuousOn (fun t ↦ Γ (x t)) K := hΓc.comp hx (fun t ht ↦ hxU t ht)
  have hW : ContinuousOn (fun t ↦ (P t).W Γ) K :=
    ((hΓx.clm_apply hV).clm_apply hV).const_smul _
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hV.norm.add hW.norm)
  set M := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hsum : ∀ t ∈ K, ‖V t‖ + ‖(P t).W Γ‖ ≤ M := by
    intro t ht
    have h := hM₀ t ht
    simp only [Pi.add_apply, Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans (le_max_left _ _)
  have hVM : ∀ t ∈ K, ‖V t‖ ≤ M := fun t ht ↦ by
    linarith [hsum t ht, norm_nonneg ((P t).W Γ)]
  have hWM : ∀ t ∈ K, ‖(P t).W Γ‖ ≤ M := fun t ht ↦ by
    linarith [hsum t ht, norm_nonneg (V t)]
  obtain ⟨ρ, hρ, hρU⟩ := (hK.image_of_continuousOn hx).exists_thickening_subset_open hd.isOpen
    (by rintro _ ⟨t, ht, rfl⟩; exact hxU t ht)
  set r := min 1 (ρ / (2 * M + 2)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hyU : ∀ u : ℝ, |u| ≤ r → ∀ t ∈ K, (P t).y Γ u ∈ U := by
    intro u hu t ht
    apply hρU
    apply Metric.ball_subset_thickening (mem_image_of_mem x ht)
    rw [Metric.mem_ball, dist_eq_norm]
    have hu1 : |u| ≤ 1 := hu.trans (min_le_left _ _)
    have hu2 : |u| ≤ ρ / (2 * M + 2) := hu.trans (min_le_right _ _)
    have hsq : u ^ 2 ≤ |u| := by
      rw [← sq_abs]; nlinarith [abs_nonneg u]
    have e : (P t).y Γ u - x t = u • V t + u ^ 2 • (P t).W Γ := by
      simp only [VarPt.y, hP, varPt]; abel
    rw [e]
    calc ‖u • V t + u ^ 2 • (P t).W Γ‖ ≤ |u| * M + |u| * M := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hVM t ht) (abs_nonneg u)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
            exact mul_le_mul hsq (hWM t ht) (norm_nonneg _) (abs_nonneg u)
      _ = 2 * M * |u| := by ring
      _ ≤ 2 * M * (ρ / (2 * M + 2)) := mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ < ρ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  -- joint continuity of the second derivative
  set S : Set (ℝ × ℝ) := Icc (-r) r ×ˢ K with hS
  have hSc : IsCompact S := isCompact_Icc.prod hK
  have mapsK : MapsTo (fun p : ℝ × ℝ ↦ p.2) S K := fun p hp ↦ hp.2
  have hxS : ContinuousOn (fun p : ℝ × ℝ ↦ x p.2) S := hx.comp continuousOn_snd mapsK
  have hVS : ContinuousOn (fun p : ℝ × ℝ ↦ V p.2) S := hV.comp continuousOn_snd mapsK
  have hq₀S : ContinuousOn (fun p : ℝ × ℝ ↦ q₀ p.2) S := hq₀.comp continuousOn_snd mapsK
  have hq₁S : ContinuousOn (fun p : ℝ × ℝ ↦ q₁ p.2) S := hq₁.comp continuousOn_snd mapsK
  have hq₂S : ContinuousOn (fun p : ℝ × ℝ ↦ q₂ p.2) S := hq₂.comp continuousOn_snd mapsK
  have hWS : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).W Γ) S := hW.comp continuousOn_snd mapsK
  have huS : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) S := continuousOn_fst
  have hyS : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).y Γ p.1) S :=
    (hxS.add (huS.smul hVS)).add ((huS.pow 2).smul hWS)
  have hy1S : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).y1 Γ p.1) S :=
    hVS.add ((continuousOn_const.mul huS).smul hWS)
  have hTS : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).T p.1) S :=
    (hq₀S.add (huS.smul hq₁S)).add ((huS.pow 2).smul hq₂S)
  have hT1S : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).T1 p.1) S :=
    hq₁S.add ((continuousOn_const.mul huS).smul hq₂S)
  have hyUS : MapsTo (fun p : ℝ × ℝ ↦ (P p.2).y Γ p.1) S U :=
    fun p hp ↦ hyU p.1 (abs_le.mpr hp.1) p.2 hp.2
  have hGyS : ContinuousOn (fun p : ℝ × ℝ ↦ G ((P p.2).y Γ p.1)) S := hGc.comp hyS hyUS
  have hΓyS : ContinuousOn (fun p : ℝ × ℝ ↦ Γ ((P p.2).y Γ p.1)) S := hΓc.comp hyS hyUS
  have hDΓyS : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ Γ ((P p.2).y Γ p.1)) S :=
    hd.contFderivΓ.comp hyS hyUS
  have hD1S : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).D1 Γ p.1) S :=
    hT1S.add ((hΓyS.clm_apply hy1S).clm_apply hTS)
  have hD1dS : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).D1d Γ p.1) S :=
    (hq₂S.const_smul _).add (((((hDΓyS.clm_apply hy1S).clm_apply hy1S).clm_apply hTS).add
      ((hΓyS.clm_apply (hWS.const_smul _)).clm_apply hTS)).add
      ((hΓyS.clm_apply hy1S).clm_apply hT1S))
  have hD2S : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).D2 Γ p.1) S :=
    hD1dS.add ((hΓyS.clm_apply hy1S).clm_apply hD1S)
  have hF2S : ContinuousOn (fun p : ℝ × ℝ ↦ (P p.2).F2 G Γ p.1) S :=
    (continuousOn_const.mul ((hGyS.clm_apply hD2S).clm_apply hTS)).add
      (continuousOn_const.mul ((hGyS.clm_apply hD1S).clm_apply hD1S))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ :=
    Metric.uniformContinuousOn_iff.mp (hSc.uniformContinuousOn_of_continuous hF2S) ε hε
  refine ⟨min r (δ₁ / 2), lt_min hr0 (by positivity), fun s hs t ht ↦ ?_⟩
  have hsr : |s| ≤ r := hs.trans (min_le_left _ _)
  have hsδ : |s| ≤ δ₁ / 2 := hs.trans (min_le_right _ _)
  refine ⟨hyU s hsr t ht, ?_⟩
  have hus : ∀ u ∈ uIcc 0 s, |u| ≤ |s| := by
    intro u hu
    simpa using abs_sub_left_of_mem_uIcc hu
  apply taylor2_abs_le
  · intro u hu
    exact (P t).hasDerivAt_F0 hd (hyU u ((hus u hu).trans hsr) t ht)
  · intro u hu
    exact (P t).hasDerivAt_F1 hd (hyU u ((hus u hu).trans hsr) t ht)
  · intro u hu
    have hu' := hus u hu
    have hmem1 : ((u, t) : ℝ × ℝ) ∈ S := ⟨abs_le.mp (hu'.trans hsr), ht⟩
    have hmem0 : ((0, t) : ℝ × ℝ) ∈ S := ⟨⟨by linarith, by linarith⟩, ht⟩
    have hdist : dist ((u, t) : ℝ × ℝ) (0, t) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
      rw [max_eq_left (abs_nonneg u)]
      linarith
    have := hδ₁' _ hmem1 _ hmem0 hdist
    rw [Real.dist_eq] at this
    exact this.le

/-- The coordinate curvature `R(h,k)v` of the Christoffel coefficients at `z`. -/
noncomputable def curvC (Γ : E → E →L[ℝ] E →L[ℝ] E) (z h k v : E) : E :=
  fderiv ℝ Γ z h k v - fderiv ℝ Γ z k h v + Γ z h (Γ z k v) - Γ z k (Γ z h v)

namespace VarPt

variable (d : VarPt E)

theorem F0_zero : d.F0 G Γ 0 = G d.x d.q₀ d.q₀ := by
  simp only [F0, y_zero, T_zero]

theorem D1_zero : d.D1 Γ 0 = d.q₁ + Γ d.x d.V d.q₀ := by
  simp only [D1, y_zero, y1_zero, T_zero, T1_zero]

theorem F1_zero : d.F1 G Γ 0 = 2 * G d.x (d.q₁ + Γ d.x d.V d.q₀) d.q₀ := by
  simp only [F1, D1_zero, y_zero, T_zero]

theorem D2_zero (hd : CoordData U G Γ) (hx : d.x ∈ U)
    (hq₂ : d.q₂ = -(1 / 2 : ℝ) • (fderiv ℝ Γ d.x d.q₀ d.V d.V + (2 : ℝ) • Γ d.x d.q₁ d.V)) :
    d.D2 Γ 0 = -curvC Γ d.x d.q₀ d.V d.V := by
  simp only [D2, D1d, D1_zero, y_zero, y1_zero, T_zero, T1_zero, W, hq₂, curvC]
  simp only [map_add, map_smul, map_neg, add_apply,
    smul_apply, neg_apply]
  rw [hd.symmDΓ hx d.V d.V d.q₀, hd.symmΓ d.x hx (Γ d.x d.V d.V) d.q₀, hd.symmΓ d.x hx d.q₁ d.V,
    hd.symmΓ d.x hx d.V d.q₀]
  module

theorem F2_zero (hd : CoordData U G Γ) (hx : d.x ∈ U)
    (hq₂ : d.q₂ = -(1 / 2 : ℝ) • (fderiv ℝ Γ d.x d.q₀ d.V d.V + (2 : ℝ) • Γ d.x d.q₁ d.V)) :
    d.F2 G Γ 0 = 2 * G d.x (d.q₁ + Γ d.x d.V d.q₀) (d.q₁ + Γ d.x d.V d.q₀)
      - 2 * G d.x (curvC Γ d.x d.q₀ d.V d.V) d.q₀ := by
  simp only [F2, d.D2_zero hd hx hq₂, D1_zero, y_zero, T_zero, map_neg,
    neg_apply]
  ring

end VarPt

end Expansion

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
