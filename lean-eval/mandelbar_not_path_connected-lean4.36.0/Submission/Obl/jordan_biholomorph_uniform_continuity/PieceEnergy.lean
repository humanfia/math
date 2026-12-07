import Submission.Port.RealIrreducible
import Submission.Obl.jordan_biholomorph_uniform_continuity.CircleEnergy
import Submission.Seed.TauCeti.Topology.JordanCurve.Separation

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

lemma periodic_lintegral_Ioc {g : ℝ → ℝ≥0∞} {T : ℝ} [hT : Fact (0 < T)]
    (hg : Function.Periodic g T) (s t : ℝ) :
    (∫⁻ θ in Ioc s (s + T), g θ) = ∫⁻ θ in Ioc t (t + T), g θ := by
  have h1 := AddCircle.lintegral_preimage T s hg.lift
  have h2 := AddCircle.lintegral_preimage T t hg.lift
  simp only [Function.Periodic.lift_coe] at h1 h2
  rw [h1, h2]

/-- The circular energy, integrated over any parameter interval of length at most `2π`,
is at most the energy over the standard period. -/
lemma lintegral_energy_Ioc_le {U : Set ℂ} {f : ℂ → ℂ} (x : ℂ) (r : ℝ) {a b : ℝ}
    (hb : b ≤ a + 2 * Real.pi) :
    (∫⁻ θ in Ioc a b, energyDensity U f (circleMap x r θ)) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, energyDensity U f (x + Complex.polarCoord.symm (r, θ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hper : Function.Periodic (fun θ => energyDensity U f (circleMap x r θ)) (2 * Real.pi) := by
    intro θ
    simp only [periodic_circleMap x r θ]
  calc
    _ ≤ ∫⁻ θ in Ioc a (a + 2 * Real.pi), energyDensity U f (circleMap x r θ) :=
      lintegral_mono_set (Ioc_subset_Ioc_right hb)
    _ = ∫⁻ θ in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), energyDensity U f (circleMap x r θ) :=
      periodic_lintegral_Ioc hper a (-Real.pi)
    _ = ∫⁻ θ in Ioc (-Real.pi) Real.pi, energyDensity U f (circleMap x r θ) := by
      congr 2
      ring_nf
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, energyDensity U f (circleMap x r θ) :=
      setLIntegral_congr Ioo_ae_eq_Ioc.symm
    _ = _ := by
      simp only [polar_eq_circleMap]

/-- Displacement along a circular arc of angular length at most `2π` staying inside the
domain is controlled by the full circular energy. -/
lemma ofReal_sq_dist_image_circle_le_energy {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (x : ℂ) {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b)
    (hb : b ≤ a + 2 * Real.pi) (hpath : MapsTo (circleMap x r) (Icc a b) U) :
    ENNReal.ofReal (dist (f (circleMap x r a)) (f (circleMap x r b)) ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r ^ 2 *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          energyDensity U f (x + Complex.polarCoord.symm (r, θ)) := by
  have hq : ContinuousOn (fun θ => ‖deriv f (circleMap x r θ)‖ ^ 2) (Icc a b) :=
    (((hf.deriv hU).continuousOn.comp (continuous_circleMap x r).continuousOn hpath).norm).pow 2
  have hqi : IntervalIntegrable (fun θ => ‖deriv f (circleMap x r θ)‖ ^ 2) volume a b :=
    hq.intervalIntegrable_of_Icc hab
  have henergy : ENNReal.ofReal (∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        energyDensity U f (x + Complex.polarCoord.symm (r, θ)) := by
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hqi.1 (Filter.Eventually.of_forall (fun θ => sq_nonneg _))]
    have heq : (∫⁻ θ in Ioc a b, ENNReal.ofReal (‖deriv f (circleMap x r θ)‖ ^ 2)) =
        ∫⁻ θ in Ioc a b, energyDensity U f (circleMap x r θ) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      dsimp only
      rw [energyDensity, indicator_of_mem (hpath (Ioc_subset_Icc_self hθ))]
    rw [heq]
    exact lintegral_energy_Ioc_le x r hb
  calc
    _ ≤ ENNReal.ofReal ((b - a) * r ^ 2 *
        ∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (sq_dist_image_circle_interval_le hU hf x hr hab hpath)
    _ = ENNReal.ofReal (b - a) * ENNReal.ofReal r ^ 2 *
        ENNReal.ofReal (∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg r)),
        ENNReal.ofReal_mul (sub_nonneg.mpr hab), ENNReal.ofReal_pow hr]
    _ ≤ _ := by
      gcongr
      linarith

/-- Every point of a circle of positive radius has an angle in any window `(β, β + 2π]`. -/
lemma exists_angle_mem_Ioc {x z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ sphere x r) (β : ℝ) :
    ∃ θ ∈ Ioc β (β + 2 * Real.pi), circleMap x r θ = z := by
  have hz' : z ∈ range (circleMap x r) := by
    rw [range_circleMap, abs_of_pos hr]
    exact hz
  obtain ⟨θ₀, rfl⟩ := hz'
  refine ⟨toIocMod Real.two_pi_pos β θ₀, toIocMod_mem_Ioc _ _ _, ?_⟩
  have h := self_sub_toIocMod Real.two_pi_pos β θ₀
  rw [show toIocMod Real.two_pi_pos β θ₀ = θ₀ - toIocDiv Real.two_pi_pos β θ₀ • (2 * Real.pi) by
    rw [← h]; ring]
  exact (periodic_circleMap x r).sub_zsmul_eq _

/-- A preconnected set on a circle, inside `U`, never leaves `U` along the arc between two of
its points, measured in a window starting at a point of the circle outside `U`. -/
lemma mapsTo_circleMap_Icc_of_isPreconnected {U P : Set ℂ} {x : ℂ} {r β θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hP : IsPreconnected P) (hPS : P ⊆ sphere x r) (hPU : P ⊆ U)
    (hβ : circleMap x r β ∉ U)
    (h₁ : θ₁ ∈ Ioo β (β + 2 * Real.pi)) (h₂ : θ₂ ∈ Ioo β (β + 2 * Real.pi)) (h12 : θ₁ ≤ θ₂)
    (hp₁ : circleMap x r θ₁ ∈ P) (hp₂ : circleMap x r θ₂ ∈ P) :
    MapsTo (circleMap x r) (Icc θ₁ θ₂) U := by
  intro t ht
  by_contra htU
  have hθ₁t : θ₁ < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact htU (hPU hp₁))
  have htθ₂ : t < θ₂ := lt_of_le_of_ne ht.2 (by rintro rfl; exact htU (hPU hp₂))
  have hβt : β < t := h₁.1.trans hθ₁t
  have htβ : t < β + 2 * Real.pi := htθ₂.trans h₂.2
  set z := circleMap x r β
  set w := circleMap x r t
  have hr0 : r ≠ 0 := hr.ne'
  have hzS : z ∈ sphere x r := circleMap_mem_sphere x hr.le β
  have hwS : w ∈ sphere x r := circleMap_mem_sphere x hr.le t
  have hzw : z ≠ w := by
    intro h
    have := eq_of_circleMap_eq hr0 (by rw [abs_lt]; constructor <;> linarith) h
    linarith
  obtain ⟨A, B, hA, hB, hAB, hunion, hsep⟩ :=
    Submission.Seed.TauCeti.exists_isPathConnected_union_eq_sphere_sdiff_pair x hzS hwS hzw
  -- the two open arcs of the window
  set A₁ := circleMap x r '' Ioo β t
  set A₂ := circleMap x r '' Ioo t (β + 2 * Real.pi)
  have hinj : ∀ a ∈ Icc β (β + 2 * Real.pi), ∀ b ∈ Icc β (β + 2 * Real.pi),
      circleMap x r a = circleMap x r b → a = b ∨ (a = β ∧ b = β + 2 * Real.pi) ∨
        (a = β + 2 * Real.pi ∧ b = β) := by
    intro a ha b hb hab
    by_cases h : |a - b| < 2 * Real.pi
    · exact Or.inl (eq_of_circleMap_eq hr0 h hab)
    · right
      rw [abs_lt, not_and_or, not_lt, not_lt] at h
      rcases h with h | h
      · left; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      · right; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hcirc_S : ∀ θ, circleMap x r θ ∈ sphere x r := fun θ => circleMap_mem_sphere x hr.le θ
  have hzβ2 : circleMap x r (β + 2 * Real.pi) = z := (periodic_circleMap x r) β
  have hA₁sub : A₁ ⊆ sphere x r \ {z, w} := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨hcirc_S θ, ?_⟩
    rintro (h | h)
    · rcases hinj θ ⟨hθ.1.le, by linarith [hθ.2]⟩ β ⟨le_rfl, by linarith⟩ h with h | h | h
      · linarith [hθ.1]
      · linarith [hθ.1, h.1]
      · linarith [hθ.2, h.1]
    · rcases hinj θ ⟨hθ.1.le, by linarith [hθ.2]⟩ t ⟨hβt.le, htβ.le⟩ h with h | h | h
      · linarith [hθ.2]
      · linarith [hθ.1, h.1]
      · linarith [hθ.2, h.1]
  have hA₂sub : A₂ ⊆ sphere x r \ {z, w} := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨hcirc_S θ, ?_⟩
    rintro (h | h)
    · rw [← hzβ2] at h
      rcases hinj θ ⟨by linarith [hθ.1], hθ.2.le⟩ (β + 2 * Real.pi) ⟨by linarith, le_rfl⟩ h with
        h | h | h
      · linarith [hθ.2]
      · linarith [hθ.1, h.1]
      · linarith [hθ.2, h.1]
    · rcases hinj θ ⟨by linarith [hθ.1], hθ.2.le⟩ t ⟨hβt.le, htβ.le⟩ h with h | h | h
      · linarith [hθ.1]
      · linarith [hθ.1, h.1]
      · linarith [hθ.2, h.1]
  have hcover : sphere x r \ {z, w} ⊆ A₁ ∪ A₂ := by
    rintro q ⟨hq, hqzw⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_angle_mem_Ioc hr hq β
    have hθz : θ ≠ β + 2 * Real.pi := by
      rintro rfl; exact hqzw (Or.inl hzβ2)
    have hθw : θ ≠ t := by rintro rfl; exact hqzw (Or.inr rfl)
    rcases lt_or_gt_of_ne hθw with h | h
    · exact Or.inl ⟨θ, ⟨hθ.1, h⟩, rfl⟩
    · exact Or.inr ⟨θ, ⟨h, lt_of_le_of_ne hθ.2 hθz⟩, rfl⟩
  have hA₁c : IsPreconnected A₁ := isPreconnected_Ioo.image _ (continuous_circleMap x r).continuousOn
  have hA₂c : IsPreconnected A₂ := isPreconnected_Ioo.image _ (continuous_circleMap x r).continuousOn
  have hPsub : P ⊆ sphere x r \ {z, w} := by
    intro q hq
    refine ⟨hPS hq, ?_⟩
    rintro (rfl | rfl)
    · exact hβ (hPU hq)
    · exact htU (hPU hq)
  have hq₁ : circleMap x r θ₁ ∈ A₁ := ⟨θ₁, ⟨h₁.1, hθ₁t⟩, rfl⟩
  have hq₂ : circleMap x r θ₂ ∈ A₂ := ⟨θ₂, ⟨htθ₂, h₂.2⟩, rfl⟩
  have hnotpc : ¬ IsPreconnected (sphere x r \ {z, w}) :=
    Submission.Seed.TauCeti.not_isPreconnected_sphere_sdiff_pair x hzS hwS hzw
  -- If both arcs were in one class, that class would be everything.
  have hdiff : ∀ C D : Set ℂ, IsPathConnected C → Disjoint C D → C ∪ D = sphere x r \ {z, w} →
      A₁ ⊆ C → A₂ ⊆ C → False := by
    intro C D hC hCD hCDu h1 h2
    apply hnotpc
    have hD : D = ∅ := by
      apply eq_empty_of_subset_empty
      intro q hq
      have hq' : q ∈ sphere x r \ {z, w} := hCDu ▸ Or.inr hq
      rcases hcover hq' with h | h
      · exact disjoint_left.mp hCD (h1 h) hq
      · exact disjoint_left.mp hCD (h2 h) hq
    rw [← hCDu, hD, union_empty]
    exact hC.isConnected.isPreconnected
  rcases hsep hA₁sub hA₁c with h1 | h1 <;> rcases hsep hA₂sub hA₂c with h2 | h2
  · exact hdiff A B hA hAB hunion h1 h2
  · rcases hsep hPsub hP with hPA | hPB
    · exact disjoint_left.mp hAB (hPA hp₂) (h2 hq₂)
    · exact disjoint_left.mp hAB (h1 hq₁) (hPB hp₁)
  · rcases hsep hPsub hP with hPA | hPB
    · exact disjoint_left.mp hAB (hPA hp₁) (h1 hq₁)
    · exact disjoint_left.mp hAB (h2 hq₂) (hPB hp₂)
  · exact hdiff B A hB hAB.symm (by rw [union_comm]; exact hunion) h1 h2

/-- On some arbitrarily small circle, every arc of angular length at most `2π` inside the
domain has image displacement less than `ε`. -/
lemma exists_circle_small_image_arcs {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hb : Bornology.IsBounded (f '' U)) (x : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ∀ a b : ℝ, a ≤ b → b ≤ a + 2 * Real.pi →
      MapsTo (circleMap x r) (Icc a b) U →
      dist (f (circleMap x r a)) (f (circleMap x r b)) < ε := by
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hbudget : 0 < ε ^ 2 / (2 * Real.pi) := div_pos (sq_pos_of_pos hε) hpi
  obtain ⟨r, hr, hsmall⟩ := exists_small_circle_deriv_energy hU hf hinj hb x hR hbudget
  refine ⟨r, hr, ?_⟩
  intro a b hab hb2 hpath
  have hdist := ofReal_sq_dist_image_circle_le_energy hU hf x hr.1.le hab hb2 hpath
  have hstrict : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r ^ 2 *
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        energyDensity U f (x + Complex.polarCoord.symm (r, θ))) < ENNReal.ofReal (ε ^ 2) := by
    calc
      _ = (ENNReal.ofReal r ^ 2 * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          energyDensity U f (x + Complex.polarCoord.symm (r, θ)))) *
          ENNReal.ofReal (2 * Real.pi) := by ac_rfl
      _ < ENNReal.ofReal (ε ^ 2 / (2 * Real.pi)) * ENNReal.ofReal (2 * Real.pi) :=
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hpi).ne' ENNReal.ofReal_ne_top hsmall
      _ = ENNReal.ofReal (ε ^ 2) := by
        rw [← ENNReal.ofReal_mul hbudget.le, div_mul_cancel₀ _ hpi.ne']
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp
    ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp (hdist.trans_lt hstrict))

/-- On a circle that is not contained in `U`, a preconnected subset of the circle lying in `U`
has image of diameter less than `ε` as soon as all arcs inside `U` do. -/
lemma dist_lt_of_isPreconnected_sphere {U P : Set ℂ} {f : ℂ → ℂ} {x : ℂ} {r ε : ℝ}
    (hr : 0 < r)
    (hsmall : ∀ a b : ℝ, a ≤ b → b ≤ a + 2 * Real.pi → MapsTo (circleMap x r) (Icc a b) U →
      dist (f (circleMap x r a)) (f (circleMap x r b)) < ε)
    (hP : IsPreconnected P) (hPS : P ⊆ sphere x r) (hPU : P ⊆ U) (hnot : ¬ sphere x r ⊆ U)
    {z w : ℂ} (hz : z ∈ P) (hw : w ∈ P) : dist (f z) (f w) < ε := by
  obtain ⟨q, hqS, hqU⟩ := not_subset.mp hnot
  obtain ⟨β, -, hβ⟩ := exists_angle_mem_Ioc hr hqS 0
  have hβU : circleMap x r β ∉ U := hβ ▸ hqU
  have hwin : ∀ p ∈ P, ∃ θ ∈ Ioo β (β + 2 * Real.pi), circleMap x r θ = p := by
    intro p hp
    obtain ⟨θ, hθ, rfl⟩ := exists_angle_mem_Ioc hr (hPS hp) β
    refine ⟨θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 ?_⟩, rfl⟩
    rintro rfl
    apply hβU
    rw [← (periodic_circleMap x r) β]
    exact hPU hp
  obtain ⟨θ₁, hθ₁, rfl⟩ := hwin z hz
  obtain ⟨θ₂, hθ₂, rfl⟩ := hwin w hw
  rcases le_total θ₁ θ₂ with h | h
  · exact hsmall θ₁ θ₂ h (by linarith [hθ₁.1, hθ₂.2])
      (mapsTo_circleMap_Icc_of_isPreconnected hr hP hPS hPU hβU hθ₁ hθ₂ h hz hw)
  · rw [dist_comm]
    exact hsmall θ₂ θ₁ h (by linarith [hθ₂.1, hθ₁.2])
      (mapsTo_circleMap_Icc_of_isPreconnected hr hP hPS hPU hβU hθ₂ hθ₁ h hw hz)

/-- **Length–area for pieces of a circle.** On some arbitrarily small circle about `x`, every
preconnected subset of the circle lying in `U` has image of diameter less than `ε`, provided the
circle is not contained in `U`. -/
lemma exists_radius_preconnected_small_image {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hb : Bornology.IsBounded (f '' U)) (x : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ∀ P ⊆ sphere x r ∩ U, IsPreconnected P → ¬ sphere x r ⊆ U →
      ∀ z ∈ P, ∀ w ∈ P, dist (f z) (f w) < ε := by
  obtain ⟨r, hr, hsmall⟩ := exists_circle_small_image_arcs hU hf hinj hb x hR hε
  refine ⟨r, hr, fun P hP hPc hnot z hz w hw => ?_⟩
  exact dist_lt_of_isPreconnected_sphere hr.1 hsmall hPc (fun p hp => (hP hp).1)
    (fun p hp => (hP hp).2) hnot hz hw

end Submission.Obl.jordan_biholomorph_uniform_continuity
