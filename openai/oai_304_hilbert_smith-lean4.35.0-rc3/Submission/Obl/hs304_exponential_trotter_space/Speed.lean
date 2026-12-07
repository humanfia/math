import Submission.Obl.hs304_exponential_trotter_space.Analytic

/-!
# Linear speed bounds for one-parameter subgroups

The escape estimate gives every one-parameter subgroup a linear speed bound
`l (φ t) ≤ L |t|`, and the bound is uniform on a compact-open neighbourhood.
-/

namespace Submission.Obl.hs304_exponential_trotter_space

variable {G : Type*} [Group G]

theorem OneParam.map_neg {φ : ℝ → G} (hφ : OneParam φ) (t : ℝ) : φ (-t) = (φ t)⁻¹ := by
  have h := hφ (-t) t
  rw [neg_add_cancel, hφ.map_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The escape estimate turns a bound on a time window into a linear speed bound. -/
theorem speed_of_window (l : GroupNorm G) {R C : ℝ} (hC : 0 ≤ C) (hesc : EscapeEstimate l R C)
    {φ : ℝ → G} (hφ : OneParam φ) {a S : ℝ} (ha : 0 < a) (hS : S < R)
    (hwin : ∀ u : ℝ, |u| ≤ a → l (φ u) ≤ S) : SpeedLE l φ (2 * C * S / a) := by
  have hsmall : ∀ s : ℝ, 0 < |s| → |s| ≤ a → l (φ s) ≤ 2 * C * S / a * |s| := by
    intro s hs0 hsa
    set n := ⌊a / |s|⌋₊ with hn
    have h1 : 1 ≤ a / |s| := (one_le_div hs0).mpr hsa
    have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.mpr h1
    have hna : (n : ℝ) * |s| ≤ a := by
      have := Nat.floor_le (div_nonneg ha.le hs0.le)
      calc (n : ℝ) * |s| ≤ a / |s| * |s| := by gcongr
        _ = a := div_mul_cancel₀ _ hs0.ne'
    have hpow : ∀ i : ℕ, i ≤ n → l (φ s ^ i) < R := by
      intro i hi
      rw [← hφ.map_nat_mul]
      refine lt_of_le_of_lt (hwin _ ?_) hS
      rw [abs_mul, Nat.abs_cast]
      calc (i : ℝ) * |s| ≤ n * |s| := by gcongr
        _ ≤ a := hna
    have he := hesc (φ s) n hpow
    have hφn : l (φ s ^ n) ≤ S := by
      rw [← hφ.map_nat_mul]
      apply hwin
      rw [abs_mul, Nat.abs_cast]
      exact hna
    have h2 : a / |s| < n + 1 := Nat.lt_floor_add_one _
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2 : a / |s| ≤ 2 * n := by linarith
    have key : (n : ℝ) * l (φ s) ≤ C * S := he.trans (mul_le_mul_of_nonneg_left hφn hC)
    have ha2 : a ≤ 2 * n * |s| := by rwa [div_le_iff₀ hs0] at hn2
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    calc l (φ s) * a ≤ l (φ s) * (2 * n * |s|) :=
          mul_le_mul_of_nonneg_left ha2 (apply_nonneg l _)
      _ = 2 * |s| * (n * l (φ s)) := by ring
      _ ≤ 2 * |s| * (C * S) := by gcongr
      _ = 2 * C * S * |s| := by ring
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hφ.map_zero]
  have ht0 : 0 < |t| := abs_pos.mpr ht
  set m := ⌈|t| / a⌉₊ with hm
  have hm1 : 0 < m := Nat.ceil_pos.mpr (div_pos ht0 ha)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set s := t / m with hs_def
  have hs : φ t = φ s ^ m := by
    rw [← hφ.map_nat_mul]
    congr 1
    rw [hs_def]
    field_simp
  have hsabs : |s| = |t| / m := by rw [hs_def, abs_div, Nat.abs_cast]
  have hs0 : 0 < |s| := by rw [hsabs]; positivity
  have hsa : |s| ≤ a := by
    rw [hsabs, div_le_iff₀ hmR]
    have := Nat.le_ceil (|t| / a)
    rw [div_le_iff₀ ha] at this
    linarith
  calc l (φ t) = l (φ s ^ m) := by rw [hs]
    _ ≤ m * l (φ s) := norm_pow_le l _ _
    _ ≤ m * (2 * C * S / a * |s|) := by gcongr; exact hsmall s hs0 hsa
    _ = 2 * C * S / a * |t| := by rw [hsabs]; field_simp

variable [TopologicalSpace G]

theorem oneParam_hom (p : ContinuousMonoidHom (Multiplicative ℝ) G) :
    OneParam (fun t => p (Multiplicative.ofAdd t)) := by
  intro s t
  simp only [ofAdd_add, map_mul]

/-- A linear speed bound holding uniformly on a compact-open neighbourhood. -/
theorem exists_speed_nhds (l : GroupNorm G) {R C : ℝ} (hl : Continuous l) (hR : 0 < R)
    (hC : 0 ≤ C) (hesc : EscapeEstimate l R C) (p₀ : ContinuousMonoidHom (Multiplicative ℝ) G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ p in nhds p₀, SpeedLE l (fun t => p (Multiplicative.ofAdd t)) L := by
  have hc : Continuous fun u : ℝ => l (p₀ (Multiplicative.ofAdd u)) :=
    hl.comp (p₀.continuous.comp continuous_ofAdd)
  have h0 : (fun u : ℝ => l (p₀ (Multiplicative.ofAdd u))) 0 < R / 2 := by
    simp only [ofAdd_zero, map_one, map_one_eq_zero]
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) 0 h0
  set a := δ / 2 with ha_def
  have ha : 0 < a := by positivity
  set K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (-a) a
  have hK : IsCompact K := isCompact_Icc.image continuous_ofAdd
  set U : Set G := {x | l x < R / 2}
  have hU : IsOpen U := isOpen_lt hl continuous_const
  have hmaps : Set.MapsTo p₀ K U := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    exact hball hu'
  have hev : ∀ᶠ p : ContinuousMonoidHom (Multiplicative ℝ) G in nhds p₀, Set.MapsTo p K U := by
    have h1 := ContinuousMap.eventually_mapsTo (f := p₀.toContinuousMap) hK hU hmaps
    exact (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous.continuousAt.eventually h1
  refine ⟨2 * C * (R / 2) / a, by positivity, ?_⟩
  filter_upwards [hev] with p hp
  apply speed_of_window l hC hesc (oneParam_hom p) ha (by linarith : R / 2 < R)
  intro u hu
  exact le_of_lt (hp ⟨u, abs_le.mp hu, rfl⟩)

end Submission.Obl.hs304_exponential_trotter_space
