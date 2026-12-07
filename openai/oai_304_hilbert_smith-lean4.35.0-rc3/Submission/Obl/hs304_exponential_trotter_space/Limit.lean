import Submission.Obl.hs304_exponential_trotter_space.Speed

/-!
# The Trotter limit

Under the gauge hypotheses of the obligation, the gauge distance `l (x⁻¹ * y)` describes
the topology of `G`, its Cauchy sequences converge (local compactness), and the Trotter
approximants of two curves with a common speed bound converge, at a rate `K / n` which is
uniform for bounded times. The limit is jointly continuous in the two one-parameter
subgroups (compact-open topology) and the time.
-/

namespace Submission.Obl.hs304_exponential_trotter_space

set_option linter.unusedSectionVars false

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The hypotheses of the obligation, bundled. -/
structure GaugeHyp (l : GroupNorm G) (R C : ℝ) : Prop where
  cont : Continuous l
  small : ∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U
  R_pos : 0 < R
  one_le_C : 1 ≤ C
  escape : EscapeEstimate l R C
  comm : CommEstimate l R C

variable {l : GroupNorm G} {R C : ℝ}

theorem GaugeHyp.C_nonneg (h : GaugeHyp l R C) : 0 ≤ C := zero_le_one.trans h.one_le_C

theorem GaugeHyp.continuous_dist (h : GaugeHyp l R C) (g : G) :
    Continuous fun y : G => l (g⁻¹ * y) :=
  h.cont.comp (continuous_const.mul continuous_id)

theorem GaugeHyp.tendsto_gauge (h : GaugeHyp l R C) {α : Type*} {F : Filter α} {f : α → G}
    {g : G} (hf : Tendsto f F (𝓝 g)) : Tendsto (fun a => l (g⁻¹ * f a)) F (𝓝 0) := by
  have h1 : Tendsto (fun y => l (g⁻¹ * y)) (𝓝 g) (𝓝 (l (g⁻¹ * g))) :=
    (h.continuous_dist g).tendsto g
  rw [inv_mul_cancel, map_one_eq_zero] at h1
  exact h1.comp hf

theorem GaugeHyp.tendsto_of_gauge (h : GaugeHyp l R C) {α : Type*} {F : Filter α} {f : α → G}
    {g : G} (hf : Tendsto (fun a => l (g⁻¹ * f a)) F (𝓝 0)) : Tendsto f F (𝓝 g) := by
  rw [tendsto_def]
  intro U hU
  have hV : (fun y => g * y) ⁻¹' U ∈ 𝓝 (1 : G) := by
    have hc : Continuous fun y : G => g * y := continuous_const.mul continuous_id
    apply hc.continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨ε, hε, hsub⟩ := h.small _ hV
  have hev : ∀ᶠ a in F, l (g⁻¹ * f a) < ε := hf.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with a ha
  have := hsub ha
  simpa using this

theorem GaugeHyp.tendsto_iff (h : GaugeHyp l R C) {α : Type*} {F : Filter α} {f : α → G}
    {g : G} : Tendsto f F (𝓝 g) ↔ Tendsto (fun a => l (g⁻¹ * f a)) F (𝓝 0) :=
  ⟨h.tendsto_gauge, h.tendsto_of_gauge⟩

theorem GaugeHyp.exists_compact_ball [LocallyCompactSpace G] (h : GaugeHyp l R C) :
    ∃ ε : ℝ, 0 < ε ∧ IsCompact {x : G | l x ≤ ε} := by
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨ε, hε, hsub⟩ := h.small K hKmem
  refine ⟨ε / 2, by positivity, hK.of_isClosed_subset (isClosed_le h.cont continuous_const) ?_⟩
  intro x hx
  apply hsub
  change l x ≤ ε / 2 at hx
  change l x < ε
  linarith

/-- Cauchy sequences for the gauge distance. -/
def GaugeCauchy (l : GroupNorm G) (x : ℕ → G) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, l ((x m)⁻¹ * x n) < ε

theorem GaugeHyp.tendsto_of_cauchy_of_mapClusterPt (h : GaugeHyp l R C) {x : ℕ → G}
    (hx : GaugeCauchy l x) {g : G} (hg : MapClusterPt g atTop x) :
    Tendsto x atTop (𝓝 g) := by
  apply h.tendsto_of_gauge
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / 2) (by positivity)
  have hnb : ∀ᶠ y in 𝓝 g, l (g⁻¹ * y) < ε / 2 := by
    have := (h.continuous_dist g).tendsto g
    rw [inv_mul_cancel, map_one_eq_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hm, hmg⟩ := (frequently_atTop.mp (hg.frequently hnb)) N
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
  calc l (g⁻¹ * x n) ≤ l (g⁻¹ * x m) + l ((x m)⁻¹ * x n) := norm_triangle l _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmg (hN m hm n hn)
    _ = ε := by ring

/-- The gauge distance is complete. -/
theorem GaugeHyp.exists_tendsto_of_cauchy [LocallyCompactSpace G] (h : GaugeHyp l R C)
    {x : ℕ → G} (hx : GaugeCauchy l x) : ∃ g, Tendsto x atTop (𝓝 g) := by
  obtain ⟨ε, hε, hK⟩ := h.exists_compact_ball
  obtain ⟨N, hN⟩ := hx ε hε
  have hKc : IsCompact ((fun y => x N * y) '' {y : G | l y ≤ ε}) :=
    hK.image (continuous_const.mul continuous_id)
  have hfreq : ∃ᶠ n in atTop, x n ∈ (fun y => x N * y) '' {y : G | l y ≤ ε} := by
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨(x N)⁻¹ * x n, (hN N le_rfl n hn).le, by simp⟩
  obtain ⟨g, -, hg⟩ := hKc.exists_mapClusterPt_of_frequently hfreq
  exact ⟨g, h.tendsto_of_cauchy_of_mapClusterPt hx hg⟩

/-- A function which is uniformly approximated near `z₀` by functions continuous at `z₀` is
continuous at `z₀`. -/
theorem GaugeHyp.continuousAt_of_approx (h : GaugeHyp l R C) {Z : Type*} [TopologicalSpace Z]
    {F : Z → G} {T : ℕ → Z → G} {z₀ : Z} (hT : ∀ n, ContinuousAt (T n) z₀)
    (happrox : ∀ ε > 0, ∃ n, ∀ᶠ z in 𝓝 z₀, l ((T n z)⁻¹ * F z) < ε) : ContinuousAt F z₀ := by
  apply h.tendsto_of_gauge
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := happrox (ε / 3) (by positivity)
  have h0 : l ((T n z₀)⁻¹ * F z₀) < ε / 3 := hn.self_of_nhds
  have hc : ∀ᶠ z in 𝓝 z₀, l ((T n z₀)⁻¹ * T n z) < ε / 3 :=
    (h.tendsto_gauge (hT n)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hn, hc] with z hz hcz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
  calc l ((F z₀)⁻¹ * F z) ≤ l ((F z₀)⁻¹ * T n z₀) + l ((T n z₀)⁻¹ * F z) :=
        norm_triangle l _ _ _
    _ ≤ l ((F z₀)⁻¹ * T n z₀) + (l ((T n z₀)⁻¹ * T n z) + l ((T n z)⁻¹ * F z)) := by
        gcongr
        exact norm_triangle l _ _ _
    _ = l ((T n z₀)⁻¹ * F z₀) + (l ((T n z₀)⁻¹ * T n z) + l ((T n z)⁻¹ * F z)) := by
        rw [norm_symm l (F z₀)]
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring

/-- The Trotter limit of two curves. -/
noncomputable def trotterLim (φ ψ : ℝ → G) (t : ℝ) : G :=
  limUnder atTop (fun n : ℕ => trotter φ ψ t n)

/-- Convergence of the Trotter approximants, with a rate uniform for a common speed bound and
bounded times. -/
theorem GaugeHyp.trotter_rate [LocallyCompactSpace G] [T2Space G] (h : GaugeHyp l R C)
    (hA1 : TrotterCauchyStatement l) (L τ : ℝ) :
    ∃ K : ℝ, ∃ N₀ : ℕ, ∀ φ ψ : ℝ → G, OneParam φ → OneParam ψ →
      SpeedLE l φ L → SpeedLE l ψ L → ∀ t : ℝ, |t| ≤ τ →
        Tendsto (fun n : ℕ => trotter φ ψ t n) atTop (𝓝 (trotterLim φ ψ t)) ∧
        ∀ n : ℕ, N₀ ≤ n → 0 < n → l ((trotter φ ψ t n)⁻¹ * trotterLim φ ψ t) ≤ K / n := by
  obtain ⟨K, N₀, hK⟩ := hA1 L τ
  refine ⟨K, N₀, ?_⟩
  intro φ ψ hφ hψ hφL hψL t ht
  have hb := hK φ ψ hφ hψ hφL hψL t ht
  have hsmall : ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ N₀ ≤ N ∧ ∀ n ≥ N, K / n < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (|K| / ε)
    refine ⟨max N (max N₀ 1), by omega, by omega, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    have hn0 : (0 : ℝ) < n := by linarith
    rw [div_lt_iff₀ hn0]
    have h1 : |K| < ε * n := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    linarith [le_abs_self K]
  have hcauchy : GaugeCauchy l (fun n => trotter φ ψ t n) := by
    intro ε hε
    obtain ⟨N, hN0, hNN₀, hN⟩ := hsmall (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hb m n (hNN₀.trans hm) (hN0.trans_le hm) (hN0.trans_le hn)
    have h2 := hb n m (hNN₀.trans hn) (hN0.trans_le hn) (hN0.trans_le hm)
    calc l ((trotter φ ψ t m)⁻¹ * trotter φ ψ t n)
        ≤ l ((trotter φ ψ t m)⁻¹ * trotter φ ψ t (m * n)) +
          l ((trotter φ ψ t (m * n))⁻¹ * trotter φ ψ t n) := norm_triangle l _ _ _
      _ = l ((trotter φ ψ t m)⁻¹ * trotter φ ψ t (m * n)) +
          l ((trotter φ ψ t n)⁻¹ * trotter φ ψ t (n * m)) := by
          rw [norm_symm l (trotter φ ψ t (m * n)), Nat.mul_comm m n]
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt (hN m hm)) (h2.trans_lt (hN n hn))
      _ = ε := by ring
  obtain ⟨g, hg⟩ := h.exists_tendsto_of_cauchy hcauchy
  have hlim : trotterLim φ ψ t = g := hg.limUnder_eq
  refine ⟨hlim ▸ hg, fun n hn hn0 => ?_⟩
  rw [hlim]
  have hsub : Tendsto (fun m : ℕ => n * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hn0) tendsto_id
  have htend : Tendsto (fun m : ℕ => l ((trotter φ ψ t n)⁻¹ * trotter φ ψ t (n * m))) atTop
      (𝓝 (l ((trotter φ ψ t n)⁻¹ * g))) :=
    ((h.continuous_dist _).tendsto g).comp (hg.comp hsub)
  apply le_of_tendsto htend
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hb n m hn hn0 hm

theorem GaugeHyp.tendsto_trotter [LocallyCompactSpace G] [T2Space G] (h : GaugeHyp l R C)
    (hA1 : TrotterCauchyStatement l) {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ}
    (hφL : SpeedLE l φ L) (hψL : SpeedLE l ψ L) (t : ℝ) :
    Tendsto (fun n : ℕ => trotter φ ψ t n) atTop (𝓝 (trotterLim φ ψ t)) := by
  obtain ⟨K, N₀, hK⟩ := h.trotter_rate hA1 L |t|
  exact (hK φ ψ hφ hψ hφL hψL t le_rfl).1

/-- The curve of a continuous one-parameter subgroup. -/
def curve (p : ContinuousMonoidHom (Multiplicative ℝ) G) : ℝ → G :=
  fun t => p (Multiplicative.ofAdd t)

@[simp] theorem curve_apply (p : ContinuousMonoidHom (Multiplicative ℝ) G) (t : ℝ) :
    curve p t = p (Multiplicative.ofAdd t) := rfl

theorem curve_oneParam (p : ContinuousMonoidHom (Multiplicative ℝ) G) : OneParam (curve p) :=
  oneParam_hom p

theorem GaugeHyp.exists_speed (h : GaugeHyp l R C)
    (p : ContinuousMonoidHom (Multiplicative ℝ) G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ q in 𝓝 p, SpeedLE l (curve q) L :=
  exists_speed_nhds l h.cont h.R_pos h.C_nonneg h.escape p

theorem continuous_trotter (n : ℕ) :
    Continuous fun z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ =>
        trotter (curve z.1.1) (curve z.1.2) z.2 n := by
  unfold trotter curve
  have hs : Continuous fun z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ => Multiplicative.ofAdd (z.2 / n) :=
    continuous_ofAdd.comp (continuous_snd.div_const _)
  exact ((continuous_fst.fst.eval hs).mul (continuous_fst.snd.eval hs)).pow n

/-- Joint continuity of the Trotter limit in the two one-parameter subgroups and the time. -/
theorem GaugeHyp.continuous_trotterLim [LocallyCompactSpace G] [T2Space G] (h : GaugeHyp l R C)
    (hA1 : TrotterCauchyStatement l) :
    Continuous fun z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ =>
        trotterLim (curve z.1.1) (curve z.1.2) z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨v₀, w₀⟩, t₀⟩
  obtain ⟨L₁, hL₁, hv⟩ := h.exists_speed v₀
  obtain ⟨L₂, hL₂, hw⟩ := h.exists_speed w₀
  obtain ⟨K, N₀, hK⟩ := h.trotter_rate hA1 (max L₁ L₂) (|t₀| + 1)
  have hnv : ∀ᶠ z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ in 𝓝 ((v₀, w₀), t₀),
        SpeedLE l (curve z.1.1) (max L₁ L₂) :=
    ((continuous_fst.fst.tendsto ((v₀, w₀), t₀)).eventually hv).mono
      fun z hz => hz.mono (le_max_left _ _)
  have hnw : ∀ᶠ z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ in 𝓝 ((v₀, w₀), t₀),
        SpeedLE l (curve z.1.2) (max L₁ L₂) :=
    ((continuous_fst.snd.tendsto ((v₀, w₀), t₀)).eventually hw).mono
      fun z hz => hz.mono (le_max_right _ _)
  have hnt : ∀ᶠ z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ in 𝓝 ((v₀, w₀), t₀),
        |z.2| ≤ |t₀| + 1 := by
    have hc : Continuous fun z : (ContinuousMonoidHom (Multiplicative ℝ) G ×
      ContinuousMonoidHom (Multiplicative ℝ) G) × ℝ => |z.2| := continuous_snd.abs
    have := (hc.tendsto ((v₀, w₀), t₀)).eventually (gt_mem_nhds (lt_add_one |t₀|))
    exact this.mono fun z hz => hz.le
  apply h.continuousAt_of_approx (T := fun n z => trotter (curve z.1.1) (curve z.1.2) z.2 n)
  · intro n
    exact (continuous_trotter n).continuousAt
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (|K| / ε)
    set n := max N (max N₀ 1) with hn_def
    have hn0 : 0 < n := by omega
    have hnN₀ : N₀ ≤ n := by omega
    have hKn : K / n < ε := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
      have hn0' : (0 : ℝ) < n := by linarith
      rw [div_lt_iff₀ hn0']
      have h1 : |K| < ε * n := by
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      linarith [le_abs_self K]
    refine ⟨n, ?_⟩
    filter_upwards [hnv, hnw, hnt] with z h1 h2 h3
    exact ((hK _ _ (curve_oneParam _) (curve_oneParam _) h1 h2 z.2 h3).2 n hnN₀ hn0).trans_lt
      hKn

end Submission.Obl.hs304_exponential_trotter_space
