/- Adapted from: here:o266
Authors and original obligation source: session x0947, commits155540be/ffefa430.
The independent-amplitude bound is x0944 commit46cfb215.
The asymptotic scalar/active/light/group argument is parameterized by
the plank input so this shared library imports no obligation module. -/
import Submission.Lib.K4ScalarProfileAmplitude.Bounds
import Submission.Lib.K4ScalarProfileAmplitude.ParameterSets
import Submission.Lib.K4ScalarProfileAmplitude.Scalar.Powers

/-! SCALAR CLUSTERING WITH AN INDEPENDENT FROSTMAN AMPLITUDE.

The accepted scalar clustering (o016) asks for ball caps `ν(ball r) ≤ N^η r^d` and a
(time, scalar) support of size `≤ N^η p^(-1-d)`, and returns a bin of mass `≥ p^d N^-ε`. Here the
caps are `ν(ball r) ≤ N^η Fp (r/p)^d` with an arbitrary amplitude `Fp > 0` (possibly a fixed power
either way), the support has size `≤ N^η p⁻¹ / Fp`, and the returned bin has mass `≥ Fp N^-ε`.
`Fp` cancels exactly against the support count: with `B = N^η Fp p^-d`, `|F| B ≤ N^η M` and
`|F| Fp N^-ε ≤ M p^d N^-ε` for `M = N^η p^(-1-d)`. So the accepted power budget
(`scalar_budget_upper`) applies unchanged. The mesh `p` may lie anywhere in
`[N^-cmax, N^-cmin]`.

- The explicit lifted-plank bound with a separate Frostman constant `B` is x0944's
  `Bounds.mass_bound` (46cfb215).
- `scalar_clustering_amp`: the asymptotic statement.
- `scalar_clustering_amp_active_bin`: the same in active units, `(ν × dt)(E ∩ bin) ≥ Fp N^-ε`.
- `light_scalar_bins_cleanup_amp` and `light_cells_cleanup_total_amp`: the light-prior-bin
  cleanup of `LightPriorBinCleanup` with amplitudes (light threshold `w Fp N^-ε`). -/

namespace Submission.Lib.K4ScalarProfileAmplitude

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace Clustering

open Submission.Lib.K4ScalarProfileAmplitude.Scalar
open ParameterSets

/- The asymptotic wrapper below follows the proof of the accepted theorem
   `Submission.k4_scalar_coefficient_clustering` (o016, session x0049, commit 0f4e1140, file
   Submission/Obl/k4_scalar_coefficient_clustering.lean), with the amplitude and the mesh range. -/
set_option maxHeartbeats 1600000 in
/-- **Scalar clustering with an independent Frostman amplitude `Fp` and a mesh `p` in
`[N^-cmax, N^-cmin]`.** -/
theorem scalar_clustering_amp (hinput : PlankInput) (d cmin cmax ε : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hcmin : 0 < cmin) (hcc : cmin ≤ cmax) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ p : ℝ, N ^ (-cmax) ≤ p → p ≤ N ^ (-cmin) →
      ∀ (α : Type) [MeasurableSpace α] (ν : Measure α) (a : α → EuclideanSpace ℝ (Fin 3))
        (E : Set (α × ℝ)) (F : Finset (ℤ × ℤ)) (Fp : ℝ), 0 < Fp →
      Measurable a → MeasurableSet E → E ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 →
      (∀ l, ‖a l‖ ≤ N ^ η) → ν Set.univ ≤ ENNReal.ofReal (N ^ η) →
      ENNReal.ofReal (N ^ (-η)) ≤ (ν.prod volume) E →
      (F.card : ℝ) ≤ N ^ η * p⁻¹ / Fp →
      (∀ l t, (l, t) ∈ E → (⌊t / p⌋, ⌊(a l 0 + t * a l 1 + t ^ 2 * a l 2) / p⌋) ∈ F) →
      (∀ (b : EuclideanSpace ℝ (Fin 3)) (r : ℝ), p ≤ r →
        ν {l | a l ∈ Metric.ball b r} ≤ ENNReal.ofReal (N ^ η * Fp * (r / p) ^ d)) →
      ∃ q : Fin 3 → ℤ, ENNReal.ofReal (Fp * N ^ (-ε)) ≤
        ν {l | (∀ j : Fin 3, ⌊a l j / p⌋ = q j) ∧
          ENNReal.ofReal (N ^ (-ε)) ≤ volume {t : ℝ | (l, t) ∈ E}} := by
  classical
  let s : ℝ := ε / 8
  let γ : ℝ := s * (1 - d)
  have hs : 0 < s := by dsimp [s]; positivity
  have hγ : 0 < γ := mul_pos hs (sub_pos.mpr hd1)
  have hγs : γ ≤ s := by dsimp [γ]; nlinarith [mul_nonneg hs.le hd0]
  have hcmax : 0 < cmax := lt_of_lt_of_le hcmin hcc
  let τ : ℝ := γ / (4 * (cmax + 2))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : (cmax + 2) * τ = γ / 4 := by dsimp [τ]; field_simp
  obtain ⟨ζ, hζ, C, hC, hplank⟩ := hinput τ hτ
  let η : ℝ := min 1 (min (ε / 12) (min (γ / 100) (cmin * ζ / 12)))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hηγ : η ≤ γ / 100 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hηζ : η ≤ cmin * ζ / 12 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have he₁ : 7 * η + (cmax + 2) * τ + s * (d - 1) < 0 := by
    have hg : s * (d - 1) = -γ := by dsimp [γ]; ring
    rw [hg, hτeq]
    linarith
  have he₂ : 6 * η + (cmax + 2) * τ + 3 * s - ε < 0 := by
    rw [hτeq]
    dsimp [s] at hs hγs ⊢
    linarith
  have hbud := negative_two_powers_eventually (C := 4000000000000 * C) he₁ he₂
  have hKevent : ∀ᶠ N : ℝ in Filter.atTop, 2 ≤ N ^ η :=
    (tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop 2)
  have hevent : ∀ᶠ N : ℝ in Filter.atTop, 8 ≤ N ∧ 2 ≤ N ^ η ∧
      4000000000000 * C * (N ^ (7 * η + (cmax + 2) * τ + s * (d - 1)) +
        N ^ (6 * η + (cmax + 2) * τ + 3 * s - ε)) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop (8 : ℝ), hKevent, hbud] with N hN hK hb
    exact ⟨hN, hK, hb⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨η, hη, max 8 N₁, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro N hN p hplo hphi α mα ν a E F Fp hFp ha hE hunit hB hν hinc hsize hF hcap
  have hN' : N₁ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hN8, hK, hbudget⟩ := hN₁ N hN'
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNgt1 : 1 < N := by linarith
  -- the mesh exponent
  have hp : 0 < p := (Real.rpow_pos_of_pos hNpos _).trans_le hplo
  obtain ⟨c, hclo, hchi, rfl⟩ : ∃ c : ℝ, cmin ≤ c ∧ c ≤ cmax ∧ N ^ (-c) = p := by
    refine ⟨-Real.logb N p, ?_, ?_, ?_⟩
    · have h := Real.logb_le_logb_of_le hNgt1 hp hphi
      rw [Real.logb_rpow hNpos hNgt1.ne'] at h
      linarith
    · have h := Real.logb_le_logb_of_le hNgt1 (Real.rpow_pos_of_pos hNpos _) hplo
      rw [Real.logb_rpow hNpos hNgt1.ne'] at h
      linarith
    · rw [neg_neg, Real.rpow_logb hNpos hNgt1.ne' hp]
  have hc : 0 < c := lt_of_lt_of_le hcmin hclo
  let K : ℝ := N ^ η
  let R : ℝ := 4 * K
  let H : ℝ := Fp * N ^ (-ε)
  let Λ : ℝ := N ^ s
  have hH : 0 < H := mul_pos hFp (Real.rpow_pos_of_pos hNpos _)
  have hΛ : 1 ≤ Λ := Real.one_le_rpow hN1 hs.le
  obtain ⟨D, hD, hlo, hhi, hhigh, hbase⟩ := discrete_scale hN8 hη.le hη1 hc
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hdense : (D : ℝ) ^ (1 - ζ) ≤ (D : ℝ) / K ^ 3 :=
    discrete_density hN1 hDpos hζ hbase (by nlinarith)
  have hlong : N ^ (-ε) ≤ 1 / K ^ 3 := long_label_threshold hN1 (by linarith)
  by_contra hno
  push_neg at hno
  have hbin : ∀ q : Fin 3 → ℤ,
      ν {l | coefficientCode (N ^ (-c)) (a l) = q ∧
        ENNReal.ofReal (1 / K ^ 3) ≤ volume {t : ℝ | (l, t) ∈ E}} ≤ ENNReal.ofReal H := by
    intro q
    have hsub : {l | coefficientCode (N ^ (-c)) (a l) = q ∧
        ENNReal.ofReal (1 / K ^ 3) ≤ volume {t : ℝ | (l, t) ∈ E}} ⊆
        {l | (∀ j : Fin 3, ⌊a l j / N ^ (-c)⌋ = q j) ∧
          ENNReal.ofReal (N ^ (-ε)) ≤ volume {t : ℝ | (l, t) ∈ E}} := by
      intro l hl
      exact ⟨fun j => congrFun hl.1 j, (ENNReal.ofReal_le_ofReal hlong).trans hl.2⟩
    exact (measure_mono hsub).trans (hno q).le
  have hinc' : ENNReal.ofReal (1 / K) ≤ (ν.prod volume) E := by
    simpa only [K, one_div, ← Real.rpow_neg hNpos.le] using hinc
  -- the Frostman constant
  set P : ℝ := N ^ (-c) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hNpos _
  let B : ℝ := K * Fp * P ^ (-d)
  have hB0 : 0 < B := by positivity
  have hcap' : ∀ b r, P ≤ r → ν {l | a l ∈ Metric.ball b r} ≤ ENNReal.ofReal (B * r ^ d) := by
    intro b r hr
    refine (hcap b r hr).trans (le_of_eq ?_)
    congr 1
    dsimp only [B, K]
    rw [Real.div_rpow (hP.le.trans hr) hP.le, Real.rpow_neg hP.le]
    field_simp
  have hb := Bounds.mass_bound hplank hC hd1 hP hK
    (show 3 * K ≤ R by dsimp [R]; linarith) hB0 hH.le hΛ hD hlo hhi hdense ν ha E hE hunit hB hν
    hinc' F hF hcap' hbin
  -- the amplitude cancels against the support count
  let M : ℝ := N ^ η * P ^ (-1 - d)
  have hi1 : P ^ (-1 - d) = P⁻¹ * P ^ (-d) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, Real.rpow_neg_one]
  have hi2 : P ^ (-1 - d) * P ^ d = P⁻¹ := by
    rw [← Real.rpow_add hP, show -1 - d + d = -1 by ring, Real.rpow_neg_one]
  have hi3 : N ^ (-c * d - ε) = P ^ d * N ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_mul hNpos.le]
  have hfFp : (F.card : ℝ) * Fp ≤ N ^ η * P⁻¹ := (le_div_iff₀ hFp).mp hsize
  have hf0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hX0 : 0 ≤ (P * Λ) ^ (d - 1) := Real.rpow_nonneg (by positivity) _
  have hfB : (F.card : ℝ) * B ≤ K * M := by
    have h1 : (F.card : ℝ) * B = ((F.card : ℝ) * Fp) * (K * P ^ (-d)) := by
      dsimp only [B]; ring
    have h2 : K * M = (N ^ η * P⁻¹) * (K * P ^ (-d)) := by
      dsimp only [M, K]; rw [hi1]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hfFp (by positivity)
  have hfH : (F.card : ℝ) * H ≤ M * N ^ (-c * d - ε) := by
    have h1 : (F.card : ℝ) * H = ((F.card : ℝ) * Fp) * N ^ (-ε) := by
      dsimp only [H]; ring
    have h2 : M * N ^ (-c * d - ε) = (N ^ η * P⁻¹) * N ^ (-ε) := by
      dsimp only [M]; rw [hi3, ← hi2]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hfFp (by positivity)
  have hZ : (F.card : ℝ) * (B * (P * Λ) ^ (d - 1) + Λ ^ 3 * H / P) ≤
      M * (N ^ η * (N ^ (-c) * N ^ s) ^ (d - 1) + (N ^ s) ^ 3 * N ^ (-c * d - ε) / N ^ (-c)) := by
    have h1 : (F.card : ℝ) * (B * (P * Λ) ^ (d - 1) + Λ ^ 3 * H / P) =
        ((F.card : ℝ) * B) * (P * Λ) ^ (d - 1) + Λ ^ 3 * ((F.card : ℝ) * H) / P := by ring
    have h2 : M * (N ^ η * (N ^ (-c) * N ^ s) ^ (d - 1) +
        (N ^ s) ^ 3 * N ^ (-c * d - ε) / N ^ (-c)) =
        (K * M) * (P * Λ) ^ (d - 1) + Λ ^ 3 * (M * N ^ (-c * d - ε)) / P := by
      dsimp only [K, Λ]; rw [← hPdef]; ring
    rw [h1, h2]
    have hΛ3 : 0 ≤ Λ ^ 3 := by positivity
    gcongr
  have hY0 : 0 ≤ 500000000000 * C * R ^ 3 / (D : ℝ) ^ 2 * (D : ℝ) ^ τ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hu := scalar_budget_upper hNpos hDpos C η c s τ d ε hC.le hτ.le hM0 hlo hhigh
    (by dsimp only [M]; rw [← hPdef])
  have hchain : 1 / (2 * K ^ 4) ≤ 500000000000 * C * (4 * N ^ η) ^ 3 / (D : ℝ) ^ 2 *
      (D : ℝ) ^ τ * M * (N ^ η * (N ^ (-c) * N ^ s) ^ (d - 1) +
        (N ^ s) ^ 3 * N ^ (-c * d - ε) / N ^ (-c)) := by
    calc 1 / (2 * K ^ 4) ≤ _ := hb
      _ = (500000000000 * C * R ^ 3 / (D : ℝ) ^ 2 * (D : ℝ) ^ τ) *
          ((F.card : ℝ) * (B * (P * Λ) ^ (d - 1) + Λ ^ 3 * H / P)) := by ring
      _ ≤ (500000000000 * C * R ^ 3 / (D : ℝ) ^ 2 * (D : ℝ) ^ τ) *
          (M * (N ^ η * (N ^ (-c) * N ^ s) ^ (d - 1) +
            (N ^ s) ^ 3 * N ^ (-c * d - ε) / N ^ (-c))) := mul_le_mul_of_nonneg_left hZ hY0
      _ = _ := by dsimp only [R, K]; ring
  have hK4 : 0 < 2 * K ^ 4 := by positivity
  have hone : 1 ≤ 4000000000000 * C *
      (N ^ (7 * η + (c + 2) * τ + s * (d - 1)) + N ^ (6 * η + (c + 2) * τ + 3 * s - ε)) := by
    have hm := mul_le_mul_of_nonneg_left hchain hK4.le
    rw [mul_one_div_cancel hK4.ne'] at hm
    exact hm.trans (by simpa only [K] using hu)
  have hmono₁ : N ^ (7 * η + (c + 2) * τ + s * (d - 1)) ≤
      N ^ (7 * η + (cmax + 2) * τ + s * (d - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hmono₂ : N ^ (6 * η + (c + 2) * τ + 3 * s - ε) ≤
      N ^ (6 * η + (cmax + 2) * τ + 3 * s - ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hle : 4000000000000 * C *
      (N ^ (7 * η + (c + 2) * τ + s * (d - 1)) + N ^ (6 * η + (c + 2) * τ + 3 * s - ε)) ≤
      4000000000000 * C * (N ^ (7 * η + (cmax + 2) * τ + s * (d - 1)) +
        N ^ (6 * η + (cmax + 2) * τ + 3 * s - ε)) := by
    gcongr
  linarith

/-- **Active-bin form.** Under the hypotheses of `scalar_clustering_amp`, some scalar `p`-bin
carries active mass `(ν × dt)(E ∩ bin) ≥ Fp N^-ε`. -/
theorem scalar_clustering_amp_active_bin (hinput : PlankInput) (d cmin cmax ε : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hcmin : 0 < cmin) (hcc : cmin ≤ cmax) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ p : ℝ, N ^ (-cmax) ≤ p → p ≤ N ^ (-cmin) →
      ∀ (α : Type) [MeasurableSpace α] (ν : Measure α) (a : α → EuclideanSpace ℝ (Fin 3))
        (E : Set (α × ℝ)) (F : Finset (ℤ × ℤ)) (Fp : ℝ), 0 < Fp →
      Measurable a → MeasurableSet E → E ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 →
      (∀ l, ‖a l‖ ≤ N ^ η) → ν Set.univ ≤ ENNReal.ofReal (N ^ η) →
      ENNReal.ofReal (N ^ (-η)) ≤ (ν.prod volume) E →
      (F.card : ℝ) ≤ N ^ η * p⁻¹ / Fp →
      (∀ l t, (l, t) ∈ E → (⌊t / p⌋, ⌊(a l 0 + t * a l 1 + t ^ 2 * a l 2) / p⌋) ∈ F) →
      (∀ (b : EuclideanSpace ℝ (Fin 3)) (r : ℝ), p ≤ r →
        ν {l | a l ∈ Metric.ball b r} ≤ ENNReal.ofReal (N ^ η * Fp * (r / p) ^ d)) →
      ∃ q : Fin 3 → ℤ, ENNReal.ofReal (Fp * N ^ (-ε)) ≤
        (ν.prod volume) (E ∩ ({l | ∀ j : Fin 3, ⌊a l j / p⌋ = q j} ×ˢ Set.univ)) := by
  obtain ⟨η, hη, N₀, hN₀, hcl⟩ := scalar_clustering_amp hinput d cmin cmax (ε / 2) hd0 hd1 hcmin hcc
    (by positivity)
  refine ⟨η, hη, N₀, hN₀, ?_⟩
  intro N hN p hplo hphi α _ ν a E F Fp hFp ha hE hunit hnorm hν hmass hcard hsupport hcap
  have hNpos : 0 < N := by linarith
  obtain ⟨q, hq⟩ := hcl N hN p hplo hphi α ν a E F Fp hFp ha hE hunit hnorm hν hmass hcard
    hsupport hcap
  have hp : 0 < p := (Real.rpow_pos_of_pos hNpos _).trans_le hplo
  have hS : MeasurableSet {l : α | ∀ j : Fin 3, ⌊a l j / p⌋ = q j} := by
    have hm : Measurable (scalarBin a p) := measurable_scalarBin ha p
    have h := hm (measurableSet_singleton q)
    convert h using 1
    ext l
    show (∀ j : Fin 3, ⌊a l j / p⌋ = q j) ↔ scalarBin a p l = q
    rw [funext_iff]
    rfl
  have hprod := ParameterSets.product_mass_ge_long_prior_floor
    ν E hE _ hS (ENNReal.ofReal (N ^ (-(ε / 2)))) (ENNReal.ofReal (Fp * N ^ (-(ε / 2)))) hq
  refine ⟨q, ?_⟩
  refine le_of_eq_of_le ?_ hprod
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _)]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add hNpos]
  congr 2
  ring


/-- **Light-prior-bin cleanup in one group, with an amplitude.** With weight `w`, amplitude
`Fp > 0` and mesh `p ∈ [N^-cmax, N^-cmin]`: if `ν ≤ θ`, `θ univ ≤ w N^η`, the scalar ball caps
`θ ≤ w N^η Fp (r/p)^d` hold for `r ≥ p`, the scalar coefficients are `≤ N^η`, and the unit-time
active set has (time, scalar) support of size `≤ N^η p⁻¹ / Fp`, then the active mass of `E` over
the scalar `p`-bins of prior mass `< w Fp N^-ε` is `< w N^-η`. -/
theorem light_scalar_bins_cleanup_amp (hinput : PlankInput) (d cmin cmax ε : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hcmin : 0 < cmin) (hcc : cmin ≤ cmax) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ p : ℝ, N ^ (-cmax) ≤ p → p ≤ N ^ (-cmin) →
      ∀ (X : Type) [MeasurableSpace X] (θ ν : Measure X) (s : X → EuclideanSpace ℝ (Fin 3))
        (E : Set (X × ℝ)) (F : Finset (ℤ × ℤ)) (w : ℝ≥0∞) (Fp : ℝ),
      w ≠ 0 → w ≠ ∞ → 0 < Fp → Measurable s → MeasurableSet E →
      E ⊆ univ ×ˢ Icc (0 : ℝ) 1 → ν ≤ θ → (∀ l, ‖s l‖ ≤ N ^ η) →
      θ univ ≤ w * ENNReal.ofReal (N ^ η) →
      (F.card : ℝ) ≤ N ^ η * p⁻¹ / Fp →
      (∀ l t, (l, t) ∈ E → (⌊t / p⌋, ⌊(s l 0 + t * s l 1 + t ^ 2 * s l 2) / p⌋) ∈ F) →
      (∀ (b : EuclideanSpace ℝ (Fin 3)) (r : ℝ), p ≤ r →
        θ {l | s l ∈ Metric.ball b r} ≤ w * ENNReal.ofReal (N ^ η * Fp * (r / p) ^ d)) →
      (ν.prod volume) (E ∩ (lightScalarSet θ s p (w * ENNReal.ofReal (Fp * N ^ (-ε))) ×ˢ univ)) <
        w * ENNReal.ofReal (N ^ (-η)) := by
  obtain ⟨η, hη, N₀, hN₀, hcl⟩ :=
    scalar_clustering_amp_active_bin hinput d cmin cmax ε hd0 hd1 hcmin hcc hε
  refine ⟨η, hη, N₀, hN₀, ?_⟩
  intro N hN p hplo hphi X _ θ ν s E F w Fp hw0 hwt hFp hs hE hunit hνθ hnorm htot hcard hsupp
    hball
  have hNpos : 0 < N := by linarith
  set thr : ℝ≥0∞ := w * ENNReal.ofReal (Fp * N ^ (-ε)) with hthr
  set Lt : Set X := lightScalarSet θ s p thr with hLtdef
  have hLt : MeasurableSet Lt := measurableSet_lightScalarSet θ hs p thr
  set E' : Set (X × ℝ) := E ∩ (Lt ×ˢ univ) with hE'def
  have hE' : MeasurableSet E' := hE.inter (hLt.prod MeasurableSet.univ)
  by_contra hbig
  have hbig' : w * ENNReal.ofReal (N ^ (-η)) ≤ (ν.prod volume) E' := not_lt.mp hbig
  have hcancel (z : ℝ≥0∞) : w⁻¹ * (w * z) = z := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hw0 hwt, one_mul]
  let ν' : Measure X := w⁻¹ • ν
  have hν'apply (A : Set X) : ν' A = w⁻¹ * ν A := rfl
  have htot' : ν' univ ≤ ENNReal.ofReal (N ^ η) := by
    rw [hν'apply]
    calc w⁻¹ * ν univ ≤ w⁻¹ * (w * ENNReal.ofReal (N ^ η)) :=
          mul_le_mul' le_rfl ((hνθ univ).trans htot)
      _ = _ := hcancel _
  have hball' (b : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : p ≤ r) :
      ν' {l | s l ∈ Metric.ball b r} ≤ ENNReal.ofReal (N ^ η * Fp * (r / p) ^ d) := by
    rw [hν'apply]
    calc w⁻¹ * ν {l | s l ∈ Metric.ball b r}
        ≤ w⁻¹ * (w * ENNReal.ofReal (N ^ η * Fp * (r / p) ^ d)) :=
          mul_le_mul' le_rfl ((hνθ _).trans (hball b r hr))
      _ = _ := hcancel _
  have hmass' : ENNReal.ofReal (N ^ (-η)) ≤ (ν'.prod volume) E' := by
    have h1 : (ν'.prod volume) E' = w⁻¹ * (ν.prod volume) E' := by
      simp only [ν', Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul]
    rw [h1]
    calc ENNReal.ofReal (N ^ (-η)) = w⁻¹ * (w * ENNReal.ofReal (N ^ (-η))) := (hcancel _).symm
      _ ≤ w⁻¹ * (ν.prod volume) E' := mul_le_mul' le_rfl hbig'
  have hunit' : E' ⊆ univ ×ˢ Icc (0 : ℝ) 1 := fun z hz => hunit hz.1
  have hsupp' : ∀ l t, (l, t) ∈ E' →
      (⌊t / p⌋, ⌊(s l 0 + t * s l 1 + t ^ 2 * s l 2) / p⌋) ∈ F :=
    fun l t h => hsupp l t h.1
  obtain ⟨q, hq⟩ := hcl N hN p hplo hphi X ν' s E' F Fp hFp hs hE' hunit' hnorm htot' hmass'
    hcard hsupp' hball'
  have hBeq : {l : X | ∀ j : Fin 3, ⌊s l j / p⌋ = q j} = {l | scalarBin s p l = q} := by
    ext l
    show (∀ j : Fin 3, ⌊s l j / p⌋ = q j) ↔ scalarBin s p l = q
    rw [funext_iff]
    rfl
  rw [hBeq] at hq
  have hpos : (ν'.prod volume) (E' ∩ ({l | scalarBin s p l = q} ×ˢ univ)) ≠ 0 := by
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal (Fp * N ^ (-ε)) :=
      ENNReal.ofReal_pos.mpr (mul_pos hFp (Real.rpow_pos_of_pos hNpos _))
    exact (h0.trans_le hq).ne'
  obtain ⟨⟨l, t⟩, hlt⟩ := nonempty_of_measure_ne_zero hpos
  have hlq : scalarBin s p l = q := hlt.2.1
  have hlight : θ {l' | scalarBin s p l' = q} < thr := by
    have hl : θ {l' | scalarBin s p l' = scalarBin s p l} < thr := hlt.1.2.1
    rwa [hlq] at hl
  have hle : (ν'.prod volume) (E' ∩ ({l | scalarBin s p l = q} ×ˢ univ)) ≤
      ν' {l | scalarBin s p l = q} := by
    calc (ν'.prod volume) (E' ∩ ({l | scalarBin s p l = q} ×ˢ univ))
        ≤ (ν'.prod volume) ({l | scalarBin s p l = q} ×ˢ Icc (0 : ℝ) 1) :=
          measure_mono fun z hz => ⟨hz.2.1, (hunit hz.1.1).2⟩
      _ = ν' {l | scalarBin s p l = q} * volume (Icc (0 : ℝ) 1) := Measure.prod_prod _ _
      _ = ν' {l | scalarBin s p l = q} := by
          rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hBlt : ν' {l | scalarBin s p l = q} < ENNReal.ofReal (Fp * N ^ (-ε)) := by
    rw [hν'apply]
    calc w⁻¹ * ν {l' | scalarBin s p l' = q} ≤ w⁻¹ * θ {l' | scalarBin s p l' = q} :=
          mul_le_mul' le_rfl (hνθ _)
      _ < w⁻¹ * thr :=
          ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hwt) (ENNReal.inv_ne_top.mpr hw0)
            hlight
      _ = _ := hcancel _
  exact absurd (hq.trans hle) (not_le.mpr hBlt)

/-- **Light-prior-bin cleanup with amplitudes, summed over the affine groups.** Per group `g`
the weight `w g` and the amplitude `Fp g > 0` are arbitrary; the light cells are the (group,
scalar `p`-bin) cells of prior mass `< w g Fp g N^-ε`. The active mass over them is at most
`N^-η Σ_{g ∈ S} w g`. -/
theorem light_cells_cleanup_total_amp (hinput : PlankInput) (d cmin cmax ε : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hcmin : 0 < cmin) (hcc : cmin ≤ cmax) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ p : ℝ, N ^ (-cmax) ≤ p → p ≤ N ^ (-cmin) →
      ∀ (X : Type) [MeasurableSpace X] (θ ν : Measure X) (s : X → EuclideanSpace ℝ (Fin 3))
        (E : Set (X × ℝ)) {G : Type*} (grp : X → G) (S : Finset G) (w : G → ℝ≥0∞)
        (Fp : G → ℝ) (F : G → Finset (ℤ × ℤ)),
      Measurable s → MeasurableSet E → E ⊆ univ ×ˢ Icc (0 : ℝ) 1 →
      (∀ g, MeasurableSet {l | grp l = g}) → ν ≤ θ → (∀ l, ‖s l‖ ≤ N ^ η) →
      ν {l | grp l ∉ S} = 0 → (∀ g ∈ S, 0 < Fp g) →
      (∀ g ∈ S, θ {l | grp l = g} ≤ w g * ENNReal.ofReal (N ^ η)) →
      (∀ g ∈ S, ((F g).card : ℝ) ≤ N ^ η * p⁻¹ / Fp g) →
      (∀ g ∈ S, ∀ l t, (l, t) ∈ E → grp l = g →
        (⌊t / p⌋, ⌊(s l 0 + t * s l 1 + t ^ 2 * s l 2) / p⌋) ∈ F g) →
      (∀ g ∈ S, ∀ (b : EuclideanSpace ℝ (Fin 3)) (r : ℝ), p ≤ r →
        θ {l | grp l = g ∧ s l ∈ Metric.ball b r} ≤
          w g * ENNReal.ofReal (N ^ η * Fp g * (r / p) ^ d)) →
      (ν.prod volume) (E ∩ (lightCellSet θ grp s p
          (fun g => w g * ENNReal.ofReal (Fp g * N ^ (-ε))) ×ˢ univ)) ≤
        (∑ g ∈ S, w g) * ENNReal.ofReal (N ^ (-η)) := by
  obtain ⟨η, hη, N₀, hN₀, hker⟩ := light_scalar_bins_cleanup_amp hinput d cmin cmax ε hd0 hd1 hcmin hcc hε
  refine ⟨η, hη, N₀, hN₀, ?_⟩
  intro N hN p hplo hphi X _ θ ν s E G grp S w Fp F hs hE hunit hgrp hνθ hnorm hS hFp htot hcard
    hsupp hball
  have hNpos : 0 < N := by linarith
  set thr : G → ℝ≥0∞ := fun g => w g * ENNReal.ofReal (Fp g * N ^ (-ε)) with hthr
  let part : G → Set (X × ℝ) := fun g =>
    E ∩ (({l | grp l = g} ∩ lightScalarSet (θ.restrict {l | grp l = g}) s p (thr g)) ×ˢ univ)
  have hgroup : ∀ g ∈ S, (ν.prod volume) (part g) ≤ w g * ENNReal.ofReal (N ^ (-η)) := by
    intro g hg
    by_cases hwt : w g = ∞
    · rw [hwt, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hNpos _)).ne']
      exact le_top
    by_cases hw0 : w g = 0
    · have hθ0 : θ {l | grp l = g} = 0 :=
        le_antisymm ((htot g hg).trans (by rw [hw0, zero_mul])) zero_le
      have hν0 : ν {l | grp l = g} = 0 := le_antisymm ((hνθ _).trans hθ0.le) zero_le
      calc (ν.prod volume) (part g) ≤ (ν.prod volume) ({l | grp l = g} ×ˢ univ) :=
            measure_mono fun z hz => ⟨hz.2.1.1, trivial⟩
        _ = 0 := by rw [Measure.prod_prod, hν0, zero_mul]
        _ ≤ _ := zero_le
    have hk := hker N hN p hplo hphi X (θ.restrict {l | grp l = g}) (ν.restrict {l | grp l = g}) s
      (E ∩ ({l | grp l = g} ×ˢ univ)) (F g) (w g) (Fp g) hw0 hwt (hFp g hg) hs
      (hE.inter ((hgrp g).prod MeasurableSet.univ)) (fun z hz => hunit hz.1)
      (Measure.restrict_mono subset_rfl hνθ) hnorm
      (by rw [Measure.restrict_apply_univ]; exact htot g hg) (hcard g hg)
      (fun l t h => hsupp g hg l t h.1 h.2.1)
      (fun b r hr => by
        rw [Measure.restrict_apply
          (show MeasurableSet {l | s l ∈ Metric.ball b r} from hs measurableSet_ball)]
        have hset : {l | s l ∈ Metric.ball b r} ∩ {l | grp l = g} =
            {l | grp l = g ∧ s l ∈ Metric.ball b r} := by
          ext l
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
        rw [hset]
        exact hball g hg b r hr)
    have hLg : MeasurableSet (lightScalarSet (θ.restrict {l | grp l = g}) s p (thr g)) :=
      measurableSet_lightScalarSet _ hs p _
    have hset : part g = E ∩ ({l | grp l = g} ×ˢ univ) ∩
        (lightScalarSet (θ.restrict {l | grp l = g}) s p (thr g) ×ˢ univ) := by
      ext z
      simp only [part, mem_inter_iff, mem_prod, mem_univ, and_true]
      tauto
    have hmeas : MeasurableSet (E ∩ ({l | grp l = g} ×ˢ univ) ∩
        (lightScalarSet (θ.restrict {l | grp l = g}) s p (thr g) ×ˢ univ)) :=
      (hE.inter ((hgrp g).prod MeasurableSet.univ)).inter (hLg.prod MeasurableSet.univ)
    rw [hset, ← prod_restrict_apply_of_subset ν (hgrp g) hmeas fun z hz => hz.1.2]
    exact hk.le
  have hcover : E ∩ (lightCellSet θ grp s p thr ×ˢ univ) ⊆
      (⋃ g ∈ S, part g) ∪ ({l | grp l ∉ S} ×ˢ univ) := by
    rintro ⟨l, t⟩ ⟨hlE, hlL, -⟩
    by_cases hgS : grp l ∈ S
    · left
      refine mem_iUnion₂.mpr ⟨grp l, hgS, hlE, ⟨rfl, ?_⟩, trivial⟩
      show (θ.restrict {l' | grp l' = grp l}) {l' | scalarBin s p l' = scalarBin s p l} <
        thr (grp l)
      rw [Measure.restrict_apply (measurableSet_scalarBin_eq hs p _)]
      have hset : {l' | scalarBin s p l' = scalarBin s p l} ∩ {l' | grp l' = grp l} =
          {l' | grp l' = grp l ∧ scalarBin s p l' = scalarBin s p l} := by
        ext l'
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
      rw [hset]
      exact hlL
    · right
      exact ⟨hgS, trivial⟩
  calc (ν.prod volume) (E ∩ (lightCellSet θ grp s p thr ×ˢ univ))
      ≤ (ν.prod volume) ((⋃ g ∈ S, part g) ∪ ({l | grp l ∉ S} ×ˢ univ)) := measure_mono hcover
    _ ≤ (ν.prod volume) (⋃ g ∈ S, part g) + (ν.prod volume) ({l | grp l ∉ S} ×ˢ univ) :=
        measure_union_le _ _
    _ ≤ (∑ g ∈ S, (ν.prod volume) (part g)) + 0 := by
        gcongr
        · exact measure_biUnion_finset_le S part
        · rw [Measure.prod_prod, hS, zero_mul]
    _ ≤ (∑ g ∈ S, w g * ENNReal.ofReal (N ^ (-η))) + 0 := by
        gcongr with g hg
        exact hgroup g hg
    _ = (∑ g ∈ S, w g) * ENNReal.ofReal (N ^ (-η)) := by rw [add_zero, Finset.sum_mul]

end Clustering

end

end Submission.Lib.K4ScalarProfileAmplitude
