import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.FrameCaps

set_option maxHeartbeats 1000000

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set

noncomputable section

/-- A real interval of radius one mesh step meets the three neighboring
integer bins around its center bin. -/
theorem floor_mem_three {x y a : ℝ} (ha : 0 < a) (hxy : |x - y| ≤ a) :
    ⌊x / a⌋ ∈ Finset.Icc (⌊y / a⌋ - 1) (⌊y / a⌋ + 1) := by
  have hlo : y - a ≤ x := by linarith [(abs_le.mp hxy).1]
  have hhi : x ≤ y + a := by linarith [(abs_le.mp hxy).2]
  have hl := Int.floor_mono (div_le_div_of_nonneg_right hlo ha.le)
  have hh := Int.floor_mono (div_le_div_of_nonneg_right hhi ha.le)
  have he₁ : (y - a) / a = y / a - 1 := by field_simp
  have he₂ : (y + a) / a = y / a + 1 := by field_simp
  rw [he₁, Int.floor_sub_one] at hl
  rw [he₂, Int.floor_add_one] at hh
  exact Finset.mem_Icc.mpr ⟨hl, hh⟩

/-- Three coordinates with diameter at most their mesh widths have a cover
by at most 27 grid states, without a bound on their absolute positions. -/
theorem exists_three_coordinate_options {Ω : Type*} (E : Set Ω)
    (value : Ω → Fin 3 → ℝ) (scale : Fin 3 → ℝ)
    (hscale : ∀ i, 0 < scale i)
    (hdiam : ∀ p ∈ E, ∀ p' ∈ E, ∀ i, |value p i - value p' i| ≤ scale i) :
    ∃ options : Finset (Fin 3 → ℤ), options.card ≤ 27 ∧
      ∀ p ∈ E, (fun i => ⌊value p i / scale i⌋) ∈ options := by
  classical
  by_cases hE : E.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hE
    let bins (i : Fin 3) := Finset.Icc (⌊value p₀ i / scale i⌋ - 1)
      (⌊value p₀ i / scale i⌋ + 1)
    let options := Fintype.piFinset bins
    have hb (i : Fin 3) : (bins i).card = 3 := by
      dsimp [bins]
      rw [Int.card_Icc]
      omega
    refine ⟨options, ?_, ?_⟩
    · change (Fintype.piFinset bins).card ≤ 27
      rw [Fintype.card_piFinset]
      simp only [hb]
      norm_num
    · intro p hp
      apply Fintype.mem_piFinset.mpr
      intro i
      exact floor_mem_three (hscale i) (hdiam p hp p₀ hp₀ i)
  · refine ⟨∅, by simp, ?_⟩
    intro p hp
    exact (hE ⟨p, hp⟩).elim

namespace Data.ListFrame

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {r v m ε : ℝ}
    (f : ListFrame cfg k r v m ε)

/-- The scalar output coordinates vary by the original four-coordinate
diameter times only the fixed frame/background budget. -/
theorem scalar_difference_bounds
    (h : Valid cfg) (hm : 0 ≤ m) {D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (p p' : α × ℝ) (hp : p.1 ∈ f.good) (hp' : p'.1 ∈ f.good)
    (hbase : ∀ i : Fin 3, |normalizedPoint cfg k f.t₀ f.q p i| ≤ 2 * cfg.K k)
    (hdiam : ∀ e : Fin 4,
      |cfg.x k p.1 (f.t₀ + f.q * p.2) e - cfg.x k p'.1 (f.t₀ + f.q * p'.2) e| ≤ D) :
    |p.2 - p'.2| ≤ D * cfg.N k ^ (m / 10) ∧
    |scalarY (f.coeff p.1) p.2 - scalarY (f.coeff p'.1) p'.2| ≤
      2 * D * (cfg.N k ^ (m / 10)) ^ 2 ∧
    |scalarX (f.coeff p.1) p.2 - scalarX (f.coeff p'.1) p'.2| ≤
      (1 + 864 * cfg.K k ^ 2 * cfg.N k ^ (m / 10)) * D := by
  let H := cfg.N k ^ (m / 10)
  let t := f.t₀ + f.q * p.2
  let t' := f.t₀ + f.q * p'.2
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hK : 1 ≤ cfg.K k := h.loss_lower k
  have hH : 1 ≤ H := Real.one_le_rpow hN1 (by positivity)
  have hH0 : 0 ≤ H := by linarith
  have hq := f.q_pos
  have ht : |t - t'| ≤ D := hdiam 0
  have hz : |cfg.x k p.1 t 1 - cfg.x k p'.1 t' 1| ≤ D := hdiam 1
  have hqi : f.q⁻¹ ≤ H := f.frame_component_bounds.1
  have hzv : |f.zv| ≤ H := f.frame_component_bounds.2
  have hu : |p.2 - p'.2| ≤ D * H := by
    have hphysical : |t - t'| = f.q * |p.2 - p'.2| := by
      rw [show t - t' = f.q * (p.2 - p'.2) by dsimp [t, t']; ring,
        abs_mul, abs_of_pos hq]
    have hdiv : |p.2 - p'.2| ≤ D / f.q := by
      apply (le_div_iff₀ hq).mpr
      nlinarith only [ht, hphysical]
    exact hdiv.trans (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hqi hD)
  refine ⟨hu, ?_, ?_⟩
  · have hY : scalarY (f.coeff p.1) p.2 - scalarY (f.coeff p'.1) p'.2 =
        ((cfg.x k p.1 t 1 - cfg.x k p'.1 t' 1) - f.zv * (t - t')) / f.q := by
      rw [f.scalarY_eq p.1 hp p.2, f.scalarY_eq p'.1 hp' p'.2]
      dsimp [t, t']
      ring
    rw [hY, abs_div, abs_of_pos hq]
    calc
      _ ≤ (|cfg.x k p.1 t 1 - cfg.x k p'.1 t' 1| + |f.zv| * |t - t'|) / f.q := by
        gcongr
        simpa only [abs_mul] using abs_sub (cfg.x k p.1 t 1 - cfg.x k p'.1 t' 1)
          (f.zv * (t - t'))
      _ ≤ (D + H * D) / f.q := by gcongr
      _ ≤ (D + H * D) * H := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hqi (by positivity)
      _ ≤ 2 * D * H ^ 2 := by
        have hh := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ D * H)
        nlinarith only [hh, mul_nonneg hD (sq_nonneg (cfg.N k ^ (m / 10)))]
  · have hbg := quadratic_background_variation f.background f.background_degree
      f.background_coeff_bound (by linarith) hD hD1
      (normalizedPoint cfg k f.t₀ f.q p) (normalizedPoint cfg k f.t₀ f.q p') hbase
      (fun i => by
        rw [normalizedPoint_eq, normalizedPoint_eq]
        simpa only [Function.comp_apply, abs_sub_comm] using hdiam (Fin.castSucc i))
    rw [f.scalarX_eq p.1 hp p.2, f.scalarX_eq p'.1 hp' p'.2]
    have hbg' : |MvPolynomial.eval (cfg.x k p.1 t ∘ Fin.castSucc) f.background -
        MvPolynomial.eval (cfg.x k p'.1 t' ∘ Fin.castSucc) f.background| ≤
        216 * H * (2 * cfg.K k) ^ 2 * D := by
      simpa only [normalizedPoint_eq, H, abs_sub_comm] using hbg
    have hx := hdiam 3
    calc
      _ = |(cfg.x k p.1 t 3 - cfg.x k p'.1 t' 3) -
          (MvPolynomial.eval (cfg.x k p.1 t ∘ Fin.castSucc) f.background -
            MvPolynomial.eval (cfg.x k p'.1 t' ∘ Fin.castSucc) f.background)| := by
        congr 1
        dsimp [t, t']
        ring
      _ ≤ |cfg.x k p.1 t 3 - cfg.x k p'.1 t' 3| +
          |MvPolynomial.eval (cfg.x k p.1 t ∘ Fin.castSucc) f.background -
            MvPolynomial.eval (cfg.x k p'.1 t' ∘ Fin.castSucc) f.background| := abs_sub _ _
      _ ≤ D + 216 * H * (2 * cfg.K k) ^ 2 * D := add_le_add hx hbg'
      _ = _ := by dsimp [H]; ring

/-- One set with sufficiently small original four-coordinate diameter meets
at most 27 scalar output states, on the unchanged original bounded support. -/
theorem exists_output_options (h : Valid cfg) (hm : 0 ≤ m)
    {D ξ Δ : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1) (hξ : 0 < ξ) (hΔ : 0 < Δ)
    (hY : 2 * D * (cfg.N k ^ (m / 10)) ^ 2 ≤ ξ)
    (hX : (1 + 864 * cfg.K k ^ 2 * cfg.N k ^ (m / 10)) * D ≤ Δ)
    (E : Set (α × ℝ))
    (hsupp : ∀ p ∈ E, p.1 ∈ f.good ∧
      ∀ i : Fin 3, |normalizedPoint cfg k f.t₀ f.q p i| ≤ 2 * cfg.K k)
    (hdiam : ∀ p ∈ E, ∀ p' ∈ E, ∀ e : Fin 4,
      |cfg.x k p.1 (f.t₀ + f.q * p.2) e - cfg.x k p'.1 (f.t₀ + f.q * p'.2) e| ≤ D) :
    ∃ options : Finset ((Fin 2 → ℤ) × ℤ), options.card ≤ 27 ∧
      ∀ p ∈ E, (scalarCell (f.coeff p.1) p.2 ξ,
        ⌊scalarX (f.coeff p.1) p.2 / Δ⌋) ∈ options := by
  classical
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hH : 1 ≤ cfg.N k ^ (m / 10) := Real.one_le_rpow hN1 (by positivity)
  let value (p : α × ℝ) : Fin 3 → ℝ :=
    ![p.2, scalarY (f.coeff p.1) p.2, scalarX (f.coeff p.1) p.2]
  let scale : Fin 3 → ℝ := ![ξ, ξ, Δ]
  obtain ⟨O, hO, hmem⟩ := exists_three_coordinate_options E value scale
    (by intro i; fin_cases i <;> assumption) (by
      intro p hp p' hp' i
      have hd := f.scalar_difference_bounds h hm hD hD1 p p' (hsupp p hp).1
        (hsupp p' hp').1 (hsupp p hp).2 (hdiam p hp p' hp')
      fin_cases i
      · apply hd.1.trans
        apply le_trans _ hY
        have hh := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ D * cfg.N k ^ (m / 10))
        nlinarith only [hh, mul_nonneg hD (sq_nonneg (cfg.N k ^ (m / 10)))]
      · exact hd.2.1.trans hY
      · exact hd.2.2.trans hX)
  let unpack (q : Fin 3 → ℤ) : (Fin 2 → ℤ) × ℤ := (![q 0, q 1], q 2)
  refine ⟨O.image unpack, Finset.card_image_le.trans hO, ?_⟩
  intro p hp
  exact Finset.mem_image.mpr ⟨_, hmem p hp, rfl⟩

end Data.ListFrame

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
