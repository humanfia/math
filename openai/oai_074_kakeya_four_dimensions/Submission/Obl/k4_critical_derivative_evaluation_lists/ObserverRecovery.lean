import Submission.Obl.k4_critical_derivative_evaluation_lists.InitialGroupRecovery
import Submission.Obl.k4_plank_projected_multiplicity.DirectionPacking

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

/-- The actual normalized fine cell used in the frozen derivative-list statement. -/
def normalizedPosition (H t₀ Z₀ ξ : ℝ) (b : Fin 6 → ℝ) (t : ℝ) : Fin 2 → ℤ :=
  fun e => ⌊(![(t - t₀) / H, (b 0 + t * b 3 - Z₀) / H] : Fin 2 → ℝ) e / ξ⌋

theorem physical_gap_of_normalized_floor_eq {H ξ x y c : ℝ}
    (hH : 0 < H) (hξ : 0 < ξ)
    (h : ⌊((x - c) / H) / ξ⌋ = ⌊((y - c) / H) / ξ⌋) :
    |x - y| ≤ H * ξ := by
  have hg := Submission.Obl.k4_plank_projected_multiplicity.abs_sub_le_mesh_of_floor_eq hξ h
  rw [← sub_div, show (x - c) - (y - c) = x - y by ring, abs_div, abs_of_pos hH] at hg
  exact (div_le_iff₀ hH).mp hg |>.trans_eq (mul_comm _ _)

theorem physical_gaps_of_observer_eq
    (b b' : Fin 6 → ℝ) (t t' H t₀ Z₀ ξ : ℝ)
    (hH : 0 < H) (hξ : 0 < ξ)
    (hposition : normalizedPosition H t₀ Z₀ ξ b t = normalizedPosition H t₀ Z₀ ξ b' t')
    (hvelocity : ⌊b 3 / ξ⌋ = ⌊b' 3 / ξ⌋) :
    |t - t'| ≤ H * ξ ∧
      |(b 0 + t * b 3) - (b' 0 + t' * b' 3)| ≤ H * ξ ∧
      |b 3 - b' 3| ≤ ξ := by
  have ht := congrFun hposition (0 : Fin 2)
  have hZ := congrFun hposition (1 : Fin 2)
  refine ⟨physical_gap_of_normalized_floor_eq hH hξ (by simpa [normalizedPosition] using ht),
    physical_gap_of_normalized_floor_eq hH hξ (by simpa [normalizedPosition] using hZ),
    Submission.Obl.k4_plank_projected_multiplicity.abs_sub_le_mesh_of_floor_eq hξ hvelocity⟩

/-- The same affine hidden fit and horizontal transverse band predict a scalar
value up to one coarse cell. The unconstrained constant coefficients cancel. -/
theorem scalar_gap_from_horizontal_fits
    (L : Fin 4 → ℝ) (c : Fin 5 → ℝ)
    (t t' Z Z' Y Y' x x' a K M : ℝ)
    (ha : 0 ≤ a) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hc3 : |c 3| ≤ K) (hc4 : |c 4| ≤ K)
    (hL : ∀ e : Fin 3, |L e.succ| ≤ M)
    (ht : |t - t'| ≤ a) (hZ : |Z - Z'| ≤ a)
    (hY : |Y - c 2 - t * c 3 - c 4 * Z| ≤ K * a)
    (hY' : |Y' - c 2 - t' * c 3 - c 4 * Z'| ≤ K * a)
    (hx : |x - (L 0 + L 1 * t + L 2 * Z + L 3 * Y)| ≤ K * a)
    (hx' : |x' - (L 0 + L 1 * t' + L 2 * Z' + L 3 * Y')| ≤ K * a) :
    |x - x'| ≤ 8 * K * M * a := by
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hYgap : |Y - Y'| ≤ 4 * K * a := by
    calc
      _ = |((Y - c 2 - t * c 3 - c 4 * Z) -
          (Y' - c 2 - t' * c 3 - c 4 * Z')) + (t - t') * c 3 + c 4 * (Z - Z')| := by
        congr 1; ring
      _ ≤ (|Y - c 2 - t * c 3 - c 4 * Z| +
          |Y' - c 2 - t' * c 3 - c 4 * Z'|) + |(t - t') * c 3| + |c 4 * (Z - Z')| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ (K * a + K * a) + a * K + K * a := by
        apply add_le_add
        · apply add_le_add (add_le_add hY hY')
          rw [abs_mul]
          exact mul_le_mul ht hc3 (abs_nonneg _) ha
        · rw [abs_mul]
          exact mul_le_mul hc4 hZ (abs_nonneg _) hK0
      _ = _ := by ring
  have hfitgap : |(L 0 + L 1 * t + L 2 * Z + L 3 * Y) -
      (L 0 + L 1 * t' + L 2 * Z' + L 3 * Y')| ≤ M * a + M * a + M * (4 * K * a) := by
    calc
      _ = |L 1 * (t - t') + L 2 * (Z - Z') + L 3 * (Y - Y')| := by congr 1; ring
      _ ≤ |L 1 * (t - t')| + |L 2 * (Z - Z')| + |L 3 * (Y - Y')| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        apply add_le_add
        · apply add_le_add
          · rw [abs_mul]; exact mul_le_mul (hL 0) ht (abs_nonneg _) hM0
          · rw [abs_mul]; exact mul_le_mul (hL 1) hZ (abs_nonneg _) hM0
        · rw [abs_mul]; exact mul_le_mul (hL 2) hYgap (abs_nonneg _) hM0
  have htriangle : |x - x'| ≤ K * a + (M * a + M * a + M * (4 * K * a)) + K * a := by
    calc
      _ ≤ |x - (L 0 + L 1 * t + L 2 * Z + L 3 * Y)| +
          |(L 0 + L 1 * t + L 2 * Z + L 3 * Y) -
            (L 0 + L 1 * t' + L 2 * Z' + L 3 * Y')| +
          |(L 0 + L 1 * t' + L 2 * Z' + L 3 * Y') - x'| :=
        (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hx hfitgap) (by simpa only [abs_sub_comm] using hx')
  have hKMa : K * a ≤ K * M * a :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK0 hM) ha
  have hMKa : M * a ≤ K * M * a :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM0 hK) ha
  nlinarith only [htriangle, hKMa, hMKa]

end
end Submission.Obl.k4_critical_derivative_evaluation_lists

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

/-- Group, time-subbin and scalar-value keys, all in original coordinates. -/
def coarseKey (D a δv δt : ℝ) (b : Fin 6 → ℝ) (t : ℝ) : Fin 5 → ℤ :=
  ![⌊b 0 / D⌋, ⌊b 1 / D⌋, ⌊b 3 / δv⌋, ⌊t / δt⌋, ⌊(b 2 + t * b 5) / a⌋]

theorem coarse_key_gap_on_horizontal_observer
    (b b' : Fin 6 → ℝ) (c : Fin 5 → ℝ) (A : Fin 4 → ℝ)
    (t t' D a δv δt H t₀ Z₀ ξ K M J : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hδv : 0 < δv) (hδt : 0 < δt) (hH : 0 < H) (hξ : 0 < ξ)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hJ : 1 ≤ J) (hDa : a ≤ J * D)
    (hHξa : H * ξ ≤ a) (hξa : ξ ≤ a)
    (hHξδt : H * ξ ≤ δt) (hξδv : ξ ≤ δv)
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hb0 : |b 0| ≤ K) (hb3 : |b 3| ≤ K)
    (hc3 : |c 3| ≤ K) (hc4 : |c 4| ≤ K)
    (hA : ∀ e : Fin 3, |A e.succ| ≤ M)
    (hfit : |b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| ≤ K * a)
    (hfit' : |b' 1 + t' * b' 4 - c 2 - t' * c 3 - c 4 * (b' 0 + t' * b' 3)| ≤ K * a)
    (hx : |b 2 + t * b 5 -
      (A 0 + A 1 * t + A 2 * (b 0 + t * b 3) + A 3 * (b 1 + t * b 4))| ≤ K * a)
    (hx' : |b' 2 + t' * b' 5 -
      (A 0 + A 1 * t' + A 2 * (b' 0 + t' * b' 3) + A 3 * (b' 1 + t' * b' 4))| ≤ K * a)
    (hdef : |b 4 + b 0| ≤ a) (hdef' : |b' 4 + b' 0| ≤ a)
    (hposition : normalizedPosition H t₀ Z₀ ξ b t = normalizedPosition H t₀ Z₀ ξ b' t')
    (hvelocity : ⌊b 3 / ξ⌋ = ⌊b' 3 / ξ⌋) :
    ∀ e : Fin 5, |(coarseKey D a δv δt b t e : ℝ) - (coarseKey D a δv δt b' t' e : ℝ)| ≤ 16 * K * M * J + 2 := by
  have hgaps := physical_gaps_of_observer_eq b b' t t' H t₀ Z₀ ξ hH hξ hposition hvelocity
  have htg : |t - t'| ≤ a := hgaps.1.trans hHξa
  have hZg : |(b 0 + t * b 3) - (b' 0 + t' * b' 3)| ≤ a := hgaps.2.1.trans hHξa
  have hvg : |b 3 - b' 3| ≤ a := hgaps.2.2.trans hξa
  have hpos := initial_position_diameter_of_horizontal_state b b' c t t' a K ha.le hK ht ht'
    hb0 hb3 hc3 hc4 hfit hfit' hdef hdef' htg hZg hvg
  have hscalar := scalar_gap_from_horizontal_fits A c t t'
    (b 0 + t * b 3) (b' 0 + t' * b' 3) (b 1 + t * b 4) (b' 1 + t' * b' 4)
    (b 2 + t * b 5) (b' 2 + t' * b' 5) a K M ha.le hK hM hc3 hc4 hA htg hZg hfit hfit' hx hx'
  have hfloor {x y p R : ℝ} (hp : 0 < p) (hxy : |x - y| ≤ R * p) :
      |(⌊x / p⌋ : ℝ) - (⌊y / p⌋ : ℝ)| ≤ R + 2 := by
    apply (Submission.Obl.k4_finite_row_graph_assembly.abs_sub_floor_le _ _).trans
    apply add_le_add _ le_rfl
    rw [← sub_div, abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hxy
  have hKM : K ≤ K * M := le_mul_of_one_le_right (by linarith) hM
  have hKM1 : 1 ≤ K * M := hK.trans hKM
  have hKMJ : K * M ≤ K * M * J := le_mul_of_one_le_right (by linarith) hJ
  have hposD (i : Fin 2) : |b (i.castAdd 4) - b' (i.castAdd 4)| ≤ (12 * K * J) * D := by
    calc
      _ ≤ 12 * K * a := hpos i
      _ ≤ 12 * K * (J * D) := mul_le_mul_of_nonneg_left hDa (by positivity)
      _ = _ := by ring
  intro e
  fin_cases e
  · change |(⌊b 0 / D⌋ : ℝ) - (⌊b' 0 / D⌋ : ℝ)| ≤ _
    exact (hfloor hD (hposD 0)).trans (by nlinarith [mul_le_mul_of_nonneg_right hKM (by linarith : 0 ≤ J)])
  · change |(⌊b 1 / D⌋ : ℝ) - (⌊b' 1 / D⌋ : ℝ)| ≤ _
    exact (hfloor hD (hposD 1)).trans (by nlinarith [mul_le_mul_of_nonneg_right hKM (by linarith : 0 ≤ J)])
  · change |(⌊b 3 / δv⌋ : ℝ) - (⌊b' 3 / δv⌋ : ℝ)| ≤ _
    exact (hfloor (R := 1) hδv (by simpa only [one_mul] using hgaps.2.2.trans hξδv)).trans (by linarith)
  · change |(⌊t / δt⌋ : ℝ) - (⌊t' / δt⌋ : ℝ)| ≤ _
    exact (hfloor (R := 1) hδt (by simpa only [one_mul] using hgaps.1.trans hHξδt)).trans (by linarith)
  · change |(⌊(b 2 + t * b 5) / a⌋ : ℝ) - (⌊(b' 2 + t' * b' 5) / a⌋ : ℝ)| ≤ _
    exact (hfloor ha hscalar).trans (by linarith)

/-- The old keys compatible with any one actual fine observer form a finite
box whose size is independent of the total number of source groups. -/
theorem coarse_key_count_on_horizontal_observer
    {Y : Type*} (S : Finset (Fin 5 → ℤ)) (G : Set Y)
    (b : Y → Fin 6 → ℝ) (time : Y → ℝ) (c : Fin 5 → ℝ) (A : Fin 4 → ℝ)
    (D a δv δt H t₀ Z₀ ξ K M J : ℝ) (q : Fin 2 → ℤ) (v : ℤ)
    (hD : 0 < D) (ha : 0 < a) (hδv : 0 < δv) (hδt : 0 < δt) (hH : 0 < H) (hξ : 0 < ξ)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hJ : 1 ≤ J) (hDa : a ≤ J * D)
    (hHξa : H * ξ ≤ a) (hξa : ξ ≤ a)
    (hHξδt : H * ξ ≤ δt) (hξδv : ξ ≤ δv)
    (hc3 : |c 3| ≤ K) (hc4 : |c 4| ≤ K)
    (hA : ∀ e : Fin 3, |A e.succ| ≤ M)
    (hwitness : ∀ r ∈ S, ∃ e ∈ G, coarseKey D a δv δt (b e) (time e) = r)
    (ht : ∀ e ∈ G, |time e| ≤ 1)
    (hb0 : ∀ e ∈ G, |b e 0| ≤ K) (hb3 : ∀ e ∈ G, |b e 3| ≤ K)
    (hfit : ∀ e ∈ G, |b e 1 + time e * b e 4 - c 2 - time e * c 3 -
      c 4 * (b e 0 + time e * b e 3)| ≤ K * a)
    (hx : ∀ e ∈ G, |b e 2 + time e * b e 5 -
      (A 0 + A 1 * time e + A 2 * (b e 0 + time e * b e 3) +
        A 3 * (b e 1 + time e * b e 4))| ≤ K * a)
    (hdef : ∀ e ∈ G, |b e 4 + b e 0| ≤ a)
    (hposition : ∀ e ∈ G, normalizedPosition H t₀ Z₀ ξ (b e) (time e) = q)
    (hvelocity : ∀ e ∈ G, ⌊b e 3 / ξ⌋ = v) :
    (S.card : ℝ) ≤ (32 * K * M * J + 6) ^ 5 := by
  have hc := Submission.Obl.k4_finite_row_graph_assembly.card_pi_grid_of_diameter S
    (R := 16 * K * M * J + 2) (by positivity) (by
      intro r hr r' hr' j
      obtain ⟨e, he, rfl⟩ := hwitness r hr
      obtain ⟨e', he', rfl⟩ := hwitness r' hr'
      exact coarse_key_gap_on_horizontal_observer (b e) (b e') c A (time e) (time e')
        D a δv δt H t₀ Z₀ ξ K M J hD ha hδv hδt hH hξ hK hM hJ hDa hHξa hξa hHξδt hξδv
        (ht e he) (ht e' he') (hb0 e he) (hb3 e he) hc3 hc4 hA
        (hfit e he) (hfit e' he') (hx e he) (hx e' he') (hdef e he) (hdef e' he')
        ((hposition e he).trans (hposition e' he').symm)
        ((hvelocity e he).trans (hvelocity e' he').symm) j)
  convert hc using 1 <;> norm_num
  ring

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
