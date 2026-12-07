import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Maximum

open Set
open scoped Topology

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

/-- Scalar consequences of the first three curvature norm evolution equations.
The Laplacian values need only obey the maximum principle for linear combinations. -/
structure ParabolicTriple {M : Type*} [TopologicalSpace M]
    (u : Fin 3 → ℝ → M → ℝ) (C K : ℝ) : Prop where
  continuous : ∀ j, ContinuousOn (fun p : ℝ × M => u j p.1 p.2) (Icc 0 1 ×ˢ univ)
  nonneg : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ u j t x
  bounded_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u 0 t x ≤ K ^ 2
  evolution : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, ∃ d l : Fin 3 → ℝ,
    (∀ j, HasDerivAt (fun s => u j s x) (d j) t) ∧
    (∀ α β γ : ℝ,
      (∀ y, α * u 0 t y + β * u 1 t y + γ * u 2 t y ≤
        α * u 0 t x + β * u 1 t x + γ * u 2 t x) →
      α * l 0 + β * l 1 + γ * l 2 ≤ 0) ∧
    d 0 - l 0 ≤ -2 * u 1 t x + C * K ^ 3 ∧
    d 1 - l 1 ≤ -2 * u 2 t x + C * K * u 1 t x ∧
    d 2 - l 2 ≤ C * K * u 2 t x + C * u 1 t x * Real.sqrt (u 2 t x)

/-- Bernstein's first derivative bound on the second half of a unit interval. -/
theorem bernstein_first (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {M : Type*} [TopologicalSpace M] [CompactSpace M]
      (u : Fin 3 → ℝ → M → ℝ), ParabolicTriple u C K →
        ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ x, u 1 t x ≤ L := by
  let A : ℝ := 1 + C * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let F₀ : ℝ := A * K ^ 2
  let L₀ : ℝ := A * C * K ^ 3
  have hF₀ : 0 ≤ F₀ := mul_nonneg hA (sq_nonneg _)
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  refine ⟨2 * (F₀ + L₀), by positivity, ?_⟩
  intro M _ _ u hu
  let F : ℝ → M → ℝ := fun t x => A * u 0 t x + t * u 1 t x
  have hFc : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc 0 1 ×ˢ univ) :=
    (continuousOn_const.mul (hu.continuous 0)).add (continuousOn_fst.mul (hu.continuous 1))
  have hFi : ∀ x, F 0 x ≤ F₀ := by
    intro x
    simpa only [F, zero_mul, add_zero] using
      mul_le_mul_of_nonneg_left (hu.bounded_zero 0 (by norm_num) x) hA
  have hFm : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, (∀ y, F t y ≤ F t x) →
      ∃ d : ℝ, HasDerivAt (fun s => F s x) d t ∧ d ≤ L₀ := by
    intro t ht x hmax
    obtain ⟨d, l, hd, hl, he0, he1, he2⟩ := hu.evolution t ht x
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hu1 := hu.nonneg 1 t ht' x
    have hu2 := hu.nonneg 2 t ht' x
    have hlF : A * l 0 + t * l 1 ≤ 0 := by
      simpa only [zero_mul, add_zero] using hl A t 0
        (fun y => by simpa only [zero_mul, add_zero] using hmax y)
    refine ⟨A * d 0 + u 1 t x + t * d 1, ?_, ?_⟩
    · convert (hd 0).const_mul A |>.fun_add ((hasDerivAt_id t).mul (hd 1)) using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    · have h0 := mul_le_mul_of_nonneg_left he0 hA
      have h1 := mul_le_mul_of_nonneg_left he1 ht.1.le
      have hCK : 0 ≤ C * K := mul_nonneg hC hK
      have htime : t * (C * K) ≤ C * K := mul_le_of_le_one_left hCK ht.2.le
      have hcoef : 0 ≤ 2 * A - 1 - t * C * K := by dsimp [A]; nlinarith
      have hneg1 := mul_nonneg hcoef hu1
      have hneg2 := mul_nonneg ht.1.le hu2
      dsimp [L₀]
      nlinarith
  have hbar := maximum_affine_bound F 0 1 F₀ L₀ zero_lt_one hFc hFi hFm
  intro t ht x
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hh := hbar t ht' x
  have hu0 := mul_nonneg hA (hu.nonneg 0 t ht' x)
  have hu1 := hu.nonneg 1 t ht' x
  have htime := mul_le_mul_of_nonneg_left ht.2 hL₀
  have hhalf := mul_le_mul_of_nonneg_right ht.1 hu1
  dsimp only [F] at hh
  nlinarith

/-- Bernstein's second derivative bound; its constant does not depend on initial derivatives. -/
theorem bernstein_second (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {M : Type*} [TopologicalSpace M] [CompactSpace M]
      (u : Fin 3 → ℝ → M → ℝ), ParabolicTriple u C K → ∀ x, u 2 1 x ≤ L := by
  obtain ⟨L₁, hL₁, hfirst⟩ := bernstein_first C K hC hK
  let B : ℝ := 2 + C * K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L₂ : ℝ := (C * L₁) ^ 2 + B * C * K * L₁
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  refine ⟨2 * (B * L₁ + L₂) + 1, by positivity, ?_⟩
  intro M _ _ u hu x
  let F : ℝ → M → ℝ := fun t y => B * u 1 t y + (t - 1 / 2) * u 2 t y
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hFc : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc (1 / 2 : ℝ) 1 ×ˢ univ) :=
    ((continuousOn_const.mul (hu.continuous 1)).add
      ((continuousOn_fst.sub continuousOn_const).mul (hu.continuous 2))).mono
        (prod_mono hsub subset_rfl)
  have hFi : ∀ y, F (1 / 2) y ≤ B * L₁ := by
    intro y
    simpa only [F, sub_self, zero_mul, add_zero] using
      mul_le_mul_of_nonneg_left (hfirst u hu (1 / 2) (by norm_num) y) hB
  have hFm : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, ∀ y, (∀ z, F t z ≤ F t y) →
      ∃ d : ℝ, HasDerivAt (fun s => F s y) d t ∧ d ≤ L₂ := by
    intro t ht y hmax
    have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.1.le, ht0.2.le⟩
    have hτ : 0 ≤ t - 1 / 2 := by linarith [ht.1]
    have hτ1 : t - 1 / 2 ≤ 1 := by linarith [ht.2]
    obtain ⟨d, l, hd, hl, he0, he1, he2⟩ := hu.evolution t ht0 y
    have hu1 := hu.nonneg 1 t ht' y
    have hu2 := hu.nonneg 2 t ht' y
    have hfirst' := hfirst u hu t ⟨ht.1.le, ht.2.le⟩ y
    have hlF : B * l 1 + (t - 1 / 2) * l 2 ≤ 0 := by
      simpa only [zero_mul, zero_add] using hl 0 B (t - 1 / 2)
        (fun z => by simpa only [zero_mul, zero_add] using hmax z)
    refine ⟨B * d 1 + u 2 t y + (t - 1 / 2) * d 2, ?_, ?_⟩
    · convert (hd 1).const_mul B |>.fun_add (((hasDerivAt_id t).sub_const (1 / 2)).mul (hd 2))
        using 1 <;> first | rfl | (simp only [id_eq]; ring)
    · have h1 := mul_le_mul_of_nonneg_left he1 hB
      have h2 := mul_le_mul_of_nonneg_left he2 hτ
      have hs := Real.sqrt_nonneg (u 2 t y)
      have hs2 := Real.sq_sqrt hu2
      have hcross : (t - 1 / 2) * (C * u 1 t y * Real.sqrt (u 2 t y)) ≤
          u 2 t y + (C * L₁) ^ 2 := by
        have hsmall : (t - 1 / 2) * (C * u 1 t y * Real.sqrt (u 2 t y)) ≤
            C * L₁ * Real.sqrt (u 2 t y) := by
          calc (t - 1 / 2) * (C * u 1 t y * Real.sqrt (u 2 t y))
              ≤ C * u 1 t y * Real.sqrt (u 2 t y) :=
                mul_le_of_le_one_left (mul_nonneg (mul_nonneg hC hu1) hs) hτ1
            _ ≤ C * L₁ * Real.sqrt (u 2 t y) := by gcongr
        have hsq := sq_nonneg (Real.sqrt (u 2 t y) - C * L₁)
        have hpos := mul_nonneg (mul_nonneg hC hL₁) hs
        nlinarith
      have hCK : 0 ≤ C * K := mul_nonneg hC hK
      have htime : (t - 1 / 2) * (C * K) ≤ C * K := mul_le_of_le_one_left hCK hτ1
      have hcoef : 0 ≤ 2 * B - 2 - (t - 1 / 2) * C * K := by dsimp [B]; nlinarith
      have hneg := mul_nonneg hcoef hu2
      have hlast := mul_le_mul_of_nonneg_left hfirst' (mul_nonneg (mul_nonneg hB hC) hK)
      dsimp [L₂]
      nlinarith
  have hbar := maximum_affine_bound F (1 / 2) 1 (B * L₁) L₂ (by norm_num) hFc hFi hFm
  have hh := hbar 1 (by norm_num) x
  have hnonneg := mul_nonneg hB (hu.nonneg 1 1 (by norm_num) x)
  dsimp only [F] at hh
  nlinarith

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
