import Submission.Obl.br3_affine_block_law_closure_rules.ReciprocalCaps
import Submission.Obl.br3_affine_block_law_closure_rules.LocalFineCounts
import Submission.Obl.br3_affine_block_law_closure_rules.OneSidedCore
import Submission.Obl.br3_affine_block_law_closure_rules.PowerBounds
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleProj

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace LocalPairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ} {b : ℕ}
    (L : LocalPairChart D q b sep)

include L in
/-- The reciprocal finite local PROJ test. Its source population is the
original normalized parent; only a column core changes the slope comparison.
Every loss condition is explicit and can be made small along the fixed law sequence. -/
theorem reciprocal_test (ht : r 1 = r 2) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hs : 0 ≤ s) (hq : ∀ a k, 0 ≤ q a k) {C : ℝ} (hC : 0 < C)
    (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k)
    (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    {a u η ξ f₀ f₁ : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep)
    (herror : 4 * (1 / (2 : ℝ) ^ b) / sep ≤ ρ ^ a)
    (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (c N J : ℕ) (hbc : b ≤ c) (hJ : 0 < J)
    (hworking : ρ * 2 ^ (b + N) ≤ 1) (hcutoff : 1 / (2 : ℝ) ^ N ≤ ρ ^ a)
    (hfine : 1 / (2 : ℝ) ^ c ≤ 2 * ((1 / (2 : ℝ) ^ b) * ρ ^ a))
    (hbin₀ : ∀ P k, 0 < q P k → D.directionMass b k P ≤ ρ ^ (f₀ - η) * D.ν k)
    (hbin₁ : ∀ P k, 0 < q P k → ρ ^ (f₁ + η) * D.ν k ≤ D.directionMass c k P)
    (hrecip : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ P k, 0 < q P k →
      D.directionMass (directionDepth (directionPrecision ρ) (a * ((j : ℝ) / J))) P k ≤
        ρ ^ (u * (a * ((j : ℝ) / J)) - η) * D.ν P)
    (hpointLoss : 9 * 2 ^ s * ρ ^ (-κ) ≤ (ρ ^ a) ^ (-ξ))
    (hpairLoss : 16 * C * ρ ^ (-κ) ≤ (ρ ^ a) ^ (-ξ))
    (hslopeLoss₀ : (ρ ^ a) ^ (-(u / J)) ≤ (ρ ^ a) ^ (-ξ))
    (hslopeLoss₁ : (160 * C * ρ ^ (-η)) * (ρ ^ a) ^ (-(u / J)) ≤ (ρ ^ a) ^ (-ξ))
    (hcountLoss : 20 * (32 / sep + 4) * ρ ^ (-2 * η) ≤ (ρ ^ a) ^ (-ξ)) :
    Nonempty (ReferenceTest (ρ ^ a) ξ s u ((f₁ - f₀) / a)) := by
  classical
  let δ := ρ ^ a
  have hρ1 : ρ < 1 := hρhalf.trans_lt (by norm_num)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hρ _
  have hδ1 : δ < 1 := Real.rpow_lt_one hρ.le hρ1 ha
  have hμ := D.localLaw_nonneg b L.anchor
  have hμ1 := D.localLaw_total b L.anchor L.original_pos
  let K₀ := 4 * C * ρ ^ (-κ)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  obtain ⟨p, hp, hp1, hpdom, hpsupp, hppair⟩ := exists_column_core L.law (L.law_nonneg hq)
    L.law_total (D.localLaw b L.anchor) hμ D.ν D.label_nonneg D.label_total hK₀.le
    (L.law_product hρ hq hC.le hdom)
  let ν := fun k => ∑ P, p P k
  have hν (k : Fin D.M) : 0 ≤ ν k := sum_nonneg (fun P _ => hp P k)
  have hν1 : ∑ k, ν k = 1 := by rw [sum_comm]; exact hp1
  have hslopes (z : ℝ) : ∀ R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ k ∈ univ.filter (fun k => |L.slope k - z| ≤ R), ν k ≤ δ ^ (-ξ) * R ^ u := by
    let F := fun R => ∑ k ∈ univ.filter (fun k => |L.slope k - z| ≤ R), ν k
    have hF1 (R : ℝ) : F R ≤ 1 := by
      rw [← hν1]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hν k)
    have hF2 (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) (R : ℝ) (hR : δ ≤ R)
        (hRj : R ≤ dscale δ J j) :
        F R ≤ (160 * C * ρ ^ (-η)) * R ^ (0 : ℝ) * dscale δ J j ^ u := by
      let d := a * ((j : ℝ) / J)
      have hd : 0 ≤ d := mul_nonneg ha.le (by positivity)
      have hscale : dscale δ J j = ρ ^ d := by
        dsimp [dscale, δ, d]
        rw [← Real.rpow_mul hρ.le]
      have hRmesh : R ≤ 1 / (2 : ℝ) ^ (directionDepth (directionPrecision ρ) d) :=
        (hRj.trans_eq hscale).trans (direction_mesh_bounds hρ hρhalf hd).1
      have hc := L.law_slope_cap_at_depth hq hsep hsep1 hsmall herror hR
        (hδ.le.trans hR) (directionDepth (directionPrecision ρ) d) hRmesh hC.le
        (Real.rpow_nonneg hρ.le (u * d - η)) hdom (hrecip j hj hjJ) z
      have hcomp : F R ≤ 2 * (∑ k ∈ univ.filter (fun k => |L.slope k - z| ≤ R), ∑ P, L.law P k) := by
        simp only [F, ν, mul_sum]
        exact sum_le_sum (fun k _ => sum_le_sum (fun P _ => hpdom P k))
      apply (hcomp.trans (mul_le_mul_of_nonneg_left hc (by norm_num))).trans_eq
      rw [Real.rpow_zero, mul_one, hscale, ← Real.rpow_mul hρ.le]
      rw [show u * d - η = -η + d * u by ring, Real.rpow_add hρ]
      ring
    have hf := frostman_of_profile hδ hδ1 hJ (by omega : 1 ≤ 1) (by omega : 1 ≤ J)
      (le_refl J) (le_refl (0 : ℝ)) hu (by positivity : 0 ≤ 160 * C * ρ ^ (-η)) F hF1 hF2
    intro R hR hR1
    have h := hf R (by rwa [dscale_self hJ]) hR1
    have hmax : max (δ ^ (-((0 + u) * ((1 : ℕ) / (J : ℝ)))))
        ((160 * C * ρ ^ (-η)) * δ ^ (-(u / J))) ≤ δ ^ (-ξ) := by
      apply max_le _ hslopeLoss₁
      simpa only [zero_add, Nat.cast_one, mul_one_div] using hslopeLoss₀
    simpa only [zero_add] using h.trans
      (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg (hδ.le.trans hR) _))
  let R := (32 / sep + 4) * ρ ^ (-(f₁ - f₀ + 2 * η))
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hcount (k : Fin D.M) :
      ((univ.filter (fun P => 0 < p P k)).image (D.directionCode c k)).card ≤ ⌊R⌋₊ :=
    Nat.le_floor (L.fine_count hρ hq hC.le hdom hsep hsep1 hsmall c hbc p hpsupp hbin₀ hbin₁ k)
  let G := L.geometry hq hsep hsep1 hδ1.le hsmall herror hmesh c ⌊R⌋₊ hfine p hpsupp hcount
  let D₀ : ReferenceData δ ξ s u := {
    np := D.M, nl := D.M, π := p, nonneg := hp, total := hp1
    μ := D.localLaw b L.anchor, μ_nonneg := hμ, μ_total := hμ1
    ν := ν, ν_nonneg := hν, ν_total := hν1
    K := 16 * C * ρ ^ (-κ), K_pos := by positivity, K_le := hpairLoss
    pair := by
      intro P k
      convert hppair P k using 1 <;> dsimp [K₀, ν] <;> ring
    x := L.x, y := L.y, xy_le := L.xy_bound
    a := L.slope, a_le := L.slope_bound hsep hsep1
    point_frostman := by
      intro z₀ z₁ R hR hR1
      exact (L.point_cap ht hρ hs N hworking z₀ z₁ R (hcutoff.trans hR) hR1).trans
        (mul_le_mul_of_nonneg_right hpointLoss (Real.rpow_nonneg (hδ.le.trans hR) _))
    label_frostman := hslopes }
  refine ⟨D₀.ofRadial G hδ ?_⟩
  change (((20 * ⌊R⌋₊ : ℕ) : ℝ)) ≤ δ ^ (-((f₁ - f₀) / a) - ξ)
  push_cast
  calc
    20 * (⌊R⌋₊ : ℝ) ≤ 20 * R := mul_le_mul_of_nonneg_left (Nat.floor_le hR0) (by norm_num)
    _ = (20 * (32 / sep + 4) * ρ ^ (-2 * η)) * δ ^ (-((f₁ - f₀) / a)) := by
      have he : δ ^ (-((f₁ - f₀) / a)) = ρ ^ (-(f₁ - f₀)) := by
        dsimp [δ]
        rw [← Real.rpow_mul hρ.le]
        congr 1
        field_simp
      rw [he]
      dsimp [R]
      rw [show -(f₁ - f₀ + 2 * η) = -2 * η + -(f₁ - f₀) by ring, Real.rpow_add hρ]
      ring
    _ ≤ δ ^ (-ξ) * δ ^ (-((f₁ - f₀) / a)) :=
      mul_le_mul_of_nonneg_right hcountLoss (Real.rpow_nonneg hδ.le _)
    _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring

end LocalPairChart

end Submission.Obl.br3_affine_block_law_closure_rules
