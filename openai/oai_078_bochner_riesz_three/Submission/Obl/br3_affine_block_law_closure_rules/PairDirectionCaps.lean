import Submission.Obl.br3_affine_block_law_closure_rules.PairChart
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleProj
import Submission.Obl.br3_affine_block_law_closure_rules.PowerBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- The actual separated full-pair law used by the two endpoint tests.
The original full first label remains in every row cap. -/
structure PairDirectionData {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ) (ε : ℝ) where
  law : Fin D.M → Fin D.M → ℝ
  nonneg : ∀ k l, 0 ≤ law k l
  total : ∑ k, ∑ l, law k l = 1
  K : ℝ
  K_pos : 0 < K
  K_le : K ≤ ρ ^ (-ε)
  domination : ∀ k l, law k l ≤ K * D.parameterPair k l
  vertical : Bool
  slope : Fin D.M → Fin D.M → ℝ
  slope_bound : ∀ k l, |slope k l| ≤ 1
  slope_eq : ∀ k l, 0 < law k l → slope k l =
    frameY vertical (D.g l - D.g k) (D.e l - D.e k) /
      frameX vertical (D.g l - D.g k) (D.e l - D.e k)
  separated : ∀ k l, 0 < law k l → ρ ^ ε ≤
    |frameX vertical (D.g l - D.g k) (D.e l - D.e k)|
  row_cap : ∀ k z R, ρ ≤ R → R ≤ 1 →
    ∑ l ∈ univ.filter (fun l => |slope k l - z| ≤ R), law k l ≤ ρ ^ (-ε) * R ^ s * D.ν k

namespace PairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ}
    (L : PairChart D q sep)

theorem row_total_le (hq : ∀ k l, 0 ≤ q k l) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ k l, q k l ≤ C * D.parameterPair k l) (k : Fin D.M) :
    ∑ l, L.law k l ≤ (4 * C) * D.ν k := by
  calc
    _ ≤ ∑ l, (4 * C) * D.parameterPair k l := by
      apply sum_le_sum
      intro l _
      apply (L.law_le hq k l).trans
      have h := mul_le_mul_of_nonneg_left (hdom k l) (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [mul_assoc] using h
    _ = _ := by rw [← mul_sum, D.parameterPair_first]

theorem row_slope_cap (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hs : 0 ≤ s)
    (hq : ∀ k l, 0 ≤ q k l) (hsep : 0 < sep) {C η ε : ℝ} (hC : 0 < C)
    (hdom : ∀ k l, q k l ≤ C * D.parameterPair k l) (J : ℕ) (hJ : 0 < J)
    (hbin : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ k l, 0 < q k l →
      D.directionMass (directionDepth (directionPrecision ρ) ((j : ℝ) / J)) k l ≤
        ρ ^ (s * ((j : ℝ) / J) - η) * D.ν k)
    (hLoss₀ : (4 * C) * ρ ^ (-(s / J)) ≤ ρ ^ (-ε))
    (hLoss₁ : (48 * C * ρ ^ (-η)) * ρ ^ (-(s / J)) ≤ ρ ^ (-ε))
    (k : Fin D.M) (z R : ℝ) (hR : ρ ≤ R) (hR1 : R ≤ 1) :
    ∑ l ∈ univ.filter (fun l => |L.slope k l - z| ≤ R), L.law k l ≤
      ρ ^ (-ε) * R ^ s * D.ν k := by
  classical
  have hρ1 : ρ < 1 := hρhalf.trans_lt (by norm_num)
  let F := fun R => ∑ l ∈ univ.filter (fun l => |L.slope k l - z| ≤ R), L.law k l
  have hFbound (R : ℝ) : F R ≤ (4 * C) * D.ν k :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _ => L.law_nonneg hq k l)).trans
      (L.row_total_le hq hC.le hdom k)
  by_cases hk : 0 < D.ν k
  · let A := (4 * C) * D.ν k
    have hA : 0 < A := by dsimp [A]; positivity
    have hF1 (R : ℝ) : F R / A ≤ 1 := by
      exact (div_le_one hA).mpr (hFbound R)
    have hF2 (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) (R : ℝ) (hR : ρ ≤ R)
        (hRj : R ≤ dscale ρ J j) :
        F R / A ≤ (12 * ρ ^ (-η)) * R ^ (0 : ℝ) * dscale ρ J j ^ s := by
      have hd : 0 ≤ (j : ℝ) / J := by positivity
      have hRmesh := hRj.trans (direction_mesh_bounds hρ hρhalf hd).1
      have hc := L.row_slope_cap_at_depth hq hsep (directionDepth (directionPrecision ρ) ((j : ℝ) / J))
        (hρ.le.trans hR) hRmesh hC.le (Real.rpow_nonneg hρ.le _) hdom (hbin j hj hjJ) k z
      apply (div_le_iff₀ hA).mpr
      convert hc using 1
      rw [Real.rpow_zero, mul_one, dscale, ← Real.rpow_mul hρ.le]
      dsimp [A]
      rw [show s * ((j : ℝ) / J) - η = -η + ((j : ℝ) / J) * s by ring, Real.rpow_add hρ]
      ring
    have hf := frostman_of_profile hρ hρ1 hJ (by omega : 1 ≤ 1) (by omega : 1 ≤ J)
      (le_refl J) (le_refl (0 : ℝ)) hs (by positivity : 0 ≤ 12 * ρ ^ (-η))
      (fun R => F R / A) hF1 hF2 R (by rwa [dscale_self hJ]) hR1
    have hmax : (4 * C) * max (ρ ^ (-((0 + s) * ((1 : ℕ) / (J : ℝ)))))
        ((12 * ρ ^ (-η)) * ρ ^ (-(s / J))) ≤ ρ ^ (-ε) := by
      rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 4 * C)]
      apply max_le
      · simpa only [zero_add, Nat.cast_one, mul_one_div] using hLoss₀
      · convert hLoss₁ using 1 <;> ring
    have h := (div_le_iff₀ hA).mp hf
    calc
      F R ≤ _ := h
      _ = ((4 * C) * max (ρ ^ (-((0 + s) * ((1 : ℕ) / (J : ℝ)))))
          ((12 * ρ ^ (-η)) * ρ ^ (-(s / J)))) * R ^ s * D.ν k := by
        dsimp [A]
        rw [zero_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg (hρ.le.trans hR) _)) hk.le
  · have hz : D.ν k = 0 := le_antisymm (not_lt.mp hk) (D.label_nonneg k)
    have h := hFbound R
    simpa only [hz, mul_zero] using h

noncomputable def toDirectionData (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hs : 0 ≤ s)
    (hq : ∀ k l, 0 ≤ q k l) (hsep : 0 < sep) {C η ε : ℝ} (hC : 0 < C)
    (hdom : ∀ k l, q k l ≤ C * D.parameterPair k l) (J : ℕ) (hJ : 0 < J)
    (hbin : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ k l, 0 < q k l →
      D.directionMass (directionDepth (directionPrecision ρ) ((j : ℝ) / J)) k l ≤
        ρ ^ (s * ((j : ℝ) / J) - η) * D.ν k)
    (hLoss₀ : (4 * C) * ρ ^ (-(s / J)) ≤ ρ ^ (-ε))
    (hLoss₁ : (48 * C * ρ ^ (-η)) * ρ ^ (-(s / J)) ≤ ρ ^ (-ε))
    (hDensity : 4 * C ≤ ρ ^ (-ε)) (hSep : ρ ^ ε ≤ sep) : PairDirectionData D ε where
  law := L.law
  nonneg := L.law_nonneg hq
  total := L.law_total
  K := 4 * C
  K_pos := by positivity
  K_le := hDensity
  domination := by
    intro k l
    exact (L.law_le hq k l).trans (by
      have h := mul_le_mul_of_nonneg_left (hdom k l) (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [mul_assoc] using h)
  vertical := L.vertical
  slope := L.slope
  slope_bound := L.slope_bound hsep
  slope_eq := by
    intro k l hkl
    exact if_pos (L.law_support hq hkl).1
  separated := fun k l hkl => hSep.trans (L.separated (k, l) (L.law_support hq hkl).1).1
  row_cap := L.row_slope_cap hρ hρhalf hs hq hsep hC hdom J hJ hbin hLoss₀ hLoss₁

end PairChart

namespace PairDirectionData

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ ε : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} (P : PairDirectionData D ε)

noncomputable def weakenLoss (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ' : ℝ} (hκ : κ ≤ κ') :
    PairDirectionData (D.weakenLoss hρ hρ1 hκ) ε where
  law := P.law
  nonneg := P.nonneg
  total := P.total
  K := P.K
  K_pos := P.K_pos
  K_le := P.K_le
  domination := P.domination
  vertical := P.vertical
  slope := P.slope
  slope_bound := P.slope_bound
  slope_eq := P.slope_eq
  separated := P.separated
  row_cap := P.row_cap

theorem absolute_cap (z R : ℝ) (hR : ρ ≤ R) (hR1 : R ≤ 1) :
    ∑ k, ∑ l ∈ univ.filter (fun l => |P.slope k l - z| ≤ R), P.law k l ≤ ρ ^ (-ε) * R ^ s := by
  calc
    _ ≤ ∑ k, ρ ^ (-ε) * R ^ s * D.ν k := sum_le_sum (fun k _ => P.row_cap k z R hR hR1)
    _ = _ := by rw [← mul_sum, D.label_total, mul_one]

end PairDirectionData

end Submission.Obl.br3_affine_block_law_closure_rules
