/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/FiniteSlopePalette.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments

namespace Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette
open Submission.Lib.K4PotentialPlaneMenus

open Set
open Submission.Lib.K4ChartLifting

noncomputable section

def slope (n : ℕ) (i : Fin (2 * n + 1)) : ℝ := (i : ℝ) / n - 1

theorem slope_abs_le_one {n : ℕ} (hn : 0 < n) (i : Fin (2 * n + 1)) : |slope n i| ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (i : ℝ) ≤ 2 * n := by exact_mod_cast (show i.val ≤ 2 * n by omega)
  have h0 : (0 : ℝ) ≤ (i : ℝ) / n := div_nonneg (by positivity) hnR.le
  have h1 : (i : ℝ) / n ≤ 2 := (div_le_iff₀ hnR).mpr hi
  exact abs_le.mpr ⟨by dsimp only [slope]; linarith, by dsimp only [slope]; linarith⟩

/-- A fixed finite palette covers every slope in the coordinate gauge.
It is chosen independently of the source, conditional laws and witnesses. -/
theorem exists_close_slope {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : |a| ≤ 1) :
    ∃ i : Fin (2 * n + 1), |slope n i - a| ≤ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let k : ℤ := ⌊(n : ℝ) * (a + 1)⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hnR.le (by linarith [(abs_le.mp ha).1]))
  have hkR : (k : ℝ) ≤ 2 * n := (Int.floor_le _).trans (by nlinarith [(abs_le.mp ha).2])
  have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  have hkn : k.toNat ≤ 2 * n := by exact_mod_cast (hcast ▸ hkR)
  let i : Fin (2 * n + 1) := ⟨k.toNat, by omega⟩
  refine ⟨i, ?_⟩
  have hh := Submission.Lib.K4VelocityStrips.midpoint_floor_center_bound (inv_pos.mpr hnR) (a + 1)
  have hh' : |(a + 1) - (k : ℝ) / n| ≤ (n : ℝ)⁻¹ := by
    simpa only [k, div_inv_eq_mul, inv_inv, div_eq_mul_inv, mul_comm] using hh
  change |((k.toNat : ℕ) : ℝ) / n - 1 - a| ≤ _
  rw [hcast, show (k : ℝ) / n - 1 - a = -((a + 1) - (k : ℝ) / n) by ring, abs_neg]
  exact hh'

def codeRadius (K B : ℝ) : ℕ := ⌈2 * K * (1 + B)⌉₊

def codeRange (K B : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(codeRadius K B : ℤ)) (codeRadius K B : ℤ)) ×ˢ
    (Finset.Icc (-(codeRadius K B : ℤ)) (codeRadius K B : ℤ))

/-- Rounding bounded actual slopes and transverse velocities always lands
in this fixed global finite range. -/
theorem rounded_code_mem (K B a b : ℝ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (ha : |a| ≤ 1) (hb : |b| ≤ 2 * B) : (⌊K * a⌋, ⌊K * b⌋) ∈ codeRange K B := by
  have hR : 2 * K * (1 + B) ≤ (codeRadius K B : ℝ) := Nat.le_ceil _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hfloor (z : ℝ) (hz : |z| ≤ 2 * K * (1 + B)) :
      ⌊z⌋ ∈ Finset.Icc (-(codeRadius K B : ℤ)) (codeRadius K B : ℤ) := by
    have hh := Frame.floor_close (show (0 : ℝ) ≤ codeRadius K B by positivity)
      (show |z - 0| ≤ (codeRadius K B : ℝ) by simpa only [sub_zero] using hz.trans hR)
    have hh' : |⌊z⌋| ≤ (codeRadius K B : ℤ) := by simpa using hh
    exact Finset.mem_Icc.mpr (abs_le.mp hh')
  apply Finset.mem_product.mpr
  constructor
  · apply hfloor
    rw [abs_mul, abs_of_nonneg hK0]
    have hh := mul_le_mul_of_nonneg_left ha hK0
    nlinarith
  · apply hfloor
    rw [abs_mul, abs_of_nonneg hK0]
    have hh := mul_le_mul_of_nonneg_left hb hK0
    nlinarith

theorem codeRange_card (K B : ℝ) : (codeRange K B).card = (2 * codeRadius K B + 1) ^ 2 := by
  have hcard : (Finset.Icc (-(codeRadius K B : ℤ)) (codeRadius K B : ℤ)).card =
      2 * codeRadius K B + 1 := by
    rw [Int.card_Icc]
    have he : (codeRadius K B : ℤ) + 1 - (-(codeRadius K B : ℤ)) =
        ((2 * codeRadius K B + 1 : ℕ) : ℤ) := by omega
    rw [he, Int.toNat_natCast]
  simp only [codeRange, Finset.card_product, hcard, pow_two]

theorem codeRange_card_bound (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ((codeRange K B).card : ℝ) ≤ (4 * K * (1 + B) + 3) ^ 2 := by
  rw [codeRange_card]
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * K * (1 + B))
  have hR : (0 : ℝ) ≤ codeRadius K B := by positivity
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  change 2 * (codeRadius K B : ℝ) + 1 ≤ _
  dsimp only [codeRadius] at hR ⊢
  linarith

end

end Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette
