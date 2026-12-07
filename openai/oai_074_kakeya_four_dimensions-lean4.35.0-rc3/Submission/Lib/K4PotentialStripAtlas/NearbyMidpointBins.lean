/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/NearbyMidpointBins.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4VelocityStrips.StripBins
import Submission.Lib.K4ChartLifting.NormAngular
import Submission.Lib.K4PotentialStripAtlas.PacketBaseDiameter

namespace Submission.Lib.K4PotentialStripAtlas.NearbyMidpointBins
open Submission.Lib.K4PotentialPlaneMenus

open Set
open Submission.Lib.K4VelocityStrips
open scoped RealInnerProductSpace

noncomputable section

/-- Perturbing the observed time/base only enlarges the midpoint-bin list
by its explicit prediction error. This list is shared throughout a fine
packet; its size is independent of all ambient position-bin ranges. -/
theorem midpoint_bin_mem_list_of_nearby_base
    {r β t t0 δY δt : ℝ} {D E : ℕ} {a v n Y0 : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) (hn : ‖n‖ = 1)
    (hvel : |inner ℝ v n - β| ≤ (D : ℝ) * r)
    (hY : ‖a + t • v - Y0‖ ≤ δY) (htt : |t - t0| ≤ δt)
    (hsmall : δY + δt * |β| ≤ (E : ℝ) * r) :
    ⌊inner ℝ (a + (1 / 2 : ℝ) • v) n / r⌋ ∈
      midpointBinList r n β t0 Y0 (D + E) := by
  let actual := inner ℝ (a + (1 / 2 : ℝ) • v) n
  let predicted := inner ℝ Y0 n + (1 / 2 - t0) * β
  have he : actual - predicted =
      (1 / 2 - t) * (inner ℝ v n - β) + inner ℝ (a + t • v - Y0) n + (t0 - t) * β := by
    simp only [actual, predicted, inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  have htime : |(1 / 2 : ℝ) - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfirst : |(1 / 2 - t) * (inner ℝ v n - β)| ≤ (D : ℝ) * r := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul htime hvel (abs_nonneg _) zero_le_one
  have hsecond : |inner ℝ (a + t • v - Y0) n| ≤ δY := by
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [hn, mul_one] using hY)
  have hthird : |(t0 - t) * β| ≤ δt * |β| := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right htt (abs_nonneg β)
  have herror : |actual - predicted| ≤ ((D + E : ℕ) : ℝ) * r := by
    rw [he]
    calc
      _ ≤ |(1 / 2 - t) * (inner ℝ v n - β) + inner ℝ (a + t • v - Y0) n| + |(t0 - t) * β| :=
        abs_add_le _ _
      _ ≤ (|(1 / 2 - t) * (inner ℝ v n - β)| + |inner ℝ (a + t • v - Y0) n|) + |(t0 - t) * β| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (D : ℝ) * r + δY + δt * |β| := add_le_add (add_le_add hfirst hsecond) hthird
      _ ≤ ((D + E : ℕ) : ℝ) * r := by push_cast; linarith
  have hdiv : |actual / r - predicted / r| ≤ ((D + E : ℕ) : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr herror
  have hfloor := Submission.Lib.K4ChartLifting.Frame.floor_close (by positivity) hdiv
  have hfloor' : |⌊actual / r⌋ - ⌊predicted / r⌋| ≤ ((D + E : ℕ) : ℤ) := by
    simpa only [Int.ceil_natCast] using hfloor
  change ⌊actual / r⌋ ∈ Finset.Icc (⌊predicted / r⌋ - (D + E)) (⌊predicted / r⌋ + (D + E))
  rw [Finset.mem_Icc]
  have hh := abs_le.mp hfloor'
  omega

/-- A finite family of midpoint codes in that common list has the same
fixed cardinality bound as at one exact observation. -/
theorem nearby_midpoint_codes_card {ι : Type} [Fintype ι]
    {r β t0 : ℝ} {D E : ℕ} {n Y0 : EuclideanSpace ℝ (Fin 2)}
    (code : ι → ℤ) (hcode : Function.Injective code)
    (hknown : ∀ i, code i ∈ midpointBinList r n β t0 Y0 (D + E)) :
    Fintype.card ι ≤ 2 * (D + E) + 1 := by
  classical
  have hh := Fintype.card_le_of_injective
    (fun i => (⟨code i, hknown i⟩ : midpointBinList r n β t0 Y0 (D + E)))
    (by intro i j hij; exact hcode (congrArg Subtype.val hij))
  simpa only [Fintype.card_coe, midpointBinList_card] using hh

/-- A bounded coarse plane menu and the common midpoint lists bound the
ENTIRE refined chart menu, with no factor for ambient global labels. -/
theorem refined_labels_card {ι : Type} [Fintype ι]
    (planeCode : ι → ℤ × ℤ) (bin : ι → ℤ)
    (hcode : Function.Injective (fun i => (planeCode i, bin i)))
    (r t0 : ℝ) (n : (ℤ × ℤ) → EuclideanSpace ℝ (Fin 2))
    (β : (ℤ × ℤ) → ℝ) (Y0 : EuclideanSpace ℝ (Fin 2)) (C Q : ℕ)
    (hplanes : (Finset.univ.image planeCode).card ≤ Q)
    (hbins : ∀ i, bin i ∈ midpointBinList r (n (planeCode i)) (β (planeCode i)) t0 Y0 C) :
    Fintype.card ι ≤ Q * (2 * C + 1) := by
  classical
  let planes := Finset.univ.image planeCode
  let menu := planes.sigma (fun c => midpointBinList r (n c) (β c) t0 Y0 C)
  let encode (i : ι) : (Σ _ : ℤ × ℤ, ℤ) := ⟨planeCode i, bin i⟩
  have hmem (i : ι) : encode i ∈ menu := Finset.mem_sigma.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hbins i⟩
  have hh := Fintype.card_le_of_injective
    (fun i => (⟨encode i, hmem i⟩ : menu))
    (by
      intro i j hij
      have he := congrArg Subtype.val hij
      apply hcode
      exact Prod.ext (congrArg Sigma.fst he) (congrArg (fun s : (Σ _ : ℤ × ℤ, ℤ) => s.2) he))
  have hm : menu.card = planes.card * (2 * C + 1) := by
    simp [menu, Finset.card_sigma, midpointBinList_card]
  have hh' : Fintype.card ι ≤ planes.card * (2 * C + 1) := by
    simpa only [Fintype.card_coe, hm] using hh
  exact hh'.trans (Nat.mul_le_mul_right (2 * C + 1) hplanes)

end

end Submission.Lib.K4PotentialStripAtlas.NearbyMidpointBins
