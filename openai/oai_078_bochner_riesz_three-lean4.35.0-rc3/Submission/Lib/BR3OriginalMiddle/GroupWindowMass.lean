/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/GroupWindowMass.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.GroupMassProduct
import Submission.Lib.BR3OriginalMiddle.FiniteCoreMass
import Submission.Lib.BR3OriginalMiddle.FiniteBlockBinProduct

namespace Submission.Lib.BR3OriginalMiddle

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω S : Type*} [Fintype Ω] [DecidableEq S]

theorem sum_fiberIn_univ_image (p : Ω → ℝ) (F : Ω → S) :
    (∑ t ∈ univ.image F, fiberIn p univ F t) = ∑ ω, p ω := by
  unfold fiberIn
  exact sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem F (mem_univ ω)) p

/-- A group symbol that determines the finest scalar bin expands a
scalar window by at most one finest mesh when its masses are summed. -/
theorem sum_fiberIn_window_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {ρ : ℝ} (hρ : 0 < ρ) (F : Ω → S) (value : Ω → ℝ) (decode : S → ℤ)
    (hcode : ∀ ω, decode (F ω) = ⌊value ω / ρ⌋) (z r : ℝ) :
    (∑ t ∈ (univ.filter (fun ω => |value ω - z| ≤ r)).image F, fiberIn p univ F t) ≤
      setMass p (univ.filter (fun ω => |value ω - z| ≤ r + ρ)) := by
  rw [← finiteCore_pullback_mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
  intro ω hω
  obtain ⟨ω', hω', hF⟩ := mem_image.mp (mem_filter.mp hω).2
  have hb : FiniteBlocks.bin ρ (value ω') = FiniteBlocks.bin ρ (value ω) := by
    simpa only [hcode, FiniteBlocks.bin] using congrArg decode hF
  have hclose := (FiniteBlocks.abs_sub_lt_of_bin_eq hρ hb).le
  have hz := (mem_filter.mp hω').2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  calc
    _ ≤ |value ω - value ω'| + |value ω' - z| := abs_sub_le _ _ _
    _ ≤ ρ + r := add_le_add (by simpa only [abs_sub_comm] using hclose) hz
    _ = _ := add_comm _ _

/-- The three GROUP products give an XY window bound even when Y is
only one component of the joint middle group. No independence inside
that group is assumed. All factors use the CURRENT column law. -/
theorem three_group_two_window_mass (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (group : Ω → Fin 3 → S) (X Y : Ω → ℝ) (decodeX decodeY : S → ℤ)
    {ρ K AX AY a b M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hK : 0 ≤ K) (hAX : 0 ≤ AX) (hAY : 0 ≤ AY) (htotal : ∑ ω, p ω = M)
    (hcodeX : ∀ ω, decodeX (group ω 0) = ⌊X ω / ρ⌋)
    (hcodeY : ∀ ω, decodeY (group ω 1) = ⌊Y ω / ρ⌋)
    (hprod : ∀ t, fiberIn p univ group t * M ^ 2 ≤
      K * ∏ j, fiberIn p univ (fun ω => group ω j) (t j))
    (hX : ∀ z r, ρ ≤ r → setMass p (univ.filter (fun ω => |X ω - z| ≤ r)) ≤ AX * r ^ a * M)
    (hY : ∀ z r, ρ ≤ r → setMass p (univ.filter (fun ω => |Y ω - z| ≤ r)) ≤ AY * r ^ b * M)
    (zX zY r : ℝ) (hr : ρ ≤ r) :
    setMass p (univ.filter (fun ω => |X ω - zX| ≤ r ∧ |Y ω - zY| ≤ r)) ≤
      K * AX * AY * (r + ρ) ^ a * (r + ρ) ^ b * M := by
  let T0 := (univ.filter (fun ω => |X ω - zX| ≤ r)).image (fun ω => group ω 0)
  let T1 := (univ.filter (fun ω => |Y ω - zY| ≤ r)).image (fun ω => group ω 1)
  let T2 := univ.image (fun ω => group ω 2)
  let T : Fin 3 → Finset S := ![T0, T1, T2]
  let E := univ.filter (fun ω => |X ω - zX| ≤ r ∧ |Y ω - zY| ≤ r)
  have hE (ω : Ω) (hω : ω ∈ E) (_hpω : 0 < p ω) (j : Fin 3) : group ω j ∈ T j := by
    fin_cases j
    · exact mem_image.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.1⟩, rfl⟩
    · exact mem_image.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.2⟩, rfl⟩
    · exact mem_image_of_mem _ (mem_univ ω)
  have hsum := mass_le_product p hp group (sq_nonneg M) hprod T E hE
  have h2 : (∑ t ∈ T2, fiberIn p univ (fun ω => group ω 2) t) = M :=
    (sum_fiberIn_univ_image p (fun ω => group ω 2)).trans htotal
  simp only [Fin.prod_univ_three] at hsum
  change (∑ ω ∈ E, p ω) * M ^ 2 ≤ K *
    ((∑ t ∈ T0, fiberIn p univ (fun ω => group ω 0) t) *
      (∑ t ∈ T1, fiberIn p univ (fun ω => group ω 1) t) *
      (∑ t ∈ T2, fiberIn p univ (fun ω => group ω 2) t)) at hsum
  rw [h2] at hsum
  have h0 := (sum_fiberIn_window_le p hp hρ (fun ω => group ω 0) X decodeX hcodeX zX r).trans
    (hX zX (r + ρ) (by linarith))
  have h1 := (sum_fiberIn_window_le p hp hρ (fun ω => group ω 1) Y decodeY hcodeY zY r).trans
    (hY zY (r + ρ) (by linarith))
  have hnon0 : 0 ≤ ∑ t ∈ T0, fiberIn p univ (fun ω => group ω 0) t :=
    sum_nonneg (fun _ _ => fiberIn_nonneg hp _ _ _)
  have hnon1 : 0 ≤ ∑ t ∈ T1, fiberIn p univ (fun ω => group ω 1) t :=
    sum_nonneg (fun _ _ => fiberIn_nonneg hp _ _ _)
  have hwin : (∑ t ∈ T0, fiberIn p univ (fun ω => group ω 0) t) *
      (∑ t ∈ T1, fiberIn p univ (fun ω => group ω 1) t) ≤
      (AX * (r + ρ) ^ a * M) * (AY * (r + ρ) ^ b * M) :=
    mul_le_mul h0 h1 hnon1 (hnon0.trans h0)
  apply (mul_le_mul_iff_left₀ (pow_pos hM 2)).mp
  calc
    _ ≤ K * ((∑ t ∈ T0, fiberIn p univ (fun ω => group ω 0) t) *
        (∑ t ∈ T1, fiberIn p univ (fun ω => group ω 1) t)) * M := by
      simpa only [setMass, mul_assoc] using hsum
    _ ≤ K * ((AX * (r + ρ) ^ a * M) * (AY * (r + ρ) ^ b * M)) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwin hK) hM.le
    _ = _ := by ring

end Submission.Lib.BR3OriginalMiddle
