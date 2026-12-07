/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/NormalizedGroupedSliceCaps.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.AffineGroupedScalarCaps
import Submission.Lib.BR3OriginalMiddle.NormalizedFiniteCore

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- The actual mass of a window after a finite point restriction. -/
theorem finiteCoreNormalizedLaw_window_mass {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (E W : Finset Ω) :
    setMass (finiteCoreNormalizedLaw p E) W = setMass p (E ∩ W) / setMass p E := by
  unfold setMass finiteCoreNormalizedLaw
  rw [← sum_div]
  congr 1
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter, mem_inter, and_comm]

/-- Two actual coordinate products give the complete `x+z` box cap on
an ACTUAL normalized finite `(X,N)` slice. All coordinate conditioning
is on finite codes; no exact real observation is conditioned on. -/
theorem normalized_double_slice_box_cap {Ω S0 S1 B : Type*}
    [Fintype Ω] [DecidableEq S0] [DecidableEq S1] [DecidableEq B]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (G0 : Fin 3 → Ω → S0) (G1 : Fin 3 → Ω → S1)
    (N : Ω → B) (X L Z : Ω → ℝ) (offset : S0 → ℝ)
    (decodeN0 : S0 → B) (decodeX : S0 → ℤ)
    (decodeN1 : S1 → B) (decodeL decodeZ : S1 → ℤ)
    {ρ α K0 K1 A AX AZ x z : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hA : 0 ≤ A)
    (hAX : 0 ≤ AX) (hAZ : 0 ≤ AZ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hN0 : ∀ ω, decodeN0 (G0 1 ω) = N ω)
    (hX : ∀ ω, decodeX (G0 0 ω) = FiniteBlocks.bin ρ (X ω))
    (hN1 : ∀ ω, decodeN1 (G1 1 ω) = N ω)
    (hL : ∀ ω, decodeL (G1 1 ω) = FiniteBlocks.bin ρ (L ω))
    (hZ : ∀ ω, decodeZ (G1 2 ω) = FiniteBlocks.bin ρ (Z ω))
    (happrox : ∀ ω, |L ω - (offset (G0 1 ω) + α * X ω)| ≤ 2 * ρ)
    (hprod0 : ∀ a, fiberIn p univ (fun ω => fun j => G0 j ω) a ≤
      K0 * ∏ j, fiberIn p univ (G0 j) (a j))
    (hprod1 : ∀ a, fiberIn p univ (fun ω => fun j => G1 j ω) a ≤
      K1 * ∏ j, fiberIn p univ (G1 j) (a j))
    (hXcap : ∀ t R, ρ ≤ R →
      setMass p (univ.filter (fun ω => |X ω - t| ≤ R)) ≤ AX * R ^ x)
    (hZcap : ∀ t R, ρ ≤ R →
      setMass p (univ.filter (fun ω => |Z ω - t| ≤ R)) ≤ AZ * R ^ z)
    (x0 : S1) (n0 : B)
    (hM : 0 < setMass p (univ.filter (fun ω => G1 0 ω = x0 ∧ N ω = n0)))
    (hratio : fiberIn p univ (G1 0) x0 * fiberIn p univ N n0 ≤
      A * setMass p (univ.filter (fun ω => G1 0 ω = x0 ∧ N ω = n0)))
    (tL tZ r : ℝ) (hr : ρ ≤ r) :
    setMass (finiteCoreNormalizedLaw p (univ.filter (fun ω => G1 0 ω = x0 ∧ N ω = n0)))
      (univ.filter (fun ω => |L ω - tL| ≤ r ∧ |Z ω - tZ| ≤ r)) ≤
      (K1 * A * (K0 * AX * (4 / α) ^ x) * AZ * (2 : ℝ) ^ (x + z)) * r ^ (x + z) := by
  let P := univ.filter (fun ω => G1 0 ω = x0 ∧ N ω = n0)
  let W := univ.filter (fun ω => |L ω - tL| ≤ r ∧ |Z ω - tZ| ≤ r)
  have hAL : 0 ≤ K0 * AX * (4 / α) ^ x := by positivity
  have hLcap := affine_scalar_cap_given_middle_parent p hp hp1 G0 N X L offset decodeN0 decodeX
    hρ hα hα1 hK0 hAX hx hN0 hX happrox hprod0 hXcap
  have hE : ∀ ω ∈ P ∩ W,
      G1 0 ω = x0 ∧ N ω = n0 ∧ |L ω - tL| ≤ r ∧ |Z ω - tZ| ≤ r := by
    intro ω hω
    obtain ⟨hP, hW⟩ := mem_inter.mp hω
    exact ⟨(mem_filter.mp hP).2.1, (mem_filter.mp hP).2.2,
      (mem_filter.mp hW).2.1, (mem_filter.mp hW).2.2⟩
  have hraw := three_group_double_slice_window p hp G1 N L Z decodeN1 decodeL decodeZ
    hρ hK1 hAL hAZ hM hN1 hL hZ hprod1 hLcap hZcap x0 n0 tL tZ r hr (P ∩ W) hE hratio
  have hr0 : 0 < r := hρ.trans_le hr
  have hC : 0 ≤ K1 * A * (K0 * AX * (4 / α) ^ x) * AZ := by positivity
  change setMass (finiteCoreNormalizedLaw p P) W ≤ _
  rw [finiteCoreNormalizedLaw_window_mass]
  calc
    _ ≤ (K1 * A * (K0 * AX * (4 / α) ^ x) * AZ) * (r + ρ) ^ (x + z) := hraw
    _ ≤ (K1 * A * (K0 * AX * (4 / α) ^ x) * AZ) * (2 * r) ^ (x + z) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hr]) (add_nonneg hx hz)) hC
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le]; ring

/-- A joint middle code determining all finest coordinate bins expands
a box by one mesh, without splitting that group into scalar factors. -/
theorem sum_fiberIn_image_box_window_le {Ω S : Type*} [Fintype Ω] [DecidableEq S] {d : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {ρ : ℝ} (hρ : 0 < ρ)
    (F : Ω → S) (value : Ω → Fin d → ℝ) (decode : S → Fin d → ℤ)
    (hcode : ∀ ω j, decode (F ω) j = FiniteBlocks.bin ρ (value ω j))
    (E : Finset Ω) (z : Fin d → ℝ) (r : ℝ)
    (hE : ∀ ω ∈ E, ∀ j, |value ω j - z j| ≤ r) :
    (∑ a ∈ E.image F, fiberIn p univ F a) ≤
      setMass p (univ.filter (fun ω => ∀ j, |value ω j - z j| ≤ r + ρ)) := by
  rw [← finiteCore_pullback_mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
  intro ω hω
  obtain ⟨ω', hω', heq⟩ := mem_image.mp (mem_filter.mp hω).2
  refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
  have hbin := congrArg (fun a => decode a j) heq
  simp only [hcode] at hbin
  have hnear := (FiniteBlocks.abs_sub_lt_of_bin_eq hρ hbin).le
  calc
    _ ≤ |value ω j - value ω' j| + |value ω' j - z j| := abs_sub_le _ _ _
    _ ≤ ρ + r := add_le_add (by simpa only [abs_sub_comm] using hnear) (hE ω' hω' j)
    _ = _ := add_comm _ _

/-- The whole joint middle-group cap survives on an ACTUAL normalized
finite `(X,Z)` slice. It keeps its joint exponent, without asserting
independence between the two middle coordinates. -/
theorem normalized_middle_slice_box_cap {Ω S : Type*}
    [Fintype Ω] [DecidableEq S] {d : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (G : Fin 3 → Ω → S)
    (U : Ω → Fin d → ℝ) (decodeU : S → Fin d → ℤ)
    {ρ K A AU q : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hAU : 0 ≤ AU) (hq : 0 ≤ q)
    (hU : ∀ ω j, decodeU (G 1 ω) j = FiniteBlocks.bin ρ (U ω j))
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn p univ (G j) (a j))
    (hUcap : ∀ (z : Fin d → ℝ) (R : ℝ), ρ ≤ R →
      setMass p (univ.filter (fun ω => ∀ j, |U ω j - z j| ≤ R)) ≤ AU * R ^ q)
    (x0 z0 : S)
    (hM : 0 < setMass p (univ.filter (fun ω => G 0 ω = x0 ∧ G 2 ω = z0)))
    (hratio : fiberIn p univ (G 0) x0 * fiberIn p univ (G 2) z0 ≤
      A * setMass p (univ.filter (fun ω => G 0 ω = x0 ∧ G 2 ω = z0)))
    (z : Fin d → ℝ) (r : ℝ) (hr : ρ ≤ r) :
    setMass (finiteCoreNormalizedLaw p (univ.filter (fun ω => G 0 ω = x0 ∧ G 2 ω = z0)))
      (univ.filter (fun ω => ∀ j, |U ω j - z j| ≤ r)) ≤
        (K * A * AU * (2 : ℝ) ^ q) * r ^ q := by
  let P := univ.filter (fun ω => G 0 ω = x0 ∧ G 2 ω = z0)
  let W := univ.filter (fun ω => ∀ j, |U ω j - z j| ≤ r)
  have hE : ∀ ω ∈ P ∩ W, G 0 ω = x0 ∧ G 2 ω = z0 :=
    fun ω hω => (mem_filter.mp (mem_inter.mp hω).1).2
  have hbox := sum_fiberIn_image_box_window_le p hp hρ (G 1) U decodeU hU (P ∩ W) z r
    (fun ω hω => (mem_filter.mp (mem_inter.mp hω).2).2)
  have hscale : ρ ≤ r + ρ := by linarith only [hr, hρ]
  have hmid : (∑ a ∈ (P ∩ W).image (G 1), fiberIn p univ (G 1) a) ≤ AU * (r + ρ) ^ q :=
    hbox.trans (hUcap z (r + ρ) hscale)
  have hraw := three_group_fixed_outer_slice p hp G hK hM hprod x0 z0 (P ∩ W) hE hratio
  have hKA : 0 ≤ K * A := mul_nonneg hK hA
  have hC : 0 ≤ K * A * AU := mul_nonneg hKA hAU
  have hr0 : 0 < r := hρ.trans_le hr
  change setMass (finiteCoreNormalizedLaw p P) W ≤ _
  rw [finiteCoreNormalizedLaw_window_mass]
  calc
    _ ≤ K * A * (AU * (r + ρ) ^ q) := hraw.trans (mul_le_mul_of_nonneg_left hmid hKA)
    _ = (K * A * AU) * (r + ρ) ^ q := by ring
    _ ≤ (K * A * AU) * (2 * r) ^ q := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith only [hr]) hq) hC
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le]; ring

end Submission.Lib.BR3OriginalMiddle
