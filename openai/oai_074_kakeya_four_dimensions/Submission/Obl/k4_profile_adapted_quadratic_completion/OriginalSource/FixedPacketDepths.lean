/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/FixedPacketDepths.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/FixedPacketDepths.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedDensitySource

/-! A fixed finite density grid brackets every actual original packet depth. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def fixedPacketDepth (L δ₀ : ℝ) (s : ℕ → ℝ) (i : ℕ) : ℝ :=
  max 0 ((s i - δ₀) * L)

def fixedPacketDepthGrid (L δ₀ : ℝ) (m : ℕ) (s : ℕ → ℝ) : Finset ℝ :=
  (Finset.range m).image (fixedPacketDepth L δ₀ s)

theorem fixedPacketDepth_mem {L δ₀ : ℝ} {m i : ℕ} {s : ℕ → ℝ} (hi : i < m) :
    fixedPacketDepth L δ₀ s i ∈ fixedPacketDepthGrid L δ₀ m s :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

/-- Every requested pure-density mask depth lies in the frozen range. -/
theorem fixedPacketDepthGrid_valid {L δ₀ κ₁ ρ Ξ u0 : ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hL : 0 < L) (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) :
    ∀ r ∈ fixedPacketDepthGrid L δ₀ m s,0 ≤ r ∧ r ≤ L := by
  obtain ⟨⟨hm,hs0,hstrict,hlast⟩,hΞ,hΞ1,hδ,hδρ,heven,hm2,hs,hmesh,
    hδΞ,hδu,hδρ100,hu0,huΞ⟩ := hgrid
  intro r hr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  have hi' := Finset.mem_range.mp hi
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hiR : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi'
  have hsi : s i ≤ 1 := by
    rw [hs i]
    exact (div_le_one hmR).mpr hiR
  refine ⟨le_max_left _ _,max_le hL.le ?_⟩
  have hh := mul_le_mul_of_nonneg_right (show s i - δ₀ ≤ 1 by linarith only [hsi,hδ]) hL.le
  simpa only [one_mul] using hh

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- The grid is chosen from nominal depths, before any path is supplied.
Its coarser neighbor loses at most the two original depth errors. -/
theorem fixedPacketDepth_bounds (i : ℕ) (hi : i < m) :
    0 ≤ fixedPacketDepth L δ₀ s i ∧ fixedPacketDepth L δ₀ s i ≤ p.r i ∧
      p.r i - fixedPacketDepth L δ₀ s i ≤ 2 * δ₀ * L := by
  have hbounds := hp.level_bounds i hi
  have habs := abs_le.mp hbounds.1
  refine ⟨le_max_left _ _,max_le hbounds.2.1.le ?_,?_⟩
  · nlinarith only [habs.1]
  · have hh : (s i - δ₀) * L ≤ fixedPacketDepth L δ₀ s i := le_max_right _ _
    nlinarith only [habs.2,hh]

end Actual

theorem profile_density_depth_comparison {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) {r₀ r loss : ℝ} (hr₀ : 0 ≤ r₀)
    (hr₀r : r₀ ≤ r) (hrL : r ≤ d.L) (hgap : r - r₀ ≤ loss) (τ : ℝ) :
    ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) ≤
      ENNReal.ofReal (d.N k ^ (loss + τ) * d.N k ^ (-d.f r)) := by
  have hprofile := hd.2.2.2.2.2.2.2.2.2.2.2.1 r₀ r hr₀ hr₀r hrL
  have hN0 : 0 < d.N k := by linarith only [hd.1 k]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hd.1 k])
  linarith only [hprofile.2,hgap]

theorem fixedPacketDepth_profile_comparison {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) {m Mp Dp k : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    (i : ℕ) (hi : i < m) (hrL : p.r i ≤ d.L) (τ : ℝ) :
    ENNReal.ofReal (d.N k ^ (-d.f (fixedPacketDepth d.L δ₀ s i) + τ)) ≤
      ENNReal.ofReal (d.N k ^ (2 * δ₀ * d.L + τ) * d.N k ^ (-d.f (p.r i))) := by
  have hb := fixedPacketDepth_bounds hp i hi
  exact profile_density_depth_comparison hd k hb.1 hb.2.1 hrL hb.2.2 τ

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
