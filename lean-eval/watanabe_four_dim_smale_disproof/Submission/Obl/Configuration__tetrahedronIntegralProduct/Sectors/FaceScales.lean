-- Adapted from o003/x0008, 8b77f76, Submission/Obl/Disk__nontrivialFundamentalGroup/FaceScales.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Sectors

/-!
# Chords and collapsing vertex clusters on radial faces
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Function
open scoped ContDiff

noncomputable section

/-- Radial coordinates whose product equals the scale of a given gap. -/
def scaleIndices (ρ : Equiv.Perm (Fin 3)) (l : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter (fun k ↦ k ≤ ρ.symm l)

theorem sectorScale_product (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) (l : Fin 3) :
    sectorScale ρ r l = ∏ k ∈ scaleIndices ρ l, r k := by
  simp only [sectorScale,scaleIndices,Finset.prod_filter]
  generalize ρ.symm l = j
  fin_cases j <;> simp [Fin.prod_univ_succ]
  ring

theorem sectorScale_zero_of_ratio (ρ : Equiv.Perm (Fin 3)) {r : Fin 3 → ℝ}
    {k l : Fin 3} (hk : r k = 0) (hkl : k ≤ ρ.symm l) : sectorScale ρ r l = 0 := by
  rw [sectorScale_product]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkl⟩) hk

theorem sectorPosition_total (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    {r : Fin 3 → ℝ} (q : Fin 3 → Fin 3 → ℝ) (h : r 0 = 0) (i : Fin 4) :
    sectorPosition t ρ b r q i = b := by
  simp [sectorPosition,fun l ↦ sectorScale_zero_of_ratio ρ (k := 0) (l := l) h (Fin.zero_le _)]

/-- The adjacent vertices at the gap whose rank is the vanishing radial
index agree along that entire coordinate face. -/
theorem sector_face_pair (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E) {r : Fin 3 → ℝ}
    (q : Fin 3 → Fin 3 → ℝ) {k : Fin 3} (hk : r k = 0) :
    sectorPosition t ρ b r q (ρ k).castSucc = sectorPosition t ρ b r q (ρ k).succ := by
  rw [sectorPosition_succ,sectorScale_zero_of_ratio ρ hk (by simp),zero_smul,add_zero]

/-- With positive largest gap the vertices are spread over at least two
different positions, even on every other radial face. -/
theorem sector_largest_gap_separates (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    {r : Fin 3 → ℝ} (q : Fin 3 → Fin 3 → ℝ) (h : 0 < r 0) :
    sectorPosition t ρ b r q (ρ 0).castSucc ≠ sectorPosition t ρ b r q (ρ 0).succ := by
  rw [sectorPosition_succ,ne_eq,left_eq_add]
  have hn : chordDirection t (q (ρ 0)) ≠ 0 := by
    intro he
    have hm := chordProjection_direction t (q (ρ 0))
    rw [he,map_zero] at hm
    norm_num at hm
  exact smul_ne_zero (by simpa [sectorScale] using h.ne') hn

/-- Removing the overall size leaves this vector for the oriented chord
from i to j in the projected vertex order. -/
def chordVector (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ)
    (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i ≠ j) : E :=
  if h : i < j then sectorChord t ρ r q h else -sectorChord t ρ r q (lt_of_le_of_ne (le_of_not_gt h) hij.symm)

def chordGap (ρ : Equiv.Perm (Fin 3)) {i j : Fin 4} (hij : i ≠ j) : Fin 3 :=
  if h : i < j then dominantGap ρ h else dominantGap ρ (lt_of_le_of_ne (le_of_not_gt h) hij.symm)

theorem chordVector_factor (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E) (r : Fin 3 → ℝ)
    (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    sectorPosition t ρ b r q j - sectorPosition t ρ b r q i =
      sectorScale ρ r (chordGap ρ hij) • chordVector t ρ r q hij := by
  by_cases h : i < j
  · simpa [chordGap,chordVector,h] using sectorChord_factorization t ρ b r q h
  · simp only [chordGap,chordVector,dite_eq_right h,smul_neg]
    rw [← sectorChord_factorization t ρ b r q (lt_of_le_of_ne (le_of_not_gt h) hij.symm),neg_sub]

theorem chordVector_ne_zero (t : ℝ) (ρ : Equiv.Perm (Fin 3)) {r : Fin 3 → ℝ}
    (hr : ∀ k, 0 ≤ r k) (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    chordVector t ρ r q hij ≠ 0 := by
  unfold chordVector
  split <;> simp [sectorChord_ne_zero t ρ hr q]

theorem contDiff_chordVector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : ℝ) (ρ : Equiv.Perm (Fin 3)) {r : X → Fin 3 → ℝ} {q : X → Fin 3 → Fin 3 → ℝ}
    (hr : ∀ l, ContDiff ℝ ∞ (fun x ↦ r x l)) (hq : ∀ l j, ContDiff ℝ ∞ (fun x ↦ q x l j))
    {i j : Fin 4} (hij : i ≠ j) : ContDiff ℝ ∞ (fun x ↦ chordVector t ρ (r x) (q x) hij) := by
  by_cases h : i < j
  · simpa only [chordVector,dite_eq_left h] using contDiff_sectorChord t ρ hr hq h
  · simp only [chordVector,dite_eq_right h]
    exact (contDiff_sectorChord t ρ hr hq _).neg

private theorem gapFactor_ignore_initial (r : Fin 3 → ℝ) (s : ℝ) (a b : Fin 3) :
    gapFactor (update r 0 s) a b = gapFactor r a b := by
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k = 0
  · subst k
    simp
  · simp [h]

theorem chordVector_ignore_initial (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ)
    (q : Fin 3 → Fin 3 → ℝ) (s : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    chordVector t ρ (update r 0 s) q hij = chordVector t ρ r q hij := by
  simp only [chordVector,sectorChord,gapFactor_ignore_initial]

/-- In the positive sector the ordinary logarithmic distance is a smooth
logarithm of a nonzero vector norm plus one logarithm per radial factor. -/
theorem chord_log_decomposition (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E) {r : Fin 3 → ℝ}
    (hr : ∀ l, 0 < r l) (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    Real.log ‖sectorPosition t ρ b r q j - sectorPosition t ρ b r q i‖ =
      Real.log ‖chordVector t ρ r q hij‖ + ∑ k ∈ scaleIndices ρ (chordGap ρ hij), Real.log (r k) := by
  have hn := norm_ne_zero_iff.mpr (chordVector_ne_zero t ρ (fun k ↦ (hr k).le) q hij)
  have hs := sectorScale_pos ρ hr (chordGap ρ hij)
  rw [chordVector_factor t ρ b r q hij,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    Real.log_mul hs.ne' hn,sectorScale_product,Real.log_prod (fun i _ ↦ (hr i).ne'),add_comm]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
