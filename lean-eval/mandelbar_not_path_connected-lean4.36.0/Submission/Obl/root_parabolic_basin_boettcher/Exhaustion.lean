import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher.Reciprocal

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_parabolic_basin_boettcher

open characteristic_basin_antiquadratic_cover

/-- Increasing preimages of a small neighborhood of infinity. -/
def basinStage (c : ℂ) : ℕ → Set ℂ
  | 0 => ball 0 (‖c‖ + 3)⁻¹
  | n + 1 => reciprocalPullback c (basinStage c n)

lemma radius_pos (c : ℂ) : 0 < ‖c‖ + 3 := by positivity

lemma mem_reciprocal_ball {u : ℂ} (hu : u ≠ 0) {R : ℝ} (hR : 0 < R) :
    u ∈ ball 0 R⁻¹ ↔ R < ‖u⁻¹‖ := by
  rw [mem_ball_zero_iff, norm_inv]
  exact lt_inv_comm₀ (norm_pos_iff.mpr hu) hR

lemma basinStage_zero_subset (c : ℂ) : basinStage c 0 ⊆ reciprocalBasin c := by
  intro u hu
  by_cases hz : u = 0
  · exact Or.inl hz
  refine Or.inr ⟨hz, (escapes_iff_exists_large c u⁻¹).mpr ⟨0, ?_⟩⟩
  exact (mem_reciprocal_ball hz (radius_pos c)).mp hu

lemma basinStage_subset {c : ℂ} (hc : c ∈ Mandelbar) (n : ℕ) :
    basinStage c n ⊆ reciprocalBasin c := by
  induction n with
  | zero => exact basinStage_zero_subset c
  | succ n ih =>
      rw [basinStage, ← reciprocalPullback_basin hc]
      exact reciprocalPullback_mono c ih

lemma basinStage_zero_mem (c : ℂ) (n : ℕ) : 0 ∈ basinStage c n := by
  induction n with
  | zero => exact mem_ball_self (inv_pos.mpr (radius_pos c))
  | succ n ih => exact reciprocalPullback_zero ih

lemma reciprocalMap_mem {c u : ℂ} (hc : c ∈ Mandelbar) (hu : u ∈ reciprocalBasin c) :
    1 + c * (conj u) ^ 2 ≠ 0 ∧ reciprocalMap c u ∈ reciprocalBasin c := by
  apply (mem_reciprocalPullback (reciprocalBasin_omits_pole hc)).mp
  rwa [reciprocalPullback_basin hc]

lemma basinStage_first_mono {c : ℂ} (hc : c ∈ Mandelbar) :
    basinStage c 0 ⊆ basinStage c 1 := by
  intro u hu
  by_cases hz : u = 0
  · subst u
    exact basinStage_zero_mem c 1
  have hD := basinStage_zero_subset c hu
  obtain ⟨hd, hm⟩ := reciprocalMap_mem hc hD
  apply (mem_reciprocalPullback
    (fun v hv => reciprocalBasin_omits_pole hc v (basinStage_zero_subset c hv))).mpr
  refine ⟨hd, ?_⟩
  apply (mem_reciprocal_ball (reciprocalMap_ne_zero hz hd) (radius_pos c)).mpr
  rw [reciprocalMap_eq_inv hz, inv_inv]
  exact norm_large_of_norm_large ((mem_reciprocal_ball hz (radius_pos c)).mp hu)

lemma basinStage_mono {c : ℂ} (hc : c ∈ Mandelbar) : Monotone (basinStage c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact basinStage_first_mono hc
  | succ n ih => exact reciprocalPullback_mono c ih

lemma basinStage_open_simplyConnected {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0)
    (n : ℕ) : IsOpen (basinStage c n) ∧ IsSimplyConnected (basinStage c n) := by
  induction n with
  | zero =>
      refine ⟨isOpen_ball, ?_⟩
      let : ContractibleSpace (ball (0 : ℂ) (‖c‖ + 3)⁻¹) :=
        (convex_ball (0 : ℂ) _).contractibleSpace
          ⟨0, mem_ball_self (inv_pos.mpr (radius_pos c))⟩
      exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) (‖c‖ + 3)⁻¹))
  | succ n ih =>
      apply reciprocalPullback_open_simplyConnected ih.1 ih.2
        (fun he => reciprocalBasin_ne_univ hc hcn
          (eq_univ_of_univ_subset (he ▸ basinStage_subset hc n)))
        (basinStage_zero_mem c n)
      exact fun u hu => reciprocalBasin_omits_pole hc u (basinStage_subset hc n hu)

lemma mem_basinStage_of_large {c : ℂ} (hc : c ∈ Mandelbar) {u : ℂ}
    (hu : u ∈ reciprocalBasin c) (hun : u ≠ 0) (n : ℕ)
    (hn : ‖c‖ + 3 < ‖(Tantibar c)^[n] u⁻¹‖) : u ∈ basinStage c n := by
  induction n generalizing u with
  | zero => exact (mem_reciprocal_ball hun (radius_pos c)).mpr hn
  | succ n ih =>
      obtain ⟨hd, hm⟩ := reciprocalMap_mem hc hu
      apply (mem_reciprocalPullback
        (fun v hv => reciprocalBasin_omits_pole hc v (basinStage_subset hc n hv))).mpr
      refine ⟨hd, ih hm (reciprocalMap_ne_zero hun hd) ?_⟩
      rw [reciprocalMap_eq_inv hun, inv_inv, ← Function.iterate_succ_apply]
      exact hn

lemma reciprocalBasin_eq_iUnion {c : ℂ} (hc : c ∈ Mandelbar) :
    reciprocalBasin c = ⋃ n : ℕ, basinStage c n := by
  apply subset_antisymm
  · intro u hu
    rcases hu with hz | ⟨hun, he⟩
    · subst u
      exact mem_iUnion.mpr ⟨0, basinStage_zero_mem c 0⟩
    obtain ⟨n, hn⟩ := (escapes_iff_exists_large c u⁻¹).mp he
    exact mem_iUnion.mpr ⟨n, mem_basinStage_of_large hc (Or.inr ⟨hun, he⟩) hun n hn⟩
  · exact iUnion_subset (basinStage_subset hc)

/-- Infinity adjoined to the escaping basin is a simply connected plane domain. -/
lemma reciprocalBasin_open_simplyConnected {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0) :
    IsOpen (reciprocalBasin c) ∧ IsSimplyConnected (reciprocalBasin c) := by
  have hstage := basinStage_open_simplyConnected hc hcn
  have ho : IsOpen (reciprocalBasin c) := by
    rw [reciprocalBasin_eq_iUnion hc]
    exact isOpen_iUnion fun n => (hstage n).1
  have hconn : IsConnected (reciprocalBasin c) := by
    rw [reciprocalBasin_eq_iUnion hc]
    refine ⟨⟨0, mem_iUnion.mpr ⟨0, basinStage_zero_mem c 0⟩⟩, ?_⟩
    exact isPreconnected_iUnion ⟨0, mem_iInter.mpr (basinStage_zero_mem c)⟩
      (fun n => (hstage n).2.isPathConnected.isConnected.isPreconnected)
  refine ⟨ho, simplyConnected_of_open_exhaustion
    (ho.isConnected_iff_isPathConnected.mp hconn) (fun n => (hstage n).1)
    (basinStage_mono hc) (fun n => (hstage n).2) (basinStage_subset hc) ?_⟩
  exact (reciprocalBasin_eq_iUnion hc).subset

end Submission.Obl.root_parabolic_basin_boettcher
