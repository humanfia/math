import Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Classical
open Submission.Lib.K4ChartLifting

noncomputable section

/-- A short hidden list turns bounded joint-cell packet menus into a
bounded menu on the ORIGINAL base cell alone. -/
def basePacketMenu {ι : Type*} [Fintype ι]
    (K : ι → Set CompactGridCensus.Observation) (mesh : ℝ)
    (lists : (Fin 3 → ℤ) → Finset ℤ) (code : Fin 3 → ℤ) : Finset ι :=
  (lists code).biUnion fun k => Finset.univ.filter
    (fun b => (CompactGridCensus.cell mesh (code,k) ∩ K b).Nonempty)

theorem basePacketMenu_card {ι : Type*} [Fintype ι]
    (K : ι → Set CompactGridCensus.Observation) (mesh : ℝ)
    (lists : (Fin 3 → ℤ) → Finset ℤ) {n : ℕ} {listBound : ℝ}
    (hjoint : ∀ code : CompactGridCensus.Code,
      (Finset.univ.filter (fun b => (CompactGridCensus.cell mesh code ∩ K b).Nonempty)).card ≤ n)
    (hlist : ∀ code, ((lists code).card : ℝ) ≤ listBound) (code : Fin 3 → ℤ) :
    ((basePacketMenu K mesh lists code).card : ℝ) ≤ listBound*n := by
  have hh : (basePacketMenu K mesh lists code).card ≤ (lists code).card*n := by
    unfold basePacketMenu
    apply (Finset.card_biUnion_le).trans
    calc
      _ ≤ ∑ _k ∈ lists code, n := Finset.sum_le_sum (fun k _ => hjoint (code,k))
      _ = (lists code).card*n := by simp
  exact (Nat.cast_le.mpr hh).trans (by exact_mod_cast mul_le_mul_of_nonneg_right (hlist code) (Nat.cast_nonneg n))

/-- The packet containing a surviving actual source event is on the
bounded menu of its existing native BASE cell. No observation fiber is
introduced or used to strengthen a strip cap. -/
theorem original_packet_mem_basePacketMenu {ι : Type*} [Fintype ι]
    (Fr : Frame) (Bv width mesh : ℝ)
    (K : ι → Set CompactGridCensus.Observation) (F : ι → Set Ev)
    (Source bad : Set Ev) (lists : (Fin 3 → ℤ) → Finset ℤ)
    (hK : ∀ b p, p ∈ Source ∩ F b → p ∉ bad →
      NativeObservation.transform Fr (obs Bv width p) ∈ K b)
    (hlist : ∀ p ∈ Source, ⌊Bv*graphPoint p.1 p.2 3/width⌋ ∈
      lists (fun i => ⌊NativeBaseLines.base Fr p i/mesh⌋))
    (b : ι) (p : Ev) (hp : p ∈ Source ∩ F b) (hbad : p ∉ bad) :
    b ∈ basePacketMenu K mesh lists (fun i => ⌊NativeBaseLines.base Fr p i/mesh⌋) := by
  unfold basePacketMenu
  apply Finset.mem_biUnion.mpr
  refine ⟨⌊Bv*graphPoint p.1 p.2 3/width⌋,hlist p hp.1,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  refine ⟨NativeObservation.transform Fr (obs Bv width p),?_,hK b p hp hbad⟩
  rw [CompactGridCensus.mem_cell_iff,NativeObservation.query_code_eq]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
