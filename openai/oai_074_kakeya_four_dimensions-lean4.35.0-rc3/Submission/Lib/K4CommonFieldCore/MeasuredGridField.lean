/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/MeasuredGridField.lean. -/
import Submission.Lib.K4CommonFieldCore.GridOccurrences
import Submission.Lib.K4CommonFieldCore.GridNumerics
import Submission.Lib.K4CommonFieldCore.MeasuredDirections

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open Submission.Lib.K4ScalarActualSwitching
open scoped ENNReal Classical

theorem gridMean_restricted_cell_test {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : SimpleFunc Ω I)
    (E : Set Ω) (P : I → Prop) :
    gridMean (fun i => (μ (E ∩ {p | cell p=i})).toReal) (fun i => if P i then 1 else 0) =
      (μ {p | p ∈ E ∧ P (cell p)}).toReal := by
  have h := gridMean_state_test (μ.restrict E) cell (fun i => cell.measurableSet_fiber i) P
  have hfiber (i : I) : (μ.restrict E) {p | cell p=i} = μ (E ∩ {p | cell p=i}) := by
    have hm : MeasurableSet {p | cell p=i} := by
      convert cell.measurableSet_fiber i using 1
      ext p
      rfl
    rw [Measure.restrict_apply hm,inter_comm]
  have htest : (μ.restrict E) {p | P (cell p)} = μ {p | p ∈ E ∧ P (cell p)} := by
    have hm : MeasurableSet {p | P (cell p)} := by
      convert cell.measurableSet_preimage {i | P i} using 1
      ext p
      rfl
    rw [Measure.restrict_apply hm]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_ofPred_eq,and_comm]
  simpa only [hfiber,htest] using h

/-- Finite grid interpolation acts on the original measurable source.
The success event is again a predicate of the old state, and the mass
floor is independent of the fine grid width. -/
theorem measured_grid_field {Ω Q I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (state : SimpleFunc Ω Q)
    (keep : Q → Prop) (cellMap : Q → I × J) (f g : Q → ℝ)
    (x : I → ℝ) (y : J → ℝ)
    (row : J → ℝ × ℝ) (column : I → ℝ × ℝ) (rowConst : J → ℝ) (columnConst : I → ℝ)
    {a M D D₀ ω ζ K e : ℝ} {G : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hD : 0 < D) (hD₀ : 0 ≤ D₀)
    (hω : 0 < ω) (hζ : 0 < ζ) (hK : 1 ≤ K) (he : 0 ≤ e)
    (hmass : ENNReal.ofReal a ≤ μ {p | keep (state p)})
    (hcap : ∀ i j, μ {p | keep (state p) ∧ cellMap (state p)=(i,j)} ≤
      ENNReal.ofReal (M*ω^2))
    (hIc : (Fintype.card I : ℝ)*ω ≤ D) (hJc : (Fintype.card J : ℝ)*ω ≤ D)
    (hnear : ∀ j, ((univ.filter (fun j' => |y j-y j'| < ζ)).card : ℕ) ≤ G)
    (hGc : (G : ℝ)*ω ≤ D₀*(ζ+ω))
    (hbudget : 2*M^2*D^3*D₀*(ζ+ω) ≤ a^3)
    (hy : ∀ j, |y j| ≤ K)
    (hrow : ∀ j, |(row j).1| ≤ K ∧ |(row j).2| ≤ K)
    (hrowConst : ∀ j, |rowConst j| ≤ K)
    (hrowFit : ∀ q, keep q →
      |f q-((row (cellMap q).2).1+(row (cellMap q).2).2*x (cellMap q).1)| ≤ e ∧
        |g q-rowConst (cellMap q).2| ≤ e)
    (hcolFit : ∀ q, keep q →
      |f q-((column (cellMap q).1).1+(column (cellMap q).1).2*y (cellMap q).2)| ≤ e ∧
        |g q-columnConst (cellMap q).1| ≤ e) :
    ∃ (β : Fin 4 → ℝ) (c : ℝ), (∀ i, |β i| ≤ 2*K^2/ζ) ∧ |c| ≤ K ∧
      ENNReal.ofReal (a^3/(2*M^2*D^4)) ≤ μ {p | keep (state p) ∧
        |f (state p)-bilinearValue β (x (cellMap (state p)).1) (y (cellMap (state p)).2)| ≤
          3*e+16*e*K/ζ ∧ |g (state p)-c| ≤ 7*e} := by
  classical
  let E : Set Ω := {p | keep (state p)}
  let cell := state.map cellMap
  let w (i : I) (j : J) : ℝ := (μ (E ∩ {p | cell p=(i,j)})).toReal
  have hW : (∑ i, ∑ j, w i j)=(μ E).toReal := by
    have h := gridMean_restricted_cell_test μ cell E (fun _ => True)
    simpa [gridMean,w,Fintype.sum_prod_type] using h
  have haW : a ≤ ∑ i, ∑ j, w i j := by
    rw [hW]
    have h := ENNReal.toReal_mono (measure_ne_top μ E) hmass
    simpa only [ENNReal.toReal_ofReal ha.le] using h
  have hW1 : (∑ i, ∑ j, w i j) ≤ 1 := by
    rw [hW]
    exact (measureReal_mono (subset_univ E)).trans_eq (by simp)
  have hmass0 : μ E ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr ha).trans_le hmass)
  obtain ⟨p₀,_⟩ := nonempty_of_measure_ne_zero hmass0
  let : Nonempty I := ⟨(cellMap (state p₀)).1⟩
  let : Nonempty J := ⟨(cellMap (state p₀)).2⟩
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hJ : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ i j, 0 ≤ w i j := fun _ _ => ENNReal.toReal_nonneg
  have hcap' (i : I) (j : J) : w i j ≤ M*ω^2 := by
    have hEq : E ∩ {p | cell p=(i,j)} = {p | keep (state p) ∧ cellMap (state p)=(i,j)} := by
      ext p
      rfl
    have h := ENNReal.toReal_mono (by finiteness) (hcap i j)
    simpa only [w,hEq,ENNReal.toReal_ofReal (by positivity : 0 ≤ M*ω^2)] using h
  let Occ (i : I) (j : J) : Set Q := {q | q ∈ state.range ∧ keep q ∧ cellMap q=(i,j)}
  have hoccupied (i : I) (j : J) (hij : 0 < w i j) : (Occ i j).Nonempty := by
    have hz : μ (E ∩ {p | cell p=(i,j)}) ≠ 0 := by
      intro hzero
      have : w i j=0 := by simp only [w,hzero,ENNReal.toReal_zero]
      linarith
    obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero hz
    exact ⟨state p,state.mem_range_self p,hp.1,hp.2⟩
  obtain ⟨hpos,hnum⟩ := grid_interpolation_mass_floor ha haW hW1 hM hD hD₀ hω hζ.le
    hI hJ (Nat.cast_nonneg G) hIc hJc hGc hbudget
  obtain ⟨β,c,hβ,hc,hgrid⟩ := exists_grid_field_of_occurrences w Occ f g x y row column
    rowConst columnConst hw (by positivity : 0 < M*ω^2) hcap' hK hζ he hy hrow hrowConst
    hoccupied (fun i j q hq => by simpa only [hq.2.2] using hrowFit q hq.2.1)
    (fun i j q hq => by simpa only [hq.2.2] using hcolFit q hq.2.1) hnear hpos
  let Success (i : I) (j : J) : Prop := ∀ q ∈ Occ i j,
    |f q-bilinearValue β (x i) (y j)| ≤ 3*e+16*e*K/ζ ∧ |g q-c| ≤ 7*e
  have hsuccess : (∑ i, ∑ j, if Success i j then w i j else 0) =
      (μ {p | p ∈ E ∧ Success (cell p).1 (cell p).2}).toReal := by
    have h := gridMean_restricted_cell_test μ cell E (fun c => Success c.1 c.2)
    calc _ = gridMean (fun c => (μ (E ∩ {p | cell p=c})).toReal)
          (fun c => if Success c.1 c.2 then 1 else 0) := by
          unfold gridMean
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases hh : Success i j <;> simp [hh,w]
      _ = _ := h
  have hfloor : ENNReal.ofReal (a^3/(2*M^2*D^4)) ≤
      μ {p | p ∈ E ∧ Success (cell p).1 (cell p).2} := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    rw [← hsuccess]
    exact hnum.trans hgrid
  refine ⟨β,c,hβ,hc,hfloor.trans (measure_mono ?_)⟩
  intro p hp
  refine ⟨hp.1,?_⟩
  exact hp.2 (state p) ⟨state.mem_range_self p,hp.1,rfl⟩

end Submission.Lib.K4CommonFieldCore
