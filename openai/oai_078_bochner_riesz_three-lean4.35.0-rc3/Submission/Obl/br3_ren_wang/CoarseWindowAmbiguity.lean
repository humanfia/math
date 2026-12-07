import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowGeometry
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Bridge
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Product
import Submission.Lib.BR3PacketFinite.Prediction

namespace Submission.Obl.br3_ren_wang.CoarseWindow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono mesh_window_factor cell mem_cell)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Lib.BR3PacketFinite
open scoped Classical

/-- Changing the spatial parent preserves bounded ambiguity in a line
cell whenever the outer window resolves at least the inner endpoint. -/
theorem pencil_chart_close_of_coarse_rounding
    {R r εC σ : ℝ} (hR : 0 < R) (hr : 0 < r) (hεC : 0 < εC) (hσ : 0 < σ)
    (hscale : εC ≤ σ) (hphysical : R * εC ≤ r * σ)
    (O o l l' : Plane) (horigin : |o 0 - O 0| ≤ 2 * R)
    (hround : roundGrid εC (pencilChart R O l) = roundGrid εC (pencilChart R O l')) :
    ∀ i : Fin 2, |pencilChart r o l i - pencilChart r o l' i| ≤ 4 * σ := by
  have houter (i : Fin 2) :
      |pencilChart R O l i - pencilChart R O l' i| ≤ 2 * εC := by
    have h₁ := roundGrid_coordinate_close hεC (pencilChart R O l) i
    have h₂ := roundGrid_coordinate_close hεC (pencilChart R O l') i
    rw [hround] at h₁
    have ht := abs_sub_le (pencilChart R O l i)
      (roundGrid εC (pencilChart R O l') i) (pencilChart R O l' i)
    rw [abs_sub_comm (pencilChart R O l i) (roundGrid εC (pencilChart R O l') i)] at ht
    linarith only [h₁, h₂, ht]
  have hslope : |l 0 - l' 0| ≤ 2 * εC := by
    simpa only [pencilChart_zero] using houter 0
  have hnum : |l 1 - l' 1 + (l 0 - l' 0) * O 0| ≤ 8 * R * εC := by
    have hh := houter 1
    rw [pencilChart_one, pencilChart_one, ← sub_div, abs_div,
      abs_of_pos (show 0 < 4 * R by positivity)] at hh
    have heq : (l 1 + l 0 * O 0 - O 1) - (l' 1 + l' 0 * O 0 - O 1) =
        l 1 - l' 1 + (l 0 - l' 0) * O 0 := by ring
    rw [heq] at hh
    have hh' := (div_le_iff₀ (show 0 < 4 * R by positivity)).mp hh
    nlinarith only [hh']
  have hprod : |(l 0 - l' 0) * (o 0 - O 0)| ≤ 4 * R * εC := by
    rw [abs_mul]
    have hh := mul_le_mul hslope horigin (abs_nonneg _) (by positivity : 0 ≤ 2 * εC)
    nlinarith only [hh]
  have hnum' : |l 1 - l' 1 + (l 0 - l' 0) * o 0| ≤ 12 * r * σ := by
    calc
      _ = |(l 1 - l' 1 + (l 0 - l' 0) * O 0) +
          (l 0 - l' 0) * (o 0 - O 0)| := by congr 1; ring
      _ ≤ |l 1 - l' 1 + (l 0 - l' 0) * O 0| +
          |(l 0 - l' 0) * (o 0 - O 0)| := abs_add_le _ _
      _ ≤ 12 * r * σ := by nlinarith only [hnum, hprod, hphysical]
  intro i
  fin_cases i
  · change |l 0 - l' 0| ≤ 4 * σ
    linarith only [hslope, hscale, hσ]
  · change |pencilChart r o l 1 - pencilChart r o l' 1| ≤ 4 * σ
    rw [pencilChart_one, pencilChart_one, ← sub_div, abs_div,
      abs_of_pos (show 0 < 4 * r by positivity)]
    apply (div_le_iff₀ (show 0 < 4 * r by positivity)).mpr
    have heq : (l 1 + l 0 * o 0 - o 1) - (l' 1 + l' 0 * o 0 - o 1) =
        l 1 - l' 1 + (l 0 - l' 0) * o 0 := by ring
    rw [heq]
    nlinarith only [hnum', mul_pos hr hσ]

theorem pointOrigin_two_levels (N : ℕ) {a c : ℕ} (hac : a ≤ c) (x : Plane) :
    |pointOrigin N c x 0 - pointOrigin N a x 0| ≤ 2 * mesh N a := by
  have hmem (j : ℕ) : x ∈ cell {x} (blockGrid N j) x :=
    mem_cell.mpr ⟨by simp, rfl⟩
  have ha := pointOrigin_cell_coordinates N a {x} x x (hmem a) 0
  have hc := pointOrigin_cell_coordinates N c {x} x x (hmem c) 0
  have ht := abs_sub_le (pointOrigin N c x 0) (x 0) (pointOrigin N a x 0)
  rw [abs_sub_comm (pointOrigin N c x 0) (x 0), abs_of_nonneg hc.1,
    abs_of_nonneg ha.1] at ht
  linarith only [ht, ha.2, hc.2, mesh_mono N hac]

/-- The actual outer line label and inner spatial parent leave only
constant uncertainty in the unrounded inner pencil coordinates. -/
theorem inner_pencil_close {N a b c d : ℕ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (x x' l l' : Plane)
    (houter : blockGrid N a x = blockGrid N a x')
    (hparent : blockGrid N c x = blockGrid N c x')
    (hline : wline N a b x l = wline N a b x' l') :
    ∀ i : Fin 2,
      |pencilChart (mesh N c) (pointOrigin N c x) l i -
        pencilChart (mesh N c) (pointOrigin N c x') l' i| ≤ 4 * wmesh N c d := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hscale : wmesh N a b ≤ wmesh N c d := by
    dsimp only [wmesh]
    exact div_le_div_of_nonneg_right (mesh_mono N (by omega : d - c ≤ b - a)) (by norm_num)
  have hphysical : mesh N a * wmesh N a b ≤ mesh N c * wmesh N c d := by
    simp only [wmesh, ← mul_div_assoc, ← mesh_window_factor N a b hab,
      ← mesh_window_factor N c d hcd]
    exact div_le_div_of_nonneg_right (mesh_mono N hdb) (by norm_num)
  have hO := pointOrigin_congr houter
  have ho := pointOrigin_congr hparent
  dsimp only [wline] at hline
  rw [← hO] at hline
  rw [← ho]
  exact pencil_chart_close_of_coarse_rounding (mesh_pos N a) (mesh_pos N c)
    (wmesh_pos N a b) (wmesh_pos N c d) hscale hphysical
    _ _ l l' (pointOrigin_two_levels N hac x) hline

/-- A fixed list covering every rounding of a point whose two coordinates
lie within four mesh lengths of the predictor. -/
noncomputable def roundingList (σ : ℝ) (v : Plane) : Finset Plane :=
  ((Icc (⌊v 0 / σ⌋ - 5) (⌊v 0 / σ⌋ + 5)).product
    (Icc (⌊v 1 / σ⌋ - 5) (⌊v 1 / σ⌋ + 5))).image
      (fun z : ℤ × ℤ => WithLp.toLp 2 ![(z.1 : ℝ) * σ, (z.2 : ℝ) * σ])

theorem card_roundingList (σ : ℝ) (v : Plane) : (roundingList σ v).card ≤ 121 := by
  have hI (z : ℤ) : (Icc (z - 5) (z + 5)).card = 11 := by
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (Icc (⌊v 0 / σ⌋ - 5) (⌊v 0 / σ⌋ + 5)).card *
        (Icc (⌊v 1 / σ⌋ - 5) (⌊v 1 / σ⌋ + 5)).card :=
      card_image_le.trans_eq (Finset.card_product _ _)
    _ = 121 := by norm_num only [hI]

theorem mem_roundingList {σ : ℝ} (hσ : 0 < σ) (v w : Plane)
    (hclose : ∀ i : Fin 2, |w i - v i| ≤ 4 * σ) :
    roundGrid σ w ∈ roundingList σ v := by
  have hcoord (i : Fin 2) :
      ⌊w i / σ⌋ ∈ Icc (⌊v i / σ⌋ - 5) (⌊v i / σ⌋ + 5) := by
    have hh := scaled_floor_prediction_error (N := 4) hσ (hclose i)
    have hb := abs_le.mp hh
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  apply mem_image.mpr
  refine ⟨(⌊w 0 / σ⌋, ⌊w 1 / σ⌋), mem_product.mpr ⟨hcoord 0, hcoord 1⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

/-- An outer ordinary window-line observation resolves every contained
ordinary line window up to a fixed entropy cost, on ANY probability law
on the original incidence atoms. -/
theorem conditional_inner_window_le {N a b c d : ℕ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)]
    (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ] :
    Information.conditional μ (gLab N c d P T)
      (fun ω => (gLab N a b P T ω, cLab N c P T ω)) ≤ Real.log 121 := by
  haveI : MeasurableSingletonClass (IΩ P T) := inferInstance
  haveI : MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass
  let query (ω : IΩ P T) := (gLab N a b P T ω, cLab N c P T ω)
  let κ (ω : IΩ P T) := (blockGrid N c ω.1.1, wline N c d ω.1.1 ω.1.2)
  let H (q : IΩ P T × IΩ P T) := univ.filter (fun ω => query ω = q)
  let list (q : IΩ P T × IΩ P T) := (H q).image (gLab N c d P T)
  apply Information.conditional_le_log_of_lists μ (gLab N c d P T) query list
    (N := 121)
  · intro ω
    exact mem_image.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  · intro q
    by_cases hq : ∃ ω : IΩ P T, query ω = q
    · obtain ⟨ω₀, hω₀⟩ := hq
      let K := roundingList (wmesh N c d)
        (pencilChart (mesh N c) (pointOrigin N c ω₀.1.1) ω₀.1.2)
      have hsub : (H q).image κ ⊆
          (({blockGrid N c ω₀.1.1} : Finset (Fin 2 → ℤ)).product K) := by
        intro z hz
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hz
        have heq : query ω = query ω₀ := (mem_filter.mp hω).2.trans hω₀.symm
        have ho := congrArg Prod.fst heq
        have hp := congrArg Prod.snd heq
        change lab (fun v : IΩ P T =>
          (blockGrid N a v.1.1, wline N a b v.1.1 v.1.2)) ω =
          lab (fun v : IΩ P T =>
          (blockGrid N a v.1.1, wline N a b v.1.1 v.1.2)) ω₀ at ho
        rw [lab_eq_iff] at ho
        change lab (fun v : IΩ P T => blockGrid N c v.1.1) ω =
          lab (fun v : IΩ P T => blockGrid N c v.1.1) ω₀ at hp
        rw [lab_eq_iff] at hp
        apply mem_product.mpr
        refine ⟨mem_singleton.mpr hp, ?_⟩
        exact mem_roundingList (wmesh_pos N c d) _ _
          (inner_pencil_close hac hcd hdb ω.1.1 ω₀.1.1 ω.1.2 ω₀.1.2
            (congrArg Prod.fst ho) hp (congrArg Prod.snd ho))
      have hraw : ((H q).image κ).card ≤ 121 :=
        (card_le_card hsub).trans (by
          have hh := Finset.card_product ({blockGrid N c ω₀.1.1} : Finset (Fin 2 → ℤ)) K
          rw [card_singleton, one_mul] at hh
          exact hh.le.trans (card_roundingList (wmesh N c d)
            (pencilChart (mesh N c) (pointOrigin N c ω₀.1.1) ω₀.1.2)))
      have heq : list q = ((H q).image κ).image (Function.invFun κ) := by
        rw [image_image]
        rfl
      rw [heq]
      exact card_image_le.trans hraw
    · have hH : H q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hq ⟨ω, (mem_filter.mp hω).2⟩
      simp only [list, hH, image_empty, card_empty, Nat.zero_le]

end Submission.Obl.br3_ren_wang.CoarseWindow
