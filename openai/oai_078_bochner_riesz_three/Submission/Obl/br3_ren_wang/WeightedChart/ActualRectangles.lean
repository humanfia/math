import Submission.Obl.br3_ren_wang.WeightedChart.RectangleEntropy
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeLabels
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Product

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_coordinate_close)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart
open scoped Classical

/-- A prefix cell of the ACTUAL rounded chart is a thin physical
rectangle. Both its origin and slope are the tube's actual anchor. -/
theorem chart_prefix_rectangle {N a₀ k J j : ℕ} {σ : ℝ} {P : Finset Plane}
    (hσ : 0 < σ) (hσr : σ ≤ mesh J j) (x l x₀ l₀ ζ : Plane)
    (hkey : tubeKey N a₀ k P x l = tubeKey N a₀ k P x₀ l₀)
    (hgrid : blockGrid J j (chartPt N a₀ k σ P x l) = blockGrid J j ζ) :
    |x 0 - (cellRep N a₀ P x₀ 0 + 4 * cside N a₀ * ζ 0)| ≤
        8 * cside N a₀ * mesh J j ∧
      |residual x (tubeAnchor N a₀ k P x₀ l₀) - 4 * twidth N a₀ k * ζ 1| ≤
        8 * twidth N a₀ k * mesh J j := by
  have hrep := cellRep_congr (P := P) (congrArg Prod.fst hkey)
  have hanchor := tubeAnchor_congr hkey
  let v := zpt (cside N a₀) (twidth N a₀ k)
    (cellRep N a₀ P x) (tubeAnchor N a₀ k P x l) x
  have hcoord (i : Fin 2) : |v i - ζ i| ≤ 2 * mesh J j := by
    have hround := roundGrid_coordinate_close hσ v i
    have hcoarse := (blockGrid_coordinate_close J j (chartPt N a₀ k σ P x l) ζ hgrid i).le
    have ht := abs_sub_le (v i) (roundGrid σ v i) (ζ i)
    rw [abs_sub_comm (v i) (roundGrid σ v i)] at ht
    change |roundGrid σ v i - ζ i| ≤ mesh J j at hcoarse
    linarith only [ht, hround, hcoarse, hσr]
  have hzero := hcoord 0
  have hone := hcoord 1
  dsimp only [v] at hzero hone
  rw [zpt_zero, hrep] at hzero
  rw [zpt_one, hanchor] at hone
  have h4r : 0 < 4 * cside N a₀ := mul_pos (by norm_num) (cside_pos N a₀)
  have h4δ : 0 < 4 * twidth N a₀ k := mul_pos (by norm_num) (twidth_pos N a₀ k)
  constructor
  · have heq : x 0 - (cellRep N a₀ P x₀ 0 + 4 * cside N a₀ * ζ 0) =
        (4 * cside N a₀) * ((x 0 - cellRep N a₀ P x₀ 0) / (4 * cside N a₀) - ζ 0) := by
      field_simp [(cside_pos N a₀).ne'] <;> ring
    rw [heq, abs_mul, abs_of_pos h4r]
    have hh := mul_le_mul_of_nonneg_left hzero h4r.le
    nlinarith only [hh]
  · have heq : residual x (tubeAnchor N a₀ k P x₀ l₀) - 4 * twidth N a₀ k * ζ 1 =
        (4 * twidth N a₀ k) *
          (residual x (tubeAnchor N a₀ k P x₀ l₀) / (4 * twidth N a₀ k) - ζ 1) := by
      field_simp [(twidth_pos N a₀ k).ne'] <;> ring
    rw [heq, abs_mul, abs_of_pos h4δ]
    have hh := mul_le_mul_of_nonneg_left hone h4δ.le
    nlinarith only [hh]

theorem tube_anchor_slope_le_two {N a₀ k : ℕ} {P : Finset Plane}
    (x l : Plane) (hl : |l 0| ≤ 1) : |tubeAnchor N a₀ k P x l 0| ≤ 2 := by
  have hh := tag_offsets (smesh_pos N k) (twidth_pos N a₀ k)
    (q₀ := cellRep N a₀ P x) (l := l) (t := tubeTag N a₀ k P x l) rfl
  have hlo : 0 ≤ l 0 - tubeAnchor N a₀ k P x l 0 := hh.1
  have hhi : l 0 - tubeAnchor N a₀ k P x l 0 < smesh N k := hh.2.1
  have hR := smesh_le_one N k
  rw [abs_le] at hl ⊢
  constructor <;> linarith only [hl.1, hl.2, hlo, hhi, hR]

noncomputable def tubeObservation (N a₀ k : ℕ) (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] : IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2)

noncomputable def chartPrefixObservation (N a₀ k J j : ℕ) (σ : ℝ)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)] : IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => blockGrid J j (chartPt N a₀ k σ P ω.1.1 ω.1.2))

local instance actualRectanglePairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

local instance actualRectangleTripleMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- The spatial parent at any coarser physical scale has bounded
ambiguity after the tube and actual chart prefix are known. -/
theorem actual_chart_parent_ambiguity {N a₀ k J j a : ℕ} {σ : ℝ}
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)]
    (p : IΩ P T → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hσ : 0 < σ) (hσr : σ ≤ mesh J j)
    (hfit : cside N a₀ * mesh J j ≤ mesh N a)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1) :
    conditional (tableMeasure p) (cLab N a P T)
      (fun ω => (tubeObservation N a₀ k P T ω,
        chartPrefixObservation N a₀ k J j σ P T ω)) ≤ Real.log 2952 := by
  let g := tubeObservation N a₀ k P T
  let z := chartPrefixObservation N a₀ k J j σ P T
  let query (ω : IΩ P T) := (g ω, z ω)
  let α (q : IΩ P T × IΩ P T) := tubeAnchor N a₀ k P q.1.1.1 q.1.1.2
  let ζ (q : IΩ P T × IΩ P T) := chartPt N a₀ k σ P q.2.1.1 q.2.1.2
  have hh := WindowRectangles.conditional_point_window_entropy p hp hprob
    (fun ω => ω.1.1) query (fun q => α q 0)
    (fun q => α q 1 + 4 * twidth N a₀ k * ζ q 1)
    (fun q => cellRep N a₀ P q.1.1.1 0 + 4 * cside N a₀ * ζ q 0)
    (r := mesh N a) (R := 8 * mesh N a) (A := 8)
    (mesh_pos N a) (by nlinarith only [mesh_pos N a]) (by norm_num) (by
      intro ω _
      have hkey := (lab_key (fun v : IΩ P T => tubeKey N a₀ k P v.1.1 v.1.2) ω).symm
      have hgrid := (lab_key (fun v : IΩ P T =>
        blockGrid J j (chartPt N a₀ k σ P v.1.1 v.1.2)) ω).symm
      have hr := chart_prefix_rectangle hσ hσr ω.1.1 ω.1.2 (g ω).1.1 (g ω).1.2
        (ζ (query ω)) hkey hgrid
      have hmem := mem_incPairs.mp (g ω).2
      have ha := tube_anchor_slope_le_two (N := N) (a₀ := a₀) (k := k) (P := P)
        (g ω).1.1 (g ω).1.2 (hbox _ hmem.1 _ hmem.2)
      refine ⟨ha, hr.1.trans (by nlinarith only [hfit]), ?_⟩
      have hwidth : 8 * twidth N a₀ k * mesh J j ≤ 8 * mesh N a := by
        have hR := smesh_le_one N k
        have hmul := mul_le_mul_of_nonneg_right hR (mul_nonneg
          (cside_pos N a₀).le (mesh_pos J j).le)
        dsimp only [twidth]
        nlinarith only [hmul, hfit]
      have hstrip := hr.2.trans hwidth
      convert hstrip using 1 <;>
        dsimp only [α, ζ, query, Submission.Lib.BR3Incidence.residual] <;> congr 1 <;> ring)
  have hobs : (fun (ω : IΩ P T) (i : Fin 2) => ⌊ω.1.1 i / mesh N a⌋) =
      (fun ω : IΩ P T => blockGrid N a ω.1.1) := by
    funext ω i
    simp [mesh, blockGrid, div_eq_mul_inv, mul_comm]
  rw [hobs] at hh
  have hratio : 8 * mesh N a / mesh N a = (8 : ℝ) :=
    mul_div_cancel_right₀ _ (mesh_pos N a).ne'
  norm_num only [hratio] at hh
  exact hh

/-- The ordinary window line of length `k` is ambiguous by at most
220 tags after the actual tube, chart prefix and spatial parent are
given. This holds for every later law on the original incidences. -/
theorem actual_chart_window_ambiguity {N a₀ k J j a : ℕ} {σ ρ : ℝ}
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)]
    (p : IΩ P T → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hσ : 0 < σ) (hσr : σ ≤ mesh J j)
    (hfit : cside N a₀ * mesh J j ≤ mesh N a)
    (hρ : ρ ≤ mesh N a * smesh N k)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    conditional (tableMeasure p) (gLab N a (a + k) P T)
      (fun ω => (tubeObservation N a₀ k P T ω,
        chartPrefixObservation N a₀ k J j σ P T ω, cLab N a P T ω)) ≤ Real.log 220 := by
  let g := tubeObservation N a₀ k P T
  let z := chartPrefixObservation N a₀ k J j σ P T
  let query (ω : IΩ P T) := (g ω, z ω, cLab N a P T ω)
  let α (q : IΩ P T × IΩ P T × IΩ P T) := tubeAnchor N a₀ k P q.1.1.1 q.1.1.2
  let ζ (q : IΩ P T × IΩ P T × IΩ P T) := chartPt N a₀ k σ P q.2.1.1.1 q.2.1.1.2
  let o (q : IΩ P T × IΩ P T × IΩ P T) := pointOrigin N a q.2.2.1.1
  have hparent (ω : IΩ P T) :
      blockGrid N a ω.1.1 = blockGrid N a (cLab N a P T ω).1.1 :=
    (lab_key (fun v : IΩ P T => blockGrid N a v.1.1) ω).symm
  have hh := WindowRectangles.conditional_pencil_window_entropy p hp hprob
    (fun ω => ω.1.1) (fun ω => ω.1.2) query o (fun q => α q 0)
    (fun q => α q 1 + 4 * twidth N a₀ k * ζ q 1)
    (fun ω => blockGrid N a ω.1.1) (fun q => blockGrid N a q.2.2.1.1)
    (r := mesh N a) (δ := smesh N k) (A := 8)
    (mesh_pos N a) (smesh_pos N k) (by norm_num)
    (fun ω _ => hparent ω) (by
      intro ω _
      have hmem := mem_incPairs.mp ω.2
      have hkey := (lab_key (fun v : IΩ P T => tubeKey N a₀ k P v.1.1 v.1.2) ω).symm
      have hgrid := (lab_key (fun v : IΩ P T =>
        blockGrid J j (chartPt N a₀ k σ P v.1.1 v.1.2)) ω).symm
      have hr := chart_prefix_rectangle hσ hσr ω.1.1 ω.1.2 (g ω).1.1 (g ω).1.2
        (ζ (query ω)) hkey hgrid
      have hO := pointOrigin_congr (hparent ω)
      have hcell := pointOrigin_cell_coordinates N a P ω.1.1 ω.1.1
        (Submission.Obl.br3_rw_multiscale_of_expansion.mem_cell.mpr ⟨hmem.1, rfl⟩) 0
      have hclose : |ω.1.1 0 - o (query ω) 0| ≤ mesh N a := by
        change |ω.1.1 0 - pointOrigin N a (cLab N a P T ω).1.1 0| ≤ _
        rw [← hO, abs_of_nonneg hcell.1]
        exact hcell.2
      have htag := tag_offsets (smesh_pos N k) (twidth_pos N a₀ k)
        (q₀ := cellRep N a₀ P ω.1.1) (l := ω.1.2) (t := tubeTag N a₀ k P ω.1.1 ω.1.2) rfl
      have hlow : 0 ≤ ω.1.2 0 - tubeAnchor N a₀ k P ω.1.1 ω.1.2 0 := htag.1
      have hhigh : ω.1.2 0 - tubeAnchor N a₀ k P ω.1.1 ω.1.2 0 < smesh N k := htag.2.1
      have hanchor : tubeAnchor N a₀ k P ω.1.1 ω.1.2 =
          tubeAnchor N a₀ k P (g ω).1.1 (g ω).1.2 := tubeAnchor_congr hkey
      have hslope : |ω.1.2 0 - α (query ω) 0| ≤ smesh N k := by
        change |ω.1.2 0 - tubeAnchor N a₀ k P (g ω).1.1 (g ω).1.2 0| ≤ _
        rw [← hanchor, abs_of_nonneg hlow]
        exact hhigh.le
      refine ⟨hclose, hslope, ?_, (hinc _ hmem.1 _ hmem.2).trans hρ⟩
      have hwidth : 8 * twidth N a₀ k * mesh J j ≤ 8 * mesh N a * smesh N k := by
        have hh := mul_le_mul_of_nonneg_left hfit (smesh_pos N k).le
        dsimp only [twidth]
        nlinarith only [hh]
      have hstrip := hr.2.trans hwidth
      convert hstrip using 1 <;>
        dsimp only [α, ζ, query, Submission.Lib.BR3Incidence.residual] <;> congr 1 <;> ring)
  have hlabel :
      (fun ω : IΩ P T => (blockGrid N a ω.1.1,
        roundGrid (smesh N k / 4) (pencilChart (mesh N a) (o (query ω)) ω.1.2))) =
      (fun ω : IΩ P T => (blockGrid N a ω.1.1, wline N a (a + k) ω.1.1 ω.1.2)) := by
    funext ω
    apply Prod.ext
    · rfl
    · have hO := pointOrigin_congr (hparent ω)
      change roundGrid (smesh N k / 4)
        (pencilChart (mesh N a) (pointOrigin N a (cLab N a P T ω).1.1) ω.1.2) = _
      rw [← hO]
      simp only [wline, wmesh, Nat.add_sub_cancel_left]
      rfl
  rw [hlabel] at hh
  norm_num only at hh
  exact hh

end Submission.Obl.br3_ren_wang.WeightedChart
