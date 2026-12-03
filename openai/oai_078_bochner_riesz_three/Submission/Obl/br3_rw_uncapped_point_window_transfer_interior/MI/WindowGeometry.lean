/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/WindowGeometry.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Window
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.WeightedCharts
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ChargedWindow
import Submission.Obl.br3_rw_multiscale_of_expansion.WindowNonconcentration

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos mesh_mono mesh_window_factor cell cell_subset cell_nonempty
    windowPoint windowPoints windowPoints_mem_unit windowPoints_separated zoom)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
open scoped Classical

theorem wmesh_pos (N a b : ℕ) : 0 < wmesh N a b := by
  unfold wmesh
  exact div_pos (mesh_pos _ _) (by norm_num)

theorem wmesh_eq_reciprocal (N a b : ℕ) :
    wmesh N a b = 1 / ((4 * 2 ^ (N * (b - a)) : ℕ) : ℝ) := by
  simp only [wmesh, mesh, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  ring

theorem roundGrid_coordinate_close {σ : ℝ} (hσ : 0 < σ) (v : Plane) (i : Fin 2) :
    |roundGrid σ v i - v i| ≤ σ := by
  have hlo := Int.floor_le (v i / σ)
  have hhi := Int.lt_floor_add_one (v i / σ)
  have hl := mul_le_mul_of_nonneg_right hlo hσ.le
  have hh := mul_lt_mul_of_pos_right hhi hσ
  rw [div_mul_cancel₀ _ hσ.ne'] at hl hh
  change |(⌊v i / σ⌋ : ℝ) * σ - v i| ≤ σ
  rw [abs_le]
  constructor <;> nlinarith

theorem roundGrid_close {σ : ℝ} (hσ : 0 < σ) (v : Plane) :
    dist (roundGrid σ v) v ≤ 2 * σ := by
  have hh := Submission.Lib.BR3Incidence.plane_dist_le (roundGrid σ v) v
  linarith [roundGrid_coordinate_close hσ v 0, roundGrid_coordinate_close hσ v 1]

theorem roundGrid_separated {σ : ℝ} (hσ : 0 < σ) (v v' : Plane)
    (hne : roundGrid σ v ≠ roundGrid σ v') :
    σ ≤ dist (roundGrid σ v) (roundGrid σ v') := by
  have hcoord : ∃ i : Fin 2, roundGrid σ v i ≠ roundGrid σ v' i := by
    by_contra h
    push_neg at h
    exact hne (by ext i; exact h i)
  obtain ⟨i, hi⟩ := hcoord
  have hfloor : ⌊v i / σ⌋ ≠ ⌊v' i / σ⌋ := by
    intro h
    apply hi
    change (⌊v i / σ⌋ : ℝ) * σ = (⌊v' i / σ⌋ : ℝ) * σ
    rw [h]
  have hh : (1 : ℝ) ≤ |(⌊v i / σ⌋ : ℝ) - (⌊v' i / σ⌋ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hfloor)
  calc
    σ = 1 * σ := (one_mul _).symm
    _ ≤ |(⌊v i / σ⌋ : ℝ) - (⌊v' i / σ⌋ : ℝ)| * σ :=
      mul_le_mul_of_nonneg_right hh hσ.le
    _ = |roundGrid σ v i - roundGrid σ v' i| := by
      change _ = |(⌊v i / σ⌋ : ℝ) * σ - (⌊v' i / σ⌋ : ℝ) * σ|
      rw [← sub_mul, abs_mul, abs_of_pos hσ]
    _ ≤ _ := by simpa only [Real.dist_eq] using
      PiLp.dist_apply_le (roundGrid σ v) (roundGrid σ v') i

theorem roundGrid_box (M : ℕ) (hM : 0 < M) (v : Plane)
    (hv : ∀ i : Fin 2, |v i| ≤ 1) (i : Fin 2) :
    |roundGrid (1 / (M : ℝ)) v i| ≤ 1 := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have harg : v i / (1 / (M : ℝ)) = (M : ℝ) * v i := by field_simp
  have hlo : -(M : ℤ) ≤ ⌊v i / (1 / (M : ℝ))⌋ := by
    apply Int.le_floor.mpr
    rw [harg]
    push_cast
    nlinarith [(abs_le.mp (hv i)).1]
  have hloR : -(M : ℝ) ≤ (⌊v i / (1 / (M : ℝ))⌋ : ℝ) := by exact_mod_cast hlo
  have hhi : (⌊v i / (1 / (M : ℝ))⌋ : ℝ) ≤ (M : ℝ) * v i := by
    calc
      _ ≤ v i / (1 / (M : ℝ)) := Int.floor_le _
      _ = _ := harg
  change |(⌊v i / (1 / (M : ℝ))⌋ : ℝ) * (1 / (M : ℝ))| ≤ 1
  rw [← div_eq_mul_one_div, abs_le]
  constructor
  · apply (le_div_iff₀ hMp).mpr
    simpa only [neg_mul, one_mul] using hloR
  · apply (div_le_iff₀ hMp).mpr
    nlinarith [(abs_le.mp (hv i)).2]

theorem pointChart_eq_zoom_quarter (N a : ℕ) (x z : Plane) (i : Fin 2) :
    pointChart (mesh N a) (pointOrigin N a x) z i = zoom N a x z i / 4 := by
  rw [pointChart_apply, pointOrigin_apply]
  change (z i - (blockGrid N a x i : ℝ) / (2 : ℝ) ^ (N * a)) /
    (4 * (1 / (2 : ℝ) ^ (N * a))) =
      ((2 : ℝ) ^ (N * a) * z i - (blockGrid N a x i : ℝ)) / 4
  field_simp

theorem windowCorner_chart_close (N a b : ℕ) (hab : a ≤ b) (x z : Plane) (i : Fin 2) :
    |windowCorner N a b x z i -
      pointChart (mesh N a) (pointOrigin N a x) z i| ≤ wmesh N a b := by
  rw [pointChart_eq_zoom_quarter]
  exact windowCorner_close N a b hab x z i

theorem wY_box (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane) (x₀ : Plane)
    {y : Plane} (hy : y ∈ wY N a b P x₀) (i : Fin 2) :
    0 ≤ y i ∧ y i ≤ 1 / 4 := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have hh := windowPoints_mem_unit N a b hab P x₀
    (mem_image_of_mem (windowPoint N a b x₀) hz) i
  rw [windowCorner_apply]
  constructor <;> linarith [hh.1, hh.2]

theorem wY_separated (N a b : ℕ) (P : Finset Plane) (x₀ : Plane)
    {y y' : Plane} (hy : y ∈ wY N a b P x₀) (hy' : y' ∈ wY N a b P x₀)
    (hne : y ≠ y') : wmesh N a b ≤ dist y y' := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨z', hz', rfl⟩ := mem_image.mp hy'
  have hn : windowPoint N a b x₀ z ≠ windowPoint N a b x₀ z' := by
    intro h
    apply hne
    exact congrArg ((1 / 4 : ℝ) • ·) h
  have hh := windowPoints_separated N a b P x₀
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hz') hn
  change mesh N (b - a) / 4 ≤
    dist ((1 / 4 : ℝ) • windowPoint N a b x₀ z) ((1 / 4 : ℝ) • windowPoint N a b x₀ z')
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  change mesh N (b - a) ≤ _ at hh
  linarith

theorem wY_nonconcentrated (N a b : ℕ) (hab : a ≤ b)
    (P : Finset Plane) (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ b → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    {d K : ℝ} (hd : 0 ≤ d) (hK : 1 ≤ K)
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ d * p a)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    Nonconcentrated (wmesh N a b) d (9 * K * (16 * (2 : ℝ) ^ N) ^ d)
      (wY N a b P x₀) := by
  classical
  let Q := windowPoints N a b P x₀
  let f : Plane → Plane := fun y => (1 / 4 : ℝ) • y
  have hf : Function.Injective f := smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0)
  have hY : wY N a b P x₀ = Q.image f := by
    simp only [wY, Q, windowPoints, image_image, f, Function.comp_def]
    rfl
  have hbase : 1 ≤ (4 * (2 : ℝ) ^ N) ^ d :=
    Real.one_le_rpow (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]) hd
  have hC : 1 ≤ 9 * K * (4 * (2 : ℝ) ^ N) ^ d :=
    one_le_mul_of_one_le_of_one_le (by linarith) hbase
  have hNC := Submission.Obl.br3_rw_multiscale_of_expansion.windowPoints_nonconcentrated
    N a b hab P p hpop hd hK hprofile hx₀
  intro z R hσR _
  have hR : 0 < R := (wmesh_pos N a b).trans_le hσR
  have hmeshR : mesh N (b - a) ≤ 4 * R := by change mesh N (b - a) / 4 ≤ R at hσR; linarith
  have hsub : Q.filter (fun y => dist (f y) z ≤ R) ⊆
      Q.filter (fun y => dist y ((4 : ℝ) • z) ≤ 4 * R) := by
    intro y hy
    obtain ⟨hyQ, hyz⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hyQ, ?_⟩
    have hh := dist_smul₀ (1 / 4 : ℝ) y ((4 : ℝ) • z)
    simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul] at hh
    change dist ((1 / 4 : ℝ) • y) z ≤ R at hyz
    linarith
  rw [hY, filter_image, card_image_of_injective _ hf, card_image_of_injective _ hf]
  calc
    _ ≤ ((Q.filter (fun y => dist y ((4 : ℝ) • z) ≤ 4 * R)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (9 * K * (4 * (2 : ℝ) ^ N) ^ d) * (4 * R) ^ d * Q.card :=
      hNC.count_le hC hd _ _ hmeshR
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hR.le,
        show (16 : ℝ) * 2 ^ N = (4 * 2 ^ N) * 4 by ring,
        Real.mul_rpow (show (0 : ℝ) ≤ 4 * 2 ^ N by positivity) (by norm_num : (0 : ℝ) ≤ 4)]
      ring

theorem wline_box (N a b : ℕ) (hab : a ≤ b) {ρ : ℝ}
    (hρmesh : ρ ≤ mesh N b) (P : Finset Plane) (x₀ z l : Plane)
    (hz : z ∈ cell P (blockGrid N a) x₀) (hl : |l 0| ≤ 1)
    (hi : |z 1 - l 0 * z 0 - l 1| ≤ ρ) :
    |wline N a b x₀ l 0| ≤ 1 ∧ |wline N a b x₀ l 1| ≤ 1 := by
  have hb := pencilChart_box (mesh_pos N a) (hρmesh.trans (mesh_mono N hab))
    (pointOrigin N a x₀) z l (pointOrigin_cell_coordinates N a P x₀ z hz) hl hi
  have hall : ∀ i : Fin 2, |pencilChart (mesh N a) (pointOrigin N a x₀) l i| ≤ 1 := by
    intro i
    fin_cases i
    · exact hb.1
    · exact hb.2
  constructor <;>
    (unfold wline; rw [wmesh_eq_reciprocal];
      exact roundGrid_box _ (by positivity) _ hall _)

/-- The corner replacement and line rounding cost at most five meshes. -/
theorem rounded_incident {σ : ℝ} (hσ : 0 ≤ σ) (y v L lamb : Plane)
    (hy : |y 0| ≤ 1) (hlamb : |lamb 0| ≤ 1)
    (hpoint : ∀ i : Fin 2, |y i - v i| ≤ σ)
    (hline : ∀ i : Fin 2, |L i - lamb i| ≤ σ)
    (hinc : |v 1 - lamb 0 * v 0 - lamb 1| ≤ σ) :
    |y 1 - L 0 * y 0 - L 1| ≤ 8 * σ := by
  let A := v 1 - lamb 0 * v 0 - lamb 1
  let B := y 1 - v 1
  let C := lamb 0 * (y 0 - v 0)
  let D := (lamb 0 - L 0) * y 0
  let E := lamb 1 - L 1
  have hC : |C| ≤ σ := by
    dsimp [C]
    rw [abs_mul]
    exact (mul_le_mul hlamb (hpoint 0) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hD : |D| ≤ σ := by
    dsimp [D]
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (hline 0) hy (abs_nonneg _) hσ).trans_eq (mul_one _)
  have hE : |E| ≤ σ := by simpa [E, abs_sub_comm] using hline 1
  have heq : y 1 - L 0 * y 0 - L 1 = ((A + B) - C) + D + E := by
    dsimp [A, B, C, D, E]
    ring
  rw [heq]
  have ha := abs_add_le A B
  have hb := abs_sub (A + B) C
  have hc := abs_add_le ((A + B) - C) D
  have hd := abs_add_le (((A + B) - C) + D) E
  have hA : |A| ≤ σ := hinc
  have hB : |B| ≤ σ := hpoint 1
  linarith

theorem wline_incident (N a b : ℕ) (hab : a ≤ b) {ρ : ℝ}
    (hρmesh : ρ ≤ mesh N b) (P : Finset Plane) (x₀ z l : Plane)
    (hz : z ∈ cell P (blockGrid N a) x₀) (hl : |l 0| ≤ 1)
    (hi : |z 1 - l 0 * z 0 - l 1| ≤ ρ) :
    |windowCorner N a b x₀ z 1 - wline N a b x₀ l 0 *
      windowCorner N a b x₀ z 0 - wline N a b x₀ l 1| ≤ 8 * wmesh N a b := by
  have hσ := wmesh_pos N a b
  have hy := wY_box N a b hab P x₀ (mem_image_of_mem _ hz) 0
  have hyabs : |windowCorner N a b x₀ z 0| ≤ 1 := by
    rw [abs_of_nonneg hy.1]
    linarith [hy.2]
  have hscale : ρ / (4 * mesh N a) ≤ wmesh N a b := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (mesh_pos N a))).mpr
    rw [wmesh, show mesh N (b - a) / 4 * (4 * mesh N a) =
      mesh N a * mesh N (b - a) by ring, ← mesh_window_factor N a b hab]
    exact hρmesh
  apply rounded_incident hσ.le (windowCorner N a b x₀ z)
    (pointChart (mesh N a) (pointOrigin N a x₀) z)
    (wline N a b x₀ l) (pencilChart (mesh N a) (pointOrigin N a x₀) l) hyabs hl
    (windowCorner_chart_close N a b hab x₀ z)
    (roundGrid_coordinate_close hσ _)
  exact (incident (mesh_pos N a) (pointOrigin N a x₀) z l hi).trans hscale

/-- The actual conditional mixture over one fine point cell has a uniform
weighted Frostman bound on its rounded chart lines. -/
theorem wν_nonconcentrated (N a b : ℕ) (hab : a ≤ b)
    {ρ s C : ℝ} (hρ : 0 < ρ) (hρmesh : ρ ≤ mesh N b)
    (hs : 0 ≤ s) (hC : 1 ≤ C)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (hm : 0 < m)
    (hPbox : ∀ z ∈ P, |z 0| ≤ 1)
    (hTcard : ∀ z ∈ P, (T z).card = m)
    (hTnc : ∀ z ∈ P, Nonconcentrated ρ s C (T z))
    (hTinc : ∀ z ∈ P, ∀ l ∈ T z, |z 1 - l 0 * z 0 - l 1| ≤ ρ)
    (x₀ y : Plane) (hy : y ∈ wY N a b P x₀)
    (z : Plane) {R : ℝ} (hσR : wmesh N a b ≤ R) :
    (∑ L ∈ (wSp N a b P T x₀ y).filter (fun L => dist L z ≤ R),
      wν N a b P T m x₀ y L) ≤ (C * (48 : ℝ) ^ s) * R ^ s := by
  classical
  let F := wfib N a b P x₀ y
  let V := wSp N a b P T x₀ y
  let den : ℝ := F.card * m
  have hF : F.Nonempty := wfib_nonempty hy
  have hden : 0 < den := by
    dsimp [den]
    have : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hFP : F ⊆ P := (filter_subset _ _).trans (cell_subset _ _ _)
  have hσ : 0 < wmesh N a b := wmesh_pos N a b
  have hR : 0 < R := hσ.trans_le hσR
  have hρσ : ρ ≤ 4 * wmesh N a b := by
    have hh := hρmesh.trans (mesh_mono N (Nat.sub_le b a))
    change ρ ≤ 4 * (mesh N (b - a) / 4)
    linarith
  have hmass : (∑ q ∈ F, (1 / den) * (m : ℝ)) = 1 := by
    rw [sum_const, nsmul_eq_mul]
    dsimp [den]
    have hFn : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
    have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  have hνEq : ∀ L ∈ V, wν N a b P T m x₀ y L =
      ∑ q ∈ F, (1 / den) * (∑ l ∈ (T q).filter (fun l => wline N a b x₀ l = L), (1 : ℝ)) := by
    intro L _
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [← mul_sum]
    unfold wν
    change (∑ q ∈ F, (((T q).filter (fun l => wline N a b x₀ l = L)).card : ℝ)) / den = _
    ring
  have htransport := PointWindow.Weighted.pencil_chart_mixture
    hρ hρσ hs hC F V T (fun _ => 1 / den) (fun _ => (m : ℝ)) (fun _ _ => 1)
    (wν N a b P T m x₀ y) (fun _ => mesh N a) (fun _ => pointOrigin N a x₀)
    (fun _ => wline N a b x₀)
    (fun _ _ => by positivity) (fun q hq => hPbox q (hFP hq))
    (fun _ _ _ _ => by norm_num)
    (by intro q hq; simp [hTcard q (hFP hq)])
    (fun q hq => hTinc q (hFP hq))
    (by
      intro q hq z t hρt ht1
      simpa only [sum_const, nsmul_eq_mul, mul_one, hTcard q (hFP hq)] using
        hTnc q (hFP hq) z t hρt ht1)
    (by
      intro q hq l hl
      exact (roundGrid_close hσ _).trans (by linarith))
    (by
      intro q hq l hl
      exact mem_biUnion.mpr ⟨q, hq, mem_image_of_mem _ hl⟩)
    hνEq z (by linarith : 4 * wmesh N a b ≤ 4 * R)
  rw [hmass] at htransport
  have hsub : V.filter (fun L => dist L z ≤ R) ⊆ V.filter (fun L => dist L z ≤ 4 * R) := by
    intro L hL
    obtain ⟨hLV, hLz⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨hLV, by linarith⟩
  calc
    _ ≤ ∑ L ∈ V.filter (fun L => dist L z ≤ 4 * R), wν N a b P T m x₀ y L :=
      sum_le_sum_of_subset_of_nonneg hsub (fun L _ _ => wν_nonneg N a b P T m x₀ y L)
    _ ≤ (C * (12 : ℝ) ^ s) * (4 * R) ^ s * 1 := htransport
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hR.le,
        show (48 : ℝ) = 12 * 4 by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
      ring

/-- The exact point-window configuration needed by the information
argument. Its pencils are the conditional mixtures of the original pencils,
with every original incidence retained in their probability laws. -/
theorem window_wcfg (N a b : ℕ) (hab : a ≤ b)
    {ρ s d C K A : ℝ} (hρ : 0 < ρ) (hρmesh : ρ ≤ mesh N b)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hpointA : 9 * K * (16 * (2 : ℝ) ^ N) ^ d ≤ A)
    (hlineA : C * (48 : ℝ) ^ s ≤ A)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (hm : 0 < m)
    (hPbox : ∀ z ∈ P, |z 0| ≤ 1)
    (hTcard : ∀ z ∈ P, (T z).card = m)
    (hTbox : ∀ z ∈ P, ∀ l ∈ T z, |l 0| ≤ 1)
    (hTnc : ∀ z ∈ P, Nonconcentrated ρ s C (T z))
    (hTinc : ∀ z ∈ P, ∀ l ∈ T z, |z 1 - l 0 * z 0 - l 1| ≤ ρ)
    (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ b → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ d * p a)
    (x₀ : Plane) (hx₀ : x₀ ∈ P) :
    WCfg (wmesh N a b) A 8 s d (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀) := by
  classical
  have hA : 0 ≤ A := (mul_nonneg (by linarith : 0 ≤ C)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 48) s)).trans hlineA
  refine ⟨hA, (cell_nonempty hx₀).image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h0 := wY_box N a b hab P x₀ hy 0
    have h1 := wY_box N a b hab P x₀ hy 1
    constructor
    · rw [abs_of_nonneg h0.1]; linarith [h0.2]
    · rw [abs_of_nonneg h1.1]; linarith [h1.2]
  · intro y hy y' hy' hne
    exact wY_separated N a b P x₀ hy hy' hne
  · exact (wY_nonconcentrated N a b hab P p hpop hd hK hprofile hx₀).mono_constant
      (wmesh_pos N a b) hpointA
  · intro y hy L
    exact wν_nonneg N a b P T m x₀ y L
  · intro y hy
    exact sum_wν hm hTcard hy
  · intro y hy L hL
    obtain ⟨z, hz, hL⟩ := mem_biUnion.mp hL
    obtain ⟨L', hL', rfl⟩ := mem_image.mp hL
    exact wline_box N a b hab hρmesh P x₀ z L' (mem_filter.mp hz).1
      (hTbox z (cell_subset _ _ _ (mem_filter.mp hz).1) L' hL')
      (hTinc z (cell_subset _ _ _ (mem_filter.mp hz).1) L' hL')
  · intro y hy L hL L' hL' hne
    obtain ⟨z, hz, hL⟩ := mem_biUnion.mp hL
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hL
    obtain ⟨z', hz', hL'⟩ := mem_biUnion.mp hL'
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hL'
    exact roundGrid_separated (wmesh_pos N a b) _ _ hne
  · intro y hy L hL
    obtain ⟨z, hz, hL⟩ := mem_biUnion.mp hL
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hL
    obtain ⟨hzcell, hzy⟩ := mem_filter.mp hz
    rw [← hzy]
    exact wline_incident N a b hab hρmesh P x₀ z l hzcell
      (hTbox z (cell_subset _ _ _ hzcell) l hl) (hTinc z (cell_subset _ _ _ hzcell) l hl)
  · intro y hy z R hσR hR1
    exact (wν_nonconcentrated N a b hab hρ hρmesh hs hC P T m hm
      hPbox hTcard hTnc hTinc x₀ y hy z hσR).trans
      (mul_le_mul_of_nonneg_right hlineA (Real.rpow_nonneg
        ((wmesh_pos N a b).le.trans hσR) _))

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
