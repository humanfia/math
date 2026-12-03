/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/AffineBaseCells.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/AffineBaseCells.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/AffineBaseCells.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/AffineBaseCells.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.OriginalBaseCells
import Submission.Obl.k4_mk_grid_transfer.Grid

/-!
Actual affine base trajectories supply the unit-volume lattice cells,
time ceilings and common tubes in the original MK3 filling estimate.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad

open MeasureTheory Set
open Submission.Lib.K4OriginalGeometricReference
open scoped ENNReal NNReal
open Submission.Obl.k4_mk_grid_transfer

noncomputable section

def unitBaseDirection (d : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖d‖⁻¹ • d

theorem norm_unitBaseDirection {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) :
    ‖unitBaseDirection d‖ = 1 := norm_smul_inv_norm hd

/-- The actual base floor label puts its rescaled point in the accepted
unit-volume lattice cell. -/
theorem scaled_base_mem_lattice_cell
    (x : EuclideanSpace ℝ (Fin 3)) {mesh : ℝ} (_hmesh : 0 < mesh)
    (b : Fin 3 → ℤ) (hcode : ∀ j, ⌊x j / mesh⌋ = b j) :
    mesh⁻¹ • x ∈ latticeCell b := by
  simp only [latticeCell, mem_preimage, mem_univ_pi, mem_Ico]
  intro j
  have hh := And.intro (Int.floor_le (x j / mesh)) (Int.lt_floor_add_one (x j / mesh))
  rw [hcode j] at hh
  simpa only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

/-- Distinct actual base labels give disjoint unit-volume cells. -/
theorem lattice_cells_disjoint_of_ne
    {b b' : Fin 3 → ℤ} (hbb : b ≠ b') : Disjoint (latticeCell b) (latticeCell b') := by
  apply disjoint_left.mpr
  intro x hx hx'
  apply hbb
  funext j
  have h₁ : ⌊x j⌋ = b j := Int.floor_eq_iff.mpr (mem_univ_pi.mp hx j)
  have h₂ : ⌊x j⌋ = b' j := Int.floor_eq_iff.mpr (mem_univ_pi.mp hx' j)
  exact h₁.symm.trans h₂

/-- If an actual affine base trajectory meets a mesh cell, its rescaled
line has a radius-four tube covering that ENTIRE unit lattice cell. -/
theorem lattice_cell_contained_in_affine_base_tube
    (a d : EuclideanSpace ℝ (Fin 3)) (hd : d ≠ 0)
    {mesh : ℝ} (hmesh : 0 < mesh) (t : ℝ) (b : Fin 3 → ℤ)
    (hcode : ∀ j, ⌊(a + t • d) j / mesh⌋ = b j)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ latticeCell b) :
    x ∈ Submission.Lib.K4ContinuousKakeya.tube 4 (mesh⁻¹ • a) (unitBaseDirection d) := by
  let y := mesh⁻¹ • (a + t • d)
  have hy : y ∈ latticeCell b := scaled_base_mem_lattice_cell _ hmesh b hcode
  have hline : y ∈ range (fun s : ℝ => mesh⁻¹ • a + s • unitBaseDirection d) := by
    refine ⟨mesh⁻¹ * t * ‖d‖, ?_⟩
    have hscalar : (mesh⁻¹ * t * ‖d‖) * ‖d‖⁻¹ = mesh⁻¹ * t := by
      field_simp [norm_ne_zero_iff.mpr hd]
    simp only [y, unitBaseDirection, smul_add, smul_smul, hscalar]
  apply Metric.mem_thickening_iff.mpr
  refine ⟨y, hline, ?_⟩
  have hx2 := dist_latticePoint_lt_two (by norm_num : 2 ≤ 3) (by norm_num : 3 ≤ 4) b hx
  have hy2 := dist_latticePoint_lt_two (by norm_num : 2 ≤ 3) (by norm_num : 3 ≤ 4) b hy
  have hh := dist_triangle x (latticePoint b) y
  rw [dist_comm (latticePoint b) y] at hh
  linarith

/-- Any finite family of actual lattice cells is contained in a ball;
its radius carries no cost in the continuous Kakeya estimate. -/
theorem finite_lattice_cells_bounded
    {I : Type*} [Fintype I] (b : I → Fin 3 → ℤ) :
    ∃ R : ℝ, ∀ i, latticeCell (b i) ⊆ Metric.closedBall 0 R := by
  classical
  refine ⟨2 + ∑ i, ‖latticePoint (b i)‖, ?_⟩
  intro i x hx
  have hd := dist_latticePoint_lt_two (by norm_num : 2 ≤ 3) (by norm_num : 3 ≤ 4) (b i) hx
  have hnorm : ‖x‖ ≤ dist x (latticePoint (b i)) + ‖latticePoint (b i)‖ := by
    simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - latticePoint (b i)) (latticePoint (b i))
  have hsum : ‖latticePoint (b i)‖ ≤ ∑ j, ‖latticePoint (b j)‖ :=
    Finset.single_le_sum (f := fun j : I => ‖latticePoint (b j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith


/-- Original affine base incidences with SAME-cell breadth fill order
mesh^(-3) cells. Every trajectory law, unit lattice cell, covering tube,
time-section ceiling and determinant-moment floor is derived from the
actual data; the original group's mass cancels. -/
theorem original_affine_base_filling
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    (inc : Measure (X × ℝ)) [IsFiniteMeasure inc]
    (S : Fin m → Set (X × ℝ)) (hS : ∀ i, MeasurableSet (S i))
    (hdisjointS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcover : inc (⋃ i, S i)ᶜ = 0)
    (K mesh : ℝ≥0) (hK : 0 < K) (hmesh : 0 < mesh)
    (hceiling : inc ≤ K • (inc.map Prod.fst).prod volume)
    (a d : X → EuclideanSpace ℝ (Fin 3)) (ha : Measurable a) (hd : Measurable d)
    (hatime : ∀ l, a l 0 = 0) (hdtime : ∀ l, d l 0 = 1)
    {B : ℝ} (hB : ∀ l, ‖a l‖ ≤ B)
    (labels : Fin m → Fin 3 → ℤ) (hlabels : Function.Injective labels)
    (hcode : ∀ i p, p ∈ S i → ∀ j,
      ⌊(a p.1 + p.2 • d p.1) j / (mesh : ℝ)⌋ = labels i j)
    {C ρ c : ℝ} (hC : 0 ≤ C)
    (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 C)
    (hρ : 0 < ρ) (hc : 0 < c) (hpositive : 0 < inc.real univ)
    (hbroad : ∀ i, ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ V < 3 →
      c * (inc.restrict (S i)).real univ ≤
        (inc.restrict (S i)).real {p |
          ρ ≤ Metric.infDist (unitBaseDirection (d p.1)) (V : Set _)}) :
    (c * ρ / 2) ^ 3 / 2 ≤
      (m : ℝ) * (8 * C * (4 : ℝ) ^ 3) ^ 2 * ((K : ℝ) * (mesh : ℝ)) ^ 3 := by
  classical
  have hmeshR : 0 < (mesh : ℝ) := hmesh
  have hdne (l : X) : d l ≠ 0 := by
    intro hz
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hz
    simp only [hdtime, PiLp.zero_apply, one_ne_zero] at hh
  let e : X → EuclideanSpace ℝ (Fin 3) := fun l => unitBaseDirection (d l)
  have he : Measurable e := hd.norm.inv.smul hd
  have heunit (l : X) : ‖e l‖ = 1 := norm_unitBaseDirection (hdne l)
  have hsections (i : Fin m) (l : X) : volume {t : ℝ | (l, t) ∈ S i} ≤ mesh := by
    have hh := joint_base_cell_time_section_bound
      (fun p j => (a p.1 + p.2 • d p.1) j) (fun _ => 0)
      (by intro p; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hatime, hdtime, mul_one, zero_add])
      hmeshR (S i) (Fin.snoc (labels i) 0) (signalMesh := 1) (by
        intro p hp
        have hbase : PhysicalGraphCells.baseCode (mesh : ℝ)
            (fun j => (a p.1 + p.2 • d p.1) j) = labels i := funext (hcode i p hp)
        rw [PhysicalGraphCells.jointCode, hbase]
        norm_num) l
    simpa using hh
  obtain ⟨R, hball⟩ := finite_lattice_cells_bounded labels
  have hdisjoint : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i => latticeCell (labels i)) := by
    intro i _ j _ hij
    exact lattice_cells_disjoint_of_ne (fun heq => hij (hlabels heq))
  have haScaled : Measurable (fun l => (mesh : ℝ)⁻¹ • a l) :=
    (measurable_const : Measurable (fun _ : X => (mesh : ℝ)⁻¹)).smul ha
  have hBScaled (l : X) : ‖(mesh : ℝ)⁻¹ • a l‖ ≤ (mesh : ℝ)⁻¹ * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hmeshR]
    exact mul_le_mul_of_nonneg_left (hB l) (by positivity)
  apply original_incidence_base_filling inc S hS hdisjointS hcover K mesh hK hmesh
    hceiling hsections (fun l => (mesh : ℝ)⁻¹ • a l) e haScaled he heunit hBScaled
    hC hMK (by norm_num : (0 : ℝ) < 4) (by positivity)
    (fun i => latticeCell (labels i)) (fun i => measurableSet_latticeCell (labels i))
    hdisjoint hball (fun i => volume_latticeCell (labels i))
    (fun i x hx p hp => lattice_cell_contained_in_affine_base_tube
      (a p.1) (d p.1) (hdne p.1) hmeshR p.2 (labels i) (hcode i p hp) x hx)
    hpositive
  intro i
  exact original_cell_determinant_moment_of_breadth inc (S i) e he heunit hρ hc (hbroad i)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad
