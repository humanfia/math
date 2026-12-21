import Submission.Obl.k4_profile_adapted_degree_reduction.StripWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePreparation
import Submission.Obl.k4_physical_parent_potential_candidates.AssignedFilling

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing

noncomputable section

namespace NativeBaseLines

def base (Fr : Frame) (x : Ev) : P3 :=
  WithLp.toLp 2 (PacketBaseDiameter.baseAt Fr x.1 x.2)

def origin (Fr : Frame) (l : Ln) : P3 := base Fr (l,Fr.t₀)

theorem measurable_base (Fr : Frame) : Measurable (base Fr) := by
  have hL : Continuous (Matrix.toEuclideanLin Fr.D⁻¹) :=
    (Matrix.toEuclideanLin Fr.D⁻¹).continuous_of_finiteDimensional
  have hp : Measurable (fun x : Ev => packetPosition Fr.D Fr.c Fr.u x.1 x.2) := by
    unfold packetPosition
    exact hL.measurable.comp (by fun_prop [Submission.Lib.K4XInterface.gy,Submission.Lib.K4XInterface.gx])
  have ht : Measurable (fun x : Ev => (x.2-Fr.t₀)/Fr.q) := by fun_prop
  change Measurable (fun x : Ev => WithLp.toLp 2 ![(x.2-Fr.t₀)/Fr.q,
    packetPosition Fr.D Fr.c Fr.u x.1 x.2 0,packetPosition Fr.D Fr.c Fr.u x.1 x.2 1])
  fun_prop

theorem measurable_origin (Fr : Frame) : Measurable (origin Fr) :=
  (measurable_base Fr).comp (measurable_id.prodMk measurable_const)

theorem measurable_velocity (Fr : Frame) :
    Measurable (CoarsePlaneAssignments.nativeVelocity Fr) := by
  have he : CoarsePlaneAssignments.nativeVelocity Fr = packetVelocity Fr.q Fr.D Fr.u :=
    funext (fun l => CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity Fr l)
  rw [he]
  exact (Narrowing.continuous_packetVelocity Fr.q Fr.D Fr.u).measurable

theorem base_first (Fr : Frame) (x : Ev) : base Fr x 0 = (x.2-Fr.t₀)/Fr.q := rfl

/-- Actual native base trajectories are affine lines with ORIGINAL time. -/
theorem base_affine (Fr : Frame) (hq : Fr.q ≠ 0) (x : Ev) :
    base Fr x = origin Fr x.1 + ((x.2-Fr.t₀)/Fr.q) •
      Submission.Lib.K4OriginalCellSampling.Sampling.lift (CoarsePlaneAssignments.nativeVelocity Fr x.1) := by
  have hh := PacketBaseDiameter.packetPosition_time_sub Fr hq x.1 Fr.t₀ x.2
  rw [← CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity] at hh
  have heq : Narrowing.packetPosition Fr.D Fr.c Fr.u x.1 x.2 =
      Narrowing.packetPosition Fr.D Fr.c Fr.u x.1 Fr.t₀ +
        ((x.2-Fr.t₀)/Fr.q) • CoarsePlaneAssignments.nativeVelocity Fr x.1 := by
    rw [← hh]
    abel
  ext i
  fin_cases i
  · simp [base,origin,PacketBaseDiameter.baseAt,Submission.Lib.K4OriginalCellSampling.Sampling.lift]
  · change Narrowing.packetPosition Fr.D Fr.c Fr.u x.1 x.2 0 =
      Narrowing.packetPosition Fr.D Fr.c Fr.u x.1 Fr.t₀ 0+
        ((x.2-Fr.t₀)/Fr.q)*CoarsePlaneAssignments.nativeVelocity Fr x.1 0
    exact congrArg (fun v : P2 => v 0) heq
  · change Narrowing.packetPosition Fr.D Fr.c Fr.u x.1 x.2 1 =
      Narrowing.packetPosition Fr.D Fr.c Fr.u x.1 Fr.t₀ 1+
        ((x.2-Fr.t₀)/Fr.q)*CoarsePlaneAssignments.nativeVelocity Fr x.1 1
    exact congrArg (fun v : P2 => v 1) heq

/-- Equal fine and assigned meshes keep the ORIGINAL native state code. -/
theorem assigned_code_same_mesh (Fr : Frame) {mesh : ℝ} (hm : 0 < mesh) (x : Ev) :
    Submission.Obl.k4_physical_parent_potential_candidates.assignedBaseCode mesh mesh (base Fr) x =
      fun i => ⌊base Fr x i/mesh⌋ := by
  funext i
  simp [Submission.Obl.k4_physical_parent_potential_candidates.assignedBaseCode,
    Submission.Obl.k4_physical_parent_potential_candidates.stateAssignedBase,hm.ne']

end NativeBaseLines

/-- The exact original observation cell is the cell of the actual native
base line used by the accepted MK filling engine. -/
theorem AtlasData.nativeCell_eq_baseLineCode {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W) (B : Fin W → ℝ)
    (aL mesh : ℝ) (a : Fin d.C₂) (x : Ev) :
    d.nativeCell T j γ B aL mesh a x =
      fun i => ⌊NativeBaseLines.base (d.frameOf T j a) x i/mesh⌋ := by
  exact NativeBaseCells.obsCode_eq_actual (d.frameOf T j a) mesh (B (γ (d.Χ a))) aL x

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Whole original assignments give the native line bounds needed for MK,
with no ambient coefficient-format loss. -/
theorem AtlasData.Valid.native_base_line_bounds
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (hκ : 1 ≤ Nk^α)
    (a : Fin d.C₂) (l : Ln) (hl : l ∈ d.A₂ a) :
    ‖NativeBaseLines.origin (d.frameOf T j a) l‖ ≤ 2*Nk^α ∧
      ‖CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) l‖ ≤ 4*Nk^α := by
  let p := d.stripParent T γ j R hj a
  have hp := hd.stripParent_valid hj a
  have hb := PlaneTemplateRefinement.chart_native_bounds p hp hκ l hl
  have htime : (d.frameOf T j a).t₀ ∈ Icc p.start
      (((p.timeIndex : ℕ)+1 : ℝ)/(2 : ℝ)^T d.i) := by
    change (j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i ∈ Icc
      ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i)
    constructor
    · exact le_rfl
    · apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hpos : ‖Narrowing.packetPosition (d.Q₂ a) (d.c₂ a) (d.u₂ a) l
      (d.frameOf T j a).t₀‖ ≤ Nk^α :=
    ((hp.2.2.2.2.2.2.2.2.2.1 l hl).2.2 _ htime).1
  constructor
  · apply (Narrowing.euclidean_norm_le_sum_abs _).trans
    simp only [Fin.sum_univ_three]
    simp only [NativeBaseLines.origin,NativeBaseLines.base,PacketBaseDiameter.baseAt,
      WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      sub_self,zero_div,abs_zero,zero_add]
    have h0 := (PiLp.norm_apply_le (Narrowing.packetPosition (d.Q₂ a) (d.c₂ a) (d.u₂ a) l
      (d.frameOf T j a).t₀) (0 : Fin 2)).trans hpos
    have h1 := (PiLp.norm_apply_le (Narrowing.packetPosition (d.Q₂ a) (d.c₂ a) (d.u₂ a) l
      (d.frameOf T j a).t₀) (1 : Fin 2)).trans hpos
    simpa [Real.norm_eq_abs,Matrix.vecHead,Matrix.vecTail,AtlasData.frameOf,two_mul] using add_le_add h0 h1
  · apply (Narrowing.euclidean_norm_le_sum_abs _).trans
    have hb' : |((d.frameOf T j a).normTraj l).2 3|+
        |((d.frameOf T j a).normTraj l).2 4| ≤ 2*Nk^α+2*Nk^α := add_le_add hb.1 hb.2.1
    simpa only [CoarsePlaneAssignments.nativeVelocity,Fin.sum_univ_two,WithLp.ofLp_toLp,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hb'.trans_eq (by ring)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
