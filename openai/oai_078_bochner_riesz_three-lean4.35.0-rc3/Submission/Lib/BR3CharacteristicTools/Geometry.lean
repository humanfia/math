/-
Adapted from: here:o079
Characteristic cone geometry, smooth slice identities, and common-sequence tools.
Written by session x0290 from the supplied Section 6 argument and Mathlib.
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Positivity

namespace Submission.Lib.BR3CharacteristicTools

open Set Filter
open scoped Topology

variable {n : ℕ}

/-- The depth cone, including its flat faces. -/
def depthCone (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    Set (Fin (n + 1) → ℝ) :=
  {z | ∀ j k : Fin n, (j, k) ∈ E →
    z k.castSucc - z j.castSucc ≤ (c k - c j) * z (Fin.last n)}

/-- The strict inequalities defining an interior parallel plane. -/
def strictDepthCone (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    Set (Fin (n + 1) → ℝ) :=
  {z | ∀ j k : Fin n, (j, k) ∈ E →
    z k.castSucc - z j.castSucc < (c k - c j) * z (Fin.last n)}

/-- The characteristic plane as a continuous linear map. -/
def planeMap (c : Fin n → ℝ) : (ℝ × ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.snoc (fun j => ContinuousLinearMap.fst ℝ ℝ ℝ +
      c j • ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem planeMap_castSucc (c : Fin n → ℝ) (q : ℝ × ℝ) (j : Fin n) :
    planeMap c q j.castSucc = q.1 + c j * q.2 := by
  simp [planeMap]

@[simp] theorem planeMap_last (c : Fin n → ℝ) (q : ℝ × ℝ) :
    planeMap c q (Fin.last n) = q.2 := by
  simp [planeMap]

theorem planeMap_eq_snoc (c : Fin n → ℝ) (q : ℝ × ℝ) :
    planeMap c q = Fin.snoc (fun j => q.1 + c j * q.2) q.2 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] theorem planeMap_mem_depthCone (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (q : ℝ × ℝ) : planeMap c q ∈ depthCone c E := by
  intro j k _
  simp only [planeMap_castSucc, planeMap_last]
  ring_nf
  exact le_rfl

/-- Translation along either tangent direction preserves every cone face. -/
@[simp] theorem planeMap_add_mem_depthCone_iff (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (q : ℝ × ℝ) (z : Fin (n + 1) → ℝ) :
    planeMap c q + z ∈ depthCone c E ↔ z ∈ depthCone c E := by
  constructor <;> intro hz j k hjk
  · have h := hz j k hjk
    simp only [Pi.add_apply, planeMap_castSucc, planeMap_last] at h
    nlinarith
  · have h := hz j k hjk
    simp only [Pi.add_apply, planeMap_castSucc, planeMap_last]
    nlinarith

@[simp] theorem planeMap_add_mem_strictDepthCone_iff (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (q : ℝ × ℝ) (z : Fin (n + 1) → ℝ) :
    planeMap c q + z ∈ strictDepthCone c E ↔ z ∈ strictDepthCone c E := by
  constructor <;> intro hz j k hjk
  · have h := hz j k hjk
    simp only [Pi.add_apply, planeMap_castSucc, planeMap_last] at h
    nlinarith
  · have h := hz j k hjk
    simp only [Pi.add_apply, planeMap_castSucc, planeMap_last]
    nlinarith

@[simp] theorem zero_mem_depthCone (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) : (0 : Fin (n + 1) → ℝ) ∈ depthCone c E := by
  intro j k _
  simp

theorem depthCone_add (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {z w : Fin (n + 1) → ℝ} (hz : z ∈ depthCone c E) (hw : w ∈ depthCone c E) :
    z + w ∈ depthCone c E := by
  intro j k hjk
  have h := add_le_add (hz j k hjk) (hw j k hjk)
  dsimp at h ⊢
  nlinarith

theorem depthCone_smul (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {z : Fin (n + 1) → ℝ} (hz : z ∈ depthCone c E) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ depthCone c E := by
  intro j k hjk
  have h := mul_le_mul_of_nonneg_left (hz j k hjk) ht
  dsimp at h ⊢
  nlinarith

theorem strictDepthCone_subset (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) : strictDepthCone c E ⊆ depthCone c E :=
  fun _ hz j k hjk => (hz j k hjk).le

theorem strictDepthCone_add (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {z w : Fin (n + 1) → ℝ} (hz : z ∈ strictDepthCone c E)
    (hw : w ∈ depthCone c E) : z + w ∈ strictDepthCone c E := by
  intro j k hjk
  have h := add_lt_add_of_lt_of_le (hz j k hjk) (hw j k hjk)
  dsimp at h ⊢
  nlinarith

theorem strictDepthCone_smul (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {z : Fin (n + 1) → ℝ} (hz : z ∈ strictDepthCone c E) {t : ℝ} (ht : 0 < t) :
    t • z ∈ strictDepthCone c E := by
  intro j k hjk
  have h := mul_lt_mul_of_pos_left (hz j k hjk) ht
  dsimp at h ⊢
  nlinarith

theorem isClosed_depthCone (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    IsClosed (depthCone c E) := by
  simp only [depthCone, ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem isOpen_strictDepthCone (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    IsOpen (strictDepthCone c E) := by
  simp only [strictDepthCone, ofPred_forall]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem strictDepthCone_subset_interior (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) : strictDepthCone c E ⊆ interior (depthCone c E) :=
  (isOpen_strictDepthCone c E).subset_interior_iff.mpr (strictDepthCone_subset c E)

theorem convex_depthCone (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    Convex ℝ (depthCone c E) := by
  intro z hz w hw a b ha hb _
  exact depthCone_add c E (depthCone_smul c E hz ha) (depthCone_smul c E hw hb)

/-- Moving in the positive label direction is strictly inward, since all
faces compare increasing clocks. This offset fixes every data coordinate. -/
theorem labelOffset_mem_strictDepthCone (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    {t : ℝ} (ht : 0 < t) :
    Fin.snoc (fun _ : Fin n => (0 : ℝ)) t ∈ strictDepthCone c E := by
  intro j k hjk
  simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self]
  exact mul_pos (sub_pos.mpr (hc (hE (j, k) hjk))) ht

/-- This strictly inward offset fixes the label coordinate. -/
theorem dataOffset_mem_strictDepthCone (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    Fin.snoc (fun j => -c j) (0 : ℝ) ∈ strictDepthCone c E := by
  intro j k hjk
  have h := hc (hE (j, k) hjk)
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero]
  linarith

theorem strictDepthCone_nonempty (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    (strictDepthCone c E).Nonempty :=
  ⟨_, labelOffset_mem_strictDepthCone c hc E hE zero_lt_one⟩

/-- Every point of the closed cone is approached from its interior. -/
theorem closure_strictDepthCone (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    closure (strictDepthCone c E) = depthCone c E := by
  apply Subset.antisymm
  · exact closure_minimal (strictDepthCone_subset c E) (isClosed_depthCone c E)
  · intro z hz
    let w : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n => 0) 1
    have hw : w ∈ strictDepthCone c E := labelOffset_mem_strictDepthCone c hc E hE
      zero_lt_one
    have ht : Tendsto (fun t : ℝ => t • w + z) (𝓝[>] 0) (𝓝 z) := by
      have hcont : Continuous (fun t : ℝ => t • w + z) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact strictDepthCone_add c E (strictDepthCone_smul c E hw ht) hz

/-- Every ambient coordinate can be fixed while moving strictly inward. -/
theorem exists_strictOffset_fixing_coordinate (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (α : Fin (n + 1)) :
    ∃ w ∈ strictDepthCone c E, w α = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) α
  · exact ⟨Fin.snoc (fun j => -c j) 0,
      dataOffset_mem_strictDepthCone c hc E hE, by simp⟩
  · exact ⟨Fin.snoc (fun _ : Fin n => 0) 1,
      labelOffset_mem_strictDepthCone c hc E hE zero_lt_one, by simp⟩

/-- The good offsets in each coordinate hyperplane accumulate at zero. -/
theorem zero_mem_closure_strictOffsets (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (α : Fin (n + 1)) :
    (0 : Fin (n + 1) → ℝ) ∈ closure (strictDepthCone c E ∩ {η | η α = 0}) := by
  obtain ⟨w, hw, hwα⟩ := exists_strictOffset_fixing_coordinate c hc E hE α
  have ht : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 (0 : Fin (n + 1) → ℝ)) := by
    have hcont : Continuous (fun t : ℝ => t • w) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨strictDepthCone_smul c E hw ht, by simp [hwα]⟩

/-- Plane translations remove an offset's own coordinate without changing
its cone inequalities. This is the full-rank parameterization used for Fubini. -/
theorem exists_plane_decomposition_fixing_coordinate (c : Fin n → ℝ)
    (α : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    ∃ (q : ℝ × ℝ) (η : Fin (n + 1) → ℝ), η α = 0 ∧ z = planeMap c q + η := by
  refine Fin.lastCases ?_ (fun j => ?_) α
  · refine ⟨(0, z (Fin.last n)), z - planeMap c (0, z (Fin.last n)), ?_, ?_⟩
    · simp
    · abel
  · refine ⟨(z j.castSucc, 0), z - planeMap c (z j.castSucc, 0), ?_, ?_⟩
    · simp
    · abel

/-- The open strip of plane parameters used throughout the trace theorem. -/
def planeStrip : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo (0 : ℝ) 1}

/-- The closed-sided depth domain with open label interval. -/
def depthDomain (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    Set (Fin (n + 1) → ℝ) := {z | z ∈ depthCone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1}

theorem isOpen_planeStrip : IsOpen planeStrip :=
  isOpen_Ioo.preimage continuous_snd

@[simp] theorem planeMap_mem_depthDomain_iff (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (q : ℝ × ℝ) :
    planeMap c q ∈ depthDomain c E ↔ q ∈ planeStrip := by
  simp [depthDomain, planeStrip]

theorem planeMap_add_smul_mem_depthDomain_iff (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (q : ℝ × ℝ) {ξ : Fin (n + 1) → ℝ}
    (hξ : ξ ∈ depthCone c E) {t : ℝ} (ht : 0 ≤ t) :
    planeMap c q + t • ξ ∈ depthDomain c E ↔
      q.2 + t * ξ (Fin.last n) ∈ Ioo (0 : ℝ) 1 := by
  simp [depthDomain, depthCone_smul c E hξ ht]

end Submission.Lib.BR3CharacteristicTools
