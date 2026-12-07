-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RealizedHeight.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RealizedRadial
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SheetSmoothing

/-! Smooth replacement of the actual ambient mass of a lifted polyhedral
complex, with a uniform lower bound in its barycentric radial direction. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace RealizedRadial

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open scoped ContDiff

variable {Y ι : Type*} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
  (F : LiftedCells q T ι) [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
  {χ : R3 ≃ₜ R3} (C : SimplexCoordinates T χ) (M : Finset F.vertices)

theorem body_formulas (w : body F.faces) (pos : 0 < mass M w.val) :
    ∃ J : Finset (R3 → ℝ), (∀ H ∈ J, ContDiffAt ℝ ∞ H (χ (position F w.val)) ∧
      fderiv ℝ H (χ (position F w.val)) (velocity F C M w) = 1-mass M w.val) ∧
      ∀ᶠ u : body F.faces in 𝓝 w, ∃ H ∈ J, mass M u.val = H (χ (position F u.val)) := by
  classical
  let I := {i : ι // w.val ∈ face (F.lifts i)}
  choose W aff using affine_mass F M
  choose H sm eq using fun i : I =>
    C.inverse_affine_germ ⟨F.simplex i.val,F.cell i.val⟩ (in_hull F i.property) (W i.val)
  have near (i : I) : ∀ᶠ u : body F.faces in 𝓝 w, u.val ∈ face (F.lifts i.val) →
      H i (χ (position F u.val)) = mass M u.val := by
    have germ := eventually_nhdsWithin_iff.mp (eq i)
    have cx := ((position_continuous F).comp (continuous_subtype_val (p := fun z => z ∈ body F.faces))).tendsto w
    filter_upwards [cx.eventually germ] with u hu ui
    exact (hu (in_hull F ui)).trans (aff i.val u.val ui)
  have incident (i : ι) : ∀ᶠ u : body F.faces in 𝓝 w, u.val ∈ face (F.lifts i) → w.val ∈ face (F.lifts i) := by
    by_cases h : w.val ∈ face (F.lifts i)
    · exact .of_forall fun _ _ => h
    · have closed := (compact_face (F.lifts i)).isClosed.preimage
        (continuous_subtype_val : Continuous (Subtype.val : body F.faces → (F.vertices → ℝ)))
      filter_upwards [closed.isOpen_compl.mem_nhds h] with u outside ui
      exact (outside ui).elim
  refine ⟨Finset.univ.image H,?_,?_⟩
  · rintro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨sm i,chord_slope F C M w i.val i.property pos (W i.val) (aff i.val)
      ((sm i).differentiableAt (by simp)) (eq i)⟩
  · filter_upwards [eventually_all.mpr incident,eventually_all.mpr near] with u inc forms
    obtain ⟨j,uj⟩ := has_carrier F u
    let i : I := ⟨j,inc j uj⟩
    exact ⟨H i,Finset.mem_image_of_mem H (Finset.mem_univ _),(forms i uj).symm⟩

variable (e : body F.faces ≃ₜ F.space)

def ambientVelocity (y : Y) : R3 := by
  classical
  exact if hy : y ∈ F.space then velocity F C M (e.symm ⟨y,hy⟩) else 0

theorem ambientVelocity_apply (w : body F.faces) : ambientVelocity F C M e (e w).val = velocity F C M w := by
  classical
  simp [ambientVelocity,(e w).property]

theorem ambientVelocity_continuous {D : Set Y} (inside : D ⊆ F.space)
    (positive : ∀ y ∈ D, 0 < ambientMass e M y) : ContinuousOn (ambientVelocity F C M e) D := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  let f : D → body F.faces := fun y => e.symm ⟨y.val,inside y.property⟩
  have cf : Continuous f := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have eq (z : D) : (e (f z)).val = z.val := congrArg Subtype.val (e.apply_symm_apply _)
  have hit (z : D) : 0 < mass M (f z).val := by
    rw [← ambientMass_apply e M (f z),eq]
    exact positive _ z.property
  exact ((velocity_continuous F C M).comp_continuous cf hit).congr (fun z =>
    ((ambientVelocity_apply F C M e (f z)).symm.trans (congrArg (ambientVelocity F C M e) (eq z))))

/-- Transfer the finite formulas to a physical projection sheet. The
realization maps an open neighborhood of a positive star point onto an
open neighborhood in the ambient manifold. -/
theorem ambient_branches (hq : IsLocalHomeomorph q)
    (coords : ∀ w : body F.faces, q (e w).val = position F w.val) (w : body F.faces)
    (inner : (e w).val ∈ interior F.space) (pos : 0 < mass M w.val) :
    ∃ h : R3 → ℝ, ambientMass e M =ᶠ[𝓝 (e w).val] h ∘ (χ ∘ q) ∧
      Nonempty (ScalarBranchesAt h (χ (q (e w).val)) (ambientVelocity F C M e (e w).val) (1-mass M w.val)) := by
  have phys : IsLocalHomeomorph (χ ∘ q) := χ.isOpenEmbedding.isLocalHomeomorph.comp hq
  obtain ⟨u,contains,reads⟩ := phys (e w).val
  let h := ambientMass e M ∘ u.symm
  have rep : ambientMass e M =ᶠ[𝓝 (e w).val] h ∘ (χ ∘ q) := by
    filter_upwards [u.open_source.mem_nhds contains] with y hy
    change ambientMass e M y = ambientMass e M (u.symm ((χ ∘ q) y))
    rw [reads,u.left_inv hy]
  obtain ⟨J,deriv,select⟩ := body_formulas F C M w pos
  have maps : map (fun b : body F.faces => (e b).val) (𝓝 w) = 𝓝 (e w).val := by
    rw [show (fun b : body F.faces => (e b).val) = Subtype.val ∘ e from rfl,
      ← Filter.map_map,e.map_nhds_eq,map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp inner)]
  have onY : ∀ᶠ y : Y in 𝓝 (e w).val, ∃ H ∈ J, ambientMass e M y = H (χ (q y)) := by
    rw [← maps]
    change ∀ᶠ b : body F.faces in 𝓝 w, ∃ H ∈ J, ambientMass e M (e b).val = H (χ (q (e b).val))
    filter_upwards [select] with b ⟨H,mem,formula⟩
    rw [ambientMass_apply,coords]
    exact ⟨H,mem,formula⟩
  refine ⟨h,rep,⟨⟨J,fun H mem => ?_,fun H mem => ?_,?_⟩⟩⟩
  · rw [coords]
    exact (deriv H mem).1
  · rw [coords,ambientVelocity_apply]
    exact (deriv H mem).2
  · change ∀ᶠ x in 𝓝 ((χ ∘ q) (e w).val), ∃ H ∈ J, h x = H x
    rw [← phys.isOpenMap.map_nhds_eq (phys.continuous.continuousAt (x := (e w).val))]
    change ∀ᶠ y in 𝓝 (e w).val, ∃ H ∈ J, h (χ (q y)) = H (χ (q y))
    filter_upwards [rep,onY] with y eq ⟨H,mem,same⟩
    exact ⟨H,mem,eq.symm.trans same⟩

/-- Smooth the actual marked height, preserving the positive radial
derivative on the closed band and the global height error on the patch. -/
theorem smooth_ambient_mass [T2Space Y] (hq : IsLocalHomeomorph q)
    (coords : ∀ w : body F.faces, q (e w).val = position F w.val)
    (inner : ∀ w : body F.faces, 0 < mass M w.val → (e w).val ∈ interior F.space)
    {ε : ℝ} (posε : 0 < ε) :
    let m := ambientMass e M
    let D := m ⁻¹' Icc (1/4:ℝ) (3/4)
    ∃ (U : Set Y) (g : Y → ℝ), IsOpen U ∧ F.space ⊆ U ∧
      (∀ y ∈ U, ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ g =ᶠ[𝓝 y] H ∘ (χ ∘ q)) ∧
      (∀ y ∈ F.space, dist (g y) (m y) < ε) ∧
      ∀ y ∈ D, ∃ H : R3 → ℝ, ContDiff ℝ ∞ H ∧ g =ᶠ[𝓝 y] H ∘ (χ ∘ q) ∧
        1/8 ≤ fderiv ℝ H (χ (q y)) (ambientVelocity F C M e y) := by
  intro m D
  have cm : Continuous m := continuous_ambientMass e M inner
  have pos (y) (hy : y ∈ D) : 0 < m y := by
    have h : m y ∈ Icc (1/4:ℝ) (3/4) := hy
    linarith [h.1]
  have sub : D ⊆ F.space := fun y hy => belongs_of_positive e M (pos y hy)
  have comp := compact_patch e
  have compact : IsCompact D := comp.of_isClosed_subset (isClosed_Icc.preimage cm) sub
  apply smooth_weight_on_sheets (χ ∘ q) (χ.isOpenEmbedding.isLocalHomeomorph.comp hq) ⟨m,cm⟩
    comp compact sub (ambientVelocity F C M e) (ambientVelocity_continuous F C M e sub pos) posε
  intro y hy
  let w := e.symm ⟨y,sub hy⟩
  have yw : (e w).val = y := congrArg Subtype.val (e.apply_symm_apply _)
  have mw : mass M w.val = m y := (ambientMass_apply e M w).symm.trans (congrArg m yw)
  have positive : 0 < mass M w.val := (pos y hy).trans_eq mw.symm
  obtain ⟨h,rep,branches⟩ := ambient_branches F C M e hq coords w (inner w positive) positive
  rw [yw] at rep branches
  have bounds : m y ∈ Icc (1/4:ℝ) (3/4) := hy
  exact ⟨h,1-mass M w.val,by linarith [bounds.2],rep,branches⟩

end RealizedRadial
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
