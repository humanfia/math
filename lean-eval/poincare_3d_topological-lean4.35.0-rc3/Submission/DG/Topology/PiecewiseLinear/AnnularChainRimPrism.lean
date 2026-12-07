-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimRadial.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimPrism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Tactic
import Submission.DG.Topology.Simplex.BoundaryRetraction
import Submission.DG.Topology.Simplex.Coordinates
import Mathlib.Topology.Homeomorph.Lemmas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimRadial.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Simplex

private noncomputable def rimRadialMidpoint (b : boundary (Fin 3)) : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
  ⟨fun i => (b.val.val i + (3 : ℝ)⁻¹) / 2, by
    constructor
    · intro i
      have hi := b.val.property.1 i
      positivity
    · rw [← Finset.sum_div, Finset.sum_add_distrib, b.val.property.2]
      norm_num⟩

private theorem rimRadialMidpoint_pos (b : boundary (Fin 3)) (i : Fin 3) :
    0 < (rimRadialMidpoint b).val i := by
  dsimp [rimRadialMidpoint]
  have hi := b.val.property.1 i
  positivity

private theorem rimRadialMidpoint_ne (b : boundary (Fin 3)) :
    rimRadialMidpoint b ≠ Convexity.StdSimplex.coordinateBarycenter := by
  obtain ⟨i, hi⟩ := b.property
  intro he
  have hei := congrArg (fun x : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) => x.val i) he
  simp only [rimRadialMidpoint, Convexity.StdSimplex.coordinateBarycenter_apply, Fintype.card_fin] at hei
  rw [hi] at hei
  norm_num at hei

private theorem rimRadialMidpoint_minimum (b : boundary (Fin 3)) :
    minimumCoordinate (rimRadialMidpoint b) = (6 : ℝ)⁻¹ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := b.property
    have h := minimumCoordinate_le (rimRadialMidpoint b) i
    change minimumCoordinate (rimRadialMidpoint b) ≤ (b.val.val i + (3 : ℝ)⁻¹) / 2 at h
    norm_num [hi] at h
    simpa only [one_div] using h
  · obtain ⟨i, hi⟩ := exists_minimumCoordinate (rimRadialMidpoint b)
    rw [hi]
    change (6 : ℝ)⁻¹ ≤ (b.val.val i + (3 : ℝ)⁻¹) / 2
    linarith [b.val.property.1 i]

theorem exists_open_simplex_radial_section :
    ∃ s : C(boundary (Fin 3), {x : punctured (Fin 3) | ∀ i, 0 < x.val.val i}),
      ∀ b, radialRetraction (s b).val = b := by
  let s : C(boundary (Fin 3), {x : punctured (Fin 3) | ∀ i, 0 < x.val.val i}) :=
    ⟨fun b => ⟨⟨rimRadialMidpoint b, rimRadialMidpoint_ne b⟩,
      rimRadialMidpoint_pos b⟩, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_subtype_val)).add continuous_const).div_const 2⟩
  refine ⟨s, fun b => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change ((rimRadialMidpoint b).val i - minimumCoordinate (rimRadialMidpoint b)) /
    (1 - (Fintype.card (Fin 3) : ℝ) * minimumCoordinate (rimRadialMidpoint b)) = b.val.val i
  rw [rimRadialMidpoint_minimum]
  simp only [rimRadialMidpoint, Fintype.card_fin]
  ring

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimRadial.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimPrism.lean ======
section


open Set Topology
open DifferentialGeometry.Simplex

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Triangle" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "Interval" => Icc (-1 : ℝ) 1

theorem exists_prism_rim_retraction
    {X : Type*} [TopologicalSpace X] {Q D R : Set X} {P : X}
    (e : (Triangle × Interval) ≃ₜ Q)
    (hD : range (fun p : Triangle => (e (p, ⟨0, by norm_num⟩) : X)) = D)
    (hR : range (fun b : boundary (Fin 3) => (e (b.val, ⟨0, by norm_num⟩) : X)) = R)
    (hP : (e (Convexity.StdSimplex.coordinateBarycenter, ⟨0, by norm_num⟩) : X) = P) :
    ∃ (U : Set Q) (r : C(U, R)), IsOpen U ∧
      (∀ x : R, ∃ y : U, ((y : Q) : X) = x ∧ r y = x) ∧
      ∃ d : C(↥(D \ (R ∪ {P})), U), (∀ x, ((d x : Q) : X) = x) ∧
        ∃ s : C(R, ↥(D \ (R ∪ {P}))), ∀ x, r (d (s x)) = x := by
  classical
  let t₀ : Interval := ⟨0, by norm_num⟩
  let fB : boundary (Fin 3) → X := fun b => (e (b.val, t₀) : X)
  have hB : IsEmbedding fB := IsEmbedding.subtypeVal.comp
    (e.isEmbedding.comp ((isEmbedding_prodMkLeft t₀).comp IsEmbedding.subtypeVal))
  let eB : boundary (Fin 3) ≃ₜ R :=
    hB.toHomeomorph.trans (Homeomorph.setCongr hR)
  have heB (b : boundary (Fin 3)) : (eB b : X) = e (b.val, t₀) := rfl
  let U : Set Q := {q | (e.symm q).1 ≠ Convexity.StdSimplex.coordinateBarycenter}
  have hU : IsOpen U :=
    isOpen_compl_singleton.preimage (continuous_fst.comp e.symm.continuous)
  let p : C(U, punctured (Fin 3)) :=
    ⟨fun y => ⟨(e.symm y.val).1, y.property⟩,
      (continuous_fst.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let r : C(U, R) := (⟨eB, eB.continuous⟩ : C(boundary (Fin 3), R)).comp (radialRetraction.comp p)
  have hrim : ∀ x : R, ∃ y : U, ((y : Q) : X) = x ∧ r y = x := by
    intro x
    let b := eB.symm x
    have hb : (e (b.val, t₀)) ∈ U := by
      change (e.symm (e (b.val, t₀))).1 ≠ Convexity.StdSimplex.coordinateBarycenter
      rw [e.symm_apply_apply]
      exact boundary_ne_barycenter b.property
    refine ⟨⟨e (b.val, t₀), hb⟩, ?_, ?_⟩
    · exact (heB b).symm.trans (congrArg Subtype.val (eB.apply_symm_apply x))
    · change eB (radialRetraction (p ⟨e (b.val, t₀), hb⟩)) = x
      have hp : p ⟨e (b.val, t₀), hb⟩ = boundaryInclusion b := by
        apply Subtype.ext
        change (e.symm (e (b.val, t₀))).1 = b.val
        rw [e.symm_apply_apply]
      rw [hp, radialRetraction_boundary, eB.apply_symm_apply]
  have hDQ : D ⊆ Q := by
    rw [← hD]
    rintro _ ⟨a, rfl⟩
    exact (e (a, t₀)).property
  have hDU (x : ↥(D \ (R ∪ {P}))) : (⟨x.val, hDQ x.property.1⟩ : Q) ∈ U := by
    have hxD := hD.symm.subset x.property.1
    obtain ⟨a, ha⟩ := hxD
    have haQ : e (a, t₀) = ⟨x.val, hDQ x.property.1⟩ := Subtype.ext ha
    change (e.symm ⟨x.val, hDQ x.property.1⟩).1 ≠ Convexity.StdSimplex.coordinateBarycenter
    rw [← haQ, e.symm_apply_apply]
    intro haP
    change a = Convexity.StdSimplex.coordinateBarycenter at haP
    apply x.property.2
    right
    exact ha.symm.trans (by simpa only [haP] using hP)
  let d : C(↥(D \ (R ∪ {P})), U) :=
    ⟨fun x => ⟨⟨x.val, hDQ x.property.1⟩, hDU x⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  obtain ⟨s₀, hs₀⟩ := exists_open_simplex_radial_section
  let f : R → X := fun x => (e (((s₀ (eB.symm x)).val.val), t₀) : X)
  have hfD (x : R) : f x ∈ D \ (R ∪ {P}) := by
    constructor
    · rw [← hD]
      exact ⟨(s₀ (eB.symm x)).val.val, rfl⟩
    · rintro (hxR | hxP)
      · rw [← hR] at hxR
        obtain ⟨b, hb⟩ := hxR
        have heq := e.injective (Subtype.ext hb)
        have hfirst : b.val = (s₀ (eB.symm x)).val.val := congrArg Prod.fst heq
        obtain ⟨i, hi⟩ := b.property
        have hp := (s₀ (eB.symm x)).property i
        rw [← hfirst, hi] at hp
        exact (lt_irrefl 0 hp)
      · have heq : e (((s₀ (eB.symm x)).val.val), t₀) =
            e (Convexity.StdSimplex.coordinateBarycenter, t₀) := Subtype.ext (hxP.trans hP.symm)
        exact (s₀ (eB.symm x)).val.property (congrArg Prod.fst (e.injective heq))
  let s : C(R, ↥(D \ (R ∪ {P}))) :=
    ⟨fun x => ⟨f x, hfD x⟩, by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (e.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val).comp
          (s₀.continuous.comp eB.symm.continuous)).prodMk continuous_const))⟩
  refine ⟨U, r, hU, hrim, d, fun _ => rfl, s, fun x => ?_⟩
  have hp : p (d (s x)) = (s₀ (eB.symm x)).val := by
    apply Subtype.ext
    change (e.symm (e (((s₀ (eB.symm x)).val.val), t₀))).1 = _
    rw [e.symm_apply_apply]
  change eB (radialRetraction (p (d (s x)))) = x
  rw [hp, hs₀, eB.apply_symm_apply]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimPrism.lean ======
