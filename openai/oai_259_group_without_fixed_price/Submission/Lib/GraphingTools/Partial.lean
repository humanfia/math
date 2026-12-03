/-
Adapted from: here:o002

Original graphing infrastructure developed in this workspace.
-/

import ChallengeDeps

/-! Operations on the partial measure-preserving bijections used in graphings. -/

namespace Submission.Lib.GraphingTools

open MeasureTheory Set

namespace Partial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The empty partial bijection pads a finite or countable graphing. -/
def empty (μ : Measure X) : FixedPrice.PartialPMPBij μ where
  dom := ∅
  cod := ∅
  toFun := id
  invFun := id
  measurableSet_dom := MeasurableSet.empty
  measurableSet_cod := MeasurableSet.empty
  measurable_invFun := measurable_id
  mapsTo_toFun := by simp
  mapsTo_invFun := by simp
  invOn := by constructor <;> intro x hx <;> rfl
  measurePreserving := by simpa using MeasurePreserving.id (0 : Measure X)

@[simp] theorem empty_dom : (empty μ).dom = ∅ := rfl
@[simp] theorem empty_cod : (empty μ).cod = ∅ := rfl

theorem measurable (φ : FixedPrice.PartialPMPBij μ) : Measurable φ.toFun :=
  φ.measurePreserving.measurable

theorem inv_toFun (φ : FixedPrice.PartialPMPBij μ) {x : X} (hx : x ∈ φ.dom) :
    φ.invFun (φ.toFun x) = x := φ.invOn.1 hx

theorem toFun_inv (φ : FixedPrice.PartialPMPBij μ) {x : X} (hx : x ∈ φ.cod) :
    φ.toFun (φ.invFun x) = x := φ.invOn.2 hx

theorem measure_dom (φ : FixedPrice.PartialPMPBij μ) : μ φ.dom = μ φ.cod := by
  simpa using φ.measurePreserving.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet

/-- Invert a partial bijection without changing its cost. -/
def symm (φ : FixedPrice.PartialPMPBij μ) : FixedPrice.PartialPMPBij μ where
  dom := φ.cod
  cod := φ.dom
  toFun := φ.invFun
  invFun := φ.toFun
  measurableSet_dom := φ.measurableSet_cod
  measurableSet_cod := φ.measurableSet_dom
  measurable_invFun := measurable φ
  mapsTo_toFun := φ.mapsTo_invFun
  mapsTo_invFun := φ.mapsTo_toFun
  invOn := φ.invOn.symm
  measurePreserving := by
    refine ⟨φ.measurable_invFun, ?_⟩
    rw [← φ.measurePreserving.map_eq,
      Measure.map_map φ.measurable_invFun (measurable φ)]
    calc
      Measure.map (φ.invFun ∘ φ.toFun) (μ.restrict φ.dom) =
          Measure.map id (μ.restrict φ.dom) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem φ.measurableSet_dom] with x hx
        exact inv_toFun φ hx
      _ = μ.restrict φ.dom := Measure.map_id

@[simp] theorem symm_dom (φ : FixedPrice.PartialPMPBij μ) : (symm φ).dom = φ.cod := rfl
@[simp] theorem symm_cod (φ : FixedPrice.PartialPMPBij μ) : (symm φ).cod = φ.dom := rfl
@[simp] theorem symm_toFun (φ : FixedPrice.PartialPMPBij μ) :
    (symm φ).toFun = φ.invFun := rfl

/-- Restrict a partial bijection to a measurable part of its domain. -/
def restrict (φ : FixedPrice.PartialPMPBij μ) (s : Set X) (hs : MeasurableSet s) :
    FixedPrice.PartialPMPBij μ where
  dom := φ.dom ∩ s
  cod := φ.cod ∩ φ.invFun ⁻¹' s
  toFun := φ.toFun
  invFun := φ.invFun
  measurableSet_dom := φ.measurableSet_dom.inter hs
  measurableSet_cod := φ.measurableSet_cod.inter (φ.measurable_invFun hs)
  measurable_invFun := φ.measurable_invFun
  mapsTo_toFun := by
    intro x hx
    refine ⟨φ.mapsTo_toFun hx.1, ?_⟩
    change φ.invFun (φ.toFun x) ∈ s
    rw [inv_toFun φ hx.1]
    exact hx.2
  mapsTo_invFun := by
    intro x hx
    exact ⟨φ.mapsTo_invFun hx.1, hx.2⟩
  invOn := by
    constructor
    · intro x hx
      exact inv_toFun φ hx.1
    · intro x hx
      exact toFun_inv φ hx.1
  measurePreserving := by
    have h := φ.measurePreserving.restrict_preimage
      (φ.measurableSet_cod.inter (φ.measurable_invFun hs))
    have hd : φ.toFun ⁻¹' (φ.cod ∩ φ.invFun ⁻¹' s) ∩ φ.dom = φ.dom ∩ s := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.2, inv_toFun φ hx.2 ▸ hx.1.2⟩
      · intro hx
        refine ⟨⟨φ.mapsTo_toFun hx.1, ?_⟩, hx.1⟩
        change φ.invFun (φ.toFun x) ∈ s
        rw [inv_toFun φ hx.1]
        exact hx.2
    have hm := φ.measurableSet_cod.inter (φ.measurable_invFun hs)
    have hsrc : (μ.restrict φ.dom).restrict (φ.toFun ⁻¹' (φ.cod ∩ φ.invFun ⁻¹' s)) =
        μ.restrict (φ.dom ∩ s) := by
      rw [Measure.restrict_restrict ((measurable φ) hm), hd]
    have htgt : (μ.restrict φ.cod).restrict (φ.cod ∩ φ.invFun ⁻¹' s) =
        μ.restrict (φ.cod ∩ φ.invFun ⁻¹' s) := by
      rw [Measure.restrict_restrict hm,
        inter_eq_self_of_subset_left inter_subset_left]
    rwa [hsrc, htgt] at h

@[simp] theorem restrict_dom (φ : FixedPrice.PartialPMPBij μ) (s : Set X)
    (hs : MeasurableSet s) : (restrict φ s hs).dom = φ.dom ∩ s := rfl

@[simp] theorem restrict_toFun (φ : FixedPrice.PartialPMPBij μ) (s : Set X)
    (hs : MeasurableSet s) : (restrict φ s hs).toFun = φ.toFun := rfl

theorem restrict_cod_eq_image (φ : FixedPrice.PartialPMPBij μ) (s : Set X)
    (hs : MeasurableSet s) : (restrict φ s hs).cod = φ.toFun '' (φ.dom ∩ s) := by
  ext x
  constructor
  · intro hx
    exact ⟨φ.invFun x, ⟨φ.mapsTo_invFun hx.1, hx.2⟩, toFun_inv φ hx.1⟩
  · rintro ⟨y, hy, rfl⟩
    exact (restrict φ s hs).mapsTo_toFun hy

theorem measurableSet_image (φ : FixedPrice.PartialPMPBij μ) {s : Set X}
    (hs : MeasurableSet s) (hsub : s ⊆ φ.dom) : MeasurableSet (φ.toFun '' s) := by
  have h : φ.dom ∩ s = s := inter_eq_self_of_subset_right hsub
  rw [← h, ← restrict_cod_eq_image φ s hs]
  exact (restrict φ s hs).measurableSet_cod

theorem measure_image (φ : FixedPrice.PartialPMPBij μ) {s : Set X}
    (hs : MeasurableSet s) (hsub : s ⊆ φ.dom) : μ (φ.toFun '' s) = μ s := by
  have h : φ.dom ∩ s = s := inter_eq_self_of_subset_right hsub
  rw [← h, ← restrict_cod_eq_image φ s hs]
  exact (measure_dom (restrict φ s hs)).symm

/-- Compose partial maps on the points where both are defined. -/
def comp (ψ φ : FixedPrice.PartialPMPBij μ) : FixedPrice.PartialPMPBij μ where
  dom := φ.dom ∩ φ.toFun ⁻¹' ψ.dom
  cod := ψ.cod ∩ ψ.invFun ⁻¹' φ.cod
  toFun := ψ.toFun ∘ φ.toFun
  invFun := φ.invFun ∘ ψ.invFun
  measurableSet_dom := φ.measurableSet_dom.inter ((measurable φ) ψ.measurableSet_dom)
  measurableSet_cod := ψ.measurableSet_cod.inter (ψ.measurable_invFun φ.measurableSet_cod)
  measurable_invFun := φ.measurable_invFun.comp ψ.measurable_invFun
  mapsTo_toFun := by
    rintro x ⟨hx, hfx⟩
    refine ⟨ψ.mapsTo_toFun hfx, ?_⟩
    change ψ.invFun (ψ.toFun (φ.toFun x)) ∈ φ.cod
    rw [inv_toFun ψ hfx]
    exact φ.mapsTo_toFun hx
  mapsTo_invFun := by
    rintro x ⟨hx, hgx⟩
    refine ⟨φ.mapsTo_invFun hgx, ?_⟩
    change φ.toFun (φ.invFun (ψ.invFun x)) ∈ ψ.dom
    rw [toFun_inv φ hgx]
    exact ψ.mapsTo_invFun hx
  invOn := by
    constructor
    · rintro x ⟨hx, hfx⟩
      change φ.invFun (ψ.invFun (ψ.toFun (φ.toFun x))) = x
      rw [inv_toFun ψ hfx, inv_toFun φ hx]
    · rintro x ⟨hx, hgx⟩
      change ψ.toFun (φ.toFun (φ.invFun (ψ.invFun x))) = x
      rw [toFun_inv φ hgx, toFun_inv ψ hx]
  measurePreserving := by
    have hφ := (restrict φ (φ.toFun ⁻¹' ψ.dom)
      ((measurable φ) ψ.measurableSet_dom)).measurePreserving
    have hc : φ.cod ∩ φ.invFun ⁻¹' (φ.toFun ⁻¹' ψ.dom) = ψ.dom ∩ φ.cod := by
      ext x
      constructor
      · rintro ⟨hx, hfx⟩
        exact ⟨by simpa only [mem_preimage, toFun_inv φ hx] using hfx, hx⟩
      · rintro ⟨hx, hcx⟩
        exact ⟨hcx, by simpa only [mem_preimage, toFun_inv φ hcx] using hx⟩
    change MeasurePreserving φ.toFun (μ.restrict (φ.dom ∩ φ.toFun ⁻¹' ψ.dom))
      (μ.restrict (φ.cod ∩ φ.invFun ⁻¹' (φ.toFun ⁻¹' ψ.dom))) at hφ
    rw [hc] at hφ
    exact (restrict ψ φ.cod φ.measurableSet_cod).measurePreserving.comp hφ

@[simp] theorem comp_toFun (ψ φ : FixedPrice.PartialPMPBij μ) :
    (comp ψ φ).toFun = ψ.toFun ∘ φ.toFun := rfl

/-- A full-domain measure-preserving automorphism defines a partial bijection. -/
def ofMeasurableEquiv (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) :
    FixedPrice.PartialPMPBij μ where
  dom := univ
  cod := univ
  toFun := e
  invFun := e.symm
  measurableSet_dom := MeasurableSet.univ
  measurableSet_cod := MeasurableSet.univ
  measurable_invFun := e.symm.measurable
  mapsTo_toFun := by simp
  mapsTo_invFun := by simp
  invOn := ⟨fun _ _ => e.symm_apply_apply _, fun _ _ => e.apply_symm_apply _⟩
  measurePreserving := by simpa using he

section Action

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- The Borel automorphism defined by an element of a p.m.p. action. -/
def actionEquiv (hμ : FixedPrice.IsPMPAction Γ μ) (g : Γ) : X ≃ᵐ X where
  toEquiv := MulAction.toPerm g
  measurable_toFun := (hμ g).measurable
  measurable_invFun := (hμ g⁻¹).measurable

/-- A group translation as a full-domain partial map. -/
def translation (hμ : FixedPrice.IsPMPAction Γ μ) (g : Γ) : FixedPrice.PartialPMPBij μ :=
  ofMeasurableEquiv (actionEquiv hμ g) (hμ g)

@[simp] theorem translation_dom (hμ : FixedPrice.IsPMPAction Γ μ) (g : Γ) :
    (translation hμ g).dom = univ := rfl

@[simp] theorem translation_toFun (hμ : FixedPrice.IsPMPAction Γ μ) (g : Γ) (x : X) :
    (translation hμ g).toFun x = g • x := rfl

end Action

end Partial

end Submission.Lib.GraphingTools
