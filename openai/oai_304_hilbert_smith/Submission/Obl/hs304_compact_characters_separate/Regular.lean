import Mathlib
import ChallengeDeps

/-! The regular unitary representation of a compact group, with no countability
hypothesis, and the continuous functions that detect its nonidentity elements. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Submission.Obl.hs304_compact_characters_separate

universe u

variable {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

variable (μ : Measure K) [μ.IsHaarMeasure]

/-- The Hilbert space on which the regular representation acts. -/
abbrev RegularHilbert : Type u := Lp ℂ 2 μ

/-- Translation acts by a complex linear isometry of `L²`. -/
def regularIsometry (x : K) : RegularHilbert μ ≃ₗᵢ[ℂ] RegularHilbert μ where
  toFun f := DomMulAct.mk x • f
  invFun f := DomMulAct.mk x⁻¹ • f
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := smul_add _ f g
  map_smul' c f := smul_comm _ c f
  norm_map' f := DomMulAct.norm_smul_Lp _ f

@[simp]
theorem regularIsometry_apply (x : K) (f : RegularHilbert μ) :
    regularIsometry μ x f = DomMulAct.mk x • f := rfl

/-- The regular representation is a homomorphism, since `K` is commutative. -/
def regularIsometryHom : K →* (RegularHilbert μ ≃ₗᵢ[ℂ] RegularHilbert μ) where
  toFun := regularIsometry μ
  map_one' := by apply LinearIsometryEquiv.ext; intro f; simp
  map_mul' x y := by
    apply LinearIsometryEquiv.ext
    intro f
    apply Lp.ext
    have h₁ := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk (x * y)) f
    have h₂ := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk x) (DomMulAct.mk y • f)
    have h₃ := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp
      (DomMulAct.smul_Lp_ae_eq (DomMulAct.mk y) f)
    filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
    change (DomMulAct.mk (x * y) • f) z = (DomMulAct.mk x • (DomMulAct.mk y • f)) z
    rw [hz₁, hz₂]
    change f ((x * y) * z) = (DomMulAct.mk y • f) (x * z)
    change (DomMulAct.mk y • f) (x * z) = f (y * (x * z)) at hz₃
    rw [hz₃]
    congr 1
    ac_rfl

/-- Translation as a unitary bounded operator. -/
def regularUnitary : K →* unitary (RegularHilbert μ →L[ℂ] RegularHilbert μ) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (regularIsometryHom μ)

/-- The regular representation as a homomorphism into bounded operators. -/
def regularRepresentation : K →* (RegularHilbert μ →L[ℂ] RegularHilbert μ) :=
  (unitary (RegularHilbert μ →L[ℂ] RegularHilbert μ)).subtype.comp (regularUnitary μ)

@[simp]
theorem regularRepresentation_apply (x : K) (f : RegularHilbert μ) :
    regularRepresentation μ x f = regularIsometry μ x f := rfl

/-- Every regular translation is a unitary operator. -/
theorem regularRepresentation_mem_unitary (x : K) :
    regularRepresentation μ x ∈ unitary (RegularHilbert μ →L[ℂ] RegularHilbert μ) :=
  (regularUnitary μ x).property

/-- The regular representation is strongly continuous. -/
theorem continuous_regularIsometry_apply [μ.Regular] (f : RegularHilbert μ) :
    Continuous (fun x : K => regularIsometry μ x f) := by
  exact continuous_const.compMeasurePreservingLp
    (show Continuous (fun x : K => (⟨fun y => x * y, continuous_const_mul x⟩ : C(K, K))) from
      (⟨fun p : K × K => p.1 * p.2, continuous_mul⟩ : C(K × K, K)).curry.continuous)
    (fun x => measurePreserving_mul_left μ x) (by simp)

/-- Continuous functions embed equivariantly into the regular Hilbert space. -/
theorem regularIsometry_toLp (x : K) (f : C(K, ℂ)) :
    regularIsometry μ x (ContinuousMap.toLp 2 μ ℂ f) =
      ContinuousMap.toLp 2 μ ℂ (f.comp ⟨fun y => x * y, continuous_const_mul x⟩) := by
  apply Lp.ext
  refine (DomMulAct.smul_Lp_ae_eq _ _).trans ?_
  have hf := (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)
  exact hf.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
    (f.comp ⟨fun y => x * y, continuous_const_mul x⟩)).symm

/-- Every nonidentity element moves a vector in the regular representation. -/
theorem exists_regularIsometry_apply_ne (x : K) (hx : x ≠ 1) :
    ∃ f : RegularHilbert μ, regularIsometry μ x f ≠ f := by
  obtain ⟨f, hf₁, hfx, _⟩ := exists_continuous_zero_one_of_isClosed
    (s := ({1} : Set K)) (t := {x}) isClosed_singleton isClosed_singleton
    (Set.disjoint_singleton.mpr hx.symm)
  let g : C(K, ℂ) := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  refine ⟨ContinuousMap.toLp 2 μ ℂ g, ?_⟩
  intro h
  rw [regularIsometry_toLp, ContinuousMap.toLp_inj] at h
  have hval := DFunLike.congr_fun h 1
  have h₁ : f 1 = 0 := hf₁ (Set.mem_singleton 1)
  have hx' : f x = 1 := hfx (Set.mem_singleton x)
  simp [g, h₁, hx'] at hval

/-- Strong continuity in the bounded-operator presentation. -/
theorem continuous_regularRepresentation_apply [μ.Regular] (f : RegularHilbert μ) :
    Continuous (fun x : K => regularRepresentation μ x f) :=
  continuous_regularIsometry_apply μ f

/-- Faithfulness in the bounded-operator presentation. -/
theorem exists_regularRepresentation_apply_ne (x : K) (hx : x ≠ 1) :
    ∃ f : RegularHilbert μ, regularRepresentation μ x f ≠ f :=
  exists_regularIsometry_apply_ne μ x hx

end Submission.Obl.hs304_compact_characters_separate
