-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/OpenCollapse.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.HomologyGerm
import all LeanPool.HopfProblem.Recognition.Smale11

/-!
# Collapsing the complement of a Euclidean coordinate patch

An open coordinate patch gives a map from a compactified Euclidean space to
another by collapsing its complement to infinity. Mayer--Vietoris proves that
this map has unit degree, without a differentiability assumption.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set
open Mathoverflow1973 SingularMayerVietoris

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Express an intersection as a subtype of its second factor. -/
def intersectionHomeomorph (U V : Set X) :
    (U ∩ V : Set X) ≃ₜ {x : V | x.val ∈ U} where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The finite part of a one-point compactification. -/
def finitePointHomeomorph (X : Type*) [TopologicalSpace X] :
    X ≃ₜ ({OnePoint.infty}ᶜ : Set (OnePoint X)) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr OnePoint.compl_infty.symm)

@[simp]
lemma finitePointHomeomorph_apply (x : X) :
    ((finitePointHomeomorph X x).val : OnePoint X) = (x : OnePoint X) := by rfl

/-- Collapse the complement of a coordinate patch and use its coordinates on the patch. -/
def openSetCollapse [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y) :
    C(X, OnePoint Y) := by
  let e' : ↥(Vᶜ)ᶜ ≃ₜ Y := (Homeomorph.setCongr (compl_compl V)).trans e
  exact ⟨fun x => e'.onePointCongr (SixSphereCube.collapse Vᶜ x),
    e'.onePointCongr.continuous.comp (SixSphereCube.continuous_collapse Vᶜ hV.isClosed_compl)⟩

lemma openSetCollapse_apply [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y)
    (x : V) : openSetCollapse V hV e x.val = ((e x : Y) : OnePoint Y) := by
  dsimp only [openSetCollapse, ContinuousMap.coe_mk]
  rw [SixSphereCube.collapse_of_not_mem Vᶜ (by simpa using x.property)]
  rfl

lemma openSetCollapse_of_notMem [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y)
    (x : X) (hx : x ∉ V) : openSetCollapse V hV e x = OnePoint.infty := by
  dsimp only [openSetCollapse, ContinuousMap.coe_mk]
  rw [SixSphereCube.collapse_of_mem Vᶜ hx]
  rfl

lemma openSetCollapse_fiber [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y)
    (x : X) (y : Y) : openSetCollapse V hV e x = (y : OnePoint Y) ↔ x = (e.symm y).val := by
  by_cases hx : x ∈ V
  · rw [show openSetCollapse V hV e x = ((e ⟨x, hx⟩ : Y) : OnePoint Y) from
      openSetCollapse_apply V hV e ⟨x, hx⟩, OnePoint.coe_eq_coe]
    constructor
    · intro he
      exact congrArg Subtype.val (e.injective (he.trans (e.apply_symm_apply y).symm))
    · intro he
      have hx' : (⟨x, hx⟩ : V) = e.symm y := Subtype.ext he
      rw [hx', e.apply_symm_apply]
  · rw [openSetCollapse_of_notMem V hV e x hx]
    exact iff_of_false (OnePoint.infty_ne_coe _) (fun h => hx (h ▸ (e.symm y).property))

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Collapsing the complement of a Euclidean patch induces an isomorphism in
homology in every degree at least two. -/
theorem bijective_homologyMap_openSetCollapse (V : Set (OnePoint E)) (hV : IsOpen V)
    (e : V ≃ₜ F) (k : ℕ) :
    Function.Bijective (singularHomologyMap (openSetCollapse V hV e) (k + 2)) := by
  let a : OnePoint E := (e.symm 0).val
  let U : Set (OnePoint E) := {a}ᶜ
  let U' : Set (OnePoint F) := {((0 : F) : OnePoint F)}ᶜ
  let V' : Set (OnePoint F) := {OnePoint.infty}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hU' : IsOpen U' := isClosed_singleton.isOpen_compl
  have hV' : IsOpen V' := isClosed_singleton.isOpen_compl
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x = a
    · exact Or.inr (hx ▸ (e.symm 0).property)
    · exact Or.inl hx
  have hcover' : U' ∪ V' = univ := Smale.OnePointCover.cover
  let : ContractibleSpace U := (Smale.OnePointCover.punctureHomeomorph a).contractibleSpace
  let : ContractibleSpace V := e.contractibleSpace
  let : ContractibleSpace U' :=
    (Smale.OnePointCover.punctureHomeomorph ((0 : F) : OnePoint F)).contractibleSpace
  let : ContractibleSpace V' := (finitePointHomeomorph F).symm.contractibleSpace
  have hfU : MapsTo (openSetCollapse V hV e) U U' := by
    intro x hx hf
    exact hx ((openSetCollapse_fiber V hV e x 0).mp hf)
  have hfV : MapsTo (openSetCollapse V hV e) V V' := by
    intro x hx
    change openSetCollapse V hV e x ≠ OnePoint.infty
    rw [openSetCollapse_apply V hV e ⟨x, hx⟩]
    exact OnePoint.coe_ne_infty _
  let ev : V ≃ₜ V' := e.trans (finitePointHomeomorph F)
  have hrestrict : ∀ x : V, x.val ∈ U ↔ (ev x).val ∈ U' := by
    intro x
    change x.val ≠ a ↔ ((e x : F) : OnePoint F) ≠ ((0 : F) : OnePoint F)
    rw [OnePoint.coe_injective.ne_iff]
    apply not_congr
    constructor
    · intro hx
      have hx' : x = e.symm 0 := Subtype.ext hx
      rw [hx', e.apply_symm_apply]
    · intro hx
      exact congrArg Subtype.val (e.injective (hx.trans (e.apply_symm_apply 0).symm))
  let ei : (U ∩ V : Set (OnePoint E)) ≃ₜ (U' ∩ V' : Set (OnePoint F)) :=
    (intersectionHomeomorph U V).trans
      ((ev.subtype hrestrict).trans (intersectionHomeomorph U' V').symm)
  apply bijective_homologyMap_of_contractible_covers U V U' V' hU hV hcover hU' hV' hcover'
    (openSetCollapse V hV e) hfU hfV ei
  intro x
  change ((e ⟨x.val, x.property.2⟩ : F) : OnePoint F) = openSetCollapse V hV e x.val
  exact (openSetCollapse_apply V hV e ⟨x.val, x.property.2⟩).symm

/-- The integer degree of a coordinate-patch collapse is a unit. -/
theorem isUnit_homologicalDegree_openSetCollapse (V : Set (OnePoint E)) (hV : IsOpen V)
    (e : V ≃ₜ F) (k : ℕ)
    (eE : HomologyCoordinate (OnePoint E) (k + 2))
    (eF : HomologyCoordinate (OnePoint F) (k + 2)) :
    IsUnit (homologicalDegree eE eF (openSetCollapse V hV e)) :=
  isUnit_homologicalDegree_of_bijective eE eF _ (bijective_homologyMap_openSetCollapse V hV e k)

end

end Submission.Seed.HSPort.hs_newman
