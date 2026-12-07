import Submission.E8CasimirElement

namespace Submission.E8CasimirRoot

open LieAlgebra LieModule RootPairing
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8FreudenthalScratch
open Submission.E8CasimirElement

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

local instance e8IndexNeg : InvolutiveNeg E8RootSystem.Index :=
  E8Complex.e8Pairing.indexNeg

set_option maxHeartbeats 0 in
theorem rootWeight_neg (a : E8RootSystem.Index) :
    (rootWeight (-a) : H → ℂ) = -(rootWeight a : H → ℂ) := by
  let P := E8Complex.e8Pairing
  let Q := LieAlgebra.IsKilling.rootSystem H
  let f := rootSystemEquiv.toHom
  ext x
  change Q.root (rootIndexEquiv (-a)) x =
    (-Q.root (rootIndexEquiv a)) x
  rw [← rootSystemEquiv_root, ← rootSystemEquiv_root]
  have hP : P.root (-a) = -P.root a := by
    change P.root (P.reflectionPerm a a) = -P.root a
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  rw [hP, map_neg]

theorem rootWeight_injective :
    Function.Injective (fun a ↦ (rootWeight a : H → ℂ)) := by
  intro a b hab
  apply rootIndexEquiv.injective
  apply Subtype.ext
  ext x
  exact congrFun hab x

theorem chosenRootTriple_f_mem_neg (a : E8RootSystem.Index) :
    (chosenRootTriple a).f ∈ rootSpace H (rootWeight (-a)) := by
  rw [rootWeight_neg]
  exact (chosenRootTriple a).f_mem

theorem exists_smul_chosenRootTriple_f (a : E8RootSystem.Index)
    {x : L} (hx : x ∈ rootSpace H (rootWeight (-a))) :
    ∃ c : ℂ, c • (chosenRootTriple a).f = x := by
  let W := rootSpace H (rootWeight (-a))
  have hdim : Module.finrank ℂ W = 1 :=
    LieAlgebra.IsKilling.finrank_rootSpace_eq_one
      (rootWeight (-a)) (rootWeight_isNonZero (-a))
  let fW : W := ⟨(chosenRootTriple a).f, chosenRootTriple_f_mem_neg a⟩
  have hfW : fW ≠ 0 := by
    intro hf
    apply (chosenRootTriple a).triple.f_ne_zero
    exact congrArg Subtype.val hf
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hfW ⟨x, hx⟩
  exact ⟨c, congrArg Subtype.val hc⟩

theorem killing_smul_chosenRootTriple_f (a : E8RootSystem.Index)
    {x : L} (hx : x ∈ rootSpace H (-rootWeight a)) :
    B (chosenRootTriple a).e x • (chosenRootTriple a).f = 60 • x := by
  have hx' : x ∈ rootSpace H (rootWeight (-a)) := by
    rwa [rootWeight_neg]
  obtain ⟨c, rfl⟩ := exists_smul_chosenRootTriple_f a hx'
  rw [map_smul, chosenRootTriple_killing]
  module

theorem killing_chosenRootTriple_e_root_eq_zero
    {a b : E8RootSystem.Index} {x : L}
    (hx : x ∈ rootSpace H (rootWeight b)) (hab : a ≠ -b) :
    B (chosenRootTriple a).e x = 0 := by
  apply LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero
    ℂ L H (chosenRootTriple a).e_mem hx
  intro hsum
  have heq : (rootWeight a : H → ℂ) = -(rootWeight b : H → ℂ) :=
    eq_neg_of_add_eq_zero_left hsum
  have heq' : (rootWeight a : H → ℂ) = (rootWeight (-b) : H → ℂ) := by
    rw [rootWeight_neg]
    exact heq
  exact hab (rootWeight_injective heq')

theorem tensorToEnd_rootTensor_root (b : E8RootSystem.Index) {x : L}
    (hx : x ∈ rootSpace H (rootWeight b)) :
    tensorToEnd B rootTensor x = 60 • x := by
  simp only [rootTensor, map_sum, LinearMap.sum_apply, tensorToEnd_tmul]
  rw [Finset.sum_eq_single (-b)]
  · apply killing_smul_chosenRootTriple_f
    rwa [rootWeight_neg, neg_neg]
  · intro a _ ha
    rw [killing_chosenRootTriple_e_root_eq_zero hx ha, zero_smul]
  · simp

theorem tensorToEnd_rootTensor_cartan (x : H) :
    tensorToEnd B rootTensor (x : L) = 0 := by
  have hx : (x : L) ∈ rootSpace H (0 : H → ℂ) := by
    rw [LieAlgebra.rootSpace_zero_eq ℂ L H]
    exact x.property
  simp only [rootTensor, map_sum, LinearMap.sum_apply, tensorToEnd_tmul]
  apply Finset.sum_eq_zero
  intro a _
  have ha0 : (rootWeight a : H → ℂ) ≠ 0 := rootWeight_isNonZero a
  have hkill :=
    LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero
      ℂ L H (chosenRootTriple a).e_mem hx (by simpa using ha0)
  rw [hkill, zero_smul]

end

end Submission.E8CasimirRoot
