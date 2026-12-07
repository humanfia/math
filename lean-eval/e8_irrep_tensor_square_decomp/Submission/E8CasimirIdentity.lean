import Submission.E8CasimirCartan

namespace Submission.E8CasimirIdentity

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8CasimirElement
open Submission.E8CasimirRoot Submission.E8CasimirCartan
open Submission.TensorCasimir

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

set_option maxHeartbeats 0
set_option maxRecDepth 4000

theorem exists_rootIndex_of_isNonZero (α : Weight ℂ H L) (hα : α.IsNonZero) :
    ∃ a : E8RootSystem.Index, (rootWeight a : H → ℂ) = (α : H → ℂ) := by
  have hmem : α ∈ H.root := by
    simpa [LieSubalgebra.root] using hα
  obtain ⟨a, ha⟩ := rootIndexEquiv.surjective (⟨α, hmem⟩ : H.root)
  refine ⟨a, ?_⟩
  have hw : rootWeight a = α := by
    change (rootIndexEquiv a : Weight ℂ H L) = α
    exact congrArg Subtype.val ha
  exact congrArg (fun w : Weight ℂ H L ↦ (w : H → ℂ)) hw

theorem tensorToEnd_scaledCasimirTensor_root (α : Weight ℂ H L)
    (hα : α.IsNonZero) {x : L} (hx : x ∈ rootSpace H α) :
    tensorToEnd B scaledCasimirTensor x = (60 : ℂ) • x := by
  obtain ⟨a, ha⟩ := exists_rootIndex_of_isNonZero α hα
  have hx' : x ∈ rootSpace H (rootWeight a) := by
    rwa [ha]
  rw [scaledCasimirTensor, map_add, LinearMap.add_apply,
    tensorToEnd_cartanTensor_root a hx', tensorToEnd_rootTensor_root a hx']
  module

theorem tensorToEnd_scaledCasimirTensor :
    tensorToEnd B scaledCasimirTensor =
      (60 : ℂ) • (LinearMap.id : Module.End ℂ L) := by
  apply LinearMap.ext
  intro x
  let P : L → Prop := fun y ↦
    tensorToEnd B scaledCasimirTensor y = (60 : ℂ) • y
  have hroot : ∀ y : L,
      y ∈ (⨆ α : Weight ℂ H L, ⨆ (_ : α.IsNonZero), rootSpace H α) → P y := by
    intro y hy
    refine LieSubmodule.iSup_induction
        (fun α : Weight ℂ H L ↦ ⨆ (_ : α.IsNonZero), rootSpace H α)
        (motive := P) hy ?_ ?_ ?_
    · intro α z hz
      refine LieSubmodule.iSup_induction
        (fun _ : α.IsNonZero ↦ rootSpace H α)
        (motive := P) hz ?_ ?_ ?_
      · intro hα w hw
        exact tensorToEnd_scaledCasimirTensor_root α hα hw
      · simp [P]
      · intro u v hu hv
        simp only [P] at hu hv ⊢
        rw [map_add, hu, hv, smul_add]
    · simp [P]
    · intro u v hu hv
      simp only [P] at hu hv ⊢
      rw [map_add, hu, hv, smul_add]
  have hx : x ∈ H.toLieSubmodule ⊔
      ⨆ α : Weight ℂ H L, ⨆ (_ : α.IsNonZero), rootSpace H α := by
    rw [LieAlgebra.cartan_sup_iSup_rootSpace_eq_top]
    simp
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    (LieSubmodule.mem_sup H.toLieSubmodule
      (⨆ α : Weight ℂ H L, ⨆ (_ : α.IsNonZero), rootSpace H α) x).mp hx
  have hy' : P y := by
    have hcartan := tensorToEnd_cartanTensor_cartan ⟨y, hy⟩
    simp only [P, scaledCasimirTensor, map_add, LinearMap.add_apply]
    rw [hcartan, tensorToEnd_rootTensor_cartan ⟨y, hy⟩]
    module
  have hz' : P z := hroot z hz
  simp only [P] at hy' hz' ⊢
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [map_add, hy', hz', smul_add]

theorem scaledCasimirTensor_eq :
    scaledCasimirTensor =
      (60 : ℂ) • element B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) := by
  let hB : (killingForm ℂ L).Nondegenerate :=
    LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L
  have hsymm : (killingForm ℂ L).IsSymm := by
    constructor
    intro x y
    simpa [killingForm] using (LieModule.traceForm_isSymm ℂ L L).eq x y
  apply tensorToEnd_injective B hB
  rw [tensorToEnd_scaledCasimirTensor, map_smul,
    tensorToEnd_element B hB hsymm]

end

end Submission.E8CasimirIdentity
