import Submission.Obl.hs304_semialgebraic_sphere_duality.ExtensionByZero

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf
open Submission.Obl.hs304_semialgebraic_sphere_duality

/-- On a preconnected space with a nonempty boundary, an actual sheaf
identified with constants on the interior and zero on the boundary has no
global sections. The accepted extension-by-zero realization is used here. -/
theorem interiorIdentification_global_isZero {X : TopCat.{0}} [PreconnectedSpace X]
    {I : Opens X} {H : RealSheaf X} (D : InteriorIdentification X I H)
    (z : X) (hz : z ∉ I) : IsZero (H.obj.obj (op ⊤)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hzero : ∀ s : H.obj.obj (op ⊤), s = 0 := by
    intro s
    apply D.extend_injective ⊤
    rw [map_zero]
    apply LocallyConstant.ext
    intro x
    let g : LocallyConstant X ℝ := (D.extendSection s).comap
      ⟨fun y => (⟨y, trivial⟩ : (⊤ : Opens X)), by fun_prop⟩
    change g x.1 = 0
    rw [g.apply_eq_of_preconnectedSpace x.1 z]
    exact D.extendFun_of_not_mem s ⟨z, trivial⟩ hz
  exact ⟨fun s t => (hzero s).trans (hzero t).symm⟩

end Submission.Obl.hs304_compact_cylinder_neutral
