-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SemialgebraicWitt.NativeFunctor

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance restrictedWittDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictedWittTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance restrictedWittSemialgebraicTriangulated {j : ℕ} (T : Geometry j) : (semialgebraicTestObjects T).IsTriangulated :=
  semialgebraicTestObjects_triangulated T

/-- The semialgebraic inclusion preserves the inherited triangulation and the
chosen shift signs of duality. -/
def semialgebraicExactInclusion {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    ExactDualityFunctor (semialgebraicDuality T h)
      (T.duality (TestSpace.sphere (2 * j + 3))) where
  toDualityFunctor := semialgebraicInclusion T h
  additive := by
    dsimp [semialgebraicInclusion]
    infer_instance
  commShift := by
    dsimp [semialgebraicInclusion]
    infer_instance
  distinguished := by
    intro S hS
    exact hS
  comparisonShift := by
    let D := T.duality (TestSpace.sphere (2 * j + 3))
    let P := semialgebraicTestObjects T
    letI := D.commShift
    exact ObjectProperty.commShift_liftCompιIso_hom P (P.ι.op ⋙ D.functor)
      (fun A => h.1 A.unop.obj A.unop.property)

/-- The connecting morphism is lifted through the full inclusion with its
actual inherited shift comparison. -/
def restrictedConnecting {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) (L : A.val.Lagrangian)
    (hL : semialgebraicTestObjects T L.obj) :
    (semialgebraicDuality T h).obj ⟨L.obj, hL⟩ ⟶
      (⟨L.obj, hL⟩ : SemialgebraicCategory T)⟦(1 : ℤ)⟧ :=
  (semialgebraicTestObjects T).ι.preimage
    (L.connecting ≫ ((semialgebraicTestObjects T).ι.commShiftIso (1 : ℤ)).inv.app
      (⟨L.obj, hL⟩ : SemialgebraicCategory T))

/-- The candidate restricted lagrangian triangle. -/
def restrictedLagrangianTriangle {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) (L : A.val.Lagrangian)
    (hL : semialgebraicTestObjects T L.obj) : Triangle (SemialgebraicCategory T) :=
  (restrictedSemialgebraicForm T h A).lagrangianTriangle ⟨L.obj, hL⟩
    (ObjectProperty.homMk L.inclusion) (restrictedConnecting T h A L hL)

theorem map_restrictedConnecting {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) (L : A.val.Lagrangian)
    (hL : semialgebraicTestObjects T L.obj) :
    (semialgebraicTestObjects T).ι.map (restrictedConnecting T h A L hL) ≫
      ((semialgebraicTestObjects T).ι.commShiftIso (1 : ℤ)).hom.app
        (⟨L.obj, hL⟩ : SemialgebraicCategory T) = L.connecting := by
  dsimp only [restrictedConnecting]
  rw [Functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- Forgetting the candidate gives exactly the original distinguished triangle. -/
theorem map_restrictedLagrangianTriangle {j : ℕ} (T : Geometry j)
    (h : SemialgebraicDuality T) (A : SemialgebraicForm T) (L : A.val.Lagrangian)
    (hL : semialgebraicTestObjects T L.obj) :
    (semialgebraicTestObjects T).ι.mapTriangle.obj
      (restrictedLagrangianTriangle T h A L hL) =
        A.val.lagrangianTriangle L.obj L.inclusion L.connecting := by
  change Triangle.mk L.inclusion _
    ((semialgebraicTestObjects T).ι.map (restrictedConnecting T h A L hL) ≫
      ((semialgebraicTestObjects T).ι.commShiftIso (1 : ℤ)).hom.app
        (⟨L.obj, hL⟩ : SemialgebraicCategory T)) = _
  rw [map_restrictedConnecting]
  rfl

/-- A lagrangian whose object is semialgebraic restricts with its entire
self-dual distinguished triangle. -/
def restrictedLagrangian {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) (L : A.val.Lagrangian)
    (hL : semialgebraicTestObjects T L.obj) :
    (restrictedSemialgebraicForm T h A).Lagrangian where
  obj := ⟨L.obj, hL⟩
  inclusion := ObjectProperty.homMk L.inclusion
  connecting := restrictedConnecting T h A L hL
  distinguished := by
    change (semialgebraicTestObjects T).ι.mapTriangle.obj
      (restrictedLagrangianTriangle T h A L hL) ∈
        distTriang (TestCategory (TestSpace.sphere (2 * j + 3)).top)
    rw [map_restrictedLagrangianTriangle]
    exact L.distinguished
  selfdual := by
    let F := semialgebraicExactInclusion T h
    let E := T.duality (TestSpace.sphere (2 * j + 3))
    let l : SemialgebraicCategory T := ⟨L.obj, hL⟩
    let S := restrictedLagrangianTriangle T h A L hL
    letI : F.functor.Full := inferInstanceAs ((semialgebraicTestObjects T).ι.Full)
    letI : F.functor.Faithful := inferInstanceAs ((semialgebraicTestObjects T).ι.Faithful)
    letI : F.functor.CommShift ℤ := F.commShift
    letI : (categoricalDuality E).functor.CommShift ℤ := E.commShift
    let t := (categoricalLagrangian A.val L).selfdualIso
    have hS : F.functor.mapTriangle.obj S =
        A.val.lagrangianTriangle L.obj L.inclusion L.connecting :=
      map_restrictedLagrangianTriangle T h A L hL
    let s : F.functor.mapTriangle.obj S ≅
        E.dualTriangle (F.functor.mapTriangle.obj S) :=
      Triangle.isoMk _ _ (E.eta L.obj) A.val.pairing (Iso.refl _)
        t.hom.comm₁ t.hom.comm₂ (by
          change ((semialgebraicTestObjects T).ι.map (restrictedConnecting T h A L hL) ≫
            ((semialgebraicTestObjects T).ι.commShiftIso (1 : ℤ)).hom.app l) ≫
            (shiftFunctor _ (1 : ℤ)).map (E.eta L.obj).hom =
            𝟙 _ ≫ (E.dualTriangle (Triangle.mk L.inclusion
              (A.val.pairing.hom ≫ E.map L.inclusion)
              ((semialgebraicTestObjects T).ι.map (restrictedConnecting T h A L hL) ≫
                ((semialgebraicTestObjects T).ι.commShiftIso (1 : ℤ)).hom.app l))).mor₃
          rw [map_restrictedConnecting]
          exact t.hom.comm₃)
    exact native_reflect_selfdual F (restrictedSemialgebraicForm T h A) l
      (ObjectProperty.homMk L.inclusion) (restrictedConnecting T h A L hL) s
      (by
        change (E.eta L.obj).hom = (E.eta L.obj).hom ≫ 𝟙 _
        exact (Category.comp_id _).symm)
      (by rfl)

end
end Submission.Lib.HS304SemialgebraicWitt
