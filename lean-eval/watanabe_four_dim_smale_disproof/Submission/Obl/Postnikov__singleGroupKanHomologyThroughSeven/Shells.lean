import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.Cylinders

/-! Gluing homotopies on a simplex boundary and comparing the missing faces of horn fillers. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HomotopicalAlgebra SSet MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.KanPostnikovSection Submission.Lib.SimplicialConnectedCover

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven

universe u
noncomputable section

private theorem boundaryDiagram (d : ℕ) : Subcomplex.MulticoequalizerDiagram.{u} (boundary d)
    (fun i : Fin (d+1) ↦ SSet.stdSimplex.face {i}ᶜ) (fun i j ↦ SSet.stdSimplex.face {i,j}ᶜ) where
  iSup_eq := (boundary_eq_iSup _).symm
  eq_inf i j := by rw [SSet.stdSimplex.face_inter_face]; congr 1; ext; simp

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
theorem glueFaces {X : SSet.{u}} {n : ℕ} (f : Fin (n+3) → (Δ[n+1] ⟶ X))
    (hf : ∀ i j (h : i < j), SSet.stdSimplex.δ (j.pred (Fin.ne_zero_of_lt h)) ≫ f i =
      SSet.stdSimplex.δ (i.castPred (Fin.ne_last_of_lt h)) ≫ f j) :
    ∃ g : (boundary (n+2)).toSSet ⟶ X, ∀ i, boundary.ι i ≫ g = f i := by
  let d := boundaryDiagram.{u} (n+2)
  let s : Multicofork (d.multispanIndex.toLinearOrder.map Subcomplex.toSSetFunctor) :=
    Multicofork.ofπ _ X (fun i ↦ (SSet.stdSimplex.faceSingletonComplIso i).inv ≫ f i) (by
      rintro ⟨⟨a,b⟩, hab : a < b⟩
      dsimp
      rw [SSet.stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hab,
        SSet.stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hab,
        hf a b hab])
  refine ⟨d.isColimit'.desc s, fun i ↦ ?_⟩
  rw [← cancel_epi (SSet.stdSimplex.faceSingletonComplIso i).inv]
  simpa [s] using! d.isColimit'.fac s (.right i)

/-- Currying in the interval variable identifies homotopies on faces with face maps. -/
def pathTranspose {T Z X : SSet.{u}} (h : Z ⊗ T ⟶ X) : Z ⟶ (ihom T).obj X :=
  curry ((β_ T Z).hom ≫ h)

@[reassoc] theorem pathTranspose_natural {T A Z X : SSet.{u}} (i : A ⟶ Z) (h : Z ⊗ T ⟶ X) :
    i ≫ pathTranspose h = pathTranspose (i ▷ T ≫ h) := by
  rw [pathTranspose, ← curry_natural_left, pathTranspose, ← Category.assoc,
    BraidedCategory.braiding_naturality_right]
  simp

def pathUntranspose {T Z X : SSet.{u}} (h : Z ⟶ (ihom T).obj X) : Z ⊗ T ⟶ X :=
  (β_ Z T).hom ≫ uncurry h

@[simp] theorem pathUntranspose_transpose {T Z X : SSet.{u}} (h : Z ⊗ T ⟶ X) :
    pathUntranspose (pathTranspose h) = h := by simp [pathTranspose, pathUntranspose]

@[simp] theorem pathTranspose_untranspose {T Z X : SSet.{u}} (h : Z ⟶ (ihom T).obj X) :
    pathTranspose (pathUntranspose h) = h := by simp [pathTranspose, pathUntranspose]

theorem glueFaceHomotopies {X T : SSet.{u}} {n : ℕ} (f : Fin (n+3) → (Δ[n+1] ⊗ T ⟶ X))
    (hf : ∀ i j (h : i < j), (SSet.stdSimplex.δ (j.pred (Fin.ne_zero_of_lt h))) ▷ T ≫ f i =
      (SSet.stdSimplex.δ (i.castPred (Fin.ne_last_of_lt h))) ▷ T ≫ f j) :
    ∃ g : (boundary (n+2)).toSSet ⊗ T ⟶ X, ∀ i, boundary.ι i ▷ T ≫ g = f i := by
  obtain ⟨g, hg⟩ := glueFaces (fun i ↦ pathTranspose (f i)) (by
    intro i j h
    simp only [pathTranspose_natural, hf i j h])
  refine ⟨pathUntranspose g, fun i ↦ ?_⟩
  apply_fun pathTranspose using fun _ _ h ↦ by simpa using congrArg pathUntranspose h
  rw [← pathTranspose_natural, pathTranspose_untranspose, hg]

theorem hornInsideBoundary {n : ℕ} (i : Fin (n+1)) :
    horn.{u} n i ≤ boundary n := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.1

theorem missingFaceBoundary {n : ℕ} (i : Fin (n+2)) :
    Subcomplex.range ((boundary.{u} n).ι ≫ SSet.stdSimplex.δ i) ≤ horn (n+1) i := by
  rintro ⟨⟨m⟩⟩ _ ⟨⟨s,hs⟩,rfl⟩
  obtain ⟨j,hj⟩ := (mem_boundary_iff_notMem_range s).mp hs
  refine (mem_horn_iff_notMem_range _ _).mpr ⟨i.succAbove j, Fin.succAbove_ne _ _, ?_⟩
  rintro ⟨l,hl⟩
  exact hj ⟨l, i.succAbove_right_injective (by exact hl)⟩

/-- The missing faces of two fillers of a horn are homotopic relative to their boundary. -/
theorem hornFillersRel {X : SSet.{u}} [KanComplex X] {n : ℕ} (i : Fin (n+2))
    (f g : Δ[n+1] ⟶ X) (hfg : ∀ j, j ≠ i → SSet.stdSimplex.δ j ≫ f = SSet.stdSimplex.δ j ≫ g)
    (x : X _⦋0⦌) (a b : X.PtSimplex n x)
    (ha : SSet.stdSimplex.δ i ≫ f = a.map) (hb : SSet.stdSimplex.δ i ≫ g = b.map) :
    a.homotopyClass = b.homotopyClass := by
  let L := horn (n+1) i
  have he : L.ι ≫ f = L.ι ≫ g := horn.hom_ext' (by
    intro j hj
    simpa only [L, horn.ι_ι_assoc] using hfg j hj)
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) L.ι (boundary 1).ι
  obtain ⟨H,h₀,h₁,hr⟩ := extendWithEnds L.ι f g (fst _ _ ≫ L.ι ≫ f)
    (by simp) (by simpa using he) s ((anodyneExtensions_pushoutObjObjι' s
      (anodyneExtensions.horn_ι i)) _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance))
  let l := Subcomplex.lift ((boundary n).ι ≫ SSet.stdSimplex.δ i) (missingFaceBoundary i)
  apply RelativeMorphism.Homotopy.eq
  refine { h := SSet.stdSimplex.δ i ▷ _ ≫ H, h₀ := by simpa [h₀] using ha,
           h₁ := by simpa [h₁] using hb, rel := ?_ }
  have hl : (boundary n).ι ≫ SSet.stdSimplex.δ i = l ≫ L.ι := rfl
  rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, hr,
    whiskerRight_fst_assoc, ← Category.assoc l, ← hl, Category.assoc, ha, a.comm]

end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
