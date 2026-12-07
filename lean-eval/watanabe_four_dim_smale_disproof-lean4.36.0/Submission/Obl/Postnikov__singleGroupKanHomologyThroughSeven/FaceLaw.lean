import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.PointedShells

/-! The relations among the faces immediately above the first non-reduced degree. -/

open CategoryTheory SSet
open scoped Simplicial
open Submission.Lib.SimplicialConnectedCover

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
universe u
noncomputable section

/-- Each horn specifies one missing face class. A horn one dimension higher
relates the resulting shell relations. -/
structure FaceLaw (P : Type u) (d : ℕ) where
  base : P
  good : (Fin (d+2) → P) → Prop
  complete (i : Fin (d+2)) (v : Fin (d+2) → P) : ∃! t, good (Function.update v i t)
  duplicate (i : Fin (d+1)) (t : P) :
    good (fun j ↦ if j = i.castSucc ∨ j = i.succ then t else base)
  exchange (a : Fin (d+3) → Fin (d+2) → P)
    (ha : ∀ i j (h : i < j), a i (j.pred (Fin.ne_zero_of_lt h)) =
      a j (i.castPred (Fin.ne_last_of_lt h))) (i : Fin (d+3)) :
    (∀ j, j ≠ i → good (a j)) → good (a i)

section
variable {X : SSet.{u}} (x : X _⦋0⦌) {n : ℕ} [Subsingleton (X _⦋n⦌)]

/-- In a reduced degree, every simplex of the next degree is based. -/
def asPointed (f : Δ[n+1] ⟶ X) : X.PtSimplex (n+1) x where
  map := f
  comm := boundary.hom_ext (fun _ ↦ SSet.yonedaEquiv.injective (Subsingleton.elim ..))

def label (f : Δ[n+1] ⟶ X) := (asPointed x f).homotopyClass

variable (n) in
def faceRep (t : pointedClasses x (n+1)) : X.PtSimplex (n+1) x :=
  (RelativeMorphism.HomotopyClass.eq_homotopyClass t).choose

omit [Subsingleton (X _⦋n⦌)] in
@[simp] theorem faceRep_class (t : pointedClasses x (n+1)) : (faceRep x n t).homotopyClass = t :=
  (RelativeMorphism.HomotopyClass.eq_homotopyClass t).choose_spec

theorem fills_labels [KanComplex X] (v : Fin (n+3) → X.PtSimplex (n+1) x) :
    Fills (fun j ↦ faceRep x n (v j).homotopyClass) ↔ Fills v :=
  fills_congr (by simp)

variable [KanComplex X]
def kanFaceLaw : FaceLaw (pointedClasses x (n+1)) (n+1) where
  base := (RelativeMorphism.const : X.PtSimplex (n+1) x).homotopyClass
  good v := Fills (fun i ↦ faceRep x n (v i))
  complete i v := by
    let r (j : Fin (n+3)) := faceRep x n (v j)
    have hc : horn.IsCompatible (i := i) (fun j _ ↦ (r j).map) := by
      rw [horn.isCompatible_iff]
      simp
    obtain ⟨f,hf⟩ := hc.exists_lift_of_kanComplex
    let a (j : Fin (n+3)) := asPointed x (SSet.stdSimplex.δ j ≫ f)
    let t := (a i).homotopyClass
    have hr (j : Fin (n+3)) : (a j).homotopyClass = Function.update v i t j := by
      by_cases h : j = i
      · simp [h,t]
      · rw [Function.update_of_ne h, ← faceRep_class x (v j)]
        exact congrArg RelativeMorphism.homotopyClass (RelativeMorphism.ext (hf j h))
    refine ⟨t, (fills_congr (a := a) (fun j ↦ (hr j).trans (faceRep_class x _).symm)).mp
      ⟨f,fun _ ↦ rfl⟩, ?_⟩
    rintro y ⟨g,hg⟩
    have he := hornFillersRel i g f (fun j hj ↦ by simp only [hg j,hf j hj,Function.update_of_ne hj,r])
      x (faceRep x n y) (a i) (by simpa using hg i) rfl
    simpa [t] using he
  duplicate i t := by
    let r := faceRep x n t
    let h := SSet.PtSimplex.RelStruct.refl r i
    let a (j : Fin (n+3)) : X.PtSimplex (n+1) x :=
      if j = i.castSucc ∨ j = i.succ then r else .const
    apply (fills_congr (a := a) (b := fun j ↦ _) ?_).mp
    · refine ⟨h.map, fun j ↦ ?_⟩
      rcases lt_trichotomy j i.castSucc with hj|rfl|hj
      · simpa [a, ne_of_lt hj, show j ≠ i.succ by grind] using h.δ_map_of_lt j hj
      · simp [a]
      · rcases eq_or_lt_of_le (show i.succ ≤ j by grind) with rfl|hj'
        · simp [a]
        · simpa [a, ne_of_gt hj, ne_of_gt hj'] using h.δ_map_of_gt j hj'
    · intro j
      rw [faceRep_class]
      simp only [a]
      split <;> simp [r]
  exchange a ha i h := by
    choose f hf using h
    have hc : horn.IsCompatible (i := i) f := by
      rw [horn.isCompatible_iff]
      intro j l hj hl hjl
      simp only [hf, ha j l hjl]
    obtain ⟨F,hF⟩ := hc.exists_lift_of_kanComplex
    refine ⟨SSet.stdSimplex.δ i ≫ F, fun m ↦ ?_⟩
    by_cases hm : m.castSucc < i
    · obtain ⟨j,rfl⟩ := i.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hm)
      have hmj : m ≤ j := by simpa using hm
      rw [SSet.stdSimplex.δ_comp_δ_assoc hmj, hF _ (ne_of_lt hm), hf]
      exact congrArg (fun z ↦ (faceRep x n z).map) (by simpa using ha m.castSucc j.succ hm)
    · have hmj : i < m.succ := by grind
      obtain ⟨j,rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hmj)
      have hjm : j ≤ m := by grind
      rw [← SSet.stdSimplex.δ_comp_δ_assoc hjm, hF _ (ne_of_gt hmj), hf]
      exact congrArg (fun z ↦ (faceRep x n z).map) (by simpa using (ha j.castSucc m.succ hmj).symm)

end
end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
