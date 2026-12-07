import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.Comparison
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration

/-! # Comparing a reduced Postnikov layer with the cocycle model

A normalized cocycle which distinguishes based simplices up to homotopy
identifies the first Postnikov layer with its coefficient cocycle group.
The comparison has the lifting property for every simplicial boundary. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.KanPostnikovSection Submission.Lib.SimplicialConnectedCover
open Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
open private projectPointed projectPointed_bijective from Submission.Lib.KanPostnikovSection

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration

noncomputable section

variable {A : Type} [AddCommGroup A] {R : SSet.{0}} {n : ℕ}

private theorem fills_of_value [KanComplex R] [Subsingleton (R _⦋n⦌)]
    (x : R _⦋0⦌) (z : R _⦋n+1⦌ → A)
    (closed : ∀ s : R _⦋n+2⦌, ∑ i : Fin (n+3), (-1 : ℤ)^i.val • z (R.δ i s) = 0)
    (sep : ∀ a b : R.PtSimplex (n+1) x,
      z (SSet.yonedaEquiv a.map) = z (SSet.yonedaEquiv b.map) → a.homotopyClass = b.homotopyClass)
    (t : (boundary (n+2)).toSSet ⟶ R)
    (ht : ∑ i : Fin (n+3), (-1 : ℤ)^i.val • z (SSet.yonedaEquiv (boundary.ι i ≫ t)) = 0) :
    Extends (boundary (n+2)).ι t := by
  let a (i : Fin (n+3)) := asPointed x (boundary.ι i ≫ t)
  have hc : horn.IsCompatible (i := (0 : Fin (n+3))) (fun j _ ↦ (a j).map) := by
    rw [horn.isCompatible_iff]
    simp
  obtain ⟨f,hf⟩ := hc.exists_lift_of_kanComplex
  let b (i : Fin (n+3)) := asPointed x (SSet.stdSimplex.δ i ≫ f)
  have hr (i : Fin (n+3)) (hi : i ≠ 0) : (b i).map = (a i).map := hf i hi
  have hs : ∑ i : Fin (n+3), (-1 : ℤ)^i.val • z (SSet.yonedaEquiv (b i).map) = 0 := by
    simpa only [b,asPointed,stdSimplex.yonedaEquiv_δ_comp] using closed (SSet.yonedaEquiv f)
  change ∑ i : Fin (n+3), (-1 : ℤ)^i.val • z (SSet.yonedaEquiv (a i).map) = 0 at ht
  have hh : ∀ i : Fin (n+3), (b i).homotopyClass = (a i).homotopyClass := by
    intro i
    apply sep
    by_cases hi : i = 0
    · subst i
      rw [Fin.sum_univ_succ] at hs ht
      simp only [Fin.val_zero, pow_zero, one_smul, hr _ (Fin.succ_ne_zero _)] at hs ht
      exact add_right_cancel (hs.trans ht.symm)
    · rw [hr i hi]
  obtain ⟨g,hg⟩ := (fills_congr hh).1 (show Fills b from ⟨f, fun _ ↦ rfl⟩)
  exact ⟨g, boundary.hom_ext fun i ↦ by simpa only [a,asPointed,boundary.ι_ι_assoc] using hg i⟩

variable {X : SSet.{0}} (c : Cocycle X A (n+1))

/-- In the defining degree the skeleton projection is bijective. -/
def skeletonDegreeEquiv : X _⦋n+1⦌ ≃ (skeletonQuot X (n+1)) _⦋n+1⦌ :=
  Equiv.ofBijective _ ⟨skeletonProj_injective X (n+1) le_rfl, skeletonProj_surjective X (n+1) _⟩

/-- A cocycle of degree k factors through the k-skeleton quotient. -/
def descend : Cocycle (skeletonQuot X (n+1)) A (n+1) where
  value y := c.value (skeletonDegreeEquiv.symm y)
  degenerate x f hf := by
    obtain ⟨x,rfl⟩ := skeletonProj_surjective X (n+1) _ x
    exact (congrArg c.value (skeletonDegreeEquiv.symm_apply_apply (X.map f.op x))).trans
      (c.degenerate x f hf)
  closed x := by
    obtain ⟨x,rfl⟩ := skeletonProj_surjective X (n+1) _ x
    convert c.closed x using 1
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun v ↦ (-1 : ℤ)^i.val • c.value v)
      (skeletonDegreeEquiv.symm_apply_apply (X.δ i x))

private theorem descend_val_proj (x : X _⦋n+1⦌) :
    (descend c).value ((skeletonProj X (n+1)).app _ x) = c.value x :=
  congrArg c.value (skeletonDegreeEquiv.symm_apply_apply x)

theorem classify_factorization :
    skeletonProj X (n+1) ≫ (descend c).classify = c.classify := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  funext θ
  exact descend_val_proj c (X.map θ.op s)

/-- Truncation does not change a degree-k cocycle's ability to distinguish
relative homotopy classes of pointed k-simplices. -/
private theorem descend_separates [KanComplex X] (w : X _⦋0⦌)
    (sep : ∀ a b : X.PtSimplex (n+1) w,
      c.value (SSet.yonedaEquiv a.map) = c.value (SSet.yonedaEquiv b.map) →
        a.homotopyClass = b.homotopyClass)
    (a b : (skeletonQuot X (n+1)).PtSimplex (n+1) ((skeletonProj X (n+1)).app _ w))
    (h : (descend c).value (SSet.yonedaEquiv a.map) =
      (descend c).value (SSet.yonedaEquiv b.map)) : a.homotopyClass = b.homotopyClass := by
  obtain ⟨a,rfl⟩ := (projectPointed_bijective X (n+1) w le_rfl).surjective a
  obtain ⟨b,rfl⟩ := (projectPointed_bijective X (n+1) w le_rfl).surjective b
  change (descend c).value (SSet.yonedaEquiv (a.map ≫ skeletonProj X (n+1))) =
    (descend c).value (SSet.yonedaEquiv (b.map ≫ skeletonProj X (n+1))) at h
  simp only [SSet.yonedaEquiv_comp, descend_val_proj] at h
  exact congrArg (skeletonQuot_pointedClassesEquiv X (n+1) w le_rfl) (sep a b h)

/-- The first Postnikov quotient maps by a trivial fibration to the cocycle
model whenever the normalized values classify the based simplices. -/
theorem descend_rlp [KanComplex X] (w : X _⦋0⦌)
    (low : ∀ m, m ≤ n → Subsingleton (X _⦋m⦌)) (onto : Function.Surjective c.value)
    (sep : ∀ a b : X.PtSimplex (n+1) w,
      c.value (SSet.yonedaEquiv a.map) = c.value (SSet.yonedaEquiv b.map) →
        a.homotopyClass = b.homotopyClass) :
    (MorphismProperty.monomorphisms SSet).rlp (descend c).classify := by
  let P := skeletonQuot X (n+1)
  let v := (skeletonProj X (n+1)).app _ w
  let : KanComplex P := skeletonQuot_kanComplex X (n+1)
  have red (m : ℕ) (hm : m ≤ n) : Subsingleton (P _⦋m⦌) := by
    have := low m hm
    exact (skeletonProj_surjective X (n+1) _).subsingleton
  let : Subsingleton (P _⦋0⦌) := red _ (Nat.zero_le _)
  let : P.IsConnected := (isConnected_iff P).mpr ⟨π₀.mk_surjective.subsingleton, ⟨v⟩⟩
  let : Subsingleton (P _⦋n⦌) := red n le_rfl
  let z := descend c
  have hz (i : Fin (n+1)) (s : P _⦋n⦌) : z.value (P.σ i s) = 0 := by
    apply z.degenerate s (SimplexCategory.σ i)
    intro hi
    have := SimplexCategory.mono_iff_injective.mpr hi
    exact Nat.not_succ_le_self _ (SimplexCategory.le_of_mono (SimplexCategory.σ i))
  apply cocycle_rlp (A := AddCommGrpCat.of A) z.value hz z.closed v red
  · exact onto.comp (skeletonDegreeEquiv (X := X) (n := n)).symm.surjective
  · exact fills_of_value v z.value z.closed (descend_separates c w sep)
  · exact fun i hi ↦ skeletonQuot_classes_subsingleton X (n+1) hi v

end

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration
