import Submission.Obl.Serre__finiteStrictFiberHomologyStep
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFiniteType

/-! # Finite generation in the strict fiber over a simply connected base -/

open CategoryTheory Limits Opposite SSet AlgebraicTopology
open Submission.Lib.SimplicialSections Submission.Lib.SimplicialSectionHomology
open Submission.Lib.SimplicialConnectedCover
open Submission.Obl.Serre__finiteStrictFiberHomologyStep
open private coefficientChains coefficientHomology coefficient_shortExact from
  Submission.Obl.Serre__finiteStrictFiberHomologyStep.Coefficients
open private alt_shortExact cyclesSequence boundariesSequence cyclesShortExact boundariesShortExact from
  Submission.Obl.Serre__finiteStrictFiberHomologyStep.DimensionShifting
open scoped Simplicial

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SerreFiniteType
open CocycleFiniteType
noncomputable section

private lemma finiteModule_of_iso {M N : ModZ} (e : M ≅ N) (h : Module.Finite ℤ N) :
    Module.Finite ℤ M := Module.Finite.equiv e.symm.toLinearEquiv

attribute [-instance] AddCommGroup.toIntModule in
private theorem freeCoefficients (K : SSet.{0}) (h : FiniteType K) (M : ModZ)
    [Module.Finite ℤ M] [Module.Free ℤ M] (j : ℕ) : Module.Finite ℤ (moduleHomology K M j) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ M
  let G := coefficientHomology K j
  let f := fun _ : I ↦ R
  let e : M ≅ ⨁ f := (Module.Free.chooseBasis ℤ M).equivFun.toModuleIso ≪≫ (ModuleCat.biproductIsoPi f).symm
  let iso := G.mapIso e ≪≫ G.mapBiproduct f ≪≫ ModuleCat.biproductIsoPi (G.obj ∘ f)
  have (i : I) : Module.Finite ℤ ((G.obj ∘ f) i) := h j
  have : Module.Finite ℤ (G.obj R) := h j
  exact finiteModule_of_iso iso (inferInstanceAs (Module.Finite ℤ (I → G.obj R)))

private theorem coefficients (K : SSet.{0}) (h : FiniteType K) (M : ModZ)
    [Module.Finite ℤ M] (n : ℕ) : Module.Finite ℤ (moduleHomology K M (n+1)) := by
  obtain ⟨d,f,hf⟩ := Module.Finite.exists_fin' ℤ M
  let S := f.shortComplexKer.map (coefficientChains K)
  have hs : S.ShortExact := coefficient_shortExact K (LinearMap.shortExact_shortComplexKer hf)
  have : Module.Finite ℤ (S.X₂.homology (n+1)) := freeCoefficients K h (ModuleCat.of ℤ (Fin d → ℤ)) _
  have : Module.Finite ℤ (S.X₁.homology n) := freeCoefficients K h (ModuleCat.of ℤ f.ker) _
  exact Resolution.finite_homology_succ_of_shortExact S hs n

private theorem first (S : ShortComplex (SimplicialObject ModZ)) (h : S.ShortExact) (j : ℕ)
    (h₃ : Module.Finite ℤ (horizontalHomology S.X₃ (j+1)))
    (h₂ : Module.Finite ℤ (horizontalHomology S.X₂ j)) :
    Module.Finite ℤ (horizontalHomology S.X₁ j) :=
  @Resolution.finiteModule_of_exact _ ((alt_shortExact h).homology_exact₁ (j+1) j rfl) h₃ h₂

/-- Following the exact sequences of cycles and boundaries through one diagonal,
the horizontal degree-zero edge is a quotient of a finitely generated module. -/
private theorem edge (P : ChainComplex (SimplicialObject ModZ) ℕ) (n : ℕ)
    (h₀ : Module.Finite ℤ (horizontalHomology (P.X 0) n))
    (hP : ∀ q i : ℕ, IsZero (horizontalHomology (P.X (q+1)) i))
    (hH : ∀ q i : ℕ, q + i + 1 = n → Module.Finite ℤ (horizontalHomology (P.homology q) (i+2))) :
    Module.Finite ℤ (horizontalHomology (P.homology n) 0) := by
  let H (j : ℕ) := alternatingFaceMapComplex ModZ ⋙ HomologicalComplex.homologyFunctor ModZ (.down ℕ) j
  have cycles (q i : ℕ) (hi : q+i=n) : Module.Finite ℤ (horizontalHomology (P.cycles q) i) := by
    induction q generalizing i with
    | zero =>
      obtain rfl : i = n := by omega
      exact finiteModule_of_iso ((H i).mapIso (P.iCyclesIso 0 0 (by simp) (P.shape _ _ (by simp)))) h₀
    | succ q ih =>
      have h := first _ (boundariesShortExact P q) (i+1) (hH q i (by omega)) (ih (i+1) (by omega))
      have := ModuleCat.subsingleton_of_isZero (hP q i)
      exact first _ (cyclesShortExact P q) i h (inferInstanceAs (Module.Finite ℤ (horizontalHomology (P.X (q+1)) i)))
  have h := cycles n 0 (by omega)
  let u := (alternatingFaceMapComplex ModZ).map (P.homologyπ n)
  have : Epi (u.f 0) := by
    change Epi (((evaluation _ ModZ).obj (op ⦋0⦌)).map (P.homologyπ n))
    infer_instance
  have he := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel u 0 (by simp)
  exact Module.Finite.of_surjective (HomologicalComplex.homologyMap u 0).hom ((ModuleCat.epi_iff_surjective _).mp he)

/-- In a Kan fibration over a simply connected base, finite type of the base
and total space implies finite type of the strict fiber. -/
theorem finiteType_fiber {E B : SSet.{0}} (p : E ⟶ B) (b : B _⦋0⦌) [KanComplex B] [B.IsConnected]
    [Subsingleton (pointedClasses b 1)] (hp : SSet.modelCategoryQuillen.J.rlp p)
    (hB : FiniteType B) (hE : FiniteType E) : FiniteType (strictFiber p b) := by
  let F := strictFiber p b
  let P := verticalComplex p
  let rowIso (q : ℕ) : P.homology q ≅ freeChains B (F.homology R q) :=
    let H := SSet.homologyFunctor R q
    let D := sectionDiagram p ⋙ H
    let e := CoefficientSystem.constantSimplexSystemOp D (fun f ↦ sectionHomology_local p hp R q f) b
    verticalHomologyOfTrivialization p q _ (e.symm ≪≫ (Functor.const B.Elements).mapIso
      (H.mapIso (sectionAtVertexIso p b).symm))
  let rowH (q j : ℕ) := HomologicalComplex.homologyMapIso
    ((alternatingFaceMapComplex _).mapIso (rowIso q)) j
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have incoming (q i : ℕ) (hi : q+i+1=n) : Module.Finite ℤ (horizontalHomology (P.homology q) (i+2)) := by
      have : Module.Finite ℤ (F.homology R q : ModZ) := ih q (by omega)
      exact finiteModule_of_iso (rowH q (i+2)) (coefficients B hB _ (i+1))
    have fg := edge P n (finiteModule_of_iso (zerothRow_homology p n) (hE n)) (positiveRows_zero p) incoming
    exact finiteModule_of_iso ((rowH n 0) ≪≫ asIso (B.homology₀ε (F.homology R n))).symm fg

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SerreFiniteType
