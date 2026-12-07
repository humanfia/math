import Mathlib
import Submission.Lib.SimplicialConnectedCover
import Submission.Lib.SimplicialSectionHomology
import Submission.Obl.Serre__finiteStrictFiberHomologyStep.Coefficients
import Submission.Obl.Serre__finiteStrictFiberHomologyStep.Rows
import Submission.Obl.Serre__finiteStrictFiberHomologyStep.LocalSystem
import Submission.Obl.Serre__finiteStrictFiberHomologyStep.DimensionShifting
/-! For the bisimplicial set of sections over base simplices, vertical homology
gives the homology of the fiber as a constant coefficient system. Horizontally,
each positive normalized row is acyclic and the zeroth row computes the total
space. The exact sequences of vertical cycles and boundaries then give the edge
finiteness bound. -/

set_option linter.unusedVariables false

open CategoryTheory SSet
open Submission.Lib.SimplicialSections Submission.Lib.SimplicialSectionHomology

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep

private theorem finiteOfIso {M N : ModZ} (e : M ≅ N) (h : Finite N) : Finite M :=
  Finite.of_injective e.hom ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)

/-- Finitely generated fiber homology gives finite coefficient homology in every incoming degree. -/
private theorem finiteIncoming (B F : SSet.{0}) [F.IsConnected] (n q : ℕ) (hq : q < n)
    (hf : ∀ i : ℕ, 0 < i → i < n → Finite (moduleHomology F (ModuleCat.of ℤ ℤ) i))
    (hb : ∀ i : ℕ, 0 < i → i ≤ n + 1 → Finite (moduleHomology B (ModuleCat.of ℤ ℤ) i)) :
    Finite (moduleHomology B (moduleHomology F (ModuleCat.of ℤ ℤ) q) (n - q + 1)) := by
  let R : ModZ := ModuleCat.of ℤ ℤ
  have : Module.Finite ℤ (moduleHomology F R q) := by
    cases q with
    | zero =>
      let e := asIso (F.homology₀ε R)
      exact Module.Finite.of_surjective e.inv.hom ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)
    | succ i =>
      have : Finite (moduleHomology F R (i + 1)) := hf _ (Nat.succ_pos _) hq
      infer_instance
  have : Finite (moduleHomology B R (n - q)) := hb (n - q) (by omega) (by omega)
  have : Finite (moduleHomology B R (n - q + 1)) := hb (n - q + 1) (by omega) (by omega)
  exact finite_homology_coefficients B (moduleHomology F R q) (n - q)

end Submission.Obl.Serre__finiteStrictFiberHomologyStep

open Submission.Obl.Serre__finiteStrictFiberHomologyStep in
theorem Submission.Serre.finiteStrictFiberHomologyStep : ∀ (E B : SSet.{0}) (p : E ⟶ B) (b : B.obj (Opposite.op (SimplexCategory.mk 0))) (F : E.Subcomplex) (n : ℕ), 5 ≤ n → n ≤ 6 → SSet.KanComplex B → B.IsConnected → Subsingleton (Submission.Lib.SimplicialConnectedCover.pointedClasses b 1) → SSet.modelCategoryQuillen.J.rlp p → (SSet.Subcomplex.ofSimplex b).preimage p = F → F.toSSet.IsConnected → (∀ q : ℕ, 0 < q → q < n → Finite ((F.toSSet.chainComplex (ModuleCat.of ℤ ℤ)).homology q)) → (∀ r : ℕ, 0 < r → r ≤ n + 1 → Finite ((B.chainComplex (ModuleCat.of ℤ ℤ)).homology r)) → Finite ((E.chainComplex (ModuleCat.of ℤ ℤ)).homology n) → Finite ((F.toSSet.chainComplex (ModuleCat.of ℤ ℤ)).homology n) := by
  intro E B p b F n _ _ hKan hB hπ hp hF hConn hlower hbase htotal
  subst F
  let F := strictFiber p b
  let R : ModZ := ModuleCat.of ℤ ℤ
  let P := verticalComplex p
  have rowIso (q : ℕ) : Nonempty (P.homology q ≅ freeChains B (F.homology R q)) := by
    let H := SSet.homologyFunctor R q
    let D := sectionDiagram p ⋙ H
    let e := CoefficientSystem.constantSimplexSystemOp D
      (fun f ↦ sectionHomology_local p hp R q f) b
    let v := H.mapIso (sectionAtVertexIso p b).symm
    exact ⟨verticalHomologyOfTrivialization p q _
      (e.symm ≪≫ (Functor.const B.Elements).mapIso v)⟩
  have hrow (q j : ℕ) : horizontalHomology (P.homology q) j ≅ B.homology (F.homology R q) j :=
    HomologicalComplex.homologyMapIso
      ((AlgebraicTopology.alternatingFaceMapComplex _).mapIso (rowIso q).some) j
  have hedge := finiteEdge P n (finiteOfIso (zerothRow_homology p n) htotal)
    (positiveRows_zero p) (fun q i hi ↦ by
      have hq : q < n := by omega
      rw [show i + 2 = n - q + 1 by omega]
      exact finiteOfIso (hrow q _) (finiteIncoming B F n q hq hlower hbase))
  exact finiteOfIso ((hrow n 0) ≪≫ asIso (B.homology₀ε (F.homology R n))).symm hedge
