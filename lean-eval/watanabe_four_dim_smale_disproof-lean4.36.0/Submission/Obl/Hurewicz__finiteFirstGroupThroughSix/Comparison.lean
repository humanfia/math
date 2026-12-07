module

import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.HomotopyExtension
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourNormalization
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourChains
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexBoundary
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FiveChains
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SixChains
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Representatives

/-!
Normalize singular simplices coherently so that the boundary of each simplex
in the target degree maps to the basepoint. The class of each normalized simplex gives a linear map
from chains to the first possible nonzero homotopy group. The signed face
relation makes the map vanish on boundaries. To see that it surjects from
homology, subtract the constant simplex from a based simplex representing
the desired homotopy class.
-/

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

open Mathoverflow1973 FirstHurewicz SingularMayerVietoris
open SecondHurewicz.SimplyConnected HigherHurewicz.SimplexGeometry
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

private abbrev SimplexHomotopies (X : Type) [TopologicalSpace X] (n : ℕ) :=
  SingularSimplex X n → C(I × Simplex n, X)

/-- Coherence makes normalization into a relative homotopy on each based simplex. -/
private theorem normalization_preserves_class {n : ℕ} {x : X}
    {H : SimplexHomotopies X n} {K : SimplexHomotopies X (n + 1)}
    (hface : FaceCompatibleHomotopies n H K)
    (hconst : H (ContinuousMap.const _ x) = ContinuousMap.const _ x)
    (hzero : ∀ τ s, K τ (0, s) = τ s)
    (τ normalized : BasedSimplex (n + 1) x) (hend : normalized.val = timeSlice (K τ.val) 1) :
    basedSimplexClass normalized = basedSimplexClass τ := by
  have h : GenLoop.Homotopic (basedSimplexLoop τ) (basedSimplexLoop normalized) := by
    refine ⟨{
      toFun := fun z => K τ.val (z.1, simplexQuotient (n + 1) z.2)
      continuous_toFun := (K τ.val).continuous.comp
        (continuous_fst.prodMk ((simplexQuotient (n + 1)).continuous.comp continuous_snd))
      map_zero_left := fun u => hzero τ.val _
      map_one_left := fun u => DFunLike.congr_fun hend.symm _
      prop' := ?_ }⟩
    intro t u hu
    obtain ⟨i, r, hr⟩ := simplexBoundary_exists_face n
      ⟨simplexQuotient (n + 1) u, simplexQuotient_boundary u hu⟩
    have he : simplexFace n i r = simplexQuotient (n + 1) u := congrArg Subtype.val hr
    have hf := DFunLike.congr_fun (hface τ.val i) (t, r)
    change K τ.val (t, simplexFace n i r) = H (τ.val.comp (simplexFace n i)) (t, r) at hf
    rw [he, basedSimplex_face τ i, hconst] at hf
    exact hf.trans ((basedSimplexLoop τ).property u hu).symm
  exact congrArg Additive.ofMul (Quotient.sound h.symm)

/-- A chain functional that kills boundaries and recovers the class on based
simplices induces a surjection from integral singular homology. -/
private theorem finite_of_class_operator (n : ℕ) (x : X)
    (F : Chains X (n + 2) →ₗ[ℤ] Additive (HomotopyGroup.Pi (n + 2) X x))
    (hb : ∀ b, F (((singularComplex X).d (n + 3) (n + 2)).hom b) = 0)
    (hbased : ∀ τ : BasedSimplex (n + 2) x, F (simplexChain X (n + 2) τ.val) = basedSimplexClass τ)
    [Finite (SingularHomology X (n + 2))] : Finite (HomotopyGroup.Pi (n + 2) X x) := by
  let f := HigherHurewicz.singularHomologyDesc (n + 2) F hb
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨τ, hτ⟩ := basedSimplexClass_surjective (n + 1) x a
    let c := HigherHurewicz.correctedSimplexCycle (n + 1) x τ.val (basedSimplex_face τ)
    refine ⟨ModuleHomology.cycleClass (singularComplex X) (n + 2) c, ?_⟩
    let base : BasedSimplex (n + 2) x := ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩
    have hbase : F (HigherHurewicz.constantSimplexChain (n + 2) x) = 0 := hbased base
    dsimp only [f, c]
    rw [HigherHurewicz.singularHomologyDesc_cycleClass,
      HigherHurewicz.correctedSimplexCycle_val, map_sub, hbase, sub_zero, hbased, hτ]
  exact Finite.of_surjective f hs

private theorem finitePiFour [SimplyConnectedSpace X] (x : X)
    [Subsingleton (HomotopyGroup.Pi 2 X x)] [Subsingleton (HomotopyGroup.Pi 3 X x)]
    [Finite (SingularHomology X 4)] : Finite (HomotopyGroup.Pi 4 X x) := by
  apply finite_of_class_operator 2 x _ (FourthHurewicz.fourSimplexClassOperator_boundary x)
  intro τ
  rw [FourthHurewicz.fourSimplexClassOperator_simplex]
  exact normalization_preserves_class (FourthHurewicz.normalizationHomotopy_face x)
    (FourthHurewicz.normalizationThreeSimplexHomotopy_const x)
    (FourthHurewicz.normalizationFourSimplexHomotopy_zero x) τ _ rfl

private theorem finitePiFive [SimplyConnectedSpace X] (x : X)
    [Subsingleton (HomotopyGroup.Pi 2 X x)] [Subsingleton (HomotopyGroup.Pi 3 X x)]
    [Subsingleton (HomotopyGroup.Pi 4 X x)]
    [Finite (SingularHomology X 5)] : Finite (HomotopyGroup.Pi 5 X x) := by
  apply finite_of_class_operator 3 x _ (FifthHurewicz.fiveSimplexClassOperator_boundary x)
  intro τ
  rw [FifthHurewicz.fiveSimplexClassOperator_simplex]
  exact normalization_preserves_class (FifthHurewicz.normalizationHomotopy_face x)
    (FifthHurewicz.normalizationFourSimplexHomotopy_const x)
    (FifthHurewicz.normalizationFiveSimplexHomotopy_zero x) τ _ rfl

private theorem finitePiSix [SimplyConnectedSpace X] (x : X)
    [Subsingleton (HomotopyGroup.Pi 2 X x)] [Subsingleton (HomotopyGroup.Pi 3 X x)]
    [Subsingleton (HomotopyGroup.Pi 4 X x)] [Subsingleton (HomotopyGroup.Pi 5 X x)]
    [Finite (SingularHomology X 6)] : Finite (HomotopyGroup.Pi 6 X x) := by
  apply finite_of_class_operator 4 x _ (SixthHurewicz.sixSimplexClassOperator_boundary x)
  intro τ
  rw [SixthHurewicz.sixSimplexClassOperator_simplex]
  exact normalization_preserves_class (SixthHurewicz.normalizationHomotopy_face x)
    (SixthHurewicz.normalizationFiveSimplexHomotopy_const x)
    (SixthHurewicz.normalizationSixSimplexHomotopy_zero x) τ _ rfl

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
