import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.FamilyCoordinates
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open NodalPicard LevelCrossings PicardExcision
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
private theorem scalar_range {S T : Scheme} (i : T ⟶ S) {B X : Over S} (j : B ⟶ X) {Y : Scheme}
    (e : Y ≅ ((Over.pullback i).obj B).left) (U : X.left.Opens) (h : Set.range j.left = U) :
    Set.range (e.hom ≫ ((Over.pullback i).map j).left) = (pullback.fst X.hom i) ⁻¹' (U : Set X.left) :=
  (e.hom.surjective.range_comp _).trans ((cartesian_range (Submission.Lib.GroupHomExtension.base_change_square i j).flip).trans
    (congrArg (fun V ↦ pullback.fst X.hom i ⁻¹' V) h))
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    (A : Type) [CommRing A] [Algebra k A]
    {P : k[X]} (hP : P.Separable) (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p P)
abbrev familyBranch (b : projectiveLine k ⟶ fiber p k) := ((Over.pullback (Spec.algebraMap k A)).map b).left
/-- The actual marked immersion of the affine nodal curve into the complete
curve, after extending scalars to A. -/
def familyNodeChart : Spec (.of (scalarNodeRing A p P)) ⟶
    ((Over.pullback (Spec.algebraMap k A)).obj (fiber p k)).left :=
  (presentedChartIso A p P hP e).hom ≫ ((Over.pullback (Spec.algebraMap k A)).map (specialMark ℤ k (inclusion p 0))).left
def familyBranchClasses (b : Bool → (projectiveLine k ⟶ fiber p k)) :=
  relative (fun s ↦ familyBranch p k A (b s))
set_option maxHeartbeats 900000 in
/-- Restriction to the actual affine chart identifies complete-branch-trivial
line classes with invertible modules that the nodal normalization trivializes. -/
def familyNodePicard [_root_.IsReduced A] (b : Bool → (projectiveLine k ⟶ fiber p k))
    [∀ s, IsClosedImmersion (b s).left]
    (hw : ∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0))
    (hpre : ∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (b s).left) :
    familyBranchClasses p k A b ≃* CommRing.relPic (scalarNodeRing A p P) (A[X]×A[X]) := by
  let i := Spec.algebraMap k A
  let F := Over.pullback i
  let b' := fun s ↦ familyBranch p k A (b s)
  let u := pullback.fst (fiber p k).hom i
  let q := pullback.fst (projectiveLine k).hom i
  let U := u ⁻¹ᵁ chartOpen p k 0
  let j := familyNodeChart p k A hP e
  let a := (scalarLineIso k A).hom.left ≫ (F.map (lineInclusion k)).left
  let m (s : Bool) := Spec.map (CommRingCat.ofHom (branchProjection (leftEvaluation A p P) (rightEvaluation A P) s))
  let n := specialMark ℤ k (inclusion p 0)
  have := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p 0)
  have hn : IsOpenImmersion n.left := inferInstanceAs
    (IsOpenImmersion ((affineFiberIso ℤ k (chartOrder p 0)).inv.left ≫ (chartMorphism p k 0).left))
  have hn' := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) i n hn
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion ((presentedChartIso A p P hP e).hom ≫ (F.map n).left))
  have : IsOpenImmersion (F.map (lineInclusion k)).left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) i _ (openImmersion_affineChart k)
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion ((scalarLineIso k A).hom.left ≫ (F.map (lineInclusion k)).left))
  have hj : Set.range j = u ⁻¹' (chartOpen p k 0 : Set (fiber p k).left) := scalar_range i n (presentedChartIso A p P hP e) _ (Set.ext (chartIn_range p k 0))
  have hA (s : Bool) : Set.range a = (b' s ⁻¹ᵁ U : Set _) := by
    have H := (Submission.Lib.GroupHomExtension.base_change_square i (b s)).flip
    have eq : q ⁻¹ᵁ (b s).left ⁻¹ᵁ chartOpen p k 0 = b' s ⁻¹ᵁ U :=
      congrArg (fun v : _ ⟶ (fiber p k).left ↦ v ⁻¹ᵁ chartOpen p k 0) H.w
    rw [← eq]
    exact scalar_range i (lineInclusion k) ((Over.forget _).mapIso (scalarLineIso k A)) _ (Set.ext fun x ↦ (hpre s x).symm)
  have fac (s : Bool) : a ≫ b' s = m s ≫ j := by
    have h := congrArg (fun v ↦ (F.map v).left) (hw s)
    simp only [Functor.map_comp,Over.comp_left] at h
    have sq := projected_square A p P hP e s
    change ( _ ≫ (F.map (lineInclusion k)).left) ≫ (F.map (b s)).left =
      m s ≫ (presentedChartIso A p P hP e).hom ≫ (F.map n).left
    rw [Category.assoc,h,← Category.assoc]
    exact (sq =≫ (F.map n).left).trans (Category.assoc _ _ _)
  exact (modular_family_excision p k A b hpre cover).trans
    ((markedRestriction b' m U j hj (fun _ ↦ a) hA fac).trans (projectedPicard _ _))
/-- The common normalization label gives a split torus chart for complete
families, over every reduced k-algebra A. -/
def familyTorus [_root_.IsReduced A] (b : Bool → (projectiveLine k ⟶ fiber p k))
    [∀ s, IsClosedImmersion (b s).left]
    (hw : ∀ s, lineInclusion k ≫ b s = chartComponents p 0 e s ≫ specialMark ℤ k (inclusion p 0))
    (hpre : ∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (cover : ∀ x : (fiber p k).left, ∃ s, x ∈ Set.range (b s).left) (o : nodeSet P) :
    familyBranchClasses p k A b ≃* ({i : nodeSet P // i ≠ o} → Aˣ) :=
  (familyNodePicard p k A hP e b hw hpre cover).trans (reducedGluingTorus _ _
    (nodeEvaluation_surjective (A := A) (fun i : nodeSet P ↦ i.val^p) ((frobenius_inj k p).comp Subtype.val_injective))
    (nodeEvaluation_surjective (A := A) (fun i : nodeSet P ↦ i.val) Subtype.val_injective) o)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
