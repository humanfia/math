import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalBaseChange
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.GenericJacobian
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularBalance
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open NodalPicardFunctor PicardBaseChange
noncomputable section
variable (p : ℕ) [Fact p.Prime]
private theorem smoothQ : SmoothOfRelativeDimension 1 (fiber p ℚ).hom := by
  obtain ⟨d, hd, hs⟩ := dimension_away p
  exact hs ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
attribute [local instance] smoothQ integral_generic proper_fiber
private abbrev qMap := scalarMap ℤ ℚ
/-- The degree test transported to the fiber of the integral curve. -/
def rationalDegrees {k : Type} [Field k] [IsAlgClosed k] (u : Spec (.of k) ⟶ Spec (.of ℚ)) :
    Subgroup (Picard.Group (pullback (model p).hom (u ≫ qMap))) :=
  (degreeZeroClasses (fiber p ℚ) u).comap (Picard.pull (fiberIso qMap (model p) (Over.mk u)).hom)
/-- The geometric fiber condition before restricting the modular curve to the Witt trait. -/
def integralCondition : FiberCondition (model p) := by
  classical
  intro k _ _ t
  exact if h : ∃ u : Spec (.of k) ⟶ Spec (.of ℚ), u ≫ qMap = t then
    h.choose_spec ▸ rationalDegrees p h.choose
  else balanced ((Over.pullback t).obj (model p))
theorem rational_cond {k : Type} [Field k] [IsAlgClosed k] (u : Spec (.of k) ⟶ Spec (.of ℚ)) :
    integralCondition p k (u ≫ qMap) = rationalDegrees p u := by
  classical
  have h : ∃ v : Spec (.of k) ⟶ Spec (.of ℚ), v ≫ qMap = u ≫ qMap := ⟨u,rfl⟩
  rw [integralCondition, dite_eq_left h]
  have eq : h.choose = u := by
    obtain ⟨a, ha⟩ := Spec.map_surjective h.choose
    obtain ⟨b, hb⟩ := Spec.map_surjective u
    rw [← ha, ← hb]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim a.hom b.hom))
  suffices ∀ (v : Spec (.of k) ⟶ Spec (.of ℚ)) (_ : v = u) (w : v ≫ qMap = u ≫ qMap),
      (w ▸ rationalDegrees p v) = rationalDegrees p u from this _ eq _
  rintro _ rfl _
  rfl
private def rationalCondition : FiberCondition (fiber p ℚ) :=
  fun _ _ _ u ↦ degreeZeroClasses (fiber p ℚ) u
theorem rational_baseCondition :
    baseCondition qMap (integralCondition p) = rationalCondition p := by
  funext k _ _ u
  apply SetLike.ext
  intro L
  change Picard.pull _ L ∈ integralCondition p k (u ≫ qMap) ↔ _
  rw [rational_cond]
  change Picard.pull (fiberIso qMap (model p) (Over.mk u)).hom (Picard.pull _ L) ∈ degreeZeroClasses (fiber p ℚ) u ↔ _
  rw [← Picard.pull_comp_apply, Iso.hom_inv_id, Picard.pull_id_apply]
  rfl
abbrev wittCondition := baseCondition (scalarMap ℤ (wittRing p)) (integralCondition p)
abbrev wittPicard := functor (sectionOver p (wittRing p)) (wittCondition p)
theorem balanced_transport {k : Type} [Field k] {X Y : Over (Spec (.of k))} (e : X ≅ Y)
    (L : Picard.Group X.left) :
    Picard.pull e.inv.left L ∈ balanced Y ↔ L ∈ balanced X := by
  rw [mem_balanced, mem_balanced]
  constructor
  · intro h f
    have he := h (f ≫ e.hom)
    rwa [← Picard.pull_comp_apply, ← Over.comp_left, Category.assoc, e.hom_inv_id,
      Category.comp_id] at he
  · intro h f
    rw [← Picard.pull_comp_apply, ← Over.comp_left]
    exact h (f ≫ e.inv)
theorem baseCondition_closed (R : Type) [CommRing R] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (t : Spec (.of k) ⟶ Spec (.of R)) :
    baseCondition (scalarMap ℤ R) (integralCondition p) k t = balanced ((Over.pullback t).obj (fiber p R)) := by
  classical
  let w := scalarMap ℤ R
  have nh : ¬ ∃ u : Spec (.of k) ⟶ Spec (.of ℚ), u ≫ qMap = t ≫ w := by
    rintro ⟨u, _⟩
    obtain ⟨a, _⟩ := Spec.map_surjective u
    have hz : a.hom (p : ℚ) = a.hom 0 := by rw [map_natCast, CharP.cast_eq_zero, map_zero]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (a.hom.injective hz)
  let e : (Over.pullback t).obj (fiber p R) ≅ (Over.pullback (t ≫ w)).obj (model p) :=
    Over.isoMk (fiberIso w (model p) (Over.mk t)) (pullbackLeftPullbackSndIso_hom_snd ..)
  apply SetLike.ext
  intro L
  change Picard.pull (fiberIso w (model p) (Over.mk t)).inv L ∈ integralCondition p k (t ≫ w) ↔ _
  rw [integralCondition, dite_eq_right nh]
  exact balanced_transport e L
theorem wittCondition_closed {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (t : Spec (.of k) ⟶ Spec (.of (wittRing p))) :
    wittCondition p k t = balanced ((Over.pullback t).obj (wittCurve p)) :=
  baseCondition_closed p _ t
theorem closedCharP : CharP (closedField p) p := by
  let hπ := WittVector.irreducible p (k := AlgebraicClosure (ZMod p))
  let e : closedField p ≃+* AlgebraicClosure (ZMod p) :=
    (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  exact charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
theorem represented_separated (G : Grp (Over (Spec (.of (wittRing p)))))
    (e : yonedaGrp.obj G ≅ wittPicard p) : IsSeparated G.X.hom := by
  let := closedCharP p
  let := Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
  apply modular_separated_of_balanced p (wittCondition p) _ G e
  exact (wittCondition_closed p (closedMap p)).le
theorem represented_commutative (G : Grp (Over (Spec (.of (wittRing p)))))
    (e : yonedaGrp.obj G ≅ wittPicard p) : IsCommMonObj G.X := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro T
  let h : (T ⟶ G.X) ≃* classes (sectionOver p (wittRing p)) (wittCondition p) T :=
    (e.app (op T)).groupIsoToMulEquiv
  refine ⟨⟨fun a b ↦ h.injective ?_⟩⟩
  rw [map_mul, map_mul]
  exact mul_comm (h a) (h b)
def rationalFunctorIso :
    (Over.map qMap).op ⋙ functor (cusp p) (integralCondition p) ≅
      RelativePicard.functor (sectionOver p ℚ) := by
  refine baseFunctorIso qMap (cusp p) (integralCondition p) ≪≫ ?_
  rw [rational_baseCondition]
  exact smoothFunctorIso (sectionOver p ℚ)
section
variable {S R B : Scheme} (f : B ⟶ R) (g : R ⟶ S) (F : (Over S)ᵒᵖ ⥤ GrpCat.{0})
def restrictComp :
    (Over.map f).op ⋙ (Over.map g).op ⋙ F ≅ (Over.map (f ≫ g)).op ⋙ F :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    ((Functor.opComp _ _).symm ≪≫ NatIso.op (Over.mapComp f g)) F
end
variable [CharZero (wittRing p)]
local notation "K" => FractionRing (wittRing p)
/-- Restricting the integral Picard functor to the generic point gives the
group functor of the specified Jacobian with scalars extended to the Witt field. -/
def genericRepresentation (M : Model p) :
    (Over.map (Spec.algebraMap (wittRing p) K)).op ⋙ wittPicard p ≅
      yonedaGrp.obj ((genericFiber K).mapGrp.obj M.J.group) := by
  let w := scalarMap ℤ (wittRing p)
  let i := Spec.algebraMap (wittRing p) K
  let j := Spec.algebraMap ℚ K
  let F := functor (cusp p) (integralCondition p)
  have eq : i ≫ w = j ≫ qMap := over_int _ _
  exact Functor.isoWhiskerLeft _ (baseFunctorIso w (cusp p) (integralCondition p)).symm ≪≫
    restrictComp i w F ≪≫ eqToIso (congrArg (fun h ↦ (Over.map h).op ⋙ F) eq) ≪≫
    (restrictComp j qMap F).symm ≪≫ Functor.isoWhiskerLeft _
      (rationalFunctorIso p ≪≫ (modular_jacobian p M).some.symm) ≪≫
    (yonedaGroupPullbackIso j M.J.group).symm
def genericMark (M : Model p) (G : Grp (Over (Spec (.of (wittRing p)))))
    (e : yonedaGrp.obj G ≅ wittPicard p) :
    (genericFiber K).mapGrp.obj G ≅ (genericFiber K).mapGrp.obj M.J.group :=
  yonedaGrp.preimageIso (yonedaGroupPullbackIso _ G ≪≫
    Functor.isoWhiskerLeft _ e ≪≫ genericRepresentation p M)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
