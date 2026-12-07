import Submission.Obl.Mazur__prime_level_jacobian_neron_model.TraitPicard
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.RationalCondition
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.LineGenerator
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.JacobianPoints
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.ModularIndex
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite IsLocalRing
open Submission.Lib.CurvePicard
open Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open SemistablePicard NodalPicardFunctor BranchDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open LevelCrossings IntegralCusps MonObj
open scoped CategoryTheory.Obj
/-- A geometric projective line has torsion-free Picard group. -/
theorem projectiveLine_torsion_trivial (k : Type) [Field k] [IsAlgClosed k]
    (L : Picard.Group (projectiveLine k).left) (hL : IsOfFinOrder L) : L = 1 := by
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : SmoothOfRelativeDimension 1 (projectiveLine k).hom := projective_line_smooth k
  have := SmoothOfRelativeDimension.smooth 1 (projectiveLine k).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  have : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := {}
  let δ := lineDegree (dvr_curve_point (projectiveLine k).hom) (projectiveLinePencil k)
  have h₁ : δ (infinityClass k) = Multiplicative.ofAdd 1 := by
    change (lineDegree (dvr_curve_point (projectiveLine k).hom) (projectiveLinePencil k)
      (CurveDivisors.lineClass _ (.ofAdd (Finsupp.single (infinityDivisor k) 1)))).toAdd = 1
    rw [degree_lineClass]
    simp [Submission.Lib.AbelFiberDegree.OrderedDivisor.degree]
  obtain ⟨d,rfl⟩ := infinity_generates k L
  obtain ⟨m,hm,he⟩ := hL.exists_pow_eq_one
  have eq := congrArg (fun b ↦ (δ b).toAdd) he
  change (δ ((infinityClass k ^ d) ^ m)).toAdd = (δ 1).toAdd at eq
  rw [map_pow, map_zpow, h₁, δ.map_one] at eq
  change m • (d • (1 : ℤ)) = 0 at eq
  simp [hm.ne'] at eq
  have hd : d = 0 := eq
  rw [hd,zpow_zero]
variable (p : ℕ) [Fact p.Prime]
local notation "R" => wittRing p
local notation "K" => FractionRing (wittRing p)
/-- Torsion geometric classes satisfy each closed Witt fiber condition, since
their pullbacks to the projective lines have finite order. -/
theorem torsion_mem_witt_closed {k : Type} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ Spec (.of R))
    (v : Over.mk t ⟶ Over.mk (closedMap p)) (a : Picard.Group (wittCurve p ⊗ Over.mk t).left)
    (h : IsOfFinOrder a) : a ∈ wittCondition p k t := by
  obtain ⟨φ,_⟩ := Spec.map_surjective v.left
  have : CharP (closedField p) p := closedCharP p
  have : CharP k p := charP_of_injective_ringHom (f := φ.hom) φ.hom.injective p
  rw [wittCondition_closed, mem_balanced]
  intro g
  apply projectiveLine_torsion_trivial
  obtain ⟨m,hm,he⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow,he,map_one]⟩
/-- A bounded ordinary Picard lift with torsion closed restriction controls
the generic-section quotient of the smooth balanced Picard representative. -/
theorem section_bound_of_picard_powers
    (G : Grp (Over (Spec (.of R)))) (e : yonedaGrp.obj G ≅ wittPicard p) (n : ℕ)
    (h : ∀ a : classes (sectionOver p R) (wittCondition p) (Over.mk (genericPointMap R K)),
      ∃ L : Picard.Group (wittCurve p).left,
        Picard.pull (pullback.fst (wittCurve p).hom (genericPointMap R K)) L = a.val ^ n ∧
        IsOfFinOrder (Picard.pull (pullback.fst (wittCurve p).hom (closedMap p)) L)) :
    ∀ x : Over.mk (genericPointMap R K) ⟶ G.X, ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ G.X,
      toUnit (Over.mk (genericPointMap R K)) ≫ b = x ^ n := by
  apply section_bound_of_represented e _ n
  intro a
  obtain ⟨L,hg,hs⟩ := h a
  have hf := ((mem_classes _ _ _).mp a.property).2
  obtain ⟨E,h₀,hE,he⟩ := rigidified_lift_of_torsion_specialization (sectionOver p R)
    (wittCondition p) L (a.val ^ n) hg (fun k _ _ t x ↦ by
      rw [map_pow]; exact Subgroup.pow_mem _ (hf k t x) n) hs (fun _ _ _ ↦ torsion_mem_witt_closed p)
  exact ⟨⟨E,(mem_classes _ _ _).mpr ⟨h₀,hE⟩⟩,Subtype.ext he⟩
open ModularAdicPicard
omit [Fact p.Prime] in
private theorem pull_change_on_fiber {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (L : Picard.Group (fiber p A).left) :
    Picard.pull (iterated p (Spec.map (CommRingCat.ofHom f))).hom.left (Picard.pull (change p f) L) =
      Picard.pull (pullback.fst (fiber p A).hom (Spec.map (CommRingCat.ofHom f))) L := by
  let t := Spec.map (CommRingCat.ofHom f)
  let E := (Over.forget _).mapIso (iterated p t)
  have eq : E.inv ≫ pullback.fst (fiber p A).hom t = change p f := pullback.lift_fst ..
  change Picard.pull E.hom (Picard.pull (change p f) L) = _
  exact (Picard.pull_comp_apply E.hom (change p f) L).symm.trans
    (congrArg (fun z ↦ Picard.pull z L) ((E.hom ≫= eq.symm).trans (E.hom_inv_id_assoc _)))
private def geometricResidue : closedField p ≃+* AlgebraicClosure (ZMod p) :=
  (Ideal.quotEquivOfEq (WittVector.irreducible p (k := AlgebraicClosure (ZMod p))).maximalIdeal_eq).trans
    WittVector.quotientPEquiv
private theorem torsion_of_balanced_residue (L : Picard.Group (wittCurve p).left)
    (h : Picard.pull (change p ((geometricResidue p).toRingHom.comp (residue R))) L ∈
      balanced (fiber p (AlgebraicClosure (ZMod p)))) :
    IsOfFinOrder (Picard.pull (pullback.fst (wittCurve p).hom (closedMap p)) L) := by
  let e := geometricResidue p
  let t := closedMap p
  let F := Picard.pull (iterated p t).hom.left
  let U := Picard.pull (change p e.symm.toRingHom)
  let z := Picard.pull (change p (e.toRingHom.comp (residue R))) L
  have cancel : change p e.symm.toRingHom ≫ change p (e.toRingHom.comp (residue R)) = change p (residue R) :=
    (change_comp ..).trans (congrArg (change p) (RingHom.ext fun a ↦ e.symm_apply_apply (residue R a)))
  have hu : U z = Picard.pull (change p (residue R)) L :=
    (Picard.pull_comp_apply _ _ L).symm.trans (congrArg (fun m ↦ Picard.pull m L) cancel)
  have eq := (congrArg F hu).trans (pull_change_on_fiber p (residue R) L)
  obtain ⟨m,hm,he⟩ := (balanced_special_torsion p _ h).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
  exact (congrArg (· ^ m) eq.symm).trans (((F.comp U).map_pow z m).symm.trans
    ((congrArg (F.comp U) he).trans (F.comp U).map_one))
private theorem cancel_picard_iso {X Y : Scheme} (e : X ≅ Y) (L : Picard.Group X) :
    Picard.pull e.hom (Picard.pull e.inv L) = L :=
  (Picard.pull_comp_apply _ _ L).symm.trans ((congrArg (fun m ↦ Picard.pull m L) e.hom_inv_id).trans
    (Picard.pull_id_apply L))
variable [CharZero (wittRing p)]
/-- On the Witt curve the unrestricted Cartier exponent times the cuspidal
exponent moves every generic balanced class into the integral Picard group. -/
theorem represented_witt_section_bound (G : Grp (Over (Spec (.of R)))) (e : yonedaGrp.obj G ≅ wittPicard p) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : Over.mk (genericPointMap R K) ⟶ G.X,
      ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ G.X, toUnit (Over.mk (genericPointMap R K)) ≫ b = x ^ n := by
  let C := wittCurve p
  let F := AlgebraicClosure K
  let genericRingMap := algebraMap R K
  let i := genericPointMap R K
  let u := algebraMap K F
  let j := Spec.map (CommRingCat.ofHom u)
  let t := j ≫ i
  let v := iterated p i
  let g := u.comp genericRingMap
  let s := (geometricResidue p).toRingHom.comp (residue R)
  have ht : t = Spec.map (CommRingCat.ofHom g) := (Spec.map_comp ..).symm
  obtain ⟨m,hm,lift⟩ := ThickNodes.witt_picard_bound p
  refine ⟨m*(p-1),Nat.mul_pos hm (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt),?_⟩
  apply section_bound_of_picard_powers p G e
  intro a
  let A := Picard.pull v.inv.left a.val
  obtain ⟨x,hx⟩ := lift A
  have raw : Picard.pull (pullback.fst C.hom i) x = a.val ^ m :=
    (pull_change_on_fiber p genericRingMap x).symm.trans ((congrArg (Picard.pull v.hom.left) hx).trans
      ((map_pow _ A m).trans (congrArg (· ^ m) (cancel_picard_iso ((Over.forget _).mapIso v) _))))
  let b : Over.mk t ⟶ Over.mk i := Over.homMk j
  let L := Picard.pull (pullback.fst C.hom t) x
  have hL : L ∈ wittCondition p F t := by
    have h := (mem_classes _ _ a.val).mp a.prop |>.2 F t b
    have eq : Picard.pull (C ◁ b).left (Picard.pull (pullback.fst C.hom i) x) = L :=
      (Picard.pull_comp_apply _ _ x).symm.trans (congrArg (fun z ↦ Picard.pull z x) (Over.whiskerLeft_left_fst b))
    rw [← eq,raw,map_pow]
    exact Subgroup.pow_mem _ h m
  let q := Spec.algebraMap ℚ F
  let z := iterated p q
  let w := iterated p t
  have deg := degree_of_geometric_class p F q _ (degree_of_witt_condition p q t L hL)
  have cancel : z.inv.left ≫ z.hom.left ≫ w.inv.left = w.inv.left := by
    rw [← Category.assoc, ← Over.comp_left, z.inv_hom_id, Over.id_left, Category.id_comp]
  have eqz := (Picard.pull_comp_apply z.inv.left (z.hom.left ≫ w.inv.left) L).symm.trans
    (congrArg (fun h ↦ Picard.pull h L) cancel)
  have fac : w.inv.left ≫ pullback.fst C.hom t = change p g := by
    change (iterated p t).inv.left ≫ pullback.fst (fiber p R).hom t = _
    rw [ht]
    exact pullback.lift_fst ..
  have eqw := (Picard.pull_comp_apply w.inv.left (pullback.fst C.hom t) x).symm.trans
    (congrArg (fun h ↦ Picard.pull h x) fac)
  have dx : modularDegree p F (Picard.pull (change p g) x) = 1 := eqz.trans eqw ▸ deg
  obtain ⟨Y,hY,hs⟩ := balanced_multiple p genericRingMap g s x dx
  refine ⟨Y,?_,torsion_of_balanced_residue p Y hs⟩
  have hpow := hY.trans ((congrArg (· ^ (p-1)) hx).trans (pow_mul A m (p-1)).symm)
  exact (pull_change_on_fiber p genericRingMap Y).symm.trans ((congrArg (Picard.pull v.hom.left) hpow).trans
    ((map_pow _ A _).trans (congrArg (· ^ (m*(p-1))) (cancel_picard_iso ((Over.forget _).mapIso v) _))))
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
