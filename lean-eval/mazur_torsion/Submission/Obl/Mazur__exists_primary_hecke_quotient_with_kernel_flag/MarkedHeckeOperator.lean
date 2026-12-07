import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TraitJacobian
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DiskSpecialization
import Submission.Obl.Mazur__prime_level_chart_albanese.Descent
import Submission.Lib.AbelianHomExtension
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedHeckeOperator
open CategoryTheory AlgebraicGeometry Limits MonObj PowerSeries
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.HeckeCuspDisk Submission.Lib.PrimeModularPolynomial
open PointTransport
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Two maps representing the same pointed Albanese determine a marked group isomorphism.
The argument is the universal isomorphism from o087/x0169, GenericHeckeModel. -/
private theorem universal_iso {S : Scheme} {X : Over S} {c : Over.mk (𝟙 S) ⟶ X}
    {J B : AbelianScheme S} {a : X ⟶ J.group.X} {b : X ⟶ B.group.X}
    (h : IsAlbanese c J a) (h' : IsAlbanese c B b) :
    ∃ e : J.group ≅ B.group, a ≫ e.hom.hom.hom = b := by
  obtain ⟨f, ⟨hf, ha⟩, -⟩ := h.2 B b h'.1
  obtain ⟨g, ⟨hg, hb⟩, -⟩ := h'.2 J a h.1
  have hfg : f ≫ g = 𝟙 _ := (h.2 J a h.1).unique
    ⟨inferInstance, (Category.assoc ..).symm.trans ((congrArg (· ≫ g) ha).trans hb)⟩
    ⟨inferInstance, Category.comp_id _⟩
  have hgf : g ≫ f = 𝟙 _ := (h'.2 B b h'.1).unique
    ⟨inferInstance, (Category.assoc ..).symm.trans ((congrArg (· ≫ f) hb).trans ha)⟩
    ⟨inferInstance, Category.comp_id _⟩
  exact ⟨⟨Grp.homMk f, Grp.homMk g, Grp.hom_ext _ _ hfg, Grp.hom_ext _ _ hgf⟩, ha⟩
variable {p : ℕ} (M : Model p)
variable {R : Type} [CommRing R] [Algebra R ℚ]
abbrev generic := sp (algebraMap R ℚ)
abbrev complexMap := (algebraMap ℚ ℂ).comp (algebraMap R ℚ)
variable {X : Over (Spec (.of R))}
variable (j : chartQ p ⟶ (Over.pullback (generic (R := R))).obj X)
variable (disk : testScheme (C (R := R)) ⟶ X)
/-- The rational chart and integral model give the same formal point at the cusp. -/
def Matches : Prop :=
  (arcQ p 1 1 ≫ j).left ≫ pullback.fst X.hom generic =
    (DiskSpecialization.arc complexMap 1 one_ne_zero 1 ≫ disk).left
theorem match_branch (h : Matches j disk) (k : ℕ+) (z : ℂ) :
    (arcQ p k z ≫ j).left ≫ pullback.fst X.hom generic =
      (DiskSpecialization.arc complexMap k k.pos.ne' z ≫ disk).left := by
  have he := congrArg ((reparametrize k z).left ≫ ·) h
  have hq : reparametrize k z ≫ arcQ p 1 1 = arcQ p k z := by
    simpa only [_root_.mul_one, PNat.val_ofNat, pow_one, _root_.one_mul] using reparametrize_arcQ p k 1 z 1
  have hi : (reparametrize k z).left ≫ (DiskSpecialization.arc (complexMap (R := R)) 1 one_ne_zero 1).left =
      (DiskSpecialization.arc (complexMap (R := R)) k k.pos.ne' z).left := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    change (branch (RingHom.id ℂ) k k.pos.ne' z).comp (branch complexMap 1 one_ne_zero 1) =
      branch complexMap k k.pos.ne' z
    simpa only [_root_.mul_one, PNat.val_ofNat, pow_one, _root_.one_mul] using
      branch_comp_substitution (complexMap (R := R)) k 1 z 1
  change (reparametrize k z).left ≫ ((arcQ p 1 1 ≫ j).left ≫ _) =
    (reparametrize k z).left ≫ (_ ≫ disk.left) at he
  rw [Over.comp_left, ← Category.assoc, ← Category.assoc, ← Over.comp_left, hq,
    ← Category.assoc, hi] at he
  exact he
/-- Transport the complex prime trace to the disk of an integral Jacobian. -/
theorem complex_trace {r : ℕ} [Fact r.Prime] (hp : p.Prime) (hrp : r ≠ p)
    {J : AbelianScheme (Spec (.of R))} (a : X ⟶ J.group.X)
    (e : (baseChange generic J).group ≅ M.J.group)
    (ha : (j ≫ (Over.pullback generic).map a) ≫ e.hom.hom.hom = M.abel)
    (T : J.group ⟶ J.group) (q : M.J.group ⟶ M.J.group)
    (hT : (Over.pullback generic).mapGrp.map T = e.hom ≫ q ≫ e.inv)
    (hq : IsHeckeTrace M.abel r Fact.out q) (hd : Matches j disk) :
    letI := J.commutative
    DiskSpecialization.arc complexMap r (NeZero.ne r) 1 ≫ (disk ≫ a) ≫ T.hom.hom =
      (∏ t : ZMod r, DiskSpecialization.arc complexMap 1 one_ne_zero (zetaM r ^ t.val) ≫ disk ≫ a) *
        (DiskSpecialization.arc complexMap (r^2) (pow_ne_zero _ (NeZero.ne r)) 1 ≫ disk ≫ a) := by
  classical
  let := J.commutative
  let := M.J.commutative
  let project := projectedGroup (generic (R := R)) complexDiskQ.hom (DiskSpecialization.disk (complexMap (R := R))).hom
    (sp_comp ..) J.group.X
  let transfer := project.toMonoidHom.comp (IsMonHom.monoidHom e.inv.hom.hom _)
  have hab : M.abel ≫ e.inv.hom.hom = j ≫ (Over.pullback generic).map a := by
    rw [← ha]
    change (_ ≫ (Grp.forget _).map e.hom) ≫ (Grp.forget _).map e.inv = _
    rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id]
    exact Category.comp_id _
  have eval_a (k : ℕ+) (z : ℂ) : transfer (arcQ p k z ≫ M.abel) =
      DiskSpecialization.arc complexMap k k.pos.ne' z ≫ disk ≫ a := by
    apply Over.OverMorphism.ext
    change (((arcQ p k z ≫ M.abel) ≫ e.inv.hom.hom).left ≫ pullback.fst J.group.X.hom generic) = _
    rw [Category.assoc,hab,← Category.assoc (arcQ p k z)]
    have hp' : ((Over.pullback generic).map a).left ≫ pullback.fst J.group.X.hom generic =
      pullback.fst X.hom generic ≫ a.left := pullback.lift_fst ..
    rw [Over.comp_left, Category.assoc, hp', ← Category.assoc, match_branch j disk hd]
    exact Category.assoc ..
  have he : q ≫ e.inv = e.inv ≫ (Over.pullback generic).mapGrp.map T := by simp [hT]
  have eval_T (x : complexDiskQ ⟶ M.J.group.X) :
      transfer (x ≫ q.hom.hom) = transfer x ≫ T.hom.hom := by
    have H := congrArg (fun f ↦ (Grp.forget _).map f) he
    apply Over.OverMorphism.ext
    change (((x ≫ q.hom.hom) ≫ e.inv.hom.hom).left ≫ pullback.fst _ _) = _
    rw [Category.assoc, show q.hom.hom ≫ e.inv.hom.hom =
        e.inv.hom.hom ≫ (Over.pullback generic).map T.hom.hom from H, ← Category.assoc,
      Over.comp_left, Category.assoc, show ((Over.pullback generic).map T.hom.hom).left ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ T.hom.hom.left from pullback.lift_fst ..]
    exact (Category.assoc ..).symm
  have trace := hq.trans (Submission.Lib.HeckePrimeIndex.prod_prime_index p r hp
    (fun n hn z ↦ arcQ p ⟨n,Nat.pos_of_ne_zero hn⟩ z ≫ M.abel))
  simp only [ite_eq_right hrp] at trace
  have H := congrArg transfer trace
  rw [← Category.assoc, eval_T, map_mul, map_prod] at H
  rw [show genericArc (sourceArc p r (Fact.out : r.Prime).pos) = arcQ p ⟨r,(Fact.out : r.Prime).pos⟩ 1 from rfl, eval_a] at H
  simp only [eval_a, Category.assoc] at H
  simp only [Category.assoc]
  exact H
section SmoothModel
variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [IsFractionRing R ℚ]
    [PerfectField (IsLocalRing.ResidueField R)] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyIntegral X.hom] [IsOpenImmersion j.left]
theorem marked_abel (x : Over.mk (𝟙 _) ⟶ X)
    (hx : infinityQ p ≫ j = pullSection generic x) :
    ∃ (J : AbelianScheme (Spec (.of R))) (a : X ⟶ J.group.X)
      (e : (baseChange generic J).group ≅ M.J.group),
      (j ≫ (Over.pullback generic).map a) ≫ e.hom.hom.hom = M.abel ∧
      ∃ n, ∀ {S : Scheme} (i : S ⟶ Spec (.of R)),
        Surjective (Submission.Lib.AbelSum.sumMap (baseChange i J) ((Over.pullback i).map a) n).left := by
  let Y := (Over.pullback generic).obj X
  have : SmoothOfRelativeDimension 1 Y.hom := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd X.hom generic))
  have : GeometricallyIntegral Y.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom generic))
  have : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have : Nonempty (chartQ p).left := ⟨(infinityQ p).left (IsLocalRing.closedPoint ℚ)⟩
  have : IsDominant j.left := ⟨(IsOpenImmersion.isOpen_range j.left).dense (Set.range_nonempty _)⟩
  obtain ⟨J,a,H,hn⟩ := TraitJacobian.integral_abel x
  rw [← hx] at H
  have U := Mazur__prime_level_chart_albanese.isAlbanese_of_restriction (infinityQ p) j H (fun B ↦ by
    have := B.proper
    exact Submission.Lib.SmoothCurveExtension.restrict_bijective_of_valuationRing j
      (fun u _ ↦ Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve Y.hom u))
  obtain ⟨e,he⟩ := universal_iso U M.universal
  exact ⟨J,a,e,he,hn⟩
end SmoothModel
variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R ℚ]
theorem extend_prime {r : ℕ} [Fact r.Prime] (J : AbelianScheme (Spec (.of R)))
    (e : (baseChange generic J).group ≅ M.J.group) :
    ∃ (T : J.group ⟶ J.group) (q : M.J.group ⟶ M.J.group),
      (Over.pullback generic).mapGrp.map T = e.hom ≫ q ≫ e.inv ∧
      M.action (M.op r) = onPoints q ∧ IsHeckeTrace M.abel r Fact.out q := by
  obtain ⟨q,hq,ht⟩ := M.primeAction r Fact.out
  let t := e.hom ≫ q ≫ e.inv
  have : IsMonHom t.hom.hom := t.hom.isMonHom_hom
  obtain ⟨u,hu,he⟩ := Submission.Lib.AbelianHomExtension.extend_abelian_hom_over_dvr R ℚ J J t.hom.hom
  exact ⟨Grp.homMk u,q,Grp.hom_ext _ _ he,hq,ht⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedHeckeOperator
