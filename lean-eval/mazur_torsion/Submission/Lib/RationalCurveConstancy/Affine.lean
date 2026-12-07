-- Adapted from: here:o048
import Submission.Lib.RationalCurveConstancy.RationalJet
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Lib.RationalCurveConstancy
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open RationalJet IsLocalRing
open scoped Polynomial
universe u
noncomputable section
private abbrev sp {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :=
  Spec.map (CommRingCat.ofHom f)
private lemma sp_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) : sp g ≫ sp f = sp (g.comp f) := (Spec.map_comp ..).symm
private lemma sp_inj {R A : Type u} [CommRing R] [CommRing A] {f g : R →+* A} (h : sp f = sp g) :
    f = g := congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h)
private lemma reduction_surjective (R : Type u) [CommRing R] : Function.Surjective (sp (reduction R)) := by
  change Function.Surjective (PrimeSpectrum.comap (reduction R))
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _
    (show Function.Surjective (reduction R) from fun x => ⟨TrivSqZeroExt.inl x, rfl⟩),
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro z hz
  have hz' : z.fst = 0 := hz
  exact ⟨2, TrivSqZeroExt.ext (by simp [pow_two, hz']) (by simp [pow_two, hz'])⟩
variable (K : Type u) [Field K]
private lemma factor_ringHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (C : A →+* B) (hi : Function.Injective C) (t : R →+* B) (hr : ∀ x, t x ∈ C.range) :
    ∃ l : R →+* A, C.comp l = t := by
  let inv := (RingEquiv.ofLeftInverse (f := C) (Classical.choose_spec hi.hasLeftInverse)).symm
  let l := inv.toRingHom.comp (t.codRestrict C.range hr)
  exact ⟨l, RingHom.ext fun z => congrArg Subtype.val (inv.symm_apply_apply (t.codRestrict C.range hr z))⟩
/-- In an affine neighborhood of the identity, compare the coefficients of the two infinitesimal
points on the affine line and at infinity. Each polynomial coefficient vanishes at infinity. -/
private theorem trivial_jet_of_integral [DecidableEq (RatFunc K)] {Y : Scheme.{u}}
    (z : Spec (.of K) ⟶ Y) (v : Spec (.of (DualNumber K[X])) ⟶ Y)
    (w : Spec (.of (DualNumber (O K))) ⟶ Y) (baseO : K →+* O K)
    (hv : sp (reduction K[X]) ≫ v = sp Polynomial.C ≫ z)
    (hw : sp (reduction (O K)) ≫ w = sp baseO ≫ z)
    (hw' : sp (dualMap (residue (O K))) ≫ w = sp ((stationary _).comp ((residue _).comp baseO)) ≫ z)
    (hvw : sp (dualMap (inclPoly K)) ≫ v = sp (dualMap (O K).subtype) ≫ w) :
    v = sp ((stationary _).comp Polynomial.C) ≫ z := by
  let y := z (closedPoint K)
  obtain ⟨A, j, hj, hy⟩ : ∃ (A : CommRingCat.{u}) (j : Spec A ⟶ Y),
      IsOpenImmersion j ∧ y ∈ Set.range j := by
    exact ⟨_, Y.affineCover.f (Y.affineCover.idx y), Y.affineCover.map_prop _, Y.affineCover.covers y⟩
  have hzr : Set.range z ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (closedPoint K)]
    exact hy
  obtain ⟨c, hc⟩ : ∃ c, sp c ≫ j = z := ⟨(Spec.preimage (IsOpenImmersion.lift j z hzr)).hom, by
    exact (congrArg (· ≫ j) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac ..)⟩
  have coords {R : Type u} [CommRing R] (a : Spec (.of (DualNumber R)) ⟶ Y)
      (b : K →+* R) (h : sp (reduction R) ≫ a = sp b ≫ z) : ∃ l, sp l ≫ j = a := by
    have hr : Set.range a ⊆ Set.range j := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨u, rfl⟩ := reduction_surjective R u
      rw [← Scheme.Hom.comp_apply, h]
      exact hzr ⟨_, rfl⟩
    refine ⟨(Spec.preimage (IsOpenImmersion.lift j a hr)).hom, ?_⟩
    exact (congrArg (· ≫ j) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac ..)
  obtain ⟨l, hl⟩ := coords v Polynomial.C hv
  obtain ⟨r, hr⟩ := coords w baseO hw
  have compat {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
      {s : _ →+* R} {t : _ →+* A} {f : R →+* B} {g : A →+* B}
      (e : sp f ≫ sp s ≫ j = sp g ≫ sp t ≫ j) : f.comp s = g.comp t := by
    apply sp_inj
    apply (cancel_mono j).mp
    rw [← sp_comp, ← sp_comp, Category.assoc, Category.assoc]
    exact e
  have h₁ := compat (show sp (dualMap (inclPoly K)) ≫ sp l ≫ j =
    sp (dualMap (O K).subtype) ≫ sp r ≫ j by rw [hl, hr, hvw])
  have h₂ := compat (show sp (dualMap (residue (O K))) ≫ sp r ≫ j =
    sp ((stationary _).comp ((residue _).comp baseO)) ≫ sp c ≫ j by rw [hr, hc, hw'])
  have h₃ := compat (show sp (reduction K[X]) ≫ sp l ≫ j = sp Polynomial.C ≫ sp c ≫ j by rw [hl, hc, hv])
  have eq : l = ((stationary _).comp Polynomial.C).comp c := by
    apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · exact DFunLike.congr_fun h₃ x
    · exact polynomial_eq_zero_of_residue_eq_zero K (congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h₁ x))
        (congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h₂ x))
  rw [← hl, ← hc, ← Category.assoc, sp_comp, eq]
private abbrev Test {K R : Type u} [CommRing K] [CommRing R] (b : K →+* R) :
    Over (Spec (.of K)) := Over.mk (sp b)
private def along {K R T : Type u} [CommRing K] [CommRing R] [CommRing T]
    {b : K →+* R} {c : K →+* T} (f : R →+* T) (hf : f.comp b = c) : Test c ⟶ Test b :=
  Over.homMk (sp f) (by change sp f ≫ sp b = sp c; rw [sp_comp, hf])
private lemma along_sq {K R A B T : Type u}
    [CommRing K] [CommRing R] [CommRing A] [CommRing B] [CommRing T]
    {b : K →+* R} {c : K →+* A} {d : K →+* B} {e : K →+* T}
    {f : R →+* A} {g : R →+* B} {h : A →+* T} {k : B →+* T}
    {hf : f.comp b = c} {hg : g.comp b = d} {hh : h.comp c = e} {hk : k.comp d = e}
    (q : h.comp f = k.comp g) :
    along h hh ≫ along f hf = along k hk ≫ along g hg := by
  apply Over.OverMorphism.ext
  change sp h ≫ sp f = sp k ≫ sp g
  rw [sp_comp, sp_comp, q]
private lemma difference_natural {S : Scheme.{u}} {V W X Y G : Over S} [GrpObj G]
    (p : X ⟶ G) {i : V ⟶ W} {j : Y ⟶ X} {s t : W ⟶ X} {s' t' : V ⟶ Y}
    (hs : i ≫ s = s' ≫ j) (ht : i ≫ t = t' ≫ j) :
    i ≫ ((s ≫ p) / (t ≫ p)) = (s' ≫ j ≫ p) / (t' ≫ j ≫ p) := by
  rw [GrpObj.comp_div, ← Category.assoc i s, ← Category.assoc i t, hs, ht, Category.assoc,
    Category.assoc]
private lemma difference_trivial {K R T B : Type u}
    [CommRing K] [CommRing R] [CommRing T] [CommRing B]
    {b : K →+* R} {c : K →+* T} {a : K →+* B}
    {G : Over (Spec (.of K))} [GrpObj G] (p : Test b ⟶ G)
    {d e : R →+* T} {hd : d.comp b = c} {he : e.comp b = c}
    {f : T →+* B} {hf : f.comp c = a} (eq : f.comp d = f.comp e) :
    along f hf ≫ ((along d hd ≫ p) / (along e he ≫ p)) = 1 := by
  rw [GrpObj.comp_div, ← Category.assoc, ← Category.assoc (along f hf) (along e he),
    along_sq (hf := hd) (hg := he) (hh := hf) (hk := hf) eq, div_self']
private lemma jet_C (x : K) : jet K (RatFunc.C x) = stationary _ (RatFunc.C x) := by
  rw [← RatFunc.algebraMap_C, jet_poly]
  exact TrivSqZeroExt.ext rfl (by simp)
private def constantsAtInfinity [DecidableEq (RatFunc K)] : K →+* O K :=
  (RatFunc.C : K →+* RatFunc K).codRestrict (O K).toSubring fun k => by
    change RatFunc.inftyValuation K (RatFunc.C k) ≤ 1
    by_cases hk : k = 0
    · simp [hk]
    · rw [RatFunc.inftyValuation.C K hk]
private theorem extend_at_infinity [DecidableEq (RatFunc K)] (G : Over (Spec (.of K)))
    [IsProper G.hom] (p : Test (RatFunc.C : K →+* RatFunc K) ⟶ G) :
    ∃ o : Test (constantsAtInfinity K) ⟶ G, along (O K).subtype rfl ≫ o = p := by
  let square : ValuativeCommSq G.hom := {
    R := O K
    K := RatFunc K
    i₁ := p.left
    i₂ := sp (constantsAtInfinity K)
    commSq := ⟨p.w.trans (sp_comp (constantsAtInfinity K) (O K).subtype).symm⟩ }
  have hex : ValuativeCriterion.Existence G.hom := by
    have hp : IsProper G.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact (ValuativeCriterion.iff.mp hp.1.1.1).1
  have := hex square
  exact ⟨Over.homMk square.commSq.lift square.commSq.fac_right,
    Over.OverMorphism.ext square.commSq.fac_left⟩
private lemma dual_stationary {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) :
    (dualMap f).comp (stationary R) = (stationary T).comp f :=
  RingHom.ext fun _ => TrivSqZeroExt.ext rfl (map_zero f)
private lemma dual_stationary_base {K R T : Type u} [CommRing K] [CommRing R] [CommRing T]
    {b : K →+* R} {c : K →+* T} {f : R →+* T} (hf : f.comp b = c) :
    (dualMap f).comp ((stationary R).comp b) = (stationary T).comp c := by
  rw [← RingHom.comp_assoc, dual_stationary, RingHom.comp_assoc, hf]
private def velocity {R : Type u} [CommRing R] {b : K →+* R}
    {G : Over (Spec (.of K))} [GrpObj G] (p : Test b ⟶ G) (d : R →+* DualNumber R)
    (hd : d.comp b = (stationary R).comp b) : Test ((stationary R).comp b) ⟶ G :=
  (along d hd ≫ p) / (along (stationary R) rfl ≫ p)
private lemma velocity_natural {R T : Type u} [CommRing R] [CommRing T]
    {b : K →+* R} {c : K →+* T} {f : R →+* T} (hf : f.comp b = c)
    {G : Over (Spec (.of K))} [GrpObj G] (p : Test b ⟶ G)
    {d : R →+* DualNumber R} {e : T →+* DualNumber T}
    {hd : d.comp b = (stationary R).comp b} {he : e.comp c = (stationary T).comp c}
    (q : (dualMap f).comp d = e.comp f) :
    along (dualMap f) (dual_stationary_base hf) ≫ velocity K p d hd =
      velocity K (along f hf ≫ p) e he :=
  difference_natural p (along_sq q) (along_sq (dual_stationary f))
private lemma velocity_vanish {R B : Type u} [CommRing R] [CommRing B] {b : K →+* R}
    {G : Over (Spec (.of K))} [GrpObj G] (p : Test b ⟶ G)
    {d : R →+* DualNumber R} {hd : d.comp b = (stationary R).comp b} {m : DualNumber R →+* B}
    (hm : m.comp d = m.comp (stationary R)) :
    sp m ≫ (velocity K p d hd).left = sp (m.comp ((stationary R).comp b)) ≫ η[G].left :=
  congrArg (fun x : Test (m.comp ((stationary R).comp b)) ⟶ G => x.left)
    (difference_trivial p (hf := rfl) (hd := hd) (he := rfl) hm)
private lemma stationary_generic (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom]
    (p : Test (Polynomial.C : K →+* K[X]) ⟶ G) :
    sp (jet K) ≫ sp (inclPoly K) ≫ p.left = sp (stationary _) ≫ sp (inclPoly K) ≫ p.left := by
  classical
  let C := (RatFunc.C : K →+* RatFunc K)
  have hP : (inclPoly K).comp Polynomial.C = C := RingHom.ext RatFunc.algebraMap_C
  let pF := along (inclPoly K) hP ≫ p
  obtain ⟨pO, hpO⟩ := extend_at_infinity K G pF
  have bP : (polyJet K).comp Polynomial.C = (stationary _).comp Polynomial.C :=
    RingHom.ext fun x => TrivSqZeroExt.ext rfl Polynomial.derivative_C
  have bF : (jet K).comp C = (stationary _).comp C := RingHom.ext (jet_C K)
  have bO : (jetAtInfinity K).comp (constantsAtInfinity K) =
      (stationary _).comp (constantsAtInfinity K) := by
    apply RingHom.ext
    intro x
    apply dualMap_injective (O K).subtype Subtype.val_injective
    exact (dualMap_jetAtInfinity K _).trans ((jet_C K x).trans
      (DFunLike.congr_fun (dual_stationary (O K).subtype) (constantsAtInfinity K x)).symm)
  let v := velocity K p (polyJet K) bP
  let w := velocity K pO (jetAtInfinity K) bO
  let u := velocity K pF (jet K) bF
  have hv : along (dualMap (inclPoly K)) (dual_stationary_base hP) ≫ v = u :=
    velocity_natural K hP p (RingHom.ext fun x => (jet_poly K x).symm)
  have hw : along (dualMap (O K).subtype) (dual_stationary_base (b := constantsAtInfinity K)
      (c := C) rfl) ≫ w = u := by
    change _ = velocity K pF (jet K) bF
    rw [← hpO]
    exact velocity_natural K rfl pO (RingHom.ext (dualMap_jetAtInfinity K))
  have hvw := congrArg (fun x => Over.Hom.left x) (hv.trans hw.symm)
  have hredP : sp (reduction K[X]) ≫ v.left = sp Polynomial.C ≫ η[G].left :=
    velocity_vanish K p rfl
  have hredO : sp (reduction (O K)) ≫ w.left = sp (constantsAtInfinity K) ≫ η[G].left :=
    velocity_vanish K pO rfl
  let res := residue (O K)
  have hres : sp (dualMap res) ≫ w.left =
      sp ((stationary _).comp (res.comp (constantsAtInfinity K))) ≫ η[G].left := by
    rw [← dual_stationary_base (f := res) rfl]
    apply velocity_vanish
    exact RingHom.ext fun x => TrivSqZeroExt.ext rfl ((residue_snd_jetAtInfinity K x).trans
      (map_zero res).symm)
  have hv1 : v = 1 := Over.OverMorphism.ext <| trivial_jet_of_integral K η[G].left v.left w.left
    (constantsAtInfinity K) hredP hredO hres hvw
  have hu1 : u = 1 := by rw [← hv, hv1, MonObj.comp_one]
  exact congrArg (fun x => Over.Hom.left x) (div_eq_one.mp hu1)
/-- A point of a proper scheme over the fraction field of a Dedekind domain extends to
the spectrum of the domain. -/
theorem extend_dedekind_point (R F : Type u) [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {S : Scheme.{u}} [S.IsSeparated]
    (b : Spec (.of R) ⟶ S) (G : Over S) [IsProper G.hom] (p : Spec (.of F) ⟶ G.left)
    (hp : p ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ b) :
    ∃ t : Over.mk b ⟶ G, Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ t.left = p := by
  let X := Spec (.of R)
  let x := genericPoint X
  let : Algebra R X.functionField :=
    instAlgebraCarrierFunctionFieldSpec (.of R)
  have : IsFractionRing R X.functionField := functionField_isFractionRing_of_affine (.of R)
  let e : F ≃ₐ[R] X.functionField := IsLocalization.algEquiv (nonZeroDivisors R) F X.functionField
  let q := sp e.toRingHom ≫ p
  let i := sp (algebraMap R F)
  have hi : sp e.toRingHom ≫ i = X.fromSpecStalk x :=
    (sp_comp (algebraMap R F) e.toRingHom).trans <|
      (congrArg sp (RingHom.ext e.commutes)).trans (Spec.fromSpecStalk_eq' _ _).symm
  have hq : q ≫ G.hom = X.fromSpecStalk x ≫ b := by
    change (sp e.toRingHom ≫ p) ≫ G.hom = _
    rw [Category.assoc, hp, ← hi, Category.assoc]
  let m := Scheme.PartialMap.ofFromSpecStalk b G.hom q hq
  have hx : x ∈ m.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk ..
  have hval (y : X) (hy : y ∉ m.domain) : ValuationRing (X.presheaf.stalk y) := by
    have hy' : (y : PrimeSpectrum R).asIdeal ≠ ⊥ := by
      intro hy0
      have : y = x := by
        change y = genericPoint (Spec (.of R))
        rw [genericPoint_eq_bot_of_affine]
        exact PrimeSpectrum.ext hy0
      exact hy (this ▸ hx)
    have : (y : PrimeSpectrum R).asIdeal.IsPrime := (y : PrimeSpectrum R).isPrime
    let : Algebra R (X.presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
    have : IsLocalization.AtPrime (X.presheaf.stalk y) (y : PrimeSpectrum R).asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R y
    have : IsDiscreteValuationRing (X.presheaf.stalk y) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hy' _
    infer_instance
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := Submission.Lib.SmoothCurveExtension.extend_from_open b G.hom
    m.domain m.dense_domain hval m.hom (Scheme.PartialMap.ofFromSpecStalk_comp ..)
  refine ⟨Over.homMk t ht, ?_⟩
  have hqt : X.fromSpecStalk x ≫ t = q := by
    rw [← m.domain.fromSpecStalkOfMem_ι x hx, Category.assoc, ht']
    exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk b G.hom q hq
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toRingEquiv.toCommRingCatIso.isIso_hom
  apply (cancel_epi (sp e.toRingHom)).mp
  change sp e.toRingHom ≫ i ≫ t = q
  rw [← Category.assoc, hi, hqt]
private lemma stationary_point (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom]
    (p : Spec (.of (RatFunc K)) ⟶ G.left) (hp : p ≫ G.hom = sp RatFunc.C) :
    sp (jet K) ≫ p = sp (stationary _) ≫ p := by
  have hi : sp (inclPoly K) ≫ sp Polynomial.C = sp (RatFunc.C : K →+* RatFunc K) :=
    (sp_comp Polynomial.C (inclPoly K)).trans (congrArg sp (RingHom.ext RatFunc.algebraMap_C))
  obtain ⟨f,hf⟩ := extend_dedekind_point K[X] (RatFunc K) (sp Polynomial.C) G p (hp.trans hi.symm)
  rw [← hf]
  exact stationary_generic K G f
/-- The coordinate values of a rational point on a proper group scheme are constant.
In positive characteristic, descent along t ↦ t^p can be repeated at any nonconstant
coordinate. Its strictly decreasing degree forces constancy. -/
private lemma generic_section (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom]
    (p : Spec (.of (RatFunc K)) ⟶ G.left) (hp : p ≫ G.hom = sp RatFunc.C) :
    ∃ s : Spec (.of K) ⟶ G.left, sp RatFunc.C ≫ s = p := by
  let C := (RatFunc.C : K →+* RatFunc K)
  let y := p (closedPoint (RatFunc K))
  let A := G.left.presheaf.stalk y
  let j := G.left.fromSpecStalk y
  let t : A →+* RatFunc K := (Scheme.stalkClosedPointTo p).hom
  have ht : sp t ≫ j = p := Scheme.Spec_stalkClosedPointTo_fromSpecStalk p
  let P (r : A →+* RatFunc K) := (sp r ≫ j) ≫ G.hom = sp C
  have dt (r : A →+* RatFunc K) (hr : P r) (a : A) : (jet K (r a)).snd = 0 := by
    have h := stationary_point K G (sp r ≫ j) hr
    have e : (jet K).comp r = (stationary _).comp r := by
      apply sp_inj
      apply (cancel_mono j).mp
      rwa [← sp_comp, ← sp_comp, Category.assoc, Category.assoc]
    exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e a)
  have values (a : A) (r : A →+* RatFunc K) (hr : P r) : r a ∈ C.range := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
    · let φ := substitutePower K (ringChar K) hprime.pos
      have hC : φ.comp C = C := RingHom.ext (substitutePower_C K _ hprime.pos)
      generalize hd : height K (r a) = n
      induction n using Nat.strong_induction_on generalizing r with
      | ind n ih =>
        by_contra hnon
        have small (z : A) := smaller_preimage K _ hprime (dt r hr z)
        obtain ⟨r',er⟩ := factor_ringHom φ φ.injective r fun z =>
          ⟨(small z).choose, (small z).choose_spec.1⟩
        have hr' : P r' := by
          have : Epi (sp φ) := Flat.epi_of_flat_of_surjective _
          apply (cancel_epi (sp φ)).mp
          rw [← Category.assoc, ← Category.assoc, sp_comp, er, sp_comp, hC]
          exact hr
        obtain ⟨w,hw,hlt⟩ := small a
        have heq : r' a = w := φ.injective ((DFunLike.congr_fun er a).trans hw.symm)
        have hlt' : height K (r' a) < n := by rw [heq, ← hd]; exact hlt hnon
        obtain ⟨c,hc⟩ := ih _ hlt' r' hr' rfl
        exact hnon ⟨c, (DFunLike.congr_fun hC c).symm.trans
          ((congrArg φ hc).trans (DFunLike.congr_fun er a))⟩
    · have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hzero
      exact constant_of_snd_jet_eq_zero K (dt r hr a)
  have hPt : P t := by change (sp t ≫ j) ≫ G.hom = sp C; rw [ht]; exact hp
  obtain ⟨l, hl⟩ := factor_ringHom C C.injective t (fun z => values z t hPt)
  exact ⟨sp l ≫ j, by rw [← Category.assoc, sp_comp, hl, ht]⟩
/-- Every morphism from the affine line over a field to a proper group
scheme factors uniquely through a rational point. -/
theorem affineLine_constancy (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom]
    (f : Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) ⟶ G) :
    ∃! s : Over.mk (𝟙 (Spec (.of K))) ⟶ G, f = toUnit _ ≫ s := by
  let C := (RatFunc.C : K →+* RatFunc K)
  have hP : (inclPoly K).comp Polynomial.C = C := RingHom.ext RatFunc.algebraMap_C
  let i := along (inclPoly K) hP
  obtain ⟨s, hs⟩ := generic_section K G (sp (inclPoly K) ≫ f.left) (by
    rw [Category.assoc, f.w]
    exact (sp_comp Polynomial.C (inclPoly K)).trans (congrArg sp hP))
  have hsG : s ≫ G.hom = 𝟙 _ := by
    have : Epi (sp C) := Flat.epi_of_flat_of_surjective _
    apply (cancel_epi (sp C)).mp
    rw [← Category.assoc, hs, Category.assoc, f.w, Category.comp_id]
    exact (sp_comp Polynomial.C (inclPoly K)).trans (congrArg sp hP)
  let t : Over.mk (𝟙 _) ⟶ G := Over.homMk s hsG
  have : IsSchemeTheoreticallyDominant (sp (inclPoly K)) :=
    Submission.Lib.GroupHomExtension.generic_point_schematically_dense K[X] (RatFunc K)
  have : IsDominant i.left := inferInstanceAs (IsDominant (sp (inclPoly K)))
  have : IsReduced (Test (Polynomial.C : K →+* K[X])).left :=
    inferInstanceAs (IsReduced (Spec (.of K[X])))
  have feq : f = toUnit _ ≫ t := by
    apply Submission.Lib.SmoothCurveExtension.restrict_injective i
    apply Over.OverMorphism.ext
    change sp (inclPoly K) ≫ f.left = sp (inclPoly K) ≫ sp Polynomial.C ≫ s
    rw [← Category.assoc, sp_comp, hP]
    exact hs.symm
  refine ⟨t, feq, ?_⟩
  intro t' ht'
  let j : Over.mk (𝟙 (Spec (.of K))) ⟶ Test (Polynomial.C : K →+* K[X]) :=
    Over.homMk (sp (Polynomial.evalRingHom (0 : K))) (by
      rw [show (Test (Polynomial.C : K →+* K[X])).hom = sp Polynomial.C from rfl, sp_comp]
      exact (congrArg sp (show (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id _ from
        RingHom.ext fun _ => Polynomial.eval_C)).trans (Spec.map_id _))
  have hj : j ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  calc
    t' = j ≫ toUnit _ ≫ t' := by rw [← Category.assoc, hj, Category.id_comp]
    _ = j ≫ toUnit _ ≫ t := congrArg (j ≫ ·) (ht'.symm.trans feq)
    _ = t := by rw [← Category.assoc, hj, Category.id_comp]
end
end Submission.Lib.RationalCurveConstancy
