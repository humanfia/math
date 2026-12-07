import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.PrimeCoefficients
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open AlgebraicGeometry CategoryTheory MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspVelocity
open Submission.Lib.HeckeCuspDisk Submission.Lib.CuspTangent Submission.Lib.HeckeChartTrace
open scoped PowerSeries
noncomputable section
private abbrev S := BaseRing⟦X⟧
private abbrev D := DualNumber S
private theorem velocity_reduces {p : ℕ} {J : AbelianScheme base} (f : chart p ⟶ J.group.X) :
    directionMap (C (R := BaseRing)) (0 : S →ₗ[S] S) ≫ velocityPoint f = 1 := by
  delta velocityPoint
  rw [GrpObj.comp_div, ← Category.assoc, ← Category.assoc]
  apply div_eq_one.mpr
  congr 1
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  refine RingHom.ext fun g => TrivSqZeroExt.ext ?_ ?_
  · exact (TrivSqZeroExt.fst_map _ _).trans (TrivSqZeroExt.fst_map _ _).symm
  · exact (TrivSqZeroExt.snd_map _ _).trans (TrivSqZeroExt.snd_map _ _).symm
private theorem velocity_spec {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) :
    Spec.map (CommRingCat.ofHom (velocityGerm a)) ≫ J.group.X.left.fromSpecStalk (origin J) =
      (velocityPoint a).left := by
  let : IsLocalRing D := {
    isUnit_or_isUnit_of_add_one := fun h =>
      (IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)).imp
        TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr }
  have spec {R : CommRingCat} [IsLocalRing R] {Y : Scheme} (f : Spec R ⟶ Y)
      {y : Y} (h : f (IsLocalRing.closedPoint R) = y) :
      Spec.map (CommRingCat.ofHom (h ▸ (Scheme.stalkClosedPointTo f).hom :
        Y.presheaf.stalk y →+* R)) ≫ Y.fromSpecStalk y = f := by
    subst y
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
  exact spec (velocityPoint a).left (velocity_center a)
private theorem first_prod {p : ℕ} {J : AbelianScheme base} {I : Type} [Fintype I]
    (f : I → (chart p ⟶ J.group.X)) (u : J.group.X.left.presheaf.stalk (origin J)) :
    letI := J.commutative
    coeff 1 (invariantExpansion (∏ i, f i) u) = ∑ i, coeff 1 (invariantExpansion (f i) u) := by
  let := J.commutative
  have hp : velocityPoint (∏ i, f i) = ∏ i, velocityPoint (f i) := by
    delta velocityPoint
    rw [comp_prod_points, comp_prod_points, ← Finset.prod_div_distrib]
  have h := snd_product (R := S) (C (R := BaseRing)) J.group.X (origin J) (fun i => velocityPoint (f i))
    (fun i => velocity_reduces (f i)) (fun i => velocityGerm (f i)) (fun i => velocity_spec (f i))
    (velocityGerm (∏ i, f i)) ((velocity_spec _).trans (congrArg (·.left) hp)) u
  simp only [invariantExpansion, coeff_succ_X_mul, coeff_map, h, map_sum]
private abbrev first {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (u : J.group.X.left.presheaf.stalk (origin J)) :=
  coeff 1 (invariantExpansion a u)
private def firstHom {p : ℕ} {J : AbelianScheme base}
    (u : J.group.X.left.presheaf.stalk (origin J)) :
    (chart p ⟶ J.group.X) →* Multiplicative (cuspResidueField p) where
  toFun f := Multiplicative.ofAdd (first f u)
  map_one' := by
    let := J.commutative
    change first 1 u = 0
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty] using
      first_prod (I := Fin 0) (fun _ => (1 : chart p ⟶ J.group.X)) u
  map_mul' f g := by
    let := J.commutative
    change first (f*g) u = first f u + first g u
    simpa only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using first_prod ![f,g] u
private theorem first_div_pow {p : ℕ} {J : AbelianScheme base} (f g : chart p ⟶ J.group.X)
    (l : ℕ) (u : J.group.X.left.presheaf.stalk (origin J)) :
    first (f/g^l) u = first f u - (l : cuspResidueField p) * first g u := by
  have h := congrArg Multiplicative.toAdd (map_div (firstHom u) f (g^l))
  rw [map_pow] at h
  change first (f/g^l) u = first f u - l • first g u at h
  simpa only [nsmul_eq_mul] using h
private theorem prime_endomorphism {p : ℕ} (hp : p.Prime) {J : AbelianScheme base}
    (a : chart p ⟶ J.group.X) (ha : IsAlbanese (infinity p) J a)
    (l : ℕ) (hl : l.Prime) (f : chart p ⟶ J.group.X) (h : TraceIdentity a f l hl.pos) :
    ∃ q : J.group.X ⟶ J.group.X, IsMonHom q ∧ ∀ m u,
      coeff m (invariantExpansion (a ≫ q) u) = coeff (l*m) (invariantExpansion a u) +
        if l ≠ p ∧ l ∣ m then (l : cuspResidueField p) * coeff (m/l) (invariantExpansion a u)
        else 0 := by
  obtain ⟨q, ⟨hq, he⟩, -⟩ := ha.2 J (centerAtInfinity f) (centerAtInfinity_pointed f)
  exact ⟨q, hq, fun m u => by rw [he, invariantExpansion_center]; exact prime_trace_coeff hp hl a f h m u⟩
/-- Prime geometric traces suffice for every positive index. At n=l*m,
compose with the operator for m and subtract l copies of the previously
constructed operator for m/l when the prime coefficient formula requires it. -/
theorem endomorphisms_of_prime_traces {p : ℕ} (hp : p.Prime) {J : AbelianScheme base}
    (a : chart p ⟶ J.group.X) (ha : IsAlbanese (infinity p) J a)
    (htrace : ∀ l (hl : l.Prime), ∃ f, TraceIdentity a f l hl.pos) (n : ℕ) (hn : 0 < n) :
    ∃ t : J.group.X ⟶ J.group.X, IsMonHom t ∧ ∀ u,
      coeff 1 (invariantExpansion (a ≫ t) u) = coeff n (invariantExpansion a u) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst n
      exact ⟨𝟙 _, inferInstance, fun u => by rw [Category.comp_id]⟩
    obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have hlt : m < l*m := by simpa only [_root_.one_mul] using Nat.mul_lt_mul_of_pos_right hl.one_lt hm
    obtain ⟨q, hq, hqm⟩ := ih m hlt hm
    obtain ⟨f,hf⟩ := htrace l hl
    obtain ⟨t, ht, htm⟩ := prime_endomorphism hp a ha l hl f hf
    have hcomp (u) : first ((a ≫ q) ≫ t) u = coeff m (invariantExpansion (a ≫ t) u) := by
      change coeff 1 (invariantExpansion ((a ≫ q) ≫ t) u) = _
      rw [invariantExpansion_comp, hqm, invariantExpansion_comp]
    by_cases hc : l ≠ p ∧ l ∣ m
    · have hd : 0 < m/l := Nat.div_pos (Nat.le_of_dvd hm hc.2) hl.pos
      obtain ⟨s, _, hsm⟩ := ih (m/l) ((Nat.div_le_self ..).trans_lt hlt) hd
      apply endomorphism_of_chart_coefficient a ha (l*m) (((a ≫ q) ≫ t) / (a ≫ s)^l)
      intro u
      change first _ u = _
      rw [first_div_pow, hcomp, htm, ite_eq_left hc]
      change _ + _ - _ * coeff 1 (invariantExpansion (a ≫ s) u) = _
      rw [hsm, add_sub_cancel_right]
    · refine ⟨q ≫ t, inferInstance, fun u => ?_⟩
      rw [← Category.assoc]
      exact (hcomp u).trans (by rw [htm, ite_eq_right hc, add_zero])
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
