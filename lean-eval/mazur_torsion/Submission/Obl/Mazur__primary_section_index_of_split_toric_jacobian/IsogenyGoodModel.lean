import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.DvrIsogeny
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GoodReductionKummer
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FiniteReturn
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (etale_isogeny two_sided_power_section)
open AlgebraicGeometry CategoryTheory Limits MonObj GrpObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
variable (A B : AbelianScheme (Spec (.of K))) (h : A.group ⟶ B.group)
  [AlgebraicGeometry.IsFinite h.hom.hom.left] [Surjective h.hom.hom.left]
private theorem iso_left {S : Scheme.{u}} {X Y : Grp (Over S)} (e : X ≅ Y) :
    IsIso e.hom.hom.hom.left :=
  inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso e).hom))
variable (J D : AbelianScheme (Spec (.of R)))
  (eA : (generic K).mapGrp.obj J.group ≅ A.group)
  (eB : (generic K).mapGrp.obj D.group ≅ B.group)
set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism of abelian schemes extending a generic isogeny is finite and surjective. -/
theorem finite_surjective_extension (q : (baseChange (test R K).hom J).group ⟶
    (baseChange (test R K).hom D).group) [AlgebraicGeometry.IsFinite q.hom.hom.left]
    [Surjective q.hom.hom.left] (f : J.group.X ⟶ D.group.X) [IsMonHom f]
    (he : (generic K).map f = q.hom.hom) : AlgebraicGeometry.IsFinite f.left ∧ Surjective f.left := by
  let i := (test R K).hom
  let F := generic (R := R) K
  let Jₖ := baseChange i J
  let Dₖ := baseChange i D
  obtain ⟨n, hn, s, _, ht⟩ := two_sided_power_section Jₖ Dₖ q
  obtain ⟨r, hr, re⟩ := extend_abelian_hom_over_dvr R K D J s.hom.hom
  have := J.proper
  have := D.proper
  have := J.smooth
  have := D.smooth
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have cp : f ≫ r = multiplication J n := by
    apply base_change_hom_injective i
    change F.map (f ≫ r) = F.map (multiplication J n)
    rw [F.map_comp, he, re, ht]
    exact (congrArg (·^n) (F.map_id _).symm).trans (F.homMonoidHom.map_pow _ n).symm
  have hpower := (power_finite_flat_dvr R J K n hn).1
  have : AlgebraicGeometry.IsFinite (f.left ≫ r.left) := by
    change AlgebraicGeometry.IsFinite (f ≫ r).left
    rwa [cp]
  have : IsSeparated (r.left ≫ J.group.X.hom) := r.w.symm ▸ inferInstance
  have := IsSeparated.of_comp r.left J.group.X.hom
  have := IsFinite.of_comp f.left r.left
  have : Surjective f.left := surjective_of_surjective_generic_map i f (he.symm ▸ ‹Surjective q.hom.hom.left›)
  exact ⟨inferInstance, inferInstance⟩
/-- Integral lift of an isogeny on fixed, marked abelian models. -/
structure IntegralIsogeny where
  map : J.group ⟶ D.group
  finite : AlgebraicGeometry.IsFinite map.hom.hom.left
  surjective : Surjective map.hom.hom.left
  comm : (generic K).map map.hom.hom ≫ eB.hom.hom.hom = eA.hom.hom.hom ≫ h.hom.hom
variable {A B h J D eA eB} in
/-- The finite flat presentation attached to the integral isogeny. -/
def IntegralIsogeny.model (u : IntegralIsogeny A B h J D eA eB) : FiniteFlatModel h.hom.hom R := by
  have := u.finite
  have := u.surjective
  exact {
    source := J.group
    target := D.group
    source_comm := J.commutative
    target_comm := D.commutative
    isogeny := u.map
    proper := D.proper
    finite := u.finite
    flat := flat_finite_isogeny R J D u.map.hom.hom
    surjective := u.surjective
    sourceIso := eA
    targetIso := eB
    comm := u.comm }
set_option backward.isDefEq.respectTransparency false in
theorem exists_integralIsogeny : Nonempty (IntegralIsogeny A B h J D eA eB) := by
  let i := (test R K).hom
  let F := generic (R := R) K
  let Jₖ := baseChange i J
  let Dₖ := baseChange i D
  let q : Jₖ.group ⟶ Dₖ.group := eA.hom ≫ h ≫ eB.inv
  have := iso_left eA
  have : IsIso eB.inv.hom.hom.left := iso_left eB.symm
  have : AlgebraicGeometry.IsFinite q.hom.hom.left :=
    inferInstanceAs (AlgebraicGeometry.IsFinite (eA.hom.hom.hom.left ≫ h.hom.hom.left ≫ eB.inv.hom.hom.left))
  have : Surjective q.hom.hom.left :=
    inferInstanceAs (Surjective (eA.hom.hom.hom.left ≫ h.hom.hom.left ≫ eB.inv.hom.hom.left))
  obtain ⟨f, hf, he⟩ := extend_abelian_hom_over_dvr R K J D q.hom.hom
  obtain ⟨hfinite, hsurj⟩ := finite_surjective_extension J D q f he
  have H : q.hom.hom ≫ eB.hom.hom.hom = eA.hom.hom.hom ≫ h.hom.hom := by
    have E : q ≫ eB.hom = eA.hom ≫ h := by simp [q]
    exact congrArg (fun t ↦ t.hom.hom) E
  exact ⟨⟨Grp.homMk f, hfinite, hsurj, (congrArg (· ≫ eB.hom.hom.hom) he).trans H⟩⟩
omit [AlgebraicGeometry.IsFinite h.hom.hom.left] in
include h eA in
/-- Quotients of good abelian varieties over a characteristic-zero DVR have good reduction. -/
theorem good_reduction_of_good_source [CharZero R] :
    ∃ D : AbelianScheme (Spec (.of R)), Nonempty ((generic K).mapGrp.obj D.group ≅ B.group) := by
  let i := (test R K).hom
  let Jₖ := baseChange i J
  let q : Jₖ.group ⟶ B.group := eA.hom ≫ h
  have := iso_left eA
  have : Surjective q.hom.hom.left := inferInstanceAs (Surjective (eA.hom.hom.hom.left ≫ h.hom.hom.left))
  obtain ⟨m, hm⟩ := exists_finite_return Jₖ B q
  exact good_reduction_of_finite_return J J B q m
include eA in
/-- Every isogeny from the generic fiber of an abelian scheme over a
characteristic-zero DVR extends, up to the specified generic identifications,
to a finite flat isogeny of abelian schemes over the DVR. -/
theorem finiteFlatModel_of_good_source [CharZero R] : Nonempty (FiniteFlatModel h.hom.hom R) := by
  obtain ⟨D, ⟨eB⟩⟩ := good_reduction_of_good_source A B h J eA
  obtain ⟨u⟩ := exists_integralIsogeny A B h J D eA eB
  exact ⟨u.model⟩
/-- The rational q-adic valuation subring is a discrete valuation ring. -/
theorem primeLocalRing_dvr (q : ℕ) [Fact q.Prime] : IsDiscreteValuationRing (primeLocalRing q) := by
  have : (Rat.padicValuation q).IsNontrivial :=
    ⟨q, by rw [Rat.padicValuation_self]; simp,
      by rw [Rat.padicValuation_self, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]; decide⟩
  infer_instance
/-- A rational Kummer class has valuation divisible by n at each prime
where the source abelian variety has good reduction. -/
theorem valuation_dvd_at_good_source (A B : AbelianScheme (Spec (.of ℚ))) (h : A.group ⟶ B.group)
    [AlgebraicGeometry.IsFinite h.hom.hom.left] [Surjective h.hom.hom.left] {n : ℕ} [NeZero n]
    {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L]
    (χ : (geometricMap h.hom.hom L).ker ≃* rootsOfUnity n L) (hc : IsCyclotomic h.hom.hom χ)
    (q : ℕ) [Fact q.Prime] (J : AbelianScheme (Spec (.of (primeLocalRing q))))
    (e : (generic ℚ).mapGrp.obj J.group ≅ A.group)
    (b : Over.mk (𝟙 (Spec (.of ℚ))) ⟶ B.group.X) (a : ℚˣ)
    (ha : letI := B.commutative; Represents h.hom.hom χ b a) : (n : ℤ) ∣ padicValRat q a.val := by
  have := A.commutative
  have := B.commutative
  have := primeLocalRing_dvr q
  have := etale_isogeny A B h
  obtain ⟨M⟩ := finiteFlatModel_of_good_source A B h J e
  exact valuation_dvd_of_finiteFlatModel h.hom.hom χ hc q M ha
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
