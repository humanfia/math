import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TraitPicard
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace RegularTrait
open AlgebraicGeometry CategoryTheory Limits
open VerticalDivisor
universe u
noncomputable section
variable {X : Scheme.{u}} [IsIntegral X]
abbrev RegularAt (F : X.functionField) (x : X) :=
  F ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range
private theorem cancel_denominator {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    (v : A →+* K) (hv : Function.Injective v) {p : A} (hp : Prime p) (F : K)
    {n : ℕ} {a b d : A} (ha : F * (v p)^n = v a) (hb : F * v d = v b)
    (hd : ¬p ∣ d) : F ∈ v.range := by
  have hba : a * d = p^n * b := hv (by
    simp only [map_mul,map_pow,← ha,← hb]; ring)
  obtain ⟨w,hw⟩ := hp.pow_dvd_of_dvd_mul_right n hd (show p^n ∣ a*d from ⟨b,hba⟩)
  exact ⟨w,mul_right_cancel₀ (pow_ne_zero n ((map_ne_zero_iff _ hv).mpr hp.ne_zero))
    ((mul_comm ..).trans ((by rw [← map_pow, ← map_mul, ← hw] : v p ^ n * v w = v a).trans ha.symm))⟩
private theorem regular_on_affine {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (p : Γ(X,U)) (hp : Prime p) (F : X.functionField)
    (hgen : ∀ y ∈ X.basicOpen p, RegularAt F y)
    (z : X) (hzU : z ∈ U) (hzp : z ∉ X.basicOpen p) (hz : RegularAt F z) :
    F ∈ (X.germToFunctionField U).hom.range := by
  let A := Γ(X,U)
  let W := X.basicOpen p
  have : Nonempty W := by
    have hxU := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
    exact ⟨_, (X.mem_basicOpen p (genericPoint X) hxU).mpr (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr hp.ne_zero))⟩
  let B := Γ(X,W)
  let φ := (X.germToFunctionField U).hom
  let ρ := (X.germToFunctionField W).hom
  let := X.algebra_section_section_basicOpen p
  have : IsLocalization.Away p B := hU.isLocalization_basicOpen p
  obtain ⟨s,hs⟩ := AffineUnits.of_regular (hU.basicOpen p) F hgen
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj p s
  have hρ (x : A) : ρ (algebraMap A B x) = φ x :=
    X.presheaf.germ_res_apply _ _ _ _
  have ha' : F * φ p ^ n = φ a := by
    have h := congrArg ρ ha
    change ρ (s * (algebraMap A B p)^n) = ρ (algebraMap A B a) at h
    rw [map_mul,map_pow,hρ p,hρ a,show ρ s = F from hs] at h
    exact h
  let P := hU.primeIdealOf ⟨z,hzU⟩
  let := X.presheaf.algebra_section_stalk (U := U) ⟨z,hzU⟩
  have := hU.isLocalization_stalk ⟨z,hzU⟩
  obtain ⟨l,hl⟩ := hz
  obtain ⟨⟨b,d⟩,hb⟩ := IsLocalization.surj P.asIdeal.primeCompl l
  have hb' : F * φ d = φ b := by
    have h := congrArg (algebraMap (X.presheaf.stalk z) X.functionField) hb
    change algebraMap _ _ (l * X.presheaf.germ U z hzU d) =
      algebraMap _ _ (X.presheaf.germ U z hzU b) at h
    simpa only [map_mul,hl,X.algebraMap_germ_eq_germToFunctionField] using h
  have hP : p ∈ P.asIdeal := by
    by_contra hn
    exact hzp ((hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨z,hzU⟩ p).mpr hn)
  have hnd : ¬p ∣ d.val := fun h ↦ d.property (P.asIdeal.mem_of_dvd h hP)
  exact cancel_denominator φ (X.germToFunctionField_injective U) hp F ha' hb' hnd
/-- On an open of a family with integral fibers over a trait, regularity on
the generic fiber and in any open meeting the special fiber implies regularity
throughout the given open. -/
theorem regular_of_generic_and_open {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : X ⟶ Spec (.of R)) [GeometricallyIntegral f] (O W : X.Opens)
    (F : X.functionField)
    (hgen : ∀ x ∈ O, x ∈ Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) →
      RegularAt F x)
    (hw : ∃ y ∈ W, y ∉ Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (hW : ∀ x ∈ O, x ∈ W → RegularAt F x) : ∀ x ∈ O, RegularAt F x := by
  obtain ⟨p,z,_,hopen,hz,hsp,hprime⟩ := TraitPicard.vertical_parameter (K := K) f
  rw [hopen] at hgen hw
  obtain ⟨y,hy,hy'⟩ := hw
  have hzW := (hsp y hy').mem_open W.isOpen hy
  intro x hx
  by_cases hp : x ∈ X.basicOpen p
  · exact hgen x hx hp
  obtain ⟨U,hU,hxU,hUO⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty U := ⟨_,hxU⟩
  let q := restrictGlobal p U
  have hq : X.basicOpen q = U ⊓ X.basicOpen p := X.basicOpen_res ..
  have hzU := (hsp x hp).mem_open U.isOpen hxU
  obtain ⟨a,ha⟩ := regular_on_affine hU q (hprime U hU ⟨x,hxU,hp⟩) F
    (fun y hy ↦ hgen y (hUO ((hq ▸ hy).1)) ((hq ▸ hy).2))
    z hzU (fun h ↦ hz ((hq ▸ h).2)) (hW z (hUO hzU) hzW)
  exact ⟨X.presheaf.germ U x hxU a, (X.algebraMap_germ_eq_germToFunctionField hxU a).trans ha⟩
end
end RegularTrait
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
