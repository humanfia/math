import Submission.Lib.LevelThirteenDescent
import Submission.Obl.Mazur__x1_13_rational_abscissas.SexticField
namespace Submission.Obl.Mazur__x1_13_rational_abscissas
open DescentField
open scoped DescentField
open NumberField Polynomial
noncomputable section
private abbrev O := 𝓞 K
private abbrev U := Oˣ
private abbrev squares := (powMonoidHom (α := U) 2).range
private abbrev Class := U ⧸ squares
private abbrev π := QuotientGroup.mk' squares
private abbrev Bits := Fin 2 × Fin 2 × Fin 2
private def productOfBits {G : Type*} [CommMonoid G] (a b c : G) (p : Bits) : G :=
  a^p.1.val * b^p.2.1.val * c^p.2.2.val
private theorem class_sq (a : U) : (π a)^2 = 1 :=
  (map_pow π a 2).symm.trans ((QuotientGroup.eq_one_iff (N := squares) _).2 ⟨a,rfl⟩)
private theorem parity_power (a : U) (e : ℤ) :
    ∃ b : Fin 2, π a ^ e = π a ^ b.val := by
  let b : Fin 2 := ⟨(e%2).toNat, by omega⟩
  refine ⟨b,?_⟩
  have he : e = 2*(e/2)+(b.val:ℤ) := by dsimp [b]; omega
  conv_lhs => rw [he, zpow_add,zpow_mul (π a) (2:ℤ) (e/2)]
  simp only [zpow_ofNat, zpow_natCast, class_sq, one_zpow]
  exact one_mul ((π a)^b.val)
/-- Dirichlet's rank and cyclicity of the roots of unity give at most eight
unit squareclasses. -/
private theorem finite_classes : Finite Class ∧ Nat.card Class ≤ 8 := by
  have hr : Units.rank K = 2 := by
    rw [Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero,complex_places]
  obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G := Units.torsion K)
  let f₀ := Units.fundSystem K (⟨0,by omega⟩ : Fin (Units.rank K))
  let f₁ := Units.fundSystem K (⟨1,by omega⟩ : Fin (Units.rank K))
  let rep := productOfBits (π g.val) (π f₀) (π f₁)
  have hsur : Function.Surjective rep := by
    intro C
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective squares C
    obtain ⟨⟨ζ,e⟩,h,_⟩ := Units.exist_unique_eq_mul_prod K u
    obtain ⟨n,rfl⟩ := hg ζ
    have he : ∏ i, (Units.fundSystem K i)^(e i) =
        f₀^(e ⟨0,by omega⟩) * f₁^(e ⟨1,by omega⟩) := by
      let σ := finCongr hr
      rw [← Fintype.prod_equiv σ.symm (fun i => (Units.fundSystem K (σ.symm i))^(e (σ.symm i))) _
        (fun _ => rfl), Fin.prod_univ_two]
      rfl
    rw [he] at h
    obtain ⟨p,hp⟩ := parity_power g.val n
    obtain ⟨q,hq⟩ := parity_power f₀ (e ⟨0,by omega⟩)
    obtain ⟨r,hr'⟩ := parity_power f₁ (e ⟨1,by omega⟩)
    refine ⟨⟨p,q,r⟩,?_⟩
    rw [h,Subgroup.coe_zpow,map_mul,map_mul,map_zpow,map_zpow,map_zpow,hp,hq,hr']
    exact mul_assoc ((π g.val)^p.val) ((π f₀)^q.val) ((π f₁)^r.val)
  refine ⟨Finite.of_surjective _ hsur,?_⟩
  simpa [Bits,Nat.card_prod] using Nat.card_le_card_of_surjective _ hsur
private def squareModTwo (v : O) := ∃ z : O, (2:O) ∣ v-z^2
private theorem squareModTwo_mul {v : O} (h : squareModTwo v) (w : O) :
    squareModTwo (v*w^2) := by
  obtain ⟨z,q,hq⟩ := h
  exact ⟨z*w,q*w^2,by linear_combination w^2*hq⟩
/-- Differentiating a polynomial representative modulo two detects an
obstruction to its value being square. The defining sextic has zero
derivative in characteristic two. -/
private theorem derivative_dvd (f : ℤ[X]) (h : squareModTwo (aeval tInt f)) :
    H (ZMod 2) ∣ derivative (f.map (Int.castRingHom (ZMod 2))) := by
  obtain ⟨z,q,hq⟩ := h
  obtain ⟨Z,hz⟩ := integralPowerBasis.exists_eq_aeval' z
  obtain ⟨Q,hQ⟩ := integralPowerBasis.exists_eq_aeval' q
  have he : aeval integralPowerBasis.gen (f-Z^2-2*Q) = 0 := by
    simp only [map_sub,map_pow,map_mul,map_ofNat,←hz,←hQ]
    change aeval tInt f - z^2 - 2*q = 0
    exact sub_eq_zero.mpr hq
  obtain ⟨w,hw⟩ := minpoly.isIntegrallyClosed_dvd integralPowerBasis.isIntegral_gen he
  rw [minpoly_integral_generator] at hw
  let red := Int.castRingHom (ZMod 2)
  have hmap := congrArg (Polynomial.map red) hw
  have hH : (H ℤ).map red = H (ZMod 2) := by norm_num [H]
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat,hH] at hmap
  have h₂ : (2 : (ZMod 2)[X]) = 0 := by reduce_mod_char
  simp only [h₂,zero_mul,sub_zero] at hmap
  have hd : derivative (H (ZMod 2)) = 0 := by
    norm_num [H,derivative_mul,derivative_pow]; ring_nf; reduce_mod_char; simp
  have hder := congrArg derivative hmap
  simp only [derivative_sub,derivative_pow,derivative_mul,hd,Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide,C_0,zero_mul,
    sub_zero,zero_add] at hder
  exact ⟨_,hder⟩
private theorem units_exist :
    ∃ a b c : U, a.val = tInt ∧ b.val = tInt+1 ∧ c.val = tInt^2+tInt+1 := by
  have ha : IsUnit tInt := by
    apply IsUnit.of_mul_eq_one (-(tInt^5+2*tInt^4+3*tInt^3+4*tInt^2+4*tInt+2))
    linear_combination -tInt_relation
  have hb : IsUnit (tInt+1) := by
    apply IsUnit.of_mul_eq_one (-(tInt^5+tInt^4+2*tInt^3+2*tInt^2+2*tInt))
    linear_combination -tInt_relation
  have hc : IsUnit (tInt^2+tInt+1) := by
    apply IsUnit.of_mul_eq_one (-(tInt^5+2*tInt^4+2*tInt^3+3*tInt^2+3*tInt))
    linear_combination -(tInt+1)*tInt_relation
  exact ⟨ha.unit,hb.unit,hc.unit,ha.unit_spec,hb.unit_spec,hc.unit_spec⟩
private theorem test_bits (p : Bits)
    (hs : squareModTwo (productOfBits tInt (tInt+1) (tInt^2+tInt+1) p)) : p = 0 := by
  let f : ℤ[X] := productOfBits X (X+1) (X^2+X+1) p
  have hv : squareModTwo (aeval tInt f) := by
    simpa [f,productOfBits] using hs
  let d := derivative (f.map (Int.castRingHom (ZMod 2)))
  have hdvd : H (ZMod 2) ∣ d := derivative_dvd _ hv
  have hdegree : d.natDegree ≤ 4 := by
    apply ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
    obtain ⟨i,j,k⟩ := p
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [f,productOfBits] <;> compute_degree!
  have hz : d = 0 := by
    by_contra h
    have hl := natDegree_le_of_dvd hdvd h
    rw [H_degree] at hl
    omega
  have h0 := congrArg (eval (0:ZMod 2)) hz
  have h1 := congrArg (eval (1:ZMod 2)) hz
  obtain ⟨i,j,k⟩ := p
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl |
    (first | (norm_num [d,f,productOfBits,derivative_mul,derivative_pow] at h0; done) |
      (norm_num [d,f,productOfBits,derivative_mul,derivative_pow] at h1; contradiction))
private theorem productOfBits_add (a b c : Class) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1)
    (p q : Bits) : productOfBits a b c (p+q) = productOfBits a b c p * productOfBits a b c q := by
  have hpow (g : Class) (hg : g^2 = 1) (i j : Fin 2) : g^(i+j).val = g^i.val*g^j.val := by
    fin_cases i <;> fin_cases j <;> simp [← sq,hg]
  change a^(p.1+q.1).val * b^(p.2.1+q.2.1).val * c^(p.2.2+q.2.2).val = _
  rw [hpow _ ha,hpow _ hb,hpow _ hc]
  unfold productOfBits
  rw [mul_mul_mul_comm (a^p.1.val) (a^q.1.val) (b^p.2.1.val) (b^q.2.1.val)]
  exact mul_mul_mul_comm _ _ _ _
/-- Reduction modulo two detects squares among the units of the sextic field. -/
theorem unit_square_of_square_mod_two (u : U) (hu : ∃ z : O, (2:O) ∣ u.val - z^2) :
    ∃ v : U, u = v^2 := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := units_exist
  let τ := productOfBits (π a) (π b) (π c)
  have hrep (p : Bits) : π (productOfBits a b c p) = τ p := by simp [τ,productOfBits]
  have hlocal (p : Bits) (hp : squareModTwo (productOfBits a b c p).val) : p = 0 :=
    test_bits p (by simpa [productOfBits,ha,hb,hc] using hp)
  have hker (p : Bits) (hp : τ p = 1) : p = 0 := by
    obtain ⟨s,hs⟩ := (QuotientGroup.eq_one_iff _).1 ((hrep p).trans hp)
    apply hlocal
    change s^2 = _ at hs
    exact ⟨s.val,by rw [← hs, Units.val_pow_eq_pow_val,sub_self]; exact dvd_zero _⟩
  have hinj : Function.Injective τ := by
    intro p q he
    have hsum : p+q=0 := hker _ (by
      rw [show τ (p+q) = τ p * τ q from productOfBits_add _ _ _ (class_sq _) (class_sq _)
        (class_sq _) _ _,he,← sq,← hrep q,class_sq])
    have inv : ∀ z : Fin 2, -z=z := by decide
    have hneg : -q = q := Prod.ext (inv _) (Prod.ext (inv _) (inv _))
    exact (eq_neg_of_add_eq_zero_left hsum).trans hneg
  obtain ⟨hfin,hcard⟩ := finite_classes
  have hsur : Function.Surjective τ := by
    apply ((Nat.bijective_iff_injective_and_card τ).2 ⟨hinj,?_⟩).2
    apply Nat.le_antisymm (Nat.card_le_card_of_injective τ hinj)
    simpa [Bits,Nat.card_prod] using hcard
  obtain ⟨p,hp⟩ := hsur (π u)
  have he : π (productOfBits a b c p) = π u := (hrep p).trans hp
  obtain ⟨v,hv⟩ := QuotientGroup.eq.mp he
  change v^2 = (productOfBits a b c p)⁻¹ * u at hv
  have ht : productOfBits a b c p = u * (v⁻¹)^2 := by
    rw [inv_pow,hv]; group
  have hp0 : p=0 := hlocal _ (by
    rw [ht,Units.val_mul,Units.val_pow_eq_pow_val]
    exact squareModTwo_mul hu _)
  rw [hp0] at hv
  exact ⟨v,by simpa [productOfBits] using hv.symm⟩
open Submission.Lib.LevelThirteenDescent
theorem descent_unit_square (e : Integersˣ)
    (h : ∃ z : Integers, (2 : Integers) ∣ (e : Integers) - z^2) :
    ∃ d : RootField, ((e : Integers) : RootField) = d^2 := by
  obtain ⟨v,hv⟩ := unit_square_of_square_mod_two e h
  exact ⟨(v.val : K), congrArg (fun w : U => (w.val : K)) hv⟩
end
end Submission.Obl.Mazur__x1_13_rational_abscissas
