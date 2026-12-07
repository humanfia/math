import Submission.Obl.Mazur__x13_affine_two_separation.Determinant
import Submission.Obl.Mazur__x13_affine_two_separation.SeedCharts
import Submission.Obl.Mazur__x13_reduced_value_unit.PolynomialData
import Submission.Obl.Mazur__x13_affine_reduced_ideal.Pair
namespace Submission.Obl.Mazur__x13_affine_two_separation.Seed
open Polynomial QuadraticAlgebra Submission.Lib.LevelThirteenDescent
open Submission.Lib.LevelThirteenChartPairs
noncomputable section
private abbrev F := ZMod 2
private theorem generic_mk (p q : ℚ[X]) :
    genericEquiv (⟨p,q⟩ : AffineRing) = (⟨p+hPoly ℚ*q,2*q⟩ : Chart ℚ) := by
  change p • (1 : Chart ℚ) + q • ((C (2 : ℚ)) • omega + algebraMap ℚ[X] _ (hPoly ℚ)) = _
  apply QuadraticAlgebra.ext <;> simp [map_ofNat] <;> ring
private theorem front_columns {s t : ℚ[X]} (hs : s.Monic) (hd : s.natDegree ≤ 2)
    (ht : s ∣ curvePolynomial-t^2) :
    ∃ (U P : ℤ[X]) (c : ℤ), redPoly U ≠ 0 ∧ U.natDegree = s.natDegree ∧
      P.natDegree ≤ 3 ∧ c ≠ 0 ∧
      (⟨U,0⟩ : Chart ℤ) ∈ frontIdeal (pairIdeal s t) ∧
      (⟨P,C c⟩ : Chart ℤ) ∈ frontIdeal (pairIdeal s t) := by
  obtain ⟨U, r, hr, hU, hmap⟩ :
      ∃ (U : ℤ[X]) (r : ℚ), r ≠ 0 ∧ U.IsPrimitive ∧ U.map (algebraMap ℤ ℚ) = C r*s := by
    by_cases hs' : s = 1
    · exact ⟨1,1,one_ne_zero,isPrimitive_one,by simp [hs']⟩
    · obtain ⟨U,r,hr,hU,_,hmap,_⟩ := Mazur__x13_reduced_value_unit.integral_equation s t hs hs' hd ht
      exact ⟨U,r,hr,hU,hmap⟩
  have hdeg : U.natDegree = s.natDegree := by
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ..),
      hmap,natDegree_C_mul hr]
  have hmod := Mazur__x13_reduced_value_unit.primitive_mod_ne hU 2 Nat.prime_two
  let T := t %ₘ s
  have hT : T.natDegree ≤ 2 := by
    by_cases hs' : s = 1
    · simp [T,hs']
    · exact (natDegree_modByMonic_lt t hs hs').le.trans hd
  let V := hPoly ℚ - T
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) V
  obtain ⟨d,hd',hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) V
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd'
  have hPm : P.map (algebraMap ℤ ℚ) = C (d : ℚ)*V := by
    simpa only [P,Algebra.smul_def,algebraMap_int_eq,eq_intCast,map_intCast] using hP
  have hPd : P.natDegree ≤ 3 := by
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ..),
      hPm,natDegree_C_mul (Int.cast_ne_zero.mpr hd0)]
    exact (natDegree_sub_le _ _).trans (max_le (by unfold hPoly; compute_degree) (by omega))
  let I := pairIdeal s t
  have h₀ : (⟨s,0⟩ : AffineRing) ∈ I := Ideal.subset_span (by simp)
  have h₁ : (⟨-T,1⟩ : AffineRing) ∈ I := by
    have he : (⟨-T,1⟩ : AffineRing) = ⟨-(t),1⟩ + algebraMap ℚ[X] _ (t /ₘ s) * ⟨s,0⟩ := by
      apply QuadraticAlgebra.ext <;> simp
      dsimp [T]
      linear_combination -(modByMonic_add_div t s)
    rw [he]
    exact I.add_mem (Ideal.subset_span (by simp)) (I.mul_mem_left _ h₀)
  refine ⟨U,P,2*d,hmod,hdeg,hPd,mul_ne_zero (by decide) hd0,?_,?_⟩
  · change genericEquiv.symm _ ∈ I
    have he : mapChart (Int.castRingHom ℚ) (⟨U,0⟩ : Chart ℤ) =
        genericEquiv (algebraMap ℚ[X] AffineRing (C r) * ⟨s,0⟩) := by
      rw [map_mul genericEquiv,AlgEquiv.commutes,generic_mk]
      apply QuadraticAlgebra.ext
      · change U.map (algebraMap ℤ ℚ) = _
        rw [hmap]; simp
      · simp [mapChart]
    rw [he,AlgEquiv.symm_apply_apply]
    exact I.mul_mem_left _ h₀
  · change genericEquiv.symm _ ∈ I
    have he : mapChart (Int.castRingHom ℚ) (⟨P,C (2*d)⟩ : Chart ℤ) =
        genericEquiv (algebraMap ℚ[X] AffineRing (C (d : ℚ)) * ⟨-T,1⟩) := by
      rw [map_mul genericEquiv,AlgEquiv.commutes,generic_mk]
      apply QuadraticAlgebra.ext
      · change P.map (algebraMap ℤ ℚ) = _
        rw [hPm]
        simp only [V,re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero,mul_one]
        ring
      · change (C (2*d)).map (Int.castRingHom ℚ) = _
        simp; ring
    rw [he,AlgEquiv.symm_apply_apply]
    exact I.mul_mem_left _ h₁
private theorem reflect_three_reverse {U : ℤ[X]} (hd : U.natDegree ≤ 3) :
    reflect 3 U.reverse = X^(3-U.natDegree)*U := by
  have hh := reflect_mul (1:ℤ[X]) U.reverse (F := 3-U.natDegree) (G := U.natDegree)
    (by simp) U.reverse_natDegree_le
  rw [Nat.sub_add_cancel hd,one_mul,reflect_one] at hh
  simpa only [reverse,reflect_reflect] using hh
private theorem two_dvd_of_poly_red {p : ℤ[X]} (hp : redPoly p = 0) : (2:ℤ[X]) ∣ p := by
  rw [← map_ofNat Polynomial.C 2, C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change p.map (Int.castRingHom (ZMod 2)) = 0 at hp
  simpa only [coeff_map,Int.coe_castRingHom,coeff_zero] using congrArg (fun t : (ZMod 2)[X] => t.coeff i) hp
private theorem two_dvd_of_coords {g h : ℤ[X]} {z : QuadraticAlgebra ℤ[X] g h}
    (h₁ : redPoly z.re = 0) (h₂ : redPoly z.im = 0) : 2 ∣ z := by
  change algebraMap ℤ[X] _ 2 ∣ z
  exact QuadraticAlgebra.algebraMap_dvd_iff.mpr ⟨two_dvd_of_poly_red h₁,two_dvd_of_poly_red h₂⟩
private theorem front_saturated (I : Ideal AffineRing) (z : Chart ℤ)
    (hz : 2*z ∈ frontIdeal I) : z ∈ frontIdeal I := by
  have h₂ : IsUnit (2 : AffineRing) := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map
      ((algebraMap ℚ[X] AffineRing).comp Polynomial.C))
  apply (I.unit_mul_mem_iff_mem h₂).mp
  simpa only [frontIdeal,Ideal.mem_comap,map_mul,map_ofNat] using hz
private theorem front_double (n : ℕ) (z : Back ℤ) : toFront n (2*z) = 2*toFront n z := by
  simp only [two_mul]
  apply QuadraticAlgebra.ext <;> exact reflect_add ..
private theorem back_saturated (I : Ideal AffineRing) (z : Back ℤ)
    (hz : 2*z ∈ backIdeal I) : z ∈ backIdeal I := by
  obtain ⟨n,hn,hz'⟩ := hz
  have re2 : (2*z).re = C (2:ℤ) * z.re := by simp [map_ofNat]
  have im2 : (2*z).im = C (2:ℤ) * z.im := by simp [map_ofNat]
  rw [Fits,re2,im2,natDegree_C_mul (by decide : (2:ℤ) ≠ 0),
    natDegree_C_mul (by decide : (2:ℤ) ≠ 0)] at hn
  exact ⟨n,hn,front_saturated _ _ ((front_double n z) ▸ hz')⟩
private theorem norm_dvd_of_generator {g h : ℤ[X]} {g' h' : F[X]}
    (ρ : QuadraticAlgebra ℤ[X] g h →+* QuadraticAlgebra F[X] g' h')
    (hsur : Function.Surjective ρ) (hker : ∀ z, ρ z = 0 → 2 ∣ z)
    (hnorm : ∀ z, (ρ z).norm = redPoly z.norm)
    (J : Ideal (QuadraticAlgebra ℤ[X] g h)) (hsat : ∀ z, 2*z ∈ J → z ∈ J)
    {a : QuadraticAlgebra F[X] g' h'} (hgen : J.map ρ = Ideal.span {a})
    {e f : QuadraticAlgebra ℤ[X] g h} (he : e ∈ J) (hf : f ∈ J)
    (hne : redPoly e.norm ≠ 0) {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]}
    (hdet : columns e f = C c*P) :
    a.norm ≠ 0 ∧ a.norm ∣ redPoly P := by
  have hm (z) (hz : z ∈ J) : a ∣ ρ z := by
    apply Ideal.mem_span_singleton.mp
    rw [← hgen]
    exact Ideal.mem_map_of_mem _ hz
  have hn : a.norm ≠ 0 := by
    obtain ⟨v,hv⟩ := hm e he
    intro H
    apply hne
    rw [← hnorm,hv,map_mul,H,zero_mul]
  have ha : a ∈ J.map ρ := by rw [hgen]; exact Ideal.subset_span (by simp)
  obtain ⟨u,hu,heu⟩ := (Ideal.mem_map_iff_of_surjective ρ hsur).mp ha
  rw [← heu,hnorm] at hn ⊢
  refine ⟨hn,norm_dvd_reduced_determinant J hn (generator_mod_two ρ hsur hker J hsat hu ?_) he hf hc hdet⟩
  simpa only [heu] using hm
theorem front_norm_red (z : Chart ℤ) : (redA z).norm = redPoly z.norm := by
  rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
  change _ = Polynomial.map _ _
  simp [redA,mapChart,hPoly,gPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_neg]
  rfl
private theorem back_norm_red (z : Back ℤ) : (redB z).norm = redPoly z.norm := by
  rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
  change _ = Polynomial.map _ _
  simp [redB,mapBack,backH,backG,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_neg]
  rfl
private theorem scalar_norm_ne {g h : ℤ[X]} {P : ℤ[X]} (hP : redPoly P ≠ 0) :
    redPoly (⟨P,0⟩ : QuadraticAlgebra ℤ[X] g h).norm ≠ 0 := by
  rw [QuadraticAlgebra.norm_def]
  simpa using mul_ne_zero hP hP
/-- The finite-chart norm degree and the infinity-chart norm order of the two
special generators together are bounded by the degree of the reduced ideal. -/
theorem seed_budget {s t : ℚ[X]} (hs : s.Monic) (hd : s.natDegree ≤ 2)
    (ht : s ∣ curvePolynomial - t^2) {a : Chart F} {b : Back F}
    (ha : (frontIdeal (pairIdeal s t)).map redA = Ideal.span {a})
    (hb : (backIdeal (pairIdeal s t)).map redB = Ideal.span {b}) :
    a.norm ≠ 0 ∧ b.norm ≠ 0 ∧ a.norm.natDegree + b.norm.natTrailingDegree ≤ s.natDegree := by
  obtain ⟨U,P,c,hU,hdeg,hP,hc,he,hf⟩ := front_columns hs hd ht
  let I := pairIdeal s t
  have hF : Fits 0 (⟨P,C c⟩ : Chart ℤ) := ⟨hP,by simp⟩
  have hreverse : redPoly U.reverse ≠ 0 := by
    change (reflect U.natDegree U).map _ ≠ 0
    rw [← reflect_map,ne_eq,reflect_eq_zero_iff]
    exact hU
  have hBe : (⟨U.reverse,0⟩ : Back ℤ) ∈ backIdeal I := by
    refine ⟨0,⟨U.reverse_natDegree_le.trans (by omega),by simp⟩,?_⟩
    have hh : toFront 0 (⟨U.reverse,0⟩ : Back ℤ) =
        algebraMap ℤ[X] (Chart ℤ) (X^(3-U.natDegree)) * ⟨U,0⟩ := by
      apply QuadraticAlgebra.ext
      · change reflect 3 U.reverse = _
        rw [reflect_three_reverse (by omega : U.natDegree ≤ 3)]
        simp only [re_mul,algebraMap_re,algebraMap_im,mul_zero,add_zero]
      · change reflect 0 (0 : ℤ[X]) = _
        simp only [reflect_zero,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero]
    rw [hh]
    exact (frontIdeal I).mul_mem_left _ he
  have hBf : toBack 0 (⟨P,C c⟩ : Chart ℤ) ∈ backIdeal I :=
    ⟨0,fits_back hF,by simpa using hf⟩
  obtain ⟨han,hda⟩ := norm_dvd_of_generator redA redA_surjective
    (fun _ hz => two_dvd_of_coords (congrArg re hz) (congrArg im hz))
    front_norm_red _ (front_saturated _) ha he hf (scalar_norm_ne hU) hc
    (P := U) (by simp [columns,mul_comm])
  obtain ⟨hbn,hdb⟩ := norm_dvd_of_generator redB redB_surjective
    (fun _ hz => two_dvd_of_coords (congrArg re hz) (congrArg im hz))
    back_norm_red _ (back_saturated _) hb hBe hBf (scalar_norm_ne hreverse) hc
    (P := U.reverse) (by
      change U.reverse * reflect 0 (C c) - _ * 0 = _
      rw [reflect_C]
      rw [pow_zero]; ring)
  exact ⟨han,hbn,hdeg ▸ degree_add_trailing_le hU hda hdb⟩
end
end Submission.Obl.Mazur__x13_affine_two_separation.Seed
