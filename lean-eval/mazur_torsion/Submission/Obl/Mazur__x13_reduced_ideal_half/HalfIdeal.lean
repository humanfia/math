import Submission.Obl.Mazur__x13_reduced_ideal_half.HalfNorm
namespace Submission.Obl.Mazur__x13_reduced_ideal_half
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
private abbrev Poly := ℚ[X]
private abbrev sc := algebraMap Poly AffineRing
private def lin (v : Poly) : AffineRing := ⟨-v, 1⟩
private abbrev principal (z : AffineRing) : Ideal AffineRing := Ideal.span {z}
private theorem pair_le {m v : Poly} {I : Ideal AffineRing} :
    pairIdeal m v ≤ I ↔ sc m ∈ I ∧ lin v ∈ I := by
  change Ideal.span {sc m, lin v} ≤ I ↔ _
  simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
private theorem scalar_mem_pair (m v : Poly) : sc m ∈ pairIdeal m v :=
  (pair_le.mp le_rfl).1
private theorem linear_mem_pair (m v : Poly) : lin v ∈ pairIdeal m v :=
  (pair_le.mp le_rfl).2
private theorem pair_mul_le {m n v z : Poly} {I : Ideal AffineRing} :
    pairIdeal m v * pairIdeal n z ≤ I ↔
      sc m * sc n ∈ I ∧ sc m * lin z ∈ I ∧ lin v * sc n ∈ I ∧ lin v * lin z ∈ I := by
  change Ideal.span {sc m,lin v} * Ideal.span {sc n,lin z} ≤ I ↔ _
  rw [Ideal.span_pair_mul_span_pair]
  simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
private theorem lin_sq (v : Poly) : (lin v)^2 = sc (curvePolynomial-v^2) - sc (2*v)*lin v := by
  apply QuadraticAlgebra.ext <;>
    simp only [lin, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im] <;> ring
private theorem lin_conj (v : Poly) : lin v * lin (-v) = sc (curvePolynomial-v^2) := by
  apply QuadraticAlgebra.ext <;>
    simp only [lin, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] <;> ring
private theorem lin_diff (v z : Poly) : lin v - lin z = sc (z-v) := by
  apply QuadraticAlgebra.ext <;> simp only [lin, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] <;> ring
private theorem span_sc_dvd {m x : Poly} {I : Ideal AffineRing} (hm : sc m ∈ I) (hd : m ∣ x) :
    sc x ∈ I := by
  obtain ⟨k,rfl⟩ := hd
  rw [map_mul]
  exact I.mul_mem_right _ hm
private theorem pair_congr_right {m v z : Poly} (h : m ∣ v-z) :
    pairIdeal m v = pairIdeal m z := by
  have le {v z : Poly} (hd : m ∣ z-v) : pairIdeal m v ≤ pairIdeal m z := by
    apply pair_le.mpr
    refine ⟨scalar_mem_pair _ _, ?_⟩
    rw [← sub_add_cancel (lin v) (lin z), lin_diff]
    exact (pairIdeal m z).add_mem (span_sc_dvd (scalar_mem_pair _ _) hd) (linear_mem_pair _ _)
  exact le_antisymm (le (by simpa only [neg_sub] using (dvd_neg.mpr h))) (le h)
private theorem pair_congr_left {m n v : Poly} (h : Associated m n) :
    pairIdeal m v = pairIdeal n v := by
  exact le_antisymm (pair_le.mpr ⟨span_sc_dvd (scalar_mem_pair _ _) h.dvd', linear_mem_pair _ _⟩)
    (pair_le.mpr ⟨span_sc_dvd (scalar_mem_pair _ _) h.dvd, linear_mem_pair _ _⟩)
private theorem bezout_mem {m n : Poly} {z : AffineRing} {I : Ideal AffineRing}
    (hc : IsCoprime m n) (hm : sc m*z ∈ I) (hn : sc n*z ∈ I) : z ∈ I := by
  obtain ⟨a,b,h⟩ := hc
  have he : z = sc a*(sc m*z) + sc b*(sc n*z) := by
    calc
      z = sc (a*m+b*n)*z := by rw [h, map_one, one_mul]
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [he]
  exact I.add_mem (I.mul_mem_left _ hm) (I.mul_mem_left _ hn)
/-- Multiplication of unramified ideals on the same choice of square root. -/
theorem pairIdeal_product {m n v : Poly} (h : m*n ∣ curvePolynomial-v^2)
    (hc : IsCoprime m (2*v)) :
    pairIdeal m v * pairIdeal n v = pairIdeal (m*n) v := by
  let I := pairIdeal m v * pairIdeal n v
  obtain ⟨hmm, hml, hlm, hll⟩ := pair_mul_le.mp (le_refl I)
  have hm : sc (m*n) ∈ I := by simpa only [map_mul] using hmm
  have hv := linear_mem_pair (m*n) v
  apply le_antisymm
  · refine pair_mul_le.mpr ⟨?_, (pairIdeal _ _).mul_mem_left _ hv,
      (pairIdeal _ _).mul_mem_right _ hv, (pairIdeal _ _).mul_mem_left _ hv⟩
    simpa only [← map_mul] using scalar_mem_pair (m*n) v
  · apply pair_le.mpr
    refine ⟨hm, bezout_mem hc hml ?_⟩
    rw [show sc (2*v)*lin v = sc (curvePolynomial-v^2) - lin v*lin v by
      linear_combination lin_sq v]
    exact I.sub_mem (span_sc_dvd hm h) hll
/-- Multiplication of conjugate unramified ideals gives the modulus. -/
theorem pairIdeal_conjugate_product {m v : Poly} (h : m ∣ curvePolynomial-v^2)
    (hc : IsCoprime m (2*v)) :
    pairIdeal m v * pairIdeal m (-v) = Ideal.span {sc m} := by
  let I := pairIdeal m v * pairIdeal m (-v)
  obtain ⟨hmm,hmp,hlm,hll⟩ := pair_mul_le.mp (le_refl I)
  apply le_antisymm
  · have hm : sc m ∈ principal (sc m) := Ideal.mem_span_singleton_self _
    apply pair_mul_le.mpr
    refine ⟨(principal _).mul_mem_left _ hm, (principal _).mul_mem_right _ hm,
      (principal _).mul_mem_left _ hm, ?_⟩
    rw [lin_conj]
    exact span_sc_dvd hm h
  · apply Ideal.span_le.mpr; apply Set.singleton_subset_iff.mpr
    apply bezout_mem hc hmm
    rw [show sc (2*v)*sc m = sc m*lin (-v) - lin v*sc m by
      rw [mul_comm (sc m) (lin (-v)), ← sub_mul, lin_diff]; congr 2; ring]
    exact I.sub_mem hmp hlm
private theorem coprime_unit_right (m : Poly) {v : Poly} (h : IsUnit v) : IsCoprime m v :=
  isCoprime_one_right.of_isCoprime_of_dvd_right h.dvd
private theorem unramified {m v : Poly} (hc : IsCoprime m curvePolynomial)
    (hd : m ∣ curvePolynomial-v^2) : IsCoprime m (2*v) := by
  have h₂ : IsUnit (2 : Poly) := by
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0))
  apply (coprime_unit_right _ h₂).mul_right
  obtain ⟨a,b,he⟩ := hc
  obtain ⟨k,hk⟩ := hd
  exact ⟨a+b*k, b*v, by linear_combination he-b*hk⟩
private def normElement (P Q : Poly) : AffineRing := ⟨P,-Q⟩
private theorem normElement_norm (P Q : Poly) :
    (normElement P Q).norm = P^2 - curvePolynomial*Q^2 := by
  simp [normElement, QuadraticAlgebra.norm_def]
  ring
private theorem primitive_principal {P Q n : Poly} (hn : P^2-curvePolynomial*Q^2 = n)
    (hcop : IsCoprime P Q) :
    ∃ V : Poly, n ∣ curvePolynomial-V^2 ∧
      pairIdeal n V = principal (normElement P Q) := by
  have hqn : IsCoprime Q n := by
    obtain ⟨a,b,h⟩ := hcop.symm.pow_right (n := 2)
    refine ⟨a+b*curvePolynomial*Q, b, ?_⟩
    linear_combination h-b*hn
  obtain ⟨a,b,hab⟩ := id hqn
  let V := a*P
  have he : P-Q*V = n*(b*P) := by dsimp [V]; linear_combination -P*hab
  have hV : n ∣ curvePolynomial - V^2 := by
    apply hqn.symm.pow_right.dvd_of_dvd_mul_left (y := Q^2)
    refine ⟨(b*P)*(P+Q*V)-1, ?_⟩
    linear_combination (P+Q*V)*he-hn
  let G := normElement P Q
  have hm : sc n ∈ principal G := by
    rw [← hn, ← normElement_norm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have hg : G = sc (P-Q*V) - sc Q *lin V := by
    apply QuadraticAlgebra.ext <;>
      simp only [G, normElement, lin, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im] <;> ring
  refine ⟨V, hV, le_antisymm (pair_le.mpr ⟨hm, ?_⟩) ?_⟩
  · apply bezout_mem hqn (z := lin V)
    · rw [show sc Q*lin V = sc (P-Q*V)-G by rw [hg]; ring]
      exact (principal G).sub_mem (span_sc_dvd hm ⟨_,he⟩) (Ideal.mem_span_singleton_self _)
    · exact (principal G).mul_mem_right _ hm
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change G ∈ _
    rw [hg]
    exact (pairIdeal n V).sub_mem (span_sc_dvd (scalar_mem_pair _ _) ⟨_,he⟩)
      ((pairIdeal n V).mul_mem_left _ (linear_mem_pair _ _))
private theorem primitive_norm {R T S u : Poly} {c : ℚ} (hu : u ≠ 0) (hc : c ≠ 0)
    (hS : S ≠ 0) (he : R^2-curvePolynomial*T^2 = C c*u*S^2) :
    ∃ P Q d w s : Poly, IsCoprime P Q ∧ d ≠ 0 ∧ s ≠ 0 ∧ s ∣ S ∧
      u = d^2*w ∧ P^2-curvePolynomial*Q^2 = C c*w*s^2 := by
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := extract_gcd R T
  let h := gcd R T
  change R = h*P at hP
  change T = h*Q at hQ
  have hc' : C c ≠ 0 := C_ne_zero.mpr hc
  have hhn : h ≠ 0 := by
    intro hh
    rw [hP, hQ, hh] at he
    simp [hc',hu,hS] at he
  obtain ⟨d,s,hd,hs,hds⟩ := extract_gcd h S
  let e := gcd h S
  change h = e*d at hd
  change S = e*s at hs
  have hes : e ≠ 0 ∧ s ≠ 0 := mul_ne_zero_iff.mp (hs ▸ hS)
  have hdn : d ≠ 0 := (mul_ne_zero_iff.mp (hd ▸ hhn)).2
  let n := P^2-curvePolynomial*Q^2
  have hn : d^2*n = C c*u*s^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hes.1)
    calc
      e^2*(d^2*n) = R^2-curvePolynomial*T^2 := by rw [hP,hQ,hd]; dsimp [n]; ring
      _ = _ := by rw [he,hs]; ring
  have hcop : IsCoprime (d^2) (s^2) := (gcd_isUnit_iff_isRelPrime.mp hds).isCoprime.pow_left.pow_right
  have hdc : IsCoprime (d^2) (C c) := coprime_unit_right _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  obtain ⟨w,hw⟩ := hdc.dvd_of_dvd_mul_left (hcop.dvd_of_dvd_mul_right ⟨n,hn.symm⟩)
  refine ⟨P,Q,d,w,s,(gcd_isUnit_iff_isRelPrime.mp hPQ).isCoprime,hdn,hes.2,
    ⟨e,hs.trans (mul_comm _ _)⟩,hw,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hdn)
  change d^2*n = _
  rw [hn,hw]
  ring
private theorem split_product {m n v B : Poly} (hB : m*n ∣ B) (hf : B ∣ curvePolynomial-v^2)
    (hc : IsCoprime B curvePolynomial) :
    pairIdeal (m*n) v = pairIdeal m v * pairIdeal n v := by
  have hm : m ∣ B := (dvd_mul_right m n).trans hB
  exact (pairIdeal_product (hB.trans hf)
    (unramified (hc.of_isCoprime_of_dvd_left hm) (hm.trans hf))).symm
private theorem split_square {m n v : Poly} (hf : m^2*n ∣ curvePolynomial-v^2)
    (hc : IsCoprime (m^2*n) curvePolynomial) :
    pairIdeal (m^2*n) v = pairIdeal m v ^ 2 * pairIdeal n v := by
  rw [split_product (dvd_refl _) hf hc, pow_two m, pow_two (pairIdeal m v),
    split_product (by simpa only [← pow_two] using dvd_mul_right (m^2) n) hf hc]
private theorem small_coprime {m : Poly} (hm : m ≠ 0) (hd : m.natDegree ≤ 2) :
    IsCoprime m curvePolynomial := by
  apply IsCoprime.symm
  apply curvePolynomial_irreducible.coprime_iff_not_dvd.mpr
  intro h
  have := natDegree_le_of_dvd h hm
  rw [curvePolynomial_degree] at this
  omega
/-- Halving in the affine ideal class group from a square value in the branch algebra. -/
theorem reduced_ideal_half (u v : Poly) (hu : u.Monic) (hd : u.natDegree ≤ 2)
    (hv : u ∣ curvePolynomial - v^2) (c : ℚ) (a : Poly) (hc : c ≠ 0)
    (ha : curvePolynomial ∣ a^2-C c*u) :
    ∃ J : Ideal AffineRing, J ≠ ⊥ ∧ SameIdealClass (pairIdeal u v) (J^2) := by
  obtain ⟨R,T,S,hS,_,hdeg,_,h⟩ := interpolated_half_norm u v a c hu hd hv ha
  obtain ⟨P,Q,d,w,s,hPQ,hD,hZ,hZS,hu',hN⟩ := primitive_norm hu.ne_zero hc hS h
  let N := s^2*w
  have hnorm : P^2-curvePolynomial*Q^2 = C c*N := by rw [hN]; dsimp [N]; ring
  have hunit : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  obtain ⟨V, hV₁, hprincipal⟩ := primitive_principal hnorm hPQ
  have hassoc := associated_unit_mul_left N (C c) hunit
  have hV := hassoc.dvd'.trans hV₁
  have hG : principal (normElement P Q) = pairIdeal N V :=
    hprincipal.symm.trans (pair_congr_left hassoc)
  have hwu : w ∣ u := hu' ▸ dvd_mul_left _ _
  have hwN : w ∣ N := dvd_mul_left _ _
  have hwd : w ∣ (v-V)*(v+V) := by
    rw [show (v-V)*(v+V) = (curvePolynomial-V^2) - (curvePolynomial-v^2) by ring]
    exact dvd_sub (hwN.trans hV) (hwu.trans hv)
  obtain ⟨p,q,hp,hq,hw⟩ := exists_dvd_and_dvd_of_dvd_mul hwd
  have hqw : q ∣ w := hw ▸ dvd_mul_left _ _
  have hW : w ≠ 0 := (mul_ne_zero_iff.mp (hu' ▸ hu.ne_zero)).2
  have hqn : q ≠ 0 := (mul_ne_zero_iff.mp (hw ▸ hW)).2
  have huc := small_coprime hu.ne_zero hd
  have hsc := (small_coprime hS hdeg).of_isCoprime_of_dvd_left hZS
  have hNc : IsCoprime N curvePolynomial := hsc.pow_left.mul_left (huc.of_isCoprime_of_dvd_left hwu)
  have hwc := huc.of_isCoprime_of_dvd_left hwu
  have hIc : pairIdeal u v = pairIdeal d v^2 * (pairIdeal p V * pairIdeal q (-V)) := by
    calc
      _ = pairIdeal d v^2 * pairIdeal w v := by
        rw [hu']; exact split_square (hu' ▸ hv) (hu' ▸ huc)
      _ = _ := by
        rw [hw, split_product (hw ▸ dvd_refl w) (hwu.trans hv) hwc, pair_congr_right hp,
          pair_congr_right (show q ∣ v-(-V) by simpa using hq)]
  have hGc : principal (normElement P Q) = pairIdeal s V^2 * (pairIdeal p V * pairIdeal q V) := by
    rw [hG, split_square hV hNc]
    rw [hw, split_product (hw ▸ dvd_refl w) (hwN.trans hV) hwc]
  have hqc : pairIdeal q V * pairIdeal q (-V) = principal (sc q) := by
    have hf := (hqw.trans hwN).trans hV
    exact pairIdeal_conjugate_product hf (unramified (hwc.of_isCoprime_of_dvd_left hqw) hf)
  have hsc' : pairIdeal s V * pairIdeal s (-V) = principal (sc s) := by
    have hsN : s ∣ N := (dvd_pow_self s (by decide : 2 ≠ 0)).trans (dvd_mul_right _ w)
    exact pairIdeal_conjugate_product (hsN.trans hV) (unramified hsc (hsN.trans hV))
  let J := pairIdeal d v * pairIdeal q (-V) * pairIdeal s (-V)
  have hJ : J ≠ ⊥ := by
    have hj : sc (d*q*s) ∈ J := by
      rw [map_mul, map_mul]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (scalar_mem_pair _ _) (scalar_mem_pair _ _))
        (scalar_mem_pair _ _)
    intro he
    have hh : sc (d*q*s) = 0 := by simpa [he] using hj
    exact mul_ne_zero (mul_ne_zero hD hqn) hZ (congrArg QuadraticAlgebra.re hh)
  have hreg : normElement P Q ∈ nonZeroDivisors AffineRing := by
    apply QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mp
    rw [mem_nonZeroDivisors_iff_ne_zero, normElement_norm,hnorm]
    exact mul_ne_zero hunit.ne_zero (mul_ne_zero (pow_ne_zero _ hZ) hW)
  refine ⟨J,hJ,⟨sc (q*s^2), QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hqn (pow_ne_zero _ hZ)))⟩,
    ⟨normElement P Q,hreg⟩, ?_⟩
  change principal (sc (q*s^2)) * pairIdeal u v = principal (normElement P Q) * J^2
  have hscale : principal (sc (q*s^2)) = (pairIdeal q V * pairIdeal q (-V)) *
      (pairIdeal s V * pairIdeal s (-V))^2 := by
    rw [hqc,hsc',map_mul,map_pow, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  rw [hscale,hIc,hGc]
  dsimp only [J]
  simp only [pow_two]
  ac_rfl
end
end Submission.Obl.Mazur__x13_reduced_ideal_half
