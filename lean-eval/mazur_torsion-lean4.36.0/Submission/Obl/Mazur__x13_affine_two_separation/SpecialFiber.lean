import Mathlib
namespace Submission.Obl.Mazur__x13_affine_two_separation.SpecialFiber
noncomputable section
open Polynomial Submodule.IsPrincipal
abbrev P := (ZMod 2)[X]
def g : P := X*(X+1)
def h : P := X^3+X^2+1
abbrev A := QuadraticAlgebra P g h
private abbrev sc := algebraMap P A
private def Ysub (v : P) : A := ⟨-v,1⟩
private def pair (u v : P) : Ideal A := Ideal.span {sc u,Ysub v}
private def normAt (v : P) := v^2-h*v-g
private theorem pair_le {u v : P} {I : Ideal A} :
    pair u v ≤ I ↔ sc u ∈ I ∧ Ysub v ∈ I := by
  simp only [pair, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
private theorem residue (v : P) (z : A) :
    z - sc z.im*Ysub v = sc (z.re+v*z.im) := by
  apply QuadraticAlgebra.ext <;>
    simp only [Ysub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im] <;> ring
private theorem conjugates (v : P) : Ysub (h-v)*Ysub v = sc (-normAt v) := by
  apply QuadraticAlgebra.ext <;>
    simp only [Ysub, normAt, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] <;> ring
private theorem normAt_ne (v : P) : normAt v ≠ 0 := by
  intro hv
  have he : v*(v-h) = g := by dsimp [normAt] at hv; linear_combination hv
  have hg : g ≠ 0 := by unfold g; exact mul_ne_zero X_ne_zero (X_add_C_ne_zero 1)
  have hd : g.natDegree = 2 := by unfold g; compute_degree!
  have hh : h.natDegree = 3 := by unfold h; compute_degree!
  have hv₁ : v.natDegree ≤ 2 := (natDegree_le_of_dvd ⟨v-h,he.symm⟩ hg).trans hd.le
  have hv₂ : (v-h).natDegree ≤ 2 := (natDegree_le_of_dvd ⟨v,he.symm.trans (mul_comm _ _)⟩ hg).trans hd.le
  have : h.natDegree ≤ 2 := by
    rw [show h = v-(v-h) by ring]
    exact (natDegree_sub_le _ _).trans (max_le hv₁ hv₂)
  omega
/-- Triangular generators over the polynomial ring, with polynomial content removed. -/
private theorem triangulate (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ d u v : P, u ∣ normAt v ∧ I = Ideal.span {sc d} * pair u v := by
  let D : Ideal P := (I.restrictScalars P).map (QuadraticAlgebra.imₗ g h)
  let d := generator D
  have hi {z : A} (hz : z ∈ I) : d ∣ z.im :=
    (mem_iff_generator_dvd D).mp ⟨z,hz,rfl⟩
  have hd {z : A} (hz : z ∈ I) : sc d ∣ z := by
    apply QuadraticAlgebra.algebraMap_dvd_iff.mpr
    refine ⟨?_,hi hz⟩
    have he := hi (I.mul_mem_left (QuadraticAlgebra.omega : A) hz)
    have e : (QuadraticAlgebra.omega * z : A).im = z.re+h*z.im := by
      simp [QuadraticAlgebra.im_mul]
    rw [e] at he
    simpa using dvd_sub he (dvd_mul_of_dvd_right (hi hz) h)
  have hd' : d ≠ 0 := by
    intro h0
    obtain ⟨z,hz,hz'⟩ := (Submodule.ne_bot_iff I).mp hI
    exact hz' (by simpa [h0] using hd hz)
  let J : Ideal A := Submodule.comap (LinearMap.mul A A (sc d)) I
  have hIJ : I = Ideal.span {sc d} * J := by
    apply (Ideal.eq_span_singleton_mul I J).mpr
    refine ⟨?_,fun _ hz => hz⟩
    intro z hz
    obtain ⟨w,hw⟩ := hd hz
    exact ⟨w,show sc d*w ∈ I from hw ▸ hz, hw.symm⟩
  obtain ⟨z,hz,hzi⟩ : ∃ z ∈ I, z.im = d := generator_mem D
  obtain ⟨w,hw⟩ := hd hz
  have hwj : w ∈ J := show sc d*w ∈ I from hw ▸ hz
  have hwi : w.im = 1 := by
    apply mul_left_cancel₀ hd'
    simpa [hw, QuadraticAlgebra.im_mul] using hzi
  let v := -w.re
  have hyv : Ysub v ∈ J := by
    have e : Ysub v = w := QuadraticAlgebra.ext (by simp [Ysub,v]) hwi.symm
    exact e ▸ hwj
  let U : Ideal P := Ideal.comap sc J
  let u := generator U
  have hmem (x : P) : sc x ∈ J ↔ u ∣ x := mem_iff_generator_dvd U
  have hj : J = pair u v := by
    apply le_antisymm _ (pair_le.mpr ⟨(hmem u).mpr dvd_rfl,hyv⟩)
    intro b hb
    have hr : sc (b.re+v*b.im) ∈ J := residue v b ▸ J.sub_mem hb (J.mul_mem_left _ hyv)
    obtain ⟨k,hk⟩ := (hmem _).mp hr
    have hb' := residue v b
    rw [hk,map_mul,sub_eq_iff_eq_add] at hb'
    rw [hb']
    exact (pair u v).add_mem ((pair u v).mul_mem_right _ (pair_le.mp le_rfl).1)
      ((pair u v).mul_mem_left _ (pair_le.mp le_rfl).2)
  have hN : sc (-normAt v) ∈ J := conjugates v ▸ J.mul_mem_left _ hyv
  exact ⟨d,u,v,dvd_neg.mp ((hmem _).mp hN),hIJ.trans (congrArg _ hj)⟩
private theorem cancel_principal {z : A} (hz : z ∈ nonZeroDivisors A) {I : Ideal A}
    (hP : (Ideal.span {z} * I).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨b,hb⟩ := hP.principal
  change Ideal.span {z} * I = Ideal.span {b} at hb
  have hbm : b ∈ Ideal.span {z} * I := hb ▸ Ideal.mem_span_singleton_self b
  obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hbm
  refine ⟨w,le_antisymm (fun t ht => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))⟩
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp
    (hb ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z) ht : z*t ∈ Ideal.span {z*w})
  exact Ideal.mem_span_singleton.mpr ⟨q,(isRegular_iff_mem_nonZeroDivisors.mpr hz).left
    (hq.trans (mul_assoc z w q))⟩
private theorem swap (u v t : P) (hE : normAt v = u*t)
    (ht : (pair t (h-v)).IsPrincipal) : (pair u v).IsPrincipal := by
  have he : Ideal.span {Ysub (h-v)} * pair u v = Ideal.span {sc u} * pair t (h-v) := by
    simp only [pair, Ideal.span_insert, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
      conjugates, map_neg, Ideal.span_singleton_neg, hE, map_mul]
    rw [mul_comm (Ysub (h-v)) (sc u), sup_comm]
  have hn : (Ysub (h-v)).norm = normAt v := by
    simp only [QuadraticAlgebra.norm_def, Ysub, normAt]; ring
  apply cancel_principal (z := Ysub (h-v))
  · exact QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mp
      (mem_nonZeroDivisors_iff_ne_zero.mpr (hn ▸ normAt_ne v))
  · rw [he]
    obtain ⟨x,hx⟩ := ht.principal
    exact ⟨sc u*x, by rw [hx,Ideal.span_singleton_mul_span_singleton]⟩
private theorem transfer {u v r : P} (hd : u ∣ v-r) : pair u v = pair u r := by
  have le {x y : P} (hxy : u ∣ y-x) : pair u x ≤ pair u y := by
    obtain ⟨k,hk⟩ := hxy
    have he : Ysub x = sc (u*k)+Ysub y := by
      rw [← hk]
      apply QuadraticAlgebra.ext <;> simp only [Ysub, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im] <;> ring
    apply pair_le.mpr
    rw [he,map_mul]
    obtain ⟨hu,hy⟩ := pair_le.mp (le_refl (pair u y))
    exact ⟨hu,(pair u y).add_mem ((pair u y).mul_mem_right _ hu) hy⟩
  exact le_antisymm (le (by simpa only [neg_sub] using (dvd_neg.mpr hd))) (le hd)
private theorem reduce_ideal
    (small : ∀ u v : P, u ≠ 0 → u.natDegree ≤ 2 → v.natDegree ≤ 1 →
      u ∣ normAt v → (pair u v).IsPrincipal) (u v : P) (hd : u ∣ normAt v) :
    (pair u v).IsPrincipal := by
  have hu := ne_zero_of_dvd_ne_zero (normAt_ne v) hd
  let r := v%u
  have hdr : u ∣ v-r := ⟨v/u,by dsimp [r]; rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  have hr : u ∣ normAt r := by
    obtain ⟨k,hk⟩ := id hdr
    obtain ⟨t,ht⟩ := hd
    refine ⟨t-k*(v+r-h),?_⟩
    dsimp [normAt] at ht ⊢
    linear_combination ht-(v+r-h)*hk
  rw [transfer hdr]
  by_cases hz : u.natDegree = 0
  · have hUnit : IsUnit u := (Polynomial.isUnit_iff_degree_eq_zero).mpr
      (by rw [degree_eq_natDegree hu,hz]; rfl)
    have he : pair u r = ⊤ := (pair u r).eq_top_of_isUnit_mem (pair_le.mp le_rfl).1
      (hUnit.map sc)
    rw [he]; infer_instance
  have hrs : r.natDegree < u.natDegree := natDegree_mod_lt _ hz
  by_cases hj : u.natDegree ≤ 2
  · exact small u r hu hj (by omega) hr
  obtain ⟨t,ht⟩ := hr
  have htn : t ≠ 0 := (mul_ne_zero_iff.mp (ht ▸ normAt_ne r)).2
  have hb : (normAt r).natDegree < 2*u.natDegree := by
    have hh : h.natDegree = 3 := by unfold h; compute_degree!
    have hg : g.natDegree = 2 := by unfold g; compute_degree!
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt (lt_of_le_of_lt (natDegree_sub_le _ _) ?_) (by omega)
    apply max_lt
    · rw [natDegree_pow]; omega
    · apply lt_of_le_of_lt natDegree_mul_le; omega
  have hlt : t.natDegree < u.natDegree := by
    rw [ht,natDegree_mul hu htn] at hb; omega
  apply swap u r t ht
  apply reduce_ideal small
  rw [show normAt (h-r) = normAt r by dsimp [normAt]; ring,ht]
  exact dvd_mul_left _ _
termination_by u.natDegree
decreasing_by exact hlt
private theorem generator_certificate (u v a b k l m : P)
    (hn : a^2+h*a*b-g*b^2 = u) (hk : a+v*b = u*k) (hl : l*u+m*b = 1) :
    (pair u v).IsPrincipal := by
  let z : A := ⟨a,b⟩
  let F := Ideal.span {z}
  have hz : z.norm = u := by
    dsimp [z,QuadraticAlgebra.norm_def]; linear_combination hn
  have hu : sc u ∈ F := by
    rw [← hz,QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact F.mul_mem_right _ (Ideal.mem_span_singleton_self z)
  have he : z - sc b*Ysub v = sc u*sc k := by
    have H := residue v z
    change z - sc b*Ysub v = sc (a+v*b) at H
    simpa only [hk,map_mul] using H
  have hlin : sc b*Ysub v ∈ F := by
    rw [show sc b*Ysub v = z-sc u*sc k by linear_combination -he]
    exact F.sub_mem (Ideal.mem_span_singleton_self _) (F.mul_mem_right _ hu)
  have he' : Ysub v = sc l*(sc u*Ysub v)+sc m*(sc b*Ysub v) := by
    calc
      _ = sc (l*u+m*b)*Ysub v := by rw [hl,map_one,one_mul]
      _ = _ := by simp only [map_add,map_mul]; ring
  refine ⟨z,le_antisymm (pair_le.mpr ⟨hu,?_⟩) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))⟩
  · rw [he']
    exact F.add_mem (F.mul_mem_left _ (F.mul_mem_right _ hu)) (F.mul_mem_left _ hlin)
  · rw [sub_eq_iff_eq_add.mp he]
    obtain ⟨eu,ev⟩ := pair_le.mp (le_refl (pair u v))
    exact (pair u v).add_mem ((pair u v).mul_mem_right _ eu) ((pair u v).mul_mem_left _ ev)
private theorem impossible_remainder {u v : P} (q r : P) (hd : u ∣ normAt v)
    (he : normAt v = u*q+r) (hr : r ≠ 0) (hs : r.natDegree < u.natDegree) : False := by
  have h := dvd_sub hd (dvd_mul_right u q)
  rw [he,add_sub_cancel_left] at h
  exact hr (eq_zero_of_dvd_of_natDegree_lt h hs)
private def quad : Fin 8 → P := ![0,1,X,1+X,X^2,1+X^2,X+X^2,1+X+X^2]
private def lin : Fin 4 → P := ![0,1,X,1+X]
private theorem quad_cases (u : P) (hd : u.natDegree ≤ 2) : ∃ i, u = quad i := by
  have e := u.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at e
  rw [e]
  generalize u.coeff 0 = a
  generalize u.coeff 1 = b
  generalize u.coeff 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c
  · refine ⟨0, ?_⟩; change C (0:ZMod 2)+C (0:ZMod 2)*X+C (0:ZMod 2)*X^2 = 0; simp
  · refine ⟨4, ?_⟩; change C (0:ZMod 2)+C (0:ZMod 2)*X+C (1:ZMod 2)*X^2 = X^2; simp
  · refine ⟨2, ?_⟩; change C (0:ZMod 2)+C (1:ZMod 2)*X+C (0:ZMod 2)*X^2 = X; simp
  · refine ⟨6, ?_⟩; change C (0:ZMod 2)+C (1:ZMod 2)*X+C (1:ZMod 2)*X^2 = X+X^2; simp
  · refine ⟨1, ?_⟩; change C (1:ZMod 2)+C (0:ZMod 2)*X+C (0:ZMod 2)*X^2 = 1; simp
  · refine ⟨5, ?_⟩; change C (1:ZMod 2)+C (0:ZMod 2)*X+C (1:ZMod 2)*X^2 = 1+X^2; simp
  · refine ⟨3, ?_⟩; change C (1:ZMod 2)+C (1:ZMod 2)*X+C (0:ZMod 2)*X^2 = 1+X; simp
  · refine ⟨7, ?_⟩; change C (1:ZMod 2)+C (1:ZMod 2)*X+C (1:ZMod 2)*X^2 = 1+X+X^2; simp
private theorem lin_cases (u : P) (hd : u.natDegree ≤ 1) : ∃ i, u = lin i := by
  have e := u.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at e
  rw [e]
  generalize u.coeff 0 = a
  generalize u.coeff 1 = b
  fin_cases a <;> fin_cases b
  · refine ⟨0, ?_⟩; change C (0:ZMod 2)+C (0:ZMod 2)*X = 0; simp
  · refine ⟨2, ?_⟩; change C (0:ZMod 2)+C (1:ZMod 2)*X = X; simp
  · refine ⟨1, ?_⟩; change C (1:ZMod 2)+C (0:ZMod 2)*X = 1; simp
  · refine ⟨3, ?_⟩; change C (1:ZMod 2)+C (1:ZMod 2)*X = 1+X; simp
private theorem small_pair (u v : P) (hu : u ≠ 0) (hd : u.natDegree ≤ 2)
    (hv : v.natDegree ≤ 1) (hdiv : u ∣ normAt v) : (pair u v).IsPrincipal := by
  obtain ⟨i,rfl⟩ := quad_cases u hd
  obtain ⟨j,rfl⟩ := lin_cases v hv
  clear hd hv
  have : CharP P 2 := inferInstance
  fin_cases i <;> fin_cases j
  · exact (hu rfl).elim
  · exact (hu rfl).elim
  · exact (hu rfl).elim
  · exact (hu rfl).elim
  · change (pair (1) (0)).IsPrincipal
    apply generator_certificate _ _ (1) (0) (1) (1) (0) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf
  · change (pair (1) (1)).IsPrincipal
    apply generator_certificate _ _ (1) (0) (1) (1) (0) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf
  · change (pair (1) (X)).IsPrincipal
    apply generator_certificate _ _ (1) (0) (1) (1) (0) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf
  · change (pair (1) (1+X)).IsPrincipal
    apply generator_certificate _ _ (1) (0) (1) (1) (0) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf
  · change (pair (X) (0)).IsPrincipal
    apply generator_certificate _ _ (X^2) (1+X^3) (X) (X^2) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X) (1)).IsPrincipal
    apply generator_certificate _ _ (1+X^5+X^6) (1+X^3) (X^2+X^4+X^5) (X^2) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X) (X)).IsPrincipal
    apply generator_certificate _ _ (X^2) (1+X^3) (1+X+X^3) (X^2) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X) (1+X)).IsPrincipal
    apply generator_certificate _ _ (1+X^5+X^6) (1+X^3) (1+X^2+X^3+X^4+X^5) (X^2) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (1+X) (0)).IsPrincipal
    apply generator_certificate _ _ (1+X+X^3+X^4) (X) (1+X^3) (1) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (1+X) (1)).IsPrincipal
    apply generator_certificate _ _ (1) (X) (1) (1) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf; reduce_mod_char!
  · change (pair (1+X) (X)).IsPrincipal
    apply generator_certificate _ _ (1) (X) (1+X) (1) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (1+X) (1+X)).IsPrincipal
    apply generator_certificate _ _ (1+X+X^3+X^4) (X) (1+X+X^3) (1) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (X^2 : P) ∣ normAt (0) at hdiv
    exact (impossible_remainder (1) (X) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (X^2 : P) ∣ normAt (1) at hdiv
    exact (impossible_remainder (X) (X) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (pair (X^2) (X)).IsPrincipal
    apply generator_certificate _ _ (X+X^2+X^4+X^7+X^8) (1+X^2+X^3+X^6+X^8+X^9) (1+X+X^6+X^7+X^8) (1+X+X^4+X^6+X^7) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X^2) (1+X)).IsPrincipal
    apply generator_certificate _ _ (1+X+X^2+X^7+X^8+X^10+X^12) (1+X^2+X^3+X^6+X^8+X^9) (X^2+X^4+X^10) (1+X+X^4+X^6+X^7) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (1+X^2 : P) ∣ normAt (0) at hdiv
    exact (impossible_remainder (1) (1+X) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (1+X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (pair (1+X^2) (1)).IsPrincipal
    apply generator_certificate _ _ (1+X^3+X^4) (X^2+X^4+X^5) (1+X^3) (1+X^2+X^3+X^4) (X) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (1+X^2 : P) ∣ normAt (X) at hdiv
    exact (impossible_remainder (1+X+X^2) (1+X) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (1+X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (pair (1+X^2) (1+X)).IsPrincipal
    apply generator_certificate _ _ (1+X^2+X^3+X^4+X^6+X^8) (X^2+X^4+X^5) (1+X^2+X^4+X^6) (1+X^2+X^3+X^4) (X) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X+X^2) (0)).IsPrincipal
    apply generator_certificate _ _ (0) (1) (0) (0) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf; reduce_mod_char!
  · change (pair (X+X^2) (1)).IsPrincipal
    apply generator_certificate _ _ (1+X^2+X^3) (1) (X) (0) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X+X^2) (X)).IsPrincipal
    apply generator_certificate _ _ (X^3+X^5+X^6) (1+X+X^3+X^6+X^7) (1+X^2+X^4+X^6) (1+X+X^5) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (pair (X+X^2) (1+X)).IsPrincipal
    apply generator_certificate _ _ (1+X+X^2+X^4+X^6+X^7+X^8+X^10) (1+X+X^3+X^6+X^7) (1+X+X^6+X^7+X^8) (1+X+X^5) (1) <;>
      apply sub_eq_zero.mp <;> (try simp only [g,h]) <;> ring_nf <;> reduce_mod_char!
  · change (1+X+X^2 : P) ∣ normAt (0) at hdiv
    exact (impossible_remainder (1) (1) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (1+X+X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (1+X+X^2 : P) ∣ normAt (1) at hdiv
    exact (impossible_remainder (1+X) (1+X) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (1+X+X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (1+X+X^2 : P) ∣ normAt (X) at hdiv
    exact (impossible_remainder (1+X^2) (1+X) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (1+X+X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
  · change (1+X+X^2 : P) ∣ normAt (1+X) at hdiv
    exact (impossible_remainder (1+X+X^2) (1) hdiv
      (by unfold normAt g h; apply sub_eq_zero.mp; ring_nf; reduce_mod_char!)
      (by apply Monic.ne_zero; monicity) (by
        rw [show (1+X+X^2 : P).natDegree = 2 by compute_degree!]; compute_degree!)).elim
/-- The affine coordinate ring of the smooth level-13 special fibre at two is principal. -/
theorem principal : IsPrincipalIdealRing A where
  principal I := by
    by_cases hI : I = ⊥
    · rw [hI]; infer_instance
    obtain ⟨d,u,v,hd,he⟩ := triangulate I hI
    obtain ⟨w,hw⟩ := (reduce_ideal small_pair u v hd).principal
    exact ⟨sc d*w, by rw [he,hw,Ideal.span_singleton_mul_span_singleton]⟩
/-- The same assertion for the integral model written with the opposite sign of Y. -/
theorem principal_negative : IsPrincipalIdealRing (QuadraticAlgebra P g (-h)) := by
  rw [CharTwo.neg_eq h]
  exact principal
end
end Submission.Obl.Mazur__x13_affine_two_separation.SpecialFiber
