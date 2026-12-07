import Submission.Obl.Mazur__x13_affine_two_separation.Sections
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Submission.Lib.LevelThirteenChartPairs Submission.Lib.LevelThirteenDescent
open Polynomial LaurentPolynomial HahnSeries
noncomputable section
private lemma exists_nat_bound (s : Series) :
    ∃ b : ℕ, ((-(b : ℤ) : ℤ) : WithTop ℤ) ≤ s.orderTop := by
  cases h : s.orderTop with
  | top => exact ⟨0,le_top⟩
  | coe v => exact ⟨(-v).toNat,WithTop.coe_le_coe.mpr (by omega)⟩
private theorem pole_bound (z : Series) {c m d : ℕ}
    (hc : ((-(c : ℤ) : ℤ) : WithTop ℤ) ≤ z.orderTop) (w : Chart ℤ)
    (hr : w.re.natDegree ≤ m+d) (hi : w.im.natDegree ≤ m+d) :
    ((-((d+c : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (expandAt z ((T (-(m:ℤ)) : Laurent) • onOverlap w)).orderTop := by
  rw [expand_shift, orderTop_mul, orderTop_single one_ne_zero, neg_neg, expand_affine]
  have h₁ : ((-((m+d+c : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (polyAtInfinity w.re).orderTop :=
    (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_polyAtInfinity_ge _)
  have h₂ : ((-((m+d+c : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (polyAtInfinity w.im * z).orderTop := by
    rw [orderTop_mul]
    calc
      _ ≤ ((-(w.im.natDegree : ℤ) - (c : ℤ) : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
      _ ≤ _ := by rw [sub_eq_add_neg, WithTop.coe_add]; exact add_le_add (orderTop_polyAtInfinity_ge _) hc
  calc
    _ = ((m:ℤ) : WithTop ℤ) + ((-((m+d+c : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [←WithTop.coe_add]; congr 1; omega
    _ ≤ _ := add_le_add_right ((le_min h₁ h₂).trans min_orderTop_le_orderTop_add) _
private theorem pole_sum (w : Chart ℤ) (m d : ℕ) (hn : w.norm.natDegree ≤ d+2*m) :
    ((-(d:ℤ) : ℤ) : WithTop ℤ) ≤
      (expandAt ordinate ((T (-(m:ℤ)) : Laurent) • onOverlap w)).orderTop +
      (expandAt conjugateOrdinate ((T (-(m:ℤ)) : Laurent) • onOverlap w)).orderTop := by
  simp only [expand_shift, neg_neg, orderTop_mul, orderTop_single one_ne_zero]
  have h := orderTop_polyAtInfinity_ge w.norm
  rw [←expand_product,orderTop_mul] at h
  calc
    _ ≤ (((m+m : ℕ) : ℤ) : WithTop ℤ) + ((-(w.norm.natDegree:ℤ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
    _ ≤ _ := by convert add_le_add_right h (((m+m : ℕ) : ℤ) : WithTop ℤ) using 1
                push_cast
                ac_rfl
/-- Only finitely many pairs of branch orders with the prescribed sum are needed. -/
private theorem split_orders {a b : WithTop ℤ} {d c : ℕ}
    (ha : ((-(c:ℤ) : ℤ) : WithTop ℤ) ≤ a) (hb : ((-(c:ℤ) : ℤ) : WithTop ℤ) ≤ b)
    (hs : ((-(d:ℤ) : ℤ) : WithTop ℤ) ≤ a+b) :
    ∃ j ∈ Finset.Icc (-(c:ℤ)) c, (j : WithTop ℤ) ≤ a ∧
      ((-(d:ℤ)-j : ℤ) : WithTop ℤ) ≤ b := by
  by_cases h : ((c:ℤ) : WithTop ℤ) ≤ a
  · exact ⟨c, Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩, h,
      (WithTop.coe_le_coe.mpr (by omega)).trans hb⟩
  · lift a to ℤ using (by intro eq; simp [eq] at h)
    refine ⟨a,Finset.mem_Icc.mpr ⟨WithTop.coe_le_coe.mp ha,
      (lt_of_not_ge (fun hh => h (WithTop.coe_le_coe.mpr hh))).le⟩,le_rfl,?_⟩
    cases b with
    | top => exact le_top
    | coe b =>
      rw [←WithTop.coe_add, WithTop.coe_le_coe] at hs
      exact WithTop.coe_le_coe.mpr (by omega)
private theorem norm_degree_le_of_bounds (f : Chart ℤ) {j : ℤ} {d : ℕ}
    (h1 : (j : WithTop ℤ) ≤ (expandAt ordinate (onOverlap f)).orderTop)
    (h2 : ((-(d:ℤ)-j : ℤ) : WithTop ℤ) ≤ (expandAt conjugateOrdinate (onOverlap f)).orderTop) :
    f.norm.natDegree ≤ d := by
  by_cases h : f.norm = 0
  · simp [h]
  have hh := add_le_add h1 h2
  rw [← WithTop.coe_add, ← orderTop_mul, expand_product, orderTop_polyAtInfinity h,
    WithTop.coe_le_coe] at hh
  omega
/-- A matching pair at every precision determines an integral section whose norm
degree is at most the colength. Both branch order conditions on a section are linear. -/
theorem extract_section (I : Ideal AffineRing) (d : ℕ)
    (h : ∀ n : ℕ, ∃ (u w : Chart ℤ) (m : ℕ), ChartPair I (n+1) u w m ∧
      w.re.natDegree ≤ m + d ∧ w.im.natDegree ≤ m + d) :
    ∃ f : Chart ℤ, toAffine f ∈ I ∧ f ≠ 0 ∧ f.norm.natDegree ≤ colength I := by
  classical
  obtain ⟨c₁,h₁⟩ := exists_nat_bound ordinate
  obtain ⟨c₂,h₂⟩ := exists_nat_bound conjugateOrdinate
  let c := max c₁ c₂
  let S := Finset.Icc (-((d+c : ℕ) : ℤ)) (↑(d+c : ℕ) : ℤ)
  choose k hk using fun j : ℤ => common_section I j (-(colength I : ℤ)-j)
  let N := ∑ j ∈ S, k j
  obtain ⟨u,w,m,hpair,hr,hi⟩ := h N
  let b : Overlap := (T (-(m:ℤ)) : Laurent) • onOverlap w
  have hbound {z : Series} {e : ℕ} (he : e ≤ c)
      (hz : ((-(e:ℤ) : ℤ) : WithTop ℤ) ≤ z.orderTop) :
      ((-((d+c : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (expandAt z b).orderTop :=
    pole_bound z ((WithTop.coe_le_coe.mpr (by omega)).trans hz) w hr hi
  obtain ⟨j,hj,hj₁,hj₂⟩ := split_orders (hbound (le_max_left c₁ c₂) h₁)
    (hbound (le_max_right c₁ c₂) h₂) (pole_sum w m _ hpair.2.2.2.2)
  have hle : k j ≤ N := Finset.single_le_sum (f := k) (by intros; omega) hj
  obtain ⟨hu, hw, hu₂, hmatch, hn⟩ := hpair
  have hpair' : ChartPair I (k j+1) u w m :=
    ⟨hu, hw, hu₂, (pow_dvd_pow (2 : Chart ℤ) (by omega : k j+1 ≤ N+1)).trans hmatch, hn⟩
  have hwm : onOverlap w ∈ affineLattice I := ⟨w,hw,rfl⟩
  have hbm : b ∈ overlapLattice I :=
    (overlapLattice I).smul_mem _ (affine_mem_overlap hwm)
  obtain ⟨f,hf,hnf,hf₁,hf₂⟩ := hk j u w m hpair' ⟨⟨b,hbm⟩,⟨hj₁,hj₂⟩,rfl⟩
  exact ⟨f,hf,hnf,norm_degree_le_of_bounds f hf₁ hf₂⟩
theorem norm_toAffine (f : Chart ℤ) : (toAffine f).norm = f.norm.map (Int.castRingHom ℚ) := by
  change (genericEquiv.symm.toAlgHom (mapChart _ f)).norm = _
  rw [QuadraticAlgebra.norm_algHom genericEquiv.symm.toAlgHom genericEquiv.symm.injective]
  rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
  simp [mapChart,hPoly,gPoly,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_add,Polynomial.map_pow]
  rfl
theorem toAffine_injective : Function.Injective toAffine := by
  apply genericEquiv.symm.injective.comp
  intro u w h
  apply QuadraticAlgebra.ext
  · exact map_injective (Int.castRingHom ℚ) Int.cast_injective (congrArg QuadraticAlgebra.re h)
  · exact map_injective (Int.castRingHom ℚ) Int.cast_injective (congrArg QuadraticAlgebra.im h)
theorem extract_affine_section (I : Ideal AffineRing) (d : ℕ)
    (h : ∀ n : ℕ, ∃ (u w : Chart ℤ) (m : ℕ), ChartPair I (n+1) u w m ∧
      w.re.natDegree ≤ m + d ∧ w.im.natDegree ≤ m + d) :
    ∃ g ∈ I, g ≠ (0 : AffineRing) ∧ g.norm.natDegree ≤ colength I := by
  obtain ⟨f,hf,hn,hd⟩ := extract_section I d h
  refine ⟨toAffine f,hf,(map_ne_zero_iff _ toAffine_injective).mpr hn,?_⟩
  rw [norm_toAffine]
  exact natDegree_map_le.trans hd
end
end Submission.Obl.Mazur__x13_affine_two_separation
