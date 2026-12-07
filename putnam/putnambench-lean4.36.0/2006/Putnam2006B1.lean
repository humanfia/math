import Mathlib

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal Pointwise

private abbrev P0 : ℝ × ℝ := (-1, -1)
private abbrev PA : ℝ × ℝ := ((1 + Real.sqrt 3) / 2, (1 - Real.sqrt 3) / 2)
private abbrev PB : ℝ × ℝ := ((1 - Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2)
private abbrev answerSet : Set (ℝ × ℝ) := {P0, PA, PB}

private abbrev sqdist (P Q : ℝ × ℝ) : ℝ :=
  (P.1 - Q.1)^2 + (P.2 - Q.2)^2

private abbrev stdVertsFin : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}

private abbrev stdTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private abbrev triMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 + Real.sqrt 3)/2, (3 - Real.sqrt 3)/2;
     (3 - Real.sqrt 3)/2, (3 + Real.sqrt 3)/2]

private abbrev triLinear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) triMatrix

private lemma sqdist_nonneg (P Q : ℝ × ℝ) : 0 ≤ sqdist P Q := by
  unfold sqdist
  nlinarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]

private lemma sqdist_comm (P Q : ℝ × ℝ) : sqdist P Q = sqdist Q P := by
  unfold sqdist
  ring

private lemma P0_ne_PA : P0 ≠ PA := by
  intro h
  have hf := congrArg Prod.fst h
  simp at hf
  have hs2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma P0_ne_PB : P0 ≠ PB := by
  intro h
  have hf := congrArg Prod.fst h
  simp at hf
  have hs2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma PA_ne_PB : PA ≠ PB := by
  intro h
  have hf := congrArg Prod.fst h
  simp at hf
  have hs2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqdist_P0_PA : sqdist P0 PA = 6 := by
  unfold sqdist
  simp
  ring_nf
  have hs2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [hs2]
  norm_num

private lemma sqdist_P0_PB : sqdist P0 PB = 6 := by
  unfold sqdist
  simp
  ring_nf
  have hs2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [hs2]
  norm_num

private lemma sqdist_PA_PB : sqdist PA PB = 6 := by
  unfold sqdist
  simp
  ring_nf
  have hs2 : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [hs2]
  norm_num

private lemma sqdist_eq_six_of_mem_answerSet {P Q : ℝ × ℝ}
    (hP : P ∈ answerSet) (hQ : Q ∈ answerSet) (hPQ : P ≠ Q) : sqdist P Q = 6 := by
  simp [answerSet] at hP hQ
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
  · exact False.elim (hPQ rfl)
  · exact sqdist_P0_PA
  · exact sqdist_P0_PB
  · rw [sqdist_comm]
    exact sqdist_P0_PA
  · exact False.elim (hPQ rfl)
  · exact sqdist_PA_PB
  · rw [sqdist_comm]
    exact sqdist_P0_PB
  · rw [sqdist_comm]
    exact sqdist_PA_PB
  · exact False.elim (hPQ rfl)

private lemma curve_point_iff (Q : ℝ × ℝ) :
    Q.1 ^ 3 + 3 * Q.1 * Q.2 + Q.2 ^ 3 = 1 ↔ Q.1 + Q.2 = 1 ∨ Q = P0 := by
  constructor
  · intro h
    have hprod :
        (Q.1 + Q.2 - 1) *
          ((Q.1 + 1)^2 - (Q.1 + 1)*(Q.2 + 1) + (Q.2 + 1)^2) = 0 := by
      nlinarith [h]
    rcases mul_eq_zero.mp hprod with hline | hq
    · left
      linarith
    · right
      set u : ℝ := Q.1 + 1 with hu
      set v : ℝ := Q.2 + 1 with hv
      have hq_uv : u ^ 2 - u * v + v ^ 2 = 0 := by
        simpa [u, v] using hq
      have hu2 : u ^ 2 = 0 := by
        nlinarith [sq_nonneg (u - v), sq_nonneg v, hq_uv]
      have hv2 : v ^ 2 = 0 := by
        nlinarith [sq_nonneg (u - v), sq_nonneg u, hq_uv]
      have hu0 : u = 0 := eq_zero_of_pow_eq_zero hu2
      have hv0 : v = 0 := eq_zero_of_pow_eq_zero hv2
      ext <;> simp <;> linarith
  · intro h
    rcases h with hline | hP
    · have hy : Q.2 = 1 - Q.1 := by linarith
      rw [hy]
      ring
    · subst Q
      norm_num [P0]

private lemma pair_eq_of_fst_eq_of_line {U V : ℝ × ℝ}
    (hU : U.1 + U.2 = 1) (hV : V.1 + V.2 = 1) (hx : U.1 = V.1) : U = V := by
  ext
  · exact hx
  · linarith

private lemma no_three_line_eqdist
    (U V W : ℝ × ℝ) (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W)
    (hU : U.1 + U.2 = 1) (hV : V.1 + V.2 = 1) (hW : W.1 + W.2 = 1)
    (h1 : sqdist U V = sqdist U W) (h2 : sqdist U V = sqdist V W) : False := by
  have huvx : U.1 ≠ V.1 := by
    intro hx
    exact hUV (pair_eq_of_fst_eq_of_line hU hV hx)
  have hvwx : V.1 ≠ W.1 := by
    intro hx
    exact hVW (pair_eq_of_fst_eq_of_line hV hW hx)
  have huwx : U.1 ≠ W.1 := by
    intro hx
    exact hUW (pair_eq_of_fst_eq_of_line hU hW hx)
  have hUVy : U.2 - V.2 = -(U.1 - V.1) := by linarith
  have hUWy : U.2 - W.2 = -(U.1 - W.1) := by linarith
  have hVWy : V.2 - W.2 = -(V.1 - W.1) := by linarith
  have hUVysq : (U.2 - V.2)^2 = (U.1 - V.1)^2 := by rw [hUVy]; ring
  have hUWysq : (U.2 - W.2)^2 = (U.1 - W.1)^2 := by rw [hUWy]; ring
  have hVWysq : (V.2 - W.2)^2 = (V.1 - W.1)^2 := by rw [hVWy]; ring
  have hsq1 : (U.1 - V.1)^2 = (U.1 - W.1)^2 := by
    unfold sqdist at h1
    nlinarith [h1, hUVysq, hUWysq]
  have hsq2 : (U.1 - V.1)^2 = (V.1 - W.1)^2 := by
    unfold sqdist at h2
    nlinarith [h2, hUVysq, hVWysq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with hsame | hopp
  · have hvw : V.1 = W.1 := by linarith
    exact hvwx hvw
  · have hcenter1 : 2 * U.1 = V.1 + W.1 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hsame2 | hopp2
    · have hcenter2 : U.1 + W.1 = 2 * V.1 := by linarith
      have huv : U.1 = V.1 := by linarith
      exact huvx huv
    · have huw : U.1 = W.1 := by linarith
      exact huwx huw

private lemma line_pair_eq_AB
    (Q R : ℝ × ℝ) (hQR : Q ≠ R)
    (hQ : Q.1 + Q.2 = 1) (hR : R.1 + R.2 = 1)
    (hPQ_PR : sqdist P0 Q = sqdist P0 R)
    (hPQ_QR : sqdist P0 Q = sqdist Q R) :
    {Q, R} = ({PA, PB} : Set (ℝ × ℝ)) := by
  have hqrx : Q.1 ≠ R.1 := by
    intro hx
    exact hQR (pair_eq_of_fst_eq_of_line hQ hR hx)
  have hPQ_formula : sqdist P0 Q = 2 * Q.1^2 - 2 * Q.1 + 5 := by
    unfold sqdist
    simp
    nlinarith [hQ]
  have hPR_formula : sqdist P0 R = 2 * R.1^2 - 2 * R.1 + 5 := by
    unfold sqdist
    simp
    nlinarith [hR]
  have hprod : (Q.1 - R.1) * (Q.1 + R.1 - 1) = 0 := by
    nlinarith [hPQ_PR, hPQ_formula, hPR_formula]
  have hsum : Q.1 + R.1 = 1 := by
    rcases mul_eq_zero.mp hprod with hsame | hsum0
    · have hx : Q.1 = R.1 := by linarith
      exact False.elim (hqrx hx)
    · linarith
  have hQR_formula : sqdist Q R = 2 * (2 * Q.1 - 1)^2 := by
    unfold sqdist
    nlinarith [hQ, hR, hsum]
  have hquad : (2 * Q.1 - 1)^2 = 3 := by
    nlinarith [hPQ_QR, hPQ_formula, hQR_formula]
  have hsqrt_sq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsign : 2 * Q.1 - 1 = Real.sqrt 3 ∨ 2 * Q.1 - 1 = - Real.sqrt 3 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hquad, hsqrt_sq]
  rcases hsign with hpos | hneg
  · have hQeq : Q = PA := by
      ext <;> simp <;> linarith
    have hReq : R = PB := by
      ext <;> simp <;> linarith
    simp [hQeq, hReq]
  · have hQeq : Q = PB := by
      ext <;> simp <;> linarith
    have hReq : R = PA := by
      ext <;> simp <;> linarith
    simp [hQeq, hReq, Set.pair_comm]

private lemma triple_eq_answer_of_pair_right {A B : ℝ × ℝ}
    (hpair : {A, B} = ({PA, PB} : Set (ℝ × ℝ))) :
    ({A, B, P0} : Set (ℝ × ℝ)) = answerSet := by
  ext x
  simp [answerSet, ← hpair, or_assoc, or_comm]

private lemma triple_eq_answer_of_pair_middle {A B : ℝ × ℝ}
    (hpair : {A, B} = ({PA, PB} : Set (ℝ × ℝ))) :
    ({A, P0, B} : Set (ℝ × ℝ)) = answerSet := by
  ext x
  simp [answerSet, ← hpair, or_assoc, or_comm]

private lemma triple_eq_answer_of_pair_left {A B : ℝ × ℝ}
    (hpair : {A, B} = ({PA, PB} : Set (ℝ × ℝ))) :
    ({P0, A, B} : Set (ℝ × ℝ)) = answerSet := by
  ext x
  simp [answerSet, ← hpair, or_assoc, or_comm]

private lemma answerSet_equilateral
    (equilateral : Set (ℝ × ℝ) → Prop)
    (hequilateral : ∀ S, equilateral S ↔ S.encard = 3 ∧
      ∃ d : ℝ, ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
      Real.sqrt ((P.1 - Q.1)^2 + (P.2 - Q.2)^2) = d) :
    equilateral answerSet := by
  rw [hequilateral]
  constructor
  · exact Set.encard_eq_three.mpr ⟨P0, PA, PB, P0_ne_PA, P0_ne_PB, PA_ne_PB, rfl⟩
  · refine ⟨Real.sqrt 6, ?_⟩
    intro P hP Q hQ hPQ
    have hsix : sqdist P Q = 6 := sqdist_eq_six_of_mem_answerSet hP hQ hPQ
    exact (Real.sqrt_inj (sqdist_nonneg P Q) (by norm_num)).2 hsix

private lemma eq_answerSet_of_subset_curve_equilateral
    (curve : Set (ℝ × ℝ))
    (hcurve : curve = {p : ℝ × ℝ | p.1 ^ 3 + 3 * p.1 * p.2 + p.2 ^ 3 = 1})
    (equilateral : Set (ℝ × ℝ) → Prop)
    (hequilateral : ∀ S, equilateral S ↔ S.encard = 3 ∧
      ∃ d : ℝ, ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
      Real.sqrt ((P.1 - Q.1)^2 + (P.2 - Q.2)^2) = d)
    {S : Set (ℝ × ℝ)} (hSsub : S ⊆ curve) (hSeq : equilateral S) :
    S = answerSet := by
  rcases (hequilateral S).mp hSeq with ⟨hcard, d, hd⟩
  rcases Set.encard_eq_three.mp hcard with ⟨U, V, W, hUV, hUW, hVW, hS⟩
  have hUmem : U ∈ S := by rw [hS]; simp
  have hVmem : V ∈ S := by rw [hS]; simp
  have hWmem : W ∈ S := by rw [hS]; simp
  have hUVd : Real.sqrt (sqdist U V) = d := by simpa [sqdist] using hd U hUmem V hVmem hUV
  have hUWd : Real.sqrt (sqdist U W) = d := by simpa [sqdist] using hd U hUmem W hWmem hUW
  have hVWd : Real.sqrt (sqdist V W) = d := by simpa [sqdist] using hd V hVmem W hWmem hVW
  have hUV_UW : sqdist U V = sqdist U W :=
    (Real.sqrt_inj (sqdist_nonneg U V) (sqdist_nonneg U W)).mp (hUVd.trans hUWd.symm)
  have hUV_VW : sqdist U V = sqdist V W :=
    (Real.sqrt_inj (sqdist_nonneg U V) (sqdist_nonneg V W)).mp (hUVd.trans hVWd.symm)
  have hUpoly : U.1 ^ 3 + 3 * U.1 * U.2 + U.2 ^ 3 = 1 := by
    have := hSsub hUmem
    rw [hcurve] at this
    simpa using this
  have hVpoly : V.1 ^ 3 + 3 * V.1 * V.2 + V.2 ^ 3 = 1 := by
    have := hSsub hVmem
    rw [hcurve] at this
    simpa using this
  have hWpoly : W.1 ^ 3 + 3 * W.1 * W.2 + W.2 ^ 3 = 1 := by
    have := hSsub hWmem
    rw [hcurve] at this
    simpa using this
  have hUclass := (curve_point_iff U).mp hUpoly
  have hVclass := (curve_point_iff V).mp hVpoly
  have hWclass := (curve_point_iff W).mp hWpoly
  rcases hUclass with hUline | hUP
  · rcases hVclass with hVline | hVP
    · rcases hWclass with hWline | hWP
      · exact False.elim (no_three_line_eqdist U V W hUV hUW hVW hUline hVline hWline hUV_UW hUV_VW)
      · subst W
        have hpair : {U, V} = ({PA, PB} : Set (ℝ × ℝ)) := by
          apply line_pair_eq_AB U V hUV hUline hVline
          · rw [sqdist_comm P0 U, sqdist_comm P0 V]
            exact hUV_UW.symm.trans hUV_VW
          · rw [sqdist_comm P0 U]
            exact hUV_UW.symm
        rw [hS]
        exact triple_eq_answer_of_pair_right hpair
    · subst V
      rcases hWclass with hWline | hWP
      · have hpair : {U, W} = ({PA, PB} : Set (ℝ × ℝ)) := by
          apply line_pair_eq_AB U W hUW hUline hWline
          · rw [sqdist_comm P0 U]
            exact hUV_VW
          · rw [sqdist_comm P0 U]
            exact hUV_UW
        rw [hS]
        exact triple_eq_answer_of_pair_middle hpair
      · exact False.elim (hVW hWP.symm)
  · subst U
    rcases hVclass with hVline | hVP
    · rcases hWclass with hWline | hWP
      · have hpair : {V, W} = ({PA, PB} : Set (ℝ × ℝ)) := by
          apply line_pair_eq_AB V W hVW hVline hWline
          · exact hUV_UW
          · exact hUV_VW
        rw [hS]
        exact triple_eq_answer_of_pair_left hpair
      · exact False.elim (hUW hWP.symm)
    · exact False.elim (hUV hVP.symm)

private lemma triLinear_det : LinearMap.det triLinear = 3 * Real.sqrt 3 := by
  rw [triLinear]
  rw [LinearMap.det_toLin]
  simp [triMatrix, Matrix.det_fin_two]
  ring_nf

private lemma answerSet_affine_image :
    answerSet = P0 +ᵥ (triLinear '' (stdVertsFin : Set (ℝ × ℝ))) := by
  ext q
  constructor
  · intro hq
    rw [Set.mem_vadd_set]
    rcases hq with rfl | rfl | rfl
    · refine ⟨triLinear (0, 0), ⟨(0, 0), by simp [stdVertsFin], rfl⟩, ?_⟩
      ext <;> simp [P0, triLinear, triMatrix, Matrix.toLin_finTwoProd_apply]
    · refine ⟨triLinear (1, 0), ⟨(1, 0), by simp [stdVertsFin], rfl⟩, ?_⟩
      ext <;> simp [P0, triLinear, triMatrix, Matrix.toLin_finTwoProd_apply] <;> ring
    · refine ⟨triLinear (0, 1), ⟨(0, 1), by simp [stdVertsFin], rfl⟩, ?_⟩
      ext <;> simp [P0, triLinear, triMatrix, Matrix.toLin_finTwoProd_apply] <;> ring
  · intro hq
    rw [Set.mem_vadd_set] at hq
    rcases hq with ⟨v, ⟨u, hu, rfl⟩, hvq⟩
    simp [stdVertsFin] at hu
    rcases hu with rfl | rfl | rfl
    · left
      rw [← hvq]
      ext <;> simp [P0, triLinear, triMatrix, Matrix.toLin_finTwoProd_apply]
    · right; left
      rw [← hvq]
      ext <;> simp [P0, triLinear, triMatrix, Matrix.toLin_finTwoProd_apply] <;> ring
    · right; right
      rw [← hvq]
      ext <;> simp [P0, triLinear, triMatrix, Matrix.toLin_finTwoProd_apply] <;> ring

private lemma convexHull_stdVertsFin :
    convexHull ℝ (stdVertsFin : Set (ℝ × ℝ)) = stdTriangle := by
  ext p
  constructor
  · rw [Finset.mem_convexHull']
    rintro ⟨w, hw_nonneg, hw_sum, hw_center⟩
    have h00 : 0 ≤ w (0, 0) := hw_nonneg (0, 0) (by simp [stdVertsFin])
    have h10 : 0 ≤ w (1, 0) := hw_nonneg (1, 0) (by simp [stdVertsFin])
    have h01 : 0 ≤ w (0, 1) := hw_nonneg (0, 1) (by simp [stdVertsFin])
    have hsum : w (0, 0) + w (1, 0) + w (0, 1) = 1 := by
      simpa [stdVertsFin, add_assoc, add_comm, add_left_comm] using hw_sum
    have hcenter : (w (1, 0), w (0, 1)) = p := by
      simpa [stdVertsFin, add_assoc, add_comm, add_left_comm] using hw_center
    have hp1 : p.1 = w (1, 0) := by simpa using (congrArg Prod.fst hcenter).symm
    have hp2 : p.2 = w (0, 1) := by simpa using (congrArg Prod.snd hcenter).symm
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  · intro hp
    rw [Finset.mem_convexHull']
    let w : ℝ × ℝ → ℝ := fun q =>
      if q = (0, 0) then 1 - p.1 - p.2 else
      if q = (1, 0) then p.1 else
      if q = (0, 1) then p.2 else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro y hy
      simp [stdVertsFin] at hy
      rcases hy with rfl | rfl | rfl
      · simp [w]
        linarith [hp.2.2]
      · simp [w]
        exact hp.1
      · simp [w]
        exact hp.2.1
    · simp [stdVertsFin, w]
    · simp [stdVertsFin, w]

private lemma volume_graph_eq_zero (f : ℝ → ℝ) (hf : Measurable f) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = f p.1} = 0 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [Measure.prod_apply (measurableSet_graph hf)]
  simp [Set.preimage]

private lemma integral_one_sub_on_Icc :
    (∫ y in (Icc (0 : ℝ) 1), (1 - y : ℝ)) = (1 / 2 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => y)
    (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)
  rw [hsub]
  rw [intervalIntegral.integral_const, integral_id]
  norm_num

private lemma volume_stdTriangle_toReal : (volume stdTriangle).toReal = (1 / 2 : ℝ) := by
  let R : Set (ℝ × ℝ) :=
    regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => 1 - x) (Icc (0 : ℝ) 1)
  have hRsub : R ⊆ stdTriangle := by
    intro p hp
    simp [R, regionBetween, stdTriangle] at hp ⊢
    rcases hp with ⟨⟨hx0, hx1⟩, hy0, hy1⟩
    constructor
    · exact hx0
    constructor
    · exact le_of_lt hy0
    · linarith
  have hdiffsub : stdTriangle \ R ⊆
      {p : ℝ × ℝ | p.2 = 0} ∪ {p : ℝ × ℝ | p.2 = 1 - p.1} := by
    intro p hp
    rcases hp with ⟨hpstd, hpnotR⟩
    simp [stdTriangle] at hpstd
    have hx1 : p.1 ≤ 1 := by linarith
    have hyupper_le : p.2 ≤ 1 - p.1 := by linarith
    by_cases hbottom : p.2 = 0
    · exact Or.inl hbottom
    · by_cases htop : p.2 = 1 - p.1
      · exact Or.inr htop
      · exfalso
        have hypos : 0 < p.2 := lt_of_le_of_ne hpstd.2.1 (Ne.symm hbottom)
        have hytop : p.2 < 1 - p.1 := lt_of_le_of_ne hyupper_le htop
        apply hpnotR
        simp [R, regionBetween]
        exact ⟨⟨hpstd.1, hx1⟩, hypos, hytop⟩
  have hboundary0 :
      (volume : Measure (ℝ × ℝ)) ({p : ℝ × ℝ | p.2 = 0} ∪
        {p : ℝ × ℝ | p.2 = 1 - p.1}) = 0 := by
    apply measure_union_null
    · exact volume_graph_eq_zero (fun _ : ℝ => (0 : ℝ)) measurable_const
    · exact volume_graph_eq_zero (fun x : ℝ => 1 - x) (measurable_const.sub measurable_id)
  have hdiff : (volume : Measure (ℝ × ℝ)) (stdTriangle \ R) = 0 :=
    measure_mono_null hdiffsub hboundary0
  have hmeasure : (volume : Measure (ℝ × ℝ)) R = volume stdTriangle :=
    measure_eq_measure_of_null_diff hRsub hdiff
  have hvolR : (volume : Measure (ℝ × ℝ)) R = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    rw [show R = regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => 1 - x)
      (Icc (0 : ℝ) 1) from rfl]
    rw [volume_regionBetween_eq_integral]
    · simpa only [Pi.sub_apply, sub_zero] using congrArg ENNReal.ofReal integral_one_sub_on_Icc
    · exact continuous_const.integrableOn_Icc
    · exact (continuous_const.sub continuous_id).integrableOn_Icc
    · exact measurableSet_Icc
    · intro x hx
      simp at hx
      linarith
  rw [← hmeasure]
  rw [hvolR]
  exact ENNReal.toReal_ofReal (by norm_num)

private lemma volume_stdConvexHull_toReal :
    (volume (convexHull ℝ (stdVertsFin : Set (ℝ × ℝ)))).toReal = (1 / 2 : ℝ) := by
  rw [convexHull_stdVertsFin]
  exact volume_stdTriangle_toReal

private lemma volume_answerSet_toReal :
    (volume (convexHull ℝ answerSet)).toReal = 3 * Real.sqrt 3 / 2 := by
  have hdet_nonneg : 0 ≤ 3 * Real.sqrt 3 := by positivity
  have hdet_abs : |LinearMap.det triLinear| = 3 * Real.sqrt 3 := by
    rw [triLinear_det]
    exact abs_of_nonneg hdet_nonneg
  rw [answerSet_affine_image]
  rw [convexHull_vadd]
  rw [MeasureTheory.measure_vadd]
  rw [← LinearMap.image_convexHull triLinear (stdVertsFin : Set (ℝ × ℝ))]
  rw [MeasureTheory.Measure.addHaar_image_linearMap]
  rw [hdet_abs]
  rw [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal hdet_nonneg]
  rw [volume_stdConvexHull_toReal]
  ring

end

-- 3 * Real.sqrt 3 / 2
/--
Show that the curve $x^3 + 3xy + y^3 = 1$ contains only one set of three distinct points, $A$, $B$, and $C$, which are vertices of an equilateral triangle, and find its area.
-/
theorem putnam_2006_b1
  (curve : Set (ℝ × ℝ))
  (hcurve : curve = {(x, y) | x ^ 3 + 3 * x * y + y ^ 3 = 1})
  (equilateral : Set (ℝ × ℝ) → Prop)
  (hequilateral : ∀ S, equilateral S ↔ S.encard = 3 ∧
    ∃ d : ℝ, ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
    Real.sqrt ((P.1 - Q.1)^2 + (P.2 - Q.2)^2) = d) :
  (∃! S : Set (ℝ × ℝ), S ⊆ curve ∧ equilateral S) ∧
  (∃ S : Set (ℝ × ℝ), S ⊆ curve ∧ equilateral S ∧ (MeasureTheory.volume (convexHull ℝ S)).toReal = ((3 * Real.sqrt 3 / 2) : ℝ )) := by
  have hcurve' : curve = {p : ℝ × ℝ | p.1 ^ 3 + 3 * p.1 * p.2 + p.2 ^ 3 = 1} := by
    rw [hcurve]
  have hanswer_subset : answerSet ⊆ curve := by
    intro Q hQ
    rw [hcurve]
    change Q.1 ^ 3 + 3 * Q.1 * Q.2 + Q.2 ^ 3 = 1
    rw [curve_point_iff]
    simp [answerSet] at hQ
    rcases hQ with rfl | rfl | rfl
    · right
      rfl
    · left
      simp
      ring
    · left
      simp
      ring
  have hanswer_equilateral : equilateral answerSet := answerSet_equilateral equilateral hequilateral
  constructor
  · refine ⟨answerSet, ⟨hanswer_subset, hanswer_equilateral⟩, ?_⟩
    intro S hS
    exact eq_answerSet_of_subset_curve_equilateral curve hcurve' equilateral hequilateral hS.1 hS.2
  · exact ⟨answerSet, hanswer_subset, hanswer_equilateral, volume_answerSet_toReal⟩
