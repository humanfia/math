import Mathlib

open Set Filter

abbrev putnam_1977_a6_solution : Prop := True
-- True

private lemma putnam_1977_a6_room_bottom (room : ℝ × ℝ → ℝ)
    (hroom : room = fun (a, b) ↦ min (min a (1 - a)) (min b (1 - b)))
    {a s : ℝ} (ha : 0 ≤ a) (has : a + s ≤ 1) :
    room (a + s / 2, s / 2) = s / 2 := by
  have h1 : s / 2 ≤ a + s / 2 := by nlinarith
  have h2 : s / 2 ≤ 1 - (a + s / 2) := by nlinarith
  have h3 : s / 2 ≤ 1 - s / 2 := by nlinarith
  rw [hroom]
  simp only
  rw [min_eq_left h3]
  exact min_eq_right (le_min h1 h2)

private lemma putnam_1977_a6_room_left (room : ℝ × ℝ → ℝ)
    (hroom : room = fun (a, b) ↦ min (min a (1 - a)) (min b (1 - b)))
    {b s : ℝ} (hb : 0 ≤ b) (hbs : b + s ≤ 1) :
    room (s / 2, b + s / 2) = s / 2 := by
  have h1 : s / 2 ≤ 1 - s / 2 := by nlinarith
  have h2 : s / 2 ≤ b + s / 2 := by nlinarith
  have h3 : s / 2 ≤ 1 - (b + s / 2) := by nlinarith
  rw [hroom]
  simp only
  rw [min_eq_left h1]
  exact min_eq_left (le_min h2 h3)

private lemma putnam_1977_a6_primitive_continuous (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ =>
      ∫ x in (0 : ℝ)..p.1, ∫ y in (0 : ℝ)..p.2, f (x, y)) := by
  let outer : ℝ × ℝ → ℝ → ℝ := fun p x => ∫ y in (0 : ℝ)..p.2, f (x, y)
  have houter_uncurry : Continuous (Function.uncurry outer) := by
    dsimp [outer, Function.uncurry]
    let inner : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun q y => f (q.2, y)
    have hinner_uncurry : Continuous (Function.uncurry inner) := by
      dsimp [inner, Function.uncurry]
      exact hf.comp (continuous_fst.snd.prodMk continuous_snd)
    simpa [inner] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := MeasureTheory.volume) (a₀ := 0) hinner_uncurry continuous_fst.snd
  simpa [outer] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := 0) houter_uncurry continuous_fst

private lemma putnam_1977_a6_grid_zero
    (F : ℝ → ℝ → ℝ)
    (h0x : ∀ y ∈ Icc (0 : ℝ) 1, F 0 y = 0)
    (h0y : ∀ x ∈ Icc (0 : ℝ) 1, F x 0 = 0)
    (hbottom : ∀ {a s : ℝ}, 0 ≤ a → 0 ≤ s → a + s ≤ 1 →
      F (a + s) s = F a s)
    (hleft : ∀ {s b : ℝ}, 0 ≤ s → 0 ≤ b → b + s ≤ 1 →
      F s (b + s) = F s b) :
    ∀ {N m n : ℕ}, 0 < N → m ≤ N → n ≤ N →
      F ((m : ℝ) / (N : ℝ)) ((n : ℝ) / (N : ℝ)) = 0 := by
  intro N m n hN hmN hnN
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNposR : 0 < (N : ℝ) := by exact_mod_cast hN
  have main : ∀ k m n : ℕ, m + n = k → m ≤ N → n ≤ N →
      F ((m : ℝ) / (N : ℝ)) ((n : ℝ) / (N : ℝ)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro m n hk hmN hnN
        by_cases hm0 : m = 0
        · subst m
          have hy : (n : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
            constructor
            · positivity
            · exact div_le_one_of_le₀
                (by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)) hNposR.le
          simpa using h0x ((n : ℝ) / (N : ℝ)) hy
        by_cases hn0 : n = 0
        · subst n
          have hx : (m : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
            constructor
            · positivity
            · exact div_le_one_of_le₀
                (by exact_mod_cast hmN : (m : ℝ) ≤ (N : ℝ)) hNposR.le
          simpa using h0y ((m : ℝ) / (N : ℝ)) hx
        by_cases hnm : n ≤ m
        · have hlt : (m - n) + n < k := by omega
          have hrec :
              F (((m - n : ℕ) : ℝ) / (N : ℝ)) ((n : ℝ) / (N : ℝ)) = 0 := by
            exact ih ((m - n) + n) hlt (m - n) n rfl (by omega) hnN
          have hadd :
              ((m - n : ℕ) : ℝ) / (N : ℝ) + (n : ℝ) / (N : ℝ) =
                (m : ℝ) / (N : ℝ) := by
            have hmn : (m - n : ℕ) + n = m := Nat.sub_add_cancel hnm
            field_simp [hNreal]
            exact_mod_cast hmn
          have hle1 :
              ((m - n : ℕ) : ℝ) / (N : ℝ) + (n : ℝ) / (N : ℝ) ≤ 1 := by
            rw [hadd]
            exact div_le_one_of_le₀
              (by exact_mod_cast hmN : (m : ℝ) ≤ (N : ℝ)) hNposR.le
          have hper := hbottom (a := ((m - n : ℕ) : ℝ) / (N : ℝ))
            (s := (n : ℝ) / (N : ℝ)) (by positivity) (by positivity) hle1
          simpa [hadd] using hper.trans hrec
        · have hmnle : m ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hnm)
          have hlt : m + (n - m) < k := by omega
          have hrec :
              F ((m : ℝ) / (N : ℝ)) (((n - m : ℕ) : ℝ) / (N : ℝ)) = 0 := by
            exact ih (m + (n - m)) hlt m (n - m) rfl hmN (by omega)
          have hadd :
              ((n - m : ℕ) : ℝ) / (N : ℝ) + (m : ℝ) / (N : ℝ) =
                (n : ℝ) / (N : ℝ) := by
            have hnm' : (n - m : ℕ) + m = n := Nat.sub_add_cancel hmnle
            field_simp [hNreal]
            exact_mod_cast hnm'
          have hle1 :
              ((n - m : ℕ) : ℝ) / (N : ℝ) + (m : ℝ) / (N : ℝ) ≤ 1 := by
            rw [hadd]
            exact div_le_one_of_le₀
              (by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)) hNposR.le
          have hper := hleft (s := (m : ℝ) / (N : ℝ))
            (b := ((n - m : ℕ) : ℝ) / (N : ℝ)) (by positivity) (by positivity) hle1
          simpa [hadd] using hper.trans hrec
  exact main (m + n) m n rfl hmN hnN

private lemma putnam_1977_a6_rat_grid (q r : ℚ)
    (hq : (q : ℝ) ∈ Icc (0 : ℝ) 1) (hr : (r : ℝ) ∈ Icc (0 : ℝ) 1) :
    ∃ N m n : ℕ, 0 < N ∧ m ≤ N ∧ n ≤ N ∧
      ((m : ℝ) / (N : ℝ) = (q : ℝ)) ∧
      ((n : ℝ) / (N : ℝ) = (r : ℝ)) := by
  have hq_nonneg_rat : (0 : ℚ) ≤ q := by exact_mod_cast hq.1
  have hr_nonneg_rat : (0 : ℚ) ≤ r := by exact_mod_cast hr.1
  have hq_num_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg_rat
  have hr_num_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg_rat
  have hq_le_one_rat : q ≤ 1 := by exact_mod_cast hq.2
  have hr_le_one_rat : r ≤ 1 := by exact_mod_cast hr.2
  have hq_num_le_den_int : q.num ≤ (q.den : ℤ) := by
    have hdennonneg : (0 : ℚ) ≤ q.den := by exact_mod_cast (le_of_lt q.den_pos)
    have hq_num_le_den_rat : (q.num : ℚ) ≤ (q.den : ℚ) := by
      have := mul_le_mul_of_nonneg_right hq_le_one_rat hdennonneg
      simpa [Rat.num_divInt_den, Rat.divInt_eq_div] using this
    exact_mod_cast hq_num_le_den_rat
  have hr_num_le_den_int : r.num ≤ (r.den : ℤ) := by
    have hdennonneg : (0 : ℚ) ≤ r.den := by exact_mod_cast (le_of_lt r.den_pos)
    have hr_num_le_den_rat : (r.num : ℚ) ≤ (r.den : ℚ) := by
      have := mul_le_mul_of_nonneg_right hr_le_one_rat hdennonneg
      simpa [Rat.num_divInt_den, Rat.divInt_eq_div] using this
    exact_mod_cast hr_num_le_den_rat
  refine ⟨q.den * r.den, q.num.toNat * r.den, r.num.toNat * q.den,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos q.den_pos r.den_pos
  · exact Nat.mul_le_mul_right _ (Int.toNat_le.mpr hq_num_le_den_int)
  · rw [mul_comm (r.num.toNat) q.den]
    exact Nat.mul_le_mul_left _ (Int.toNat_le.mpr hr_num_le_den_int)
  · have hqnumI : ((q.num.toNat : ℕ) : ℤ) = q.num :=
      Int.toNat_of_nonneg hq_num_nonneg
    have hqnumR : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast hqnumI
    calc
      ((q.num.toNat * r.den : ℕ) : ℝ) / ((q.den * r.den : ℕ) : ℝ)
          = ((q.num : ℝ) * (r.den : ℝ)) /
              ((q.den : ℝ) * (r.den : ℝ)) := by
              norm_num [Nat.cast_mul, hqnumR]
      _ = (q.num : ℝ) / (q.den : ℝ) := by
              field_simp [show (q.den : ℝ) ≠ 0 by positivity,
                show (r.den : ℝ) ≠ 0 by positivity]
      _ = (q : ℝ) := by rw [Rat.cast_def]
  · have hrnumI : ((r.num.toNat : ℕ) : ℤ) = r.num :=
      Int.toNat_of_nonneg hr_num_nonneg
    have hrnumR : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast hrnumI
    calc
      ((r.num.toNat * q.den : ℕ) : ℝ) / ((q.den * r.den : ℕ) : ℝ)
          = ((r.num : ℝ) * (q.den : ℝ)) /
              ((q.den : ℝ) * (r.den : ℝ)) := by
              norm_num [Nat.cast_mul, hrnumR, mul_comm, mul_left_comm, mul_assoc]
      _ = (r.num : ℝ) / (r.den : ℝ) := by
              field_simp [show (q.den : ℝ) ≠ 0 by positivity,
                show (r.den : ℝ) ≠ 0 by positivity]
      _ = (r : ℝ) := by rw [Rat.cast_def]

private lemma putnam_1977_a6_grid_dense
    (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hgrid : ∀ {N m n : ℕ}, 0 < N → m ≤ N → n ≤ N →
      F ((m : ℝ) / (N : ℝ)) ((n : ℝ) / (N : ℝ)) = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F x y = 0 := by
  let G : ℝ × ℝ → ℝ := fun p => F p.1 p.2
  let castProd : ℚ × ℚ → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
  let U : Set (ℝ × ℝ) := (Ioo (0 : ℝ) 1).prod (Ioo (0 : ℝ) 1)
  have hcastDense : DenseRange castProd := by
    simpa [castProd, Prod.map_map] using
      (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have hUopen : IsOpen U := by
    exact isOpen_Ioo.prod isOpen_Ioo
  have hRatOn : Set.EqOn G 0 (castProd '' (castProd ⁻¹' U)) := by
    intro p hp
    rcases hp with ⟨qr, hqr, rfl⟩
    have hqIoo : (qr.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := hqr.1
    have hrIoo : (qr.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := hqr.2
    have hqIcc : (qr.1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hqIoo.1, le_of_lt hqIoo.2⟩
    have hrIcc : (qr.2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
    rcases putnam_1977_a6_rat_grid qr.1 qr.2 hqIcc hrIcc with
      ⟨N, m, n, hN, hmN, hnN, hmq, hnr⟩
    simpa [G, castProd, hmq.symm, hnr.symm] using hgrid hN hmN hnN
  have hRatClosure : Set.EqOn G 0 (closure (castProd '' (castProd ⁻¹' U))) :=
    hRatOn.closure hF continuous_zero
  have hUsubset : U ⊆ closure (castProd '' (castProd ⁻¹' U)) :=
    hcastDense.subset_closure_image_preimage_of_isOpen hUopen
  have hUzero : Set.EqOn G 0 U := by
    intro p hp
    exact hRatClosure (hUsubset hp)
  have hUclosure : Set.EqOn G 0 (closure U) := hUzero.closure hF continuous_zero
  have hclosure : closure U = (Icc (0 : ℝ) 1).prod (Icc (0 : ℝ) 1) := by
    change closure ((Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1)) =
      (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)
    rw [closure_prod_eq, closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
  intro x hx y hy
  have hp : (x, y) ∈ closure U := by
    rw [hclosure]
    exact ⟨hx, hy⟩
  exact hUclosure hp

private lemma putnam_1977_a6_recover_from_primitive_zero
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hFzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (∫ u in (0 : ℝ)..x, ∫ v in (0 : ℝ)..y, f (u, v)) = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f (x, y) = 0 := by
  have hsegzero : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..y, f (x, v)) = 0 := by
    intro x hx y hy
    let A : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..y, f (u, v)
    let H : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, A u
    have hAcont : Continuous A := by
      let g : ℝ → ℝ → ℝ := fun u v => f (u, v)
      have hg : Continuous (Function.uncurry g) := by
        dsimp [g, Function.uncurry]
        simpa using hf
      simpa [A, g] using
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (μ := MeasureTheory.volume) (a₀ := 0) hg continuous_const
    have hderiv_ftc : deriv H x = A x := by
      simpa [H] using Continuous.deriv_integral A hAcont 0 x
    have hev : H =ᶠ[nhds x] (fun _ : ℝ => 0) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      simpa [H, A] using hFzero t htIcc y hy
    have hderiv_zero : deriv H x = 0 := by
      rw [hev.deriv_eq, deriv_const]
    simpa [A] using hderiv_ftc.symm.trans hderiv_zero
  have hopenzero : Set.EqOn (fun p : ℝ × ℝ => f p) 0
      ((Ioo (0 : ℝ) 1).prod (Ioo (0 : ℝ) 1)) := by
    intro p hp
    have hx : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
    have hy : p.2 ∈ Ioo (0 : ℝ) 1 := hp.2
    have hseg_ev :
        (fun t : ℝ => ∫ v in (0 : ℝ)..t, f (p.1, v)) =ᶠ[nhds p.2]
          (fun _ : ℝ => 0) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      exact hsegzero p.1 hx t htIcc
    have hcont_line : Continuous (fun v : ℝ => f (p.1, v)) := by continuity
    have hderiv_ftc :
        deriv (fun t : ℝ => ∫ v in (0 : ℝ)..t, f (p.1, v)) p.2 =
          f (p.1, p.2) := by
      simpa using
        Continuous.deriv_integral (fun v : ℝ => f (p.1, v)) hcont_line 0 p.2
    have hderiv_zero :
        deriv (fun t : ℝ => ∫ v in (0 : ℝ)..t, f (p.1, v)) p.2 = 0 := by
      rw [hseg_ev.deriv_eq, deriv_const]
    simpa using hderiv_ftc.symm.trans hderiv_zero
  have hclosedzero : Set.EqOn (fun p : ℝ × ℝ => f p) 0
      (closure ((Ioo (0 : ℝ) 1).prod (Ioo (0 : ℝ) 1))) :=
    hopenzero.closure hf continuous_zero
  have hclosure :
      closure ((Ioo (0 : ℝ) 1).prod (Ioo (0 : ℝ) 1)) =
        (Icc (0 : ℝ) 1).prod (Icc (0 : ℝ) 1) := by
    change closure ((Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1)) =
      (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)
    rw [closure_prod_eq, closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
  intro x hx y hy
  have hp : (x, y) ∈ closure ((Ioo (0 : ℝ) 1).prod (Ioo (0 : ℝ) 1)) := by
    rw [hclosure]
    exact ⟨hx, hy⟩
  exact hclosedzero hp

private lemma putnam_1977_a6_periodicities
    (X : Set (ℝ × ℝ))
    (hX : X = Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (room : ℝ × ℝ → ℝ)
    (hroom : room = fun (a, b) ↦ min (min a (1 - a)) (min b (1 - b)))
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hsq : ∀ P ∈ X, ∫ x in (P.1 - room P)..(P.1 + room P),
      ∫ y in (P.2 - room P)..(P.2 + room P), f (x, y) = 0) :
    (∀ {a s : ℝ}, 0 ≤ a → 0 ≤ s → a + s ≤ 1 →
      (∫ u in (0 : ℝ)..(a + s), ∫ v in (0 : ℝ)..s, f (u, v)) =
      (∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..s, f (u, v))) ∧
    (∀ {s b : ℝ}, 0 ≤ s → 0 ≤ b → b + s ≤ 1 →
      (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..(b + s), f (u, v)) =
      (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..b, f (u, v))) := by
  constructor
  · intro a s ha hs has
    let P : ℝ × ℝ := (a + s / 2, s / 2)
    have hPmem : P ∈ X := by
      rw [hX]
      change (a + s / 2, s / 2) ∈ (Icc (0 : ℝ) 1).prod (Icc (0 : ℝ) 1)
      constructor
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    have hroomP : room P = s / 2 := by
      simpa [P] using putnam_1977_a6_room_bottom room hroom ha has
    have hsquare : (∫ u in a..(a + s), ∫ v in (0 : ℝ)..s, f (u, v)) = 0 := by
      have h := hsq P hPmem
      simpa [P, hroomP, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    let A : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..s, f (u, v)
    have hAcont : Continuous A := by
      let g : ℝ → ℝ → ℝ := fun u v => f (u, v)
      have hg : Continuous (Function.uncurry g) := by
        dsimp [g, Function.uncurry]
        simpa using hf
      simpa [A, g] using
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (μ := MeasureTheory.volume) (a₀ := 0) hg continuous_const
    have hsub :
        (∫ u in (0 : ℝ)..(a + s), A u) - (∫ u in (0 : ℝ)..a, A u) =
          ∫ u in a..(a + s), A u := by
      simpa using intervalIntegral.integral_interval_sub_left (a := (0 : ℝ))
        (b := a + s) (c := a) (f := A) (μ := MeasureTheory.volume)
        (hAcont.intervalIntegrable 0 (a + s)) (hAcont.intervalIntegrable 0 a)
    apply sub_eq_zero.mp
    rw [hsub]
    simpa [A] using hsquare
  · intro s b hs hb hbs
    let P : ℝ × ℝ := (s / 2, b + s / 2)
    have hPmem : P ∈ X := by
      rw [hX]
      change (s / 2, b + s / 2) ∈ (Icc (0 : ℝ) 1).prod (Icc (0 : ℝ) 1)
      constructor
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    have hroomP : room P = s / 2 := by
      simpa [P] using putnam_1977_a6_room_left room hroom hb hbs
    have hsquare : (∫ u in (0 : ℝ)..s, ∫ v in b..(b + s), f (u, v)) = 0 := by
      have h := hsq P hPmem
      simpa [P, hroomP, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    let A : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..(b + s), f (u, v)
    let B : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..b, f (u, v)
    let C : ℝ → ℝ := fun u => ∫ v in b..(b + s), f (u, v)
    have hAint : IntervalIntegrable A MeasureTheory.volume 0 s := by
      have hAcont : Continuous A := by
        let g : ℝ → ℝ → ℝ := fun u v => f (u, v)
        have hg : Continuous (Function.uncurry g) := by
          dsimp [g, Function.uncurry]
          simpa using hf
        simpa [A, g] using
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (μ := MeasureTheory.volume) (a₀ := 0) hg continuous_const
      exact hAcont.intervalIntegrable 0 s
    have hBint : IntervalIntegrable B MeasureTheory.volume 0 s := by
      have hBcont : Continuous B := by
        let g : ℝ → ℝ → ℝ := fun u v => f (u, v)
        have hg : Continuous (Function.uncurry g) := by
          dsimp [g, Function.uncurry]
          simpa using hf
        simpa [B, g] using
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
            (μ := MeasureTheory.volume) (a₀ := 0) hg continuous_const
      exact hBcont.intervalIntegrable 0 s
    have hsub :
        (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..(b + s), f (u, v)) -
        (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..b, f (u, v)) =
        ∫ u in (0 : ℝ)..s, ∫ v in b..(b + s), f (u, v) := by
      calc
        (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..(b + s), f (u, v)) -
            (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..b, f (u, v))
            = ∫ u in (0 : ℝ)..s, (A u - B u) := by
                simpa [A, B] using (intervalIntegral.integral_sub hAint hBint).symm
        _ = ∫ u in (0 : ℝ)..s, C u := by
            apply intervalIntegral.integral_congr
            intro u hu
            have hline : Continuous (fun v : ℝ => f (u, v)) := by continuity
            simpa [A, B, C] using intervalIntegral.integral_interval_sub_left
              (a := (0 : ℝ)) (b := b + s) (c := b)
              (f := fun v : ℝ => f (u, v)) (μ := MeasureTheory.volume)
              (hline.intervalIntegrable 0 (b + s)) (hline.intervalIntegrable 0 b)
        _ = ∫ u in (0 : ℝ)..s, ∫ v in b..(b + s), f (u, v) := by rfl
    apply sub_eq_zero.mp
    rw [hsub]
    simpa using hsquare
/--
Let $X$ be the square $[0, 1] \times [0, 1]$, and let $f : X \to \mathbb{R}$ be continuous. If $\int_Y f(x, y) \, dx \, dy = 0$ for all squares $Y$ such that
\begin{itemize}
\item[(1)] $Y \subseteq X$,
\item[(2)] $Y$ has sides parallel to those of $X$,
\item[(3)] at least one of $Y$'s sides is contained in the boundary of $X$,
\end{itemize}
is it true that $f(x, y) = 0$ for all $x, y$?
-/
theorem putnam_1977_a6
(X : Set (ℝ × ℝ))
(hX : X = Set.prod (Icc 0 1) (Icc 0 1))
(room : (ℝ × ℝ) → ℝ)
(hroom : room = fun (a,b) ↦ min (min a (1 - a)) (min b (1 - b)))
: ((∀ f : (ℝ × ℝ) → ℝ, Continuous f → (∀ P ∈ X, ∫ x in (P.1 - room P)..(P.1 + room P), ∫ y in (P.2 - room P)..(P.2 + room P), f (x, y) = 0) → (∀ P ∈ X, f P = 0)) ↔ putnam_1977_a6_solution) :=
by
  rw [putnam_1977_a6_solution]
  constructor
  · intro _
    trivial
  · intro _ f hf hsq P hPX
    let F : ℝ → ℝ → ℝ := fun x y =>
      ∫ u in (0 : ℝ)..x, ∫ v in (0 : ℝ)..y, f (u, v)
    have hperiods := putnam_1977_a6_periodicities X hX room hroom f hf hsq
    have h0x : ∀ y ∈ Icc (0 : ℝ) 1, F 0 y = 0 := by
      intro y hy
      simp [F]
    have h0y : ∀ x ∈ Icc (0 : ℝ) 1, F x 0 = 0 := by
      intro x hx
      simp [F]
    have hgrid : ∀ {N m n : ℕ}, 0 < N → m ≤ N → n ≤ N →
        F ((m : ℝ) / (N : ℝ)) ((n : ℝ) / (N : ℝ)) = 0 :=
      putnam_1977_a6_grid_zero F h0x h0y hperiods.1 hperiods.2
    have hFzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F x y = 0 :=
      putnam_1977_a6_grid_dense F (by simpa [F] using putnam_1977_a6_primitive_continuous f hf)
        hgrid
    have hfzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f (x, y) = 0 :=
      putnam_1977_a6_recover_from_primitive_zero f hf (by simpa [F] using hFzero)
    have hPbox : P.1 ∈ Icc (0 : ℝ) 1 ∧ P.2 ∈ Icc (0 : ℝ) 1 := by
      have : P ∈ (Icc (0 : ℝ) 1).prod (Icc (0 : ℝ) 1) := by
        simpa [hX] using hPX
      exact this
    exact hfzero P.1 hPbox.1 P.2 hPbox.2
