import Mathlib

open Polynomial Filter Topology Real Set Nat List

abbrev putnam_2016_b5_solution : Set (Set.Ioi (1 : ℝ) → Set.Ioi (1 : ℝ)) :=
  {f : Set.Ioi (1 : ℝ) → Set.Ioi (1 : ℝ) |
    ∃ c : ℝ, c > 0 ∧ ∀ x : Set.Ioi (1 : ℝ), (f x : ℝ) = (x : ℝ) ^ c}

private lemma putnam_2016_b5_log_three_div_log_two_irrational :
    Irrational (Real.log 3 / Real.log 2) := by
  intro hrat
  rcases hrat with ⟨q, hq⟩
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hratio_pos : 0 < (q : ℝ) := by
    rw [hq]
    exact div_pos hlog3pos hlog2pos
  have hqpos : 0 < q := (Rat.cast_pos).mp hratio_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hmul : (q.den : ℝ) * Real.log (3 : ℝ) =
      (q.num : ℝ) * Real.log (2 : ℝ) := by
    have hq' : Real.log (3 : ℝ) / Real.log (2 : ℝ) =
        (q.num : ℝ) / (q.den : ℝ) := by
      simpa [Rat.cast_def] using hq.symm
    have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp [hlog2pos.ne', hden_ne] at hq' ⊢
    nlinarith
  have hnum_cast : (q.num : ℝ) = (q.num.natAbs : ℕ) := by
    have hnum_int : (q.num.natAbs : ℤ) = q.num :=
      Int.natAbs_of_nonneg hnum_pos.le
    rw [← hnum_int]
    norm_num
  have hExp : (3 : ℝ) ^ q.den = (2 : ℝ) ^ q.num.natAbs := by
    calc
      (3 : ℝ) ^ q.den = Real.exp ((q.den : ℝ) * Real.log (3 : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ = Real.exp ((q.num : ℝ) * Real.log (2 : ℝ)) := by rw [hmul]
      _ = Real.exp ((q.num.natAbs : ℕ) * Real.log (2 : ℝ)) := by rw [hnum_cast]
      _ = (2 : ℝ) ^ q.num.natAbs := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hNat : 3 ^ q.den = 2 ^ q.num.natAbs := by
    exact_mod_cast hExp
  have h3dvd_left : 3 ∣ 3 ^ q.den := dvd_pow_self 3 q.den_ne_zero
  have h3dvd_right : 3 ∣ 2 ^ q.num.natAbs := by
    simpa [hNat] using h3dvd_left
  have h3dvd2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd_right
  norm_num at h3dvd2

private lemma putnam_2016_b5_dense_upper_endpoint {A B t ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hirr : Irrational (B / A)) (hε : 0 < ε) :
    ∃ a b : ℕ, 0 < a ∧ t < (a : ℝ) * B - (b : ℝ) * A ∧
      (a : ℝ) * B - (b : ℝ) * A < t + ε := by
  let δ : ℝ := min ε (A / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hA)
  have hδ_lt_A : δ < A := by
    have hA2 : A / 2 < A := by linarith
    exact lt_of_le_of_lt (min_le_right ε (A / 2)) hA2
  letI : Fact (0 < A) := ⟨hA⟩
  let y : AddCircle A := ((B : ℝ) : AddCircle A)
  let target : AddCircle A := (((t + δ / 2 : ℝ)) : AddCircle A)
  let U : Set ℝ := Ioo t (t + δ)
  let S : Set (AddCircle A) := ((↑) : ℝ → AddCircle A) '' U
  have hUopen : IsOpen U := isOpen_Ioo
  have htargetU : (t + δ / 2) ∈ U := by
    constructor <;> linarith
  have htargetS : target ∈ S := ⟨t + δ / 2, htargetU, rfl⟩
  have hSopen : IsOpen S := by
    let e := AddCircle.openPartialHomeomorphCoe A t
    have hUsub : U ⊆ e.source := by
      intro x hx
      change x ∈ Ioo t (t + A)
      exact ⟨hx.1, lt_trans hx.2 (by linarith)⟩
    have hsource_inter : e.source ∩ U = U :=
      inter_eq_self_of_subset_right hUsub
    have hEq : S = e.target ∩ e.symm ⁻¹' U := by
      calc
        S = (e : ℝ → AddCircle A) '' U := rfl
        _ = e '' (e.source ∩ U) := by rw [hsource_inter]
        _ = e.target ∩ e.symm ⁻¹' (e.source ∩ U) := e.image_source_inter_eq U
        _ = e.target ∩ e.symm ⁻¹' U := by rw [hsource_inter]
    rw [hEq]
    exact e.isOpen_inter_preimage_symm hUopen
  have hdZ : DenseRange (fun z : ℤ => z • y) := by
    dsimp [y]
    exact (AddCircle.denseRange_zsmul_coe_iff).2 hirr
  have htarget_closure : target ∈ (AddSubgroup.zmultiples y).topologicalClosure := by
    change target ∈ ((AddSubgroup.zmultiples y).topologicalClosure : Set (AddCircle A))
    rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples,
      hdZ.closure_range]
    simp
  have hcluster : MapClusterPt target atTop (fun n : ℕ => n • y) :=
    (mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples).2 htarget_closure
  have hfreq : ∃ᶠ n : ℕ in atTop, n • y ∈ S :=
    hcluster.frequently (hSopen.mem_nhds htargetS)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, t + δ < (N : ℝ) * B := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((t + δ) / B)
    refine ⟨N, ?_⟩
    have := mul_lt_mul_of_pos_right hN hB
    field_simp [hB.ne'] at this
    linarith
  obtain ⟨n, hn_ge, hnS⟩ := (Filter.frequently_atTop.mp hfreq) (max N 1)
  have hn_ge_N : N ≤ n := le_trans (le_max_left N 1) hn_ge
  have hn_pos : 0 < n :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn_ge)
  rcases hnS with ⟨u, huU, hnu⟩
  have hnu_real : (((n : ℝ) * B : ℝ) : AddCircle A) = (u : AddCircle A) := by
    simpa [y, nsmul_eq_mul] using hnu.symm
  have hmem : (n : ℝ) * B - u ∈ AddSubgroup.zmultiples A :=
    (QuotientAddGroup.eq_iff_sub_mem.mp hnu_real)
  rcases (AddSubgroup.mem_zmultiples_iff.mp hmem) with ⟨k, hk⟩
  have hk_real : (k : ℝ) * A = (n : ℝ) * B - u := by
    simpa [zsmul_eq_mul] using hk
  have hnB_gt : t + δ < (n : ℝ) * B := by
    exact lt_of_lt_of_le hN
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_ge_N) hB.le)
  have hdiff_pos : 0 < (n : ℝ) * B - u := by
    linarith [huU.2]
  have hk_nonneg : 0 ≤ k := by
    by_contra hkneg
    have hklt : (k : ℝ) < 0 := by exact_mod_cast (Int.lt_of_not_ge hkneg)
    have : (k : ℝ) * A < 0 := mul_neg_of_neg_of_pos hklt hA
    linarith
  let b : ℕ := k.natAbs
  have hb_cast : (b : ℝ) = (k : ℝ) := by
    have hb_int : (b : ℤ) = k := Int.natAbs_of_nonneg hk_nonneg
    exact_mod_cast hb_int
  refine ⟨n, b, hn_pos, ?_, ?_⟩
  · have hEqU : u = (n : ℝ) * B - (b : ℝ) * A := by
      rw [hb_cast, hk_real]
      ring
    linarith [huU.1]
  · have hEqU : u = (n : ℝ) * B - (b : ℝ) * A := by
      rw [hb_cast, hk_real]
      ring
    have hδ_le : δ ≤ ε := min_le_left ε (A / 2)
    linarith [huU.2]

private lemma putnam_2016_b5_increment_interval {A B : ℝ} {H : ℝ → ℝ}
    (hAB : A ≤ B)
    (hstep : ∀ x d : ℝ, A ≤ d → d ≤ B →
      A ≤ H (x + d) - H x ∧ H (x + d) - H x ≤ B) :
    ∀ a b : ℕ, ∀ x t : ℝ,
      (a : ℝ) * A - (b : ℝ) * B ≤ t →
      t ≤ (a : ℝ) * B - (b : ℝ) * A →
      (a : ℝ) * A - (b : ℝ) * B ≤ H (x + t) - H x ∧
      H (x + t) - H x ≤ (a : ℝ) * B - (b : ℝ) * A := by
  intro a
  induction a with
  | zero =>
      intro b
      induction b with
      | zero =>
          intro x t htL htU
          have ht : t = 0 := by norm_num at htL htU ⊢; linarith
          subst t
          constructor <;> simp
      | succ b ihb =>
          intro x t htL htU
          let L0 : ℝ := - (b : ℝ) * B
          let U0 : ℝ := - (b : ℝ) * A
          let e : ℝ := max A (L0 - t)
          have hL0U0 : L0 ≤ U0 := by
            dsimp [L0, U0]
            have hbnonneg : 0 ≤ (b : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hAB hbnonneg]
          have heA : A ≤ e := le_max_left _ _
          have heB : e ≤ B := by
            apply max_le hAB
            dsimp [L0] at htL ⊢
            norm_num at htL ⊢
            linarith
          have heU : e ≤ U0 - t := by
            apply max_le
            · dsimp [U0] at htU ⊢
              norm_num at htU ⊢
              linarith
            · linarith [hL0U0]
          have htL0 : L0 ≤ t + e := by
            dsimp [e]
            have : L0 - t ≤ max A (L0 - t) := le_max_right _ _
            linarith
          have htU0 : t + e ≤ U0 := by linarith
          have hrec := ihb x (t + e) (by simpa [L0] using htL0)
            (by simpa [U0] using htU0)
          have hst := hstep (x + t) e heA heB
          have hst' : A ≤ H (x + (t + e)) - H (x + t) ∧
              H (x + (t + e)) - H (x + t) ≤ B := by
            convert hst using 1 <;> ring_nf
          have hdecomp : H (x + t) - H x =
              (H (x + (t + e)) - H x) -
                (H (x + (t + e)) - H (x + t)) := by ring_nf
          have htargetL : (0 : ℝ) * A - ((b + 1 : ℕ) : ℝ) * B =
              ((0 : ℝ) * A - (b : ℝ) * B) - B := by
            norm_num [Nat.cast_add, Nat.cast_one]
            ring
          have htargetU : (0 : ℝ) * B - ((b + 1 : ℕ) : ℝ) * A =
              ((0 : ℝ) * B - (b : ℝ) * A) - A := by
            norm_num [Nat.cast_add, Nat.cast_one]
            ring
          constructor
          · rw [hdecomp]
            nlinarith [hrec.1, hst'.2, htargetL]
          · rw [hdecomp]
            nlinarith [hrec.2, hst'.1, htargetU]
  | succ a iha =>
      intro b x t htL htU
      let L0 : ℝ := (a : ℝ) * A - (b : ℝ) * B
      let U0 : ℝ := (a : ℝ) * B - (b : ℝ) * A
      let d : ℝ := max A (t - U0)
      have hL0U0 : L0 ≤ U0 := by
        dsimp [L0, U0]
        have hanonneg : 0 ≤ (a : ℝ) := by positivity
        have hbnonneg : 0 ≤ (b : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hAB hanonneg,
          mul_le_mul_of_nonneg_left hAB hbnonneg]
      have hdA : A ≤ d := le_max_left _ _
      have hdB : d ≤ B := by
        apply max_le hAB
        dsimp [U0] at htU ⊢
        norm_num at htU ⊢
        linarith
      have hdL : d ≤ t - L0 := by
        apply max_le
        · dsimp [L0] at htL ⊢
          norm_num at htL ⊢
          linarith
        · linarith [hL0U0]
      have htL0 : L0 ≤ t - d := by linarith
      have htU0 : t - d ≤ U0 := by
        dsimp [d]
        have : t - U0 ≤ max A (t - U0) := le_max_right _ _
        linarith
      have hrec := iha b x (t - d) (by simpa [L0] using htL0)
        (by simpa [U0] using htU0)
      have hst := hstep (x + (t - d)) d hdA hdB
      have hstep' : A ≤ H (x + t) - H (x + (t - d)) ∧
          H (x + t) - H (x + (t - d)) ≤ B := by
        convert hst using 1 <;> ring_nf
      have hdecomp : H (x + t) - H x =
          (H (x + (t - d)) - H x) +
            (H (x + t) - H (x + (t - d))) := by ring_nf
      have htargetL : (((a + 1 : ℕ) : ℝ) * A - (b : ℝ) * B) =
          ((a : ℝ) * A - (b : ℝ) * B) + A := by
        norm_num [Nat.cast_add, Nat.cast_one]
        ring
      have htargetU : (((a + 1 : ℕ) : ℝ) * B - (b : ℝ) * A) =
          ((a : ℝ) * B - (b : ℝ) * A) + B := by
        norm_num [Nat.cast_add, Nat.cast_one]
        ring
      constructor
      · rw [hdecomp]
        nlinarith [hrec.1, hstep'.1, htargetL]
      · rw [hdecomp]
        nlinarith [hrec.2, hstep'.2, htargetU]

private lemma putnam_2016_b5_increment_eq {A B : ℝ} {H : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : A < B) (hirr : Irrational (B / A))
    (hstep : ∀ x d : ℝ, A ≤ d → d ≤ B →
      A ≤ H (x + d) - H x ∧ H (x + d) - H x ≤ B) :
    ∀ x t : ℝ, H (x + t) - H x = t := by
  have hinterval := putnam_2016_b5_increment_interval hAB.le hstep
  intro x t
  have upper_bound : ∀ ε : ℝ, 0 < ε → H (x + t) - H x < t + ε := by
    intro ε hε
    let η : ℝ := min ε ((B - A) / 2)
    have hηpos : 0 < η := lt_min hε (half_pos (sub_pos.mpr hAB))
    obtain ⟨a, b, ha_pos, htu, huε⟩ :=
      putnam_2016_b5_dense_upper_endpoint hA hB hirr hηpos (t := t)
    let U : ℝ := (a : ℝ) * B - (b : ℝ) * A
    let L : ℝ := (a : ℝ) * A - (b : ℝ) * B
    have hη_le_eps : η ≤ ε := min_le_left ε ((B - A) / 2)
    have hη_lt_width : η < B - A := by
      have hhalf : (B - A) / 2 < B - A := by linarith
      exact lt_of_le_of_lt (min_le_right ε ((B - A) / 2)) hhalf
    have hwidth : U - L = ((a : ℝ) + (b : ℝ)) * (B - A) := by
      dsimp [U, L]
      ring
    have hwidth_ge : B - A ≤ U - L := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
      have hb0 : 0 ≤ (b : ℝ) := by positivity
      nlinarith [hwidth, sub_pos.mpr hAB]
    have hLle : L ≤ t := by
      nlinarith [hwidth_ge, hη_lt_width, huε]
    have hbnd := hinterval a b x t hLle (le_of_lt (by simpa [U] using htu))
    nlinarith [hbnd.2, huε, hη_le_eps]
  have lower_bound : ∀ ε : ℝ, 0 < ε → t - ε < H (x + t) - H x := by
    intro ε hε
    let η : ℝ := min ε ((B - A) / 2)
    have hηpos : 0 < η := lt_min hε (half_pos (sub_pos.mpr hAB))
    obtain ⟨a, b, ha_pos, hneg_lt, hneg_eps⟩ :=
      putnam_2016_b5_dense_upper_endpoint hA hB hirr hηpos (t := -t)
    let L : ℝ := (b : ℝ) * A - (a : ℝ) * B
    let U : ℝ := (b : ℝ) * B - (a : ℝ) * A
    have hη_le_eps : η ≤ ε := min_le_left ε ((B - A) / 2)
    have hη_lt_width : η < B - A := by
      have hhalf : (B - A) / 2 < B - A := by linarith
      exact lt_of_le_of_lt (min_le_right ε ((B - A) / 2)) hhalf
    have hL_gt : t - η < L := by
      dsimp [L] at *
      nlinarith
    have hLle : L ≤ t := by
      dsimp [L] at *
      nlinarith
    have hwidth : U - L = ((a : ℝ) + (b : ℝ)) * (B - A) := by
      dsimp [U, L]
      ring
    have hwidth_ge : B - A ≤ U - L := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
      have hb0 : 0 ≤ (b : ℝ) := by positivity
      nlinarith [hwidth, sub_pos.mpr hAB]
    have hUge : t ≤ U := by
      dsimp [U, L]
      nlinarith [hwidth_ge, hη_lt_width, hL_gt]
    have hbnd := hinterval b a x t hLle hUge
    nlinarith [hbnd.1, hL_gt, hη_le_eps]
  apply le_antisymm
  · by_contra hnot
    have hlt : t < H (x + t) - H x := lt_of_not_ge hnot
    have hpos : 0 < (H (x + t) - H x - t) / 2 := by linarith
    have hup := upper_bound ((H (x + t) - H x - t) / 2) hpos
    linarith
  · by_contra hnot
    have hlt : H (x + t) - H x < t := lt_of_not_ge hnot
    have hpos : 0 < (t - (H (x + t) - H x)) / 2 := by linarith
    have hlo := lower_bound ((t - (H (x + t) - H x)) / 2) hpos
    linarith

private lemma putnam_2016_b5_rpow_sq {x c : ℝ} (hx : 0 < x) :
    (x ^ c) ^ (2 : ℕ) = (x ^ (2 : ℕ)) ^ c := by
  calc
    (x ^ c) ^ (2 : ℕ) = (x ^ c) ^ (2 : ℝ) :=
      (Real.rpow_natCast (x ^ c) 2).symm
    _ = x ^ (c * 2) := (Real.rpow_mul hx.le c 2).symm
    _ = x ^ (2 * c) := by ring_nf
    _ = (x ^ (2 : ℝ)) ^ c := Real.rpow_mul hx.le 2 c
    _ = (x ^ (2 : ℕ)) ^ c := congrArg (fun z : ℝ => z ^ c) (Real.rpow_natCast x 2)

private lemma putnam_2016_b5_rpow_cube {x c : ℝ} (hx : 0 < x) :
    (x ^ c) ^ (3 : ℕ) = (x ^ (3 : ℕ)) ^ c := by
  calc
    (x ^ c) ^ (3 : ℕ) = (x ^ c) ^ (3 : ℝ) :=
      (Real.rpow_natCast (x ^ c) 3).symm
    _ = x ^ (c * 3) := (Real.rpow_mul hx.le c 3).symm
    _ = x ^ (3 * c) := by ring_nf
    _ = (x ^ (3 : ℝ)) ^ c := Real.rpow_mul hx.le 3 c
    _ = (x ^ (3 : ℕ)) ^ c := congrArg (fun z : ℝ => z ^ c) (Real.rpow_natCast x 3)

/--
Find all functions $f$ from the interval $(1,\infty)$ to $(1,\infty)$ with the following property: if $x,y \in (1,\infty)$ and $x^2 \leq y \leq x^3$, then $(f(x))^2 \leq f(y) \leq (f(x))^3$.
-/
theorem putnam_2016_b5
  (f : Set.Ioi (1 : ℝ) → Set.Ioi (1 : ℝ)) :
  f ∈ putnam_2016_b5_solution ↔
    (∀ x y : Set.Ioi (1 : ℝ), ((x : ℝ) ^ 2 ≤ y ∧ y ≤ (x : ℝ) ^ 3) → ((f x : ℝ) ^ 2 ≤ f y ∧ f y ≤ (f x : ℝ) ^ 3)) := by
  constructor
  · rintro ⟨c, hcpos, hfc⟩ x y hxy
    have hxpos : 0 < (x : ℝ) := lt_trans zero_lt_one (Set.mem_Ioi.mp x.property)
    have hypos : 0 < (y : ℝ) := lt_trans zero_lt_one (Set.mem_Ioi.mp y.property)
    have hcle : 0 ≤ c := le_of_lt hcpos
    have hleft_base : ((x : ℝ) ^ (2 : ℕ)) ^ c ≤ (y : ℝ) ^ c :=
      Real.rpow_le_rpow (sq_nonneg (x : ℝ)) hxy.1 hcle
    have hright_base : (y : ℝ) ^ c ≤ ((x : ℝ) ^ (3 : ℕ)) ^ c :=
      Real.rpow_le_rpow hypos.le hxy.2 hcle
    constructor
    · rw [hfc x, hfc y]
      rwa [putnam_2016_b5_rpow_sq hxpos]
    · rw [hfc x, hfc y]
      rwa [putnam_2016_b5_rpow_cube hxpos]
  · intro hprop
    let X : ℝ → Set.Ioi (1 : ℝ) :=
      fun s => ⟨Real.exp (Real.exp s), by
        exact Real.one_lt_exp_iff.mpr (Real.exp_pos s)⟩
    let H : ℝ → ℝ :=
      fun s => Real.log (Real.log ((f (X s) : Set.Ioi (1 : ℝ)) : ℝ))
    let A : ℝ := Real.log 2
    let B : ℝ := Real.log 3
    have hApos : 0 < A := Real.log_pos (by norm_num)
    have hBpos : 0 < B := Real.log_pos (by norm_num)
    have hABlt : A < B := by
      dsimp [A, B]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hirr : Irrational (B / A) := by
      dsimp [A, B]
      exact putnam_2016_b5_log_three_div_log_two_irrational
    have hstep : ∀ s d : ℝ, A ≤ d → d ≤ B →
        A ≤ H (s + d) - H s ∧ H (s + d) - H s ≤ B := by
      intro s d hdA hdB
      have hed_lower : (2 : ℝ) ≤ Real.exp d := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by simpa [A] using hdA)
      have hed_upper : Real.exp d ≤ (3 : ℝ) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        exact Real.exp_le_exp.mpr (by simpa [B] using hdB)
      have hxy : ((X s : ℝ) ^ 2 ≤ (X (s + d) : ℝ) ∧
          (X (s + d) : ℝ) ≤ (X s : ℝ) ^ 3) := by
        have hspos : 0 < Real.exp s := Real.exp_pos s
        constructor
        · calc
            (X s : ℝ) ^ 2 = Real.exp (2 * Real.exp s) := by
              change (Real.exp (Real.exp s)) ^ 2 = Real.exp (2 * Real.exp s)
              rw [← Real.exp_nat_mul]
              norm_num [mul_comm]
            _ ≤ Real.exp (Real.exp (s + d)) := by
              apply Real.exp_le_exp.mpr
              rw [Real.exp_add]
              nlinarith
            _ = (X (s + d) : ℝ) := rfl
        · calc
            (X (s + d) : ℝ) = Real.exp (Real.exp (s + d)) := rfl
            _ ≤ Real.exp (3 * Real.exp s) := by
              apply Real.exp_le_exp.mpr
              rw [Real.exp_add]
              nlinarith
            _ = (X s : ℝ) ^ 3 := by
              change Real.exp (3 * Real.exp s) = (Real.exp (Real.exp s)) ^ 3
              rw [← Real.exp_nat_mul]
              norm_num [mul_comm]
      have hfxy := hprop (X s) (X (s + d)) hxy
      have hfxpos : 0 < ((f (X s) : Set.Ioi (1 : ℝ)) : ℝ) :=
        lt_trans zero_lt_one (Set.mem_Ioi.mp (f (X s)).property)
      have hfypos : 0 < ((f (X (s + d)) : Set.Ioi (1 : ℝ)) : ℝ) :=
        lt_trans zero_lt_one (Set.mem_Ioi.mp (f (X (s + d))).property)
      have hlogfxpos : 0 < Real.log (((f (X s) : Set.Ioi (1 : ℝ)) : ℝ)) :=
        Real.log_pos (f (X s)).property
      have hlogfypos : 0 < Real.log (((f (X (s + d)) : Set.Ioi (1 : ℝ)) : ℝ)) :=
        Real.log_pos (f (X (s + d))).property
      have hlog_lower : 2 * Real.log (((f (X s) : Set.Ioi (1 : ℝ)) : ℝ)) ≤
          Real.log (((f (X (s + d)) : Set.Ioi (1 : ℝ)) : ℝ)) := by
        have := Real.log_le_log (sq_pos_of_pos hfxpos) hfxy.1
        simpa [Real.log_pow] using this
      have hlog_upper : Real.log (((f (X (s + d)) : Set.Ioi (1 : ℝ)) : ℝ)) ≤
          3 * Real.log (((f (X s) : Set.Ioi (1 : ℝ)) : ℝ)) := by
        have := Real.log_le_log hfypos hfxy.2
        simpa [Real.log_pow] using this
      constructor
      · have := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hlogfxpos)
          hlog_lower
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogfxpos.ne'] at this
        dsimp [H, A]
        linarith
      · have := Real.log_le_log hlogfypos hlog_upper
        rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hlogfxpos.ne'] at this
        dsimp [H, B]
        linarith
    have hHincr : ∀ s t : ℝ, H (s + t) - H s = t :=
      putnam_2016_b5_increment_eq hApos hBpos hABlt hirr hstep
    let c : ℝ := Real.exp (H 0)
    refine ⟨c, Real.exp_pos (H 0), ?_⟩
    intro x
    have hxpos : 0 < (x : ℝ) := lt_trans zero_lt_one (Set.mem_Ioi.mp x.property)
    have hxlogpos : 0 < Real.log (x : ℝ) := Real.log_pos x.property
    let s : ℝ := Real.log (Real.log (x : ℝ))
    have hXs : X s = x := by
      apply Subtype.ext
      dsimp [X, s]
      rw [Real.exp_log hxlogpos, Real.exp_log hxpos]
    have hHlin : H s = s + H 0 := by
      have := hHincr 0 s
      have hsub : H s - H 0 = s := by simpa using this
      linarith
    have hHpoint : Real.log (Real.log (((f x : Set.Ioi (1 : ℝ)) : ℝ))) =
        Real.log (Real.log (x : ℝ)) + H 0 := by
      simpa [H, s, hXs] using hHlin
    have hlogf : Real.log (((f x : Set.Ioi (1 : ℝ)) : ℝ)) =
        c * Real.log (x : ℝ) := by
      have hcong := congrArg Real.exp hHpoint
      rw [Real.exp_log (Real.log_pos (f x).property), Real.exp_add,
        Real.exp_log hxlogpos] at hcong
      have hc : c = Real.exp (H 0) := rfl
      nlinarith
    calc
      ((f x : Set.Ioi (1 : ℝ)) : ℝ) =
          Real.exp (Real.log (((f x : Set.Ioi (1 : ℝ)) : ℝ))) := by
        have hfxpos_final : 0 < (((f x : Set.Ioi (1 : ℝ)) : ℝ)) :=
          lt_trans zero_lt_one (Set.mem_Ioi.mp (f x).property)
        rw [Real.exp_log hfxpos_final]
      _ = Real.exp (Real.log (x : ℝ) * c) := by
        rw [hlogf]
        ring_nf
      _ = (x : ℝ) ^ c := by
        rw [Real.rpow_def_of_pos hxpos]
