import Mathlib

open Topology Filter Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

lemma putnam_2011_a6_gset_card {G : Type*} (gset : Set G) (k : ℕ)
    (hk : gset.encard = k) :
    letI : Fintype gset := (Set.finite_of_encard_eq_coe hk).fintype
    Fintype.card gset = k := by
  classical
  letI : Fintype gset := (Set.finite_of_encard_eq_coe hk).fintype
  have hcard : gset.encard = (Fintype.card gset : ℕ∞) := by
    rw [Set.encard_eq_coe_toFinset_card]
    rw [Set.toFinset_card]
  exact ENat.coe_inj.mp (hcard.symm.trans hk)

lemma putnam_2011_a6_char_prod {G : Type*} [CommGroup G] {m : ℕ} (f : Fin m → G)
    (ψ : AddChar (Additive G) ℂ) :
    ψ (Additive.ofMul (∏ i : Fin m, f i)) =
      ∏ i : Fin m, ψ (Additive.ofMul (f i)) := by
  rw [show (Additive.ofMul (∏ i : Fin m, f i) : Additive G) =
      ∑ i : Fin m, Additive.ofMul (f i) by simp]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma putnam_2011_a6_count_complex {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (b : β) :
    (({a : α | g a = b}.ncard : ℂ)) =
      ∑ a : α, if g a = b then (1 : ℂ) else 0 := by
  rw [Set.ncard_eq_toFinset_card']
  rw [Set.toFinset_card]
  rw [Fintype.card_subtype]
  rw [Finset.card_filter]
  norm_num

lemma putnam_2011_a6_prob_expect {G : Type*} [CommGroup G] [DecidableEq G]
    {gset : Set G} [Fintype gset] {k m : ℕ}
    (hgcard : Fintype.card gset = k) (x : G) :
    ((({f : Fin m → gset | (∏ i : Fin m, (f i).1) = x}.ncard : ℝ) /
          k ^ m : ℝ) : ℂ)
      = 𝔼 f : Fin m → gset,
          if (∏ i : Fin m, (f i).1) = x then (1 : ℂ) else 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  rw [Complex.ofReal_div]
  norm_num only [Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [putnam_2011_a6_count_complex]
  rw [Fintype.card_fun]
  rw [hgcard]
  simp

lemma putnam_2011_a6_kernel {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (Fintype.card G : ℂ)⁻¹ *
      (∑ ψ : AddChar (Additive G) ℂ,
        ψ (Additive.ofMul y) * ψ (- Additive.ofMul x))
      = if y = x then 1 else 0 := by
  classical
  have hsum :
      (∑ ψ : AddChar (Additive G) ℂ,
        ψ (Additive.ofMul y) * ψ (- Additive.ofMul x)) =
      ∑ ψ : AddChar (Additive G) ℂ,
        ψ (Additive.ofMul y - Additive.ofMul x) := by
    apply Finset.sum_congr rfl
    intro ψ hψ
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [hsum]
  rw [AddChar.sum_apply_eq_ite]
  by_cases h : y = x
  · subst h
    simp
  · have hne : (Additive.ofMul y - Additive.ofMul x : Additive G) ≠ 0 := by
      intro hz
      have hz' : y / x = 1 := by
        simpa using congrArg Additive.toMul hz
      exact h (div_eq_one.mp hz')
    simp [hne, h]

lemma putnam_2011_a6_rearrange {δ χ : Type*} [Fintype δ] [Fintype χ]
    (c : ℂ) (H : δ → χ → ℂ) (K : χ → ℂ) :
    c * (∑ ψ : χ, (𝔼 f : δ, H f ψ) * K ψ)
      = 𝔼 f : δ, c * (∑ ψ : χ, H f ψ * K ψ) := by
  classical
  calc
    c * (∑ ψ : χ, (𝔼 f : δ, H f ψ) * K ψ)
        = c * (∑ ψ : χ, 𝔼 f : δ, H f ψ * K ψ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro ψ hψ
          rw [Finset.expect_mul]
    _ = c * (𝔼 f : δ, ∑ ψ : χ, H f ψ * K ψ) := by
          rw [Finset.expect_sum_comm]
    _ = 𝔼 f : δ, c * (∑ ψ : χ, H f ψ * K ψ) := by
          rw [Finset.mul_expect]

lemma putnam_2011_a6_prob_fourier {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {gset : Set G} [Fintype gset] (m : ℕ) (x : G) :
    (𝔼 f : Fin m → gset,
          if (∏ i : Fin m, (f i).1) = x then (1 : ℂ) else 0)
      = (Fintype.card G : ℂ)⁻¹ *
          ∑ ψ : AddChar (Additive G) ℂ,
            (𝔼 a : gset, ψ (Additive.ofMul a.1)) ^ m * ψ (- Additive.ofMul x) := by
  classical
  symm
  simp_rw [show ∀ ψ : AddChar (Additive G) ℂ,
      (𝔼 a : gset, ψ (Additive.ofMul a.1)) ^ m =
        𝔼 f : Fin m → gset, ψ (Additive.ofMul (∏ i : Fin m, (f i).1)) by
      intro ψ
      calc
        (𝔼 a : gset, ψ (Additive.ofMul a.1)) ^ m
            = 𝔼 f : Fin m → gset,
                ∏ i : Fin m, ψ (Additive.ofMul (f i).1) := by
              simpa using (Finset.expect_pow (s := (Finset.univ : Finset gset))
                (f := fun a : gset => ψ (Additive.ofMul a.1)) m)
        _ = 𝔼 f : Fin m → gset,
              ψ (Additive.ofMul (∏ i : Fin m, (f i).1)) := by
              apply Finset.expect_congr rfl
              intro f hf
              rw [putnam_2011_a6_char_prod]]
  rw [putnam_2011_a6_rearrange]
  apply Finset.expect_congr rfl
  intro f hf
  exact putnam_2011_a6_kernel (x := x) (y := ∏ i : Fin m, (f i).1)

lemma putnam_2011_a6_exists_char_not_one_on_gset
    {G : Type*} [CommGroup G] [Fintype G]
    {gset : Set G}
    (hgsetgen : Subgroup.closure gset = ⊤)
    {ψ : AddChar (Additive G) ℂ} (hψ : ψ ≠ 0) :
    ∃ a ∈ gset, ψ (Additive.ofMul a) ≠ 1 := by
  classical
  by_contra! h
  let H : Subgroup G :=
    { carrier := {x : G | ψ (Additive.ofMul x) = 1}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change ψ (Additive.ofMul (x * y)) = 1
        rw [show (Additive.ofMul (x * y) : Additive G) =
          Additive.ofMul x + Additive.ofMul y by rfl]
        rw [AddChar.map_add_eq_mul, hx, hy, one_mul]
      inv_mem' := by
        intro x hx
        change ψ (Additive.ofMul x⁻¹) = 1
        rw [show (Additive.ofMul x⁻¹ : Additive G) = - Additive.ofMul x by rfl]
        rw [AddChar.map_neg_eq_inv, hx, inv_one] }
  have hsubset : gset ≤ H := by
    intro x hx
    exact h x hx
  have hle : Subgroup.closure gset ≤ H := (Subgroup.closure_le H).mpr hsubset
  have htop : (⊤ : Subgroup G) ≤ H := by
    simpa [hgsetgen] using hle
  have hallG : ∀ x : G, ψ (Additive.ofMul x) = 1 := by
    intro x
    exact htop trivial
  apply hψ
  rw [AddChar.eq_zero_iff]
  intro a
  simpa using hallG (Additive.toMul a)

lemma putnam_2011_a6_avg_norm_lt_one
    {G : Type*} [CommGroup G] [Fintype G]
    {gset : Set G} [Fintype gset] {k : ℕ}
    (hgcard : Fintype.card gset = k)
    (hgset1 : 1 ∈ gset)
    (hgsetgen : Subgroup.closure gset = ⊤)
    {ψ : AddChar (Additive G) ℂ} (hψ : ψ ≠ 0) :
    ‖(𝔼 a : gset, ψ (Additive.ofMul a.1))‖ < 1 := by
  classical
  have hkpos : 0 < k := by
    rw [← hgcard]
    exact Fintype.card_pos_iff.mpr ⟨⟨1, hgset1⟩⟩
  obtain ⟨a, ha, haneq⟩ :=
    putnam_2011_a6_exists_char_not_one_on_gset (G := G) hgsetgen hψ
  let i : gset := ⟨1, hgset1⟩
  let j : gset := ⟨a, ha⟩
  have hij : (fun a : gset => ψ (Additive.ofMul a.1)) i ≠
      (fun a : gset => ψ (Additive.ofMul a.1)) j := by
    dsimp [i, j]
    simpa using haneq.symm
  have h0 : ∀ x ∈ (Finset.univ : Finset gset), 0 ≤ ((k : ℝ)⁻¹) := by
    intro x hx
    exact inv_nonneg.mpr (Nat.cast_nonneg k)
  have h1 : (∑ x ∈ (Finset.univ : Finset gset), ((k : ℝ)⁻¹)) = 1 := by
    simp [hgcard, hkpos.ne']
  have hi0 : ((k : ℝ)⁻¹) ≠ 0 := by
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hkpos.ne')
  have hz : ∀ x ∈ (Finset.univ : Finset gset),
      ‖ψ (Additive.ofMul x.1)‖ ≤ (1 : ℝ) := by
    intro x hx
    rw [AddChar.norm_apply]
  have hstrict := norm_sum_lt_of_strictConvexSpace (t := (Finset.univ : Finset gset))
      (w := fun _ : gset => ((k : ℝ)⁻¹)) (r := (1 : ℝ))
      (z := fun x : gset => ψ (Additive.ofMul x.1)) h0 h1
      (i := i) (j := j) (by simp [i]) (by simp [j]) hij hi0 hi0 hz
  convert hstrict using 2
  rw [Fintype.expect_eq_sum_div_card]
  rw [hgcard]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Complex.real_smul, Complex.ofReal_inv]
  norm_num
  ring_nf

lemma putnam_2011_a6_wInner_sum_left {ι β : Type*} [Fintype ι] [DecidableEq β]
    {w : ι → ℝ} (s : Finset β) (u : β → ι → ℂ) (v : ι → ℂ) :
    ⟪(∑ b ∈ s, u b), v⟫_[ℂ, w] = ∑ b ∈ s, ⟪u b, v⟫_[ℂ, w] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, RCLike.wInner_add_left, ih]

lemma putnam_2011_a6_wInner_sum_right {ι β : Type*} [Fintype ι] [DecidableEq β]
    {w : ι → ℝ} (s : Finset β) (u : ι → ℂ) (v : β → ι → ℂ) :
    ⟪u, (∑ b ∈ s, v b)⟫_[ℂ, w] = ∑ b ∈ s, ⟪u, v b⟫_[ℂ, w] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, RCLike.wInner_add_right, ih]

lemma putnam_2011_a6_parseval_inv {A : Type*} [AddCommGroup A] [Fintype A]
    (c : AddChar A ℂ → ℂ) :
    ⟪(∑ ψ : AddChar A ℂ, c ψ • ((ψ⁻¹ : AddChar A ℂ) : A → ℂ)),
      (∑ ψ : AddChar A ℂ, c ψ • ((ψ⁻¹ : AddChar A ℂ) : A → ℂ))⟫ₙ_[ℂ]
      = ∑ ψ : AddChar A ℂ, conj (c ψ) * c ψ := by
  classical
  rw [putnam_2011_a6_wInner_sum_left]
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [putnam_2011_a6_wInner_sum_right]
  calc
    (∑ φ : AddChar A ℂ,
        ⟪c ψ • ((ψ⁻¹ : AddChar A ℂ) : A → ℂ),
          c φ • ((φ⁻¹ : AddChar A ℂ) : A → ℂ)⟫ₙ_[ℂ])
        = ∑ φ : AddChar A ℂ,
            conj (c ψ) * c φ *
              ⟪((ψ⁻¹ : AddChar A ℂ) : A → ℂ),
                ((φ⁻¹ : AddChar A ℂ) : A → ℂ)⟫ₙ_[ℂ] := by
          apply Finset.sum_congr rfl
          intro φ hφ
          rw [RCLike.wInner_smul_left, RCLike.wInner_smul_right]
          simp [mul_assoc]
    _ = conj (c ψ) * c ψ := by
          simp [AddChar.wInner_cWeight_eq_boole]

lemma putnam_2011_a6_sum_if_ne_zero_mul {X : Type*} [Fintype X] [DecidableEq X]
    [Zero X] (F K : X → ℂ) (hK0 : K 0 = 1) :
    (∑ x : X, (if x = 0 then 0 else F x) * K x) =
      ∑ x : X, F x * K x - F 0 := by
  classical
  have hif : (∑ x : X, (if x = 0 then 0 else F x) * K x) =
      ∑ x ∈ (Finset.univ : Finset X).filter (fun x => x ≠ 0), F x * K x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : x = 0 <;> simp [h]
  have htotal := Finset.sum_eq_add_sum_diff_singleton
    (s := (Finset.univ : Finset X)) (i := (0 : X)) (by simp) (fun x => F x * K x)
  rw [hif]
  rw [Finset.filter_ne']
  rw [show (Finset.univ : Finset X).erase 0 = (Finset.univ : Finset X) \ {0} by
    ext x; simp]
  rw [show (∑ x : X, F x * K x) =
      F 0 + ∑ x ∈ (Finset.univ : Finset X) \ {0}, F x * K x by
    simp [hK0] at htotal ⊢]
  abel

lemma putnam_2011_a6_winner_real_sum {G : Type*} [Fintype G] (r : G → ℝ) :
    ((Fintype.card G : ℂ) *
      ⟪(fun a : Additive G => (r (Additive.toMul a) : ℂ)),
        (fun a : Additive G => (r (Additive.toMul a) : ℂ))⟫ₙ_[ℂ])
      = ((∑ x : G, (r x) ^ 2 : ℝ) : ℂ) := by
  classical
  rw [RCLike.wInner_cWeight_eq_expect]
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr Additive.toMul
  rw [← hcard]
  rw [Fintype.card_mul_expect]
  have hsum :
      (∑ i : Additive G,
        ⟪(r (Additive.toMul i) : ℂ), (r (Additive.toMul i) : ℂ)⟫_ℂ)
      = ∑ x : G, ((r x) ^ 2 : ℂ) := by
    rw [← (Additive.ofMul : G ≃ Additive G).sum_comp]
    apply Finset.sum_congr rfl
    intro x hx
    simpa using (show ⟪(r x : ℂ), (r x : ℂ)⟫_ℂ =
        (((r x) ^ 2 : ℝ) : ℂ) by
      rw [RCLike.inner_apply]
      simp [pow_two])
  rw [hsum]
  simp [Complex.ofReal_pow]

lemma putnam_2011_a6_coeff_scalar (z : ℂ) (N : ℕ) (hN : N ≠ 0) :
    (N : ℂ) * (conj ((N : ℂ)⁻¹ * z) * ((N : ℂ)⁻¹ * z)) =
      (1 / (N : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) := by
  rw [← Complex.normSq_eq_conj_mul_self]
  rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast]
  rw [Complex.normSq_eq_norm_sq]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [one_div]
  have real_id (a : ℝ) :
      (N : ℝ) * (((N * N : ℕ) : ℝ)⁻¹ * a) = (N : ℝ)⁻¹ * a := by
    norm_num [Nat.cast_mul]
    field_simp [hNr]
  exact_mod_cast real_id (‖z‖ ^ (2 : ℕ))

lemma putnam_2011_a6_coeff_sum {X : Type*} [Fintype X] [DecidableEq X] [Zero X]
    (lam : X → ℂ) (N m : ℕ) (hN : N ≠ 0) :
    ((N : ℂ) * ∑ ψ : X,
      conj (if ψ = 0 then 0 else (N : ℂ)⁻¹ * lam ψ ^ m) *
        (if ψ = 0 then 0 else (N : ℂ)⁻¹ * lam ψ ^ m))
      = (((1 / (N : ℝ)) * ∑ ψ : X,
          if ψ = 0 then 0 else ‖lam ψ‖ ^ (2 * m)) : ℂ) := by
  classical
  rw [Finset.mul_sum]
  change (∑ ψ : X, (N : ℂ) *
      (conj (if ψ = 0 then 0 else (N : ℂ)⁻¹ * lam ψ ^ m) *
        (if ψ = 0 then 0 else (N : ℂ)⁻¹ * lam ψ ^ m))) =
    ((1 / (N : ℝ) : ℂ) *
      ((∑ ψ : X, if ψ = 0 then 0 else ‖lam ψ‖ ^ (2 * m) : ℝ) : ℂ))
  rw [Complex.ofReal_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ hψ
  by_cases h : ψ = 0
  · simp [h]
  · simp only [if_neg h]
    rw [putnam_2011_a6_coeff_scalar (lam ψ ^ m) N hN]
    congr 1
    rw [Complex.norm_pow]
    rw [← pow_mul]
    ring_nf

lemma putnam_2011_a6_tendsto_ratio_pow {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hb0 : 0 < b) :
    Tendsto (fun m : ℕ => (a / b) ^ (2 * m)) atTop (𝓝 0) := by
  have h0 : 0 ≤ a / b := div_nonneg ha0 hb0.le
  have h1 : a / b < 1 := (div_lt_one hb0).mpr hab
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp
    (Filter.tendsto_atTop_mono
      (fun m : ℕ => Nat.le_mul_of_pos_left m (by norm_num : 0 < 2)) Filter.tendsto_id)

lemma putnam_2011_a6_finite_spectral_limit {X : Type*} [Fintype X] [DecidableEq X]
    [Zero X] (r : X → ℝ)
    (hr0 : ∀ x, 0 ≤ r x)
    (hrlt : ∀ x, x ≠ 0 → r x < 1)
    (hex : ∃ x, x ≠ 0 ∧ 0 < r x)
    {N : ℝ} (hNpos : 0 < N) :
    ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      Tendsto (fun m : ℕ => (1 / b ^ (2 * m)) * ((1 / N) *
        (∑ x : X, if x = 0 then 0 else (r x) ^ (2 * m)))) atTop (𝓝 C) := by
  classical
  let S : Finset X := Finset.univ.filter (fun x => x ≠ 0 ∧ 0 < r x)
  have hSnon : S.Nonempty := by
    rcases hex with ⟨x, hx0, hxpos⟩
    exact ⟨x, by simp [S, hx0, hxpos]⟩
  obtain ⟨x0, hx0S, hx0max⟩ := Finset.exists_max_image S r hSnon
  let b : ℝ := r x0
  have hx0S_props : x0 ≠ 0 ∧ 0 < r x0 := by simpa [S] using hx0S
  have hx0_ne : x0 ≠ 0 := hx0S_props.1
  have hbpos : 0 < b := by simpa [b] using hx0S_props.2
  have hblt : b < 1 := hrlt x0 hx0_ne
  let top : Finset X := S.filter (fun x => r x = b)
  have htop_non : top.Nonempty := by
    refine ⟨x0, ?_⟩
    simp [top, hx0S, b]
  let C : ℝ := (1 / N) * top.card
  refine ⟨b, ⟨hbpos, hblt⟩, C, ?_, ?_⟩
  · have hcardpos : 0 < (top.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr htop_non
    positivity
  · have hterm : ∀ x : X,
        Tendsto (fun m : ℕ =>
          (if x = 0 then 0 else (1 / b ^ (2 * m)) * (r x) ^ (2 * m))) atTop
          (𝓝 (if x ∈ top then 1 else 0 : ℝ)) := by
      intro x
      by_cases hxzero : x = 0
      · subst hxzero
        have h0not : (0 : X) ∉ top := by simp [top, S]
        simp [h0not]
      · by_cases hxpos : 0 < r x
        · have hxS : x ∈ S := by simp [S, hxzero, hxpos]
          have hle : r x ≤ b := by simpa [b] using hx0max x hxS
          by_cases hxb : r x = b
          · have htop : x ∈ top := by simp [top, hxS, hxb]
            have heq :
                (fun m : ℕ => (b ^ (2 * m))⁻¹ * (r x) ^ (2 * m)) =
                  fun _ : ℕ => (1 : ℝ) := by
              funext m
              rw [hxb]
              field_simp [pow_ne_zero _ hbpos.ne']
            simp [hxzero, htop, one_div, heq]
          · have hlt : r x < b := lt_of_le_of_ne hle hxb
            have htop : x ∉ top := by simp [top, hxb]
            have htend := putnam_2011_a6_tendsto_ratio_pow (a := r x) (b := b)
              (hr0 x) hlt hbpos
            have heq :
                (fun m : ℕ => (b ^ (2 * m))⁻¹ * (r x) ^ (2 * m)) =
                  fun m : ℕ => (r x / b) ^ (2 * m) := by
              funext m
              rw [div_pow]
              field_simp [pow_ne_zero _ hbpos.ne']
            simpa [hxzero, htop, one_div, heq] using htend
        · have hrx : r x = 0 := le_antisymm (le_of_not_gt hxpos) (hr0 x)
          have htop : x ∉ top := by simp [top, S, hxzero, hrx]
          have hev :
              (fun m : ℕ =>
                (if x = 0 then 0 else (1 / b ^ (2 * m)) * (r x) ^ (2 * m)))
                =ᶠ[atTop] fun _ : ℕ => (0 : ℝ) := by
            refine eventually_atTop.2 ⟨1, ?_⟩
            intro m hm
            have hmpos : 2 * m ≠ 0 := by omega
            simp [hxzero, hrx, hmpos]
          simpa [htop] using Filter.Tendsto.congr' hev.symm tendsto_const_nhds
    have hsum : Tendsto (fun m : ℕ => ∑ x : X,
        (if x = 0 then 0 else (1 / b ^ (2 * m)) * (r x) ^ (2 * m))) atTop
        (𝓝 (∑ x : X, (if x ∈ top then 1 else 0 : ℝ))) := by
      exact tendsto_finset_sum Finset.univ (fun x hx => hterm x)
    have hsumtop : (∑ x : X, (if x ∈ top then 1 else 0 : ℝ)) = top.card := by
      rw [← Finset.sum_filter]
      simp
    have hmain : Tendsto (fun m : ℕ => (1 / N) * ∑ x : X,
        (if x = 0 then 0 else (1 / b ^ (2 * m)) * (r x) ^ (2 * m))) atTop
        (𝓝 C) := by
      simpa [C, hsumtop, mul_comm, mul_left_comm, mul_assoc] using hsum.const_mul (1 / N)
    convert hmain using 1
    ext m
    calc
      (1 / b ^ (2 * m)) *
          ((1 / N) * ∑ x : X, if x = 0 then 0 else r x ^ (2 * m))
          = (1 / N) * ((1 / b ^ (2 * m)) *
              ∑ x : X, if x = 0 then 0 else r x ^ (2 * m)) := by ring
      _ = (1 / N) * (∑ x : X,
              (1 / b ^ (2 * m)) * (if x = 0 then 0 else r x ^ (2 * m))) := by
            rw [Finset.mul_sum]
      _ = (1 / N) * (∑ x : X,
              if x = 0 then 0 else (1 / b ^ (2 * m)) * r x ^ (2 * m)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            by_cases h : x = 0 <;> simp [h]

/--
Let $G$ be an abelian group with $n$ elements, and let $\{g_1=e,g_2,\dots,g_k\} \subsetneq G$ be a (not necessarily minimal) set of distinct generators of $G$. A special die, which randomly selects one of the elements $g_1,g_2,\dots,g_k$ with equal probability, is rolled $m$ times and the selected elements are multiplied to produce an element $g \in G$. Prove that there exists a real number $b \in (0,1)$ such that $\lim_{m \to \infty} \frac{1}{b^{2m}} \sum_{x \in G} (\text{Prob}(g=x)-\frac{1}{n})^2$ is positive and finite.
-/
theorem putnam_2011_a6
(G : Type*) [CommGroup G] [Fintype G]
(n : ℕ)
(gset : Set G)
(k : ℕ)
(mgprob : ℕ → G → ℝ)
(hmgprob : mgprob = (fun (m : ℕ) (x : G) => ({f : Fin m → gset | (∏ i : Fin m, (f i).1) = x}.ncard : ℝ) / k ^ m))
(hn : n = (Fintype.elems : Finset G).card)
(hk : gset.encard = k)
(hgsetprop : k < n)
(hgset1 : 1 ∈ gset)
(hgsetgen : Subgroup.closure gset = ⊤)
: ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, Tendsto (fun m : ℕ => (1 / b ^ (2 * m)) * (∑ x : G, (mgprob m x - 1 / n) ^ 2)) atTop (𝓝 C) :=
by
  classical
  letI : Fintype gset := (Set.finite_of_encard_eq_coe hk).fintype
  have hgcard : Fintype.card gset = k := putnam_2011_a6_gset_card gset k hk
  have hncard : n = Fintype.card G := by simpa using hn
  have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hnpos : 0 < n := by simpa [hncard] using hGpos
  let lam : AddChar (Additive G) ℂ → ℂ :=
    fun ψ => 𝔼 a : gset, ψ (Additive.ofMul a.1)
  haveI : Nonempty gset := ⟨⟨1, hgset1⟩⟩
  have hlam0 : lam 0 = 1 := by simp [lam]
  have hlam_lt : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 → ‖lam ψ‖ < 1 := by
    intro ψ hψ
    exact putnam_2011_a6_avg_norm_lt_one (G := G) (gset := gset)
      (k := k) hgcard hgset1 hgsetgen hψ
  have hproper : ∃ x : G, x ∉ gset := by
    by_contra hnone
    have hall : ∀ x : G, x ∈ gset := by
      intro x
      by_contra hx
      exact hnone ⟨x, hx⟩
    have hset : gset = Set.univ := by
      ext x
      simp [hall x]
    have hcard_eq : Fintype.card gset = Fintype.card G := by
      subst hset
      simp
    have : k = n := by
      rw [← hgcard, hcard_eq, hncard]
    omega
  have hlam_pos : ∃ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 ∧ 0 < ‖lam ψ‖ := by
    by_contra hnone
    push_neg at hnone
    have hallzero : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 → lam ψ = 0 := by
      intro ψ hψ
      exact norm_eq_zero.mp (le_antisymm (hnone ψ hψ) (norm_nonneg _))
    rcases hproper with ⟨x, hxg⟩
    have hprob_zero :
        (𝔼 f : Fin 1 → gset,
          if (∏ i : Fin 1, (f i).1) = x then (1 : ℂ) else 0) = 0 := by
      apply Finset.expect_eq_zero
      intro f hf
      have hne : (f 0).1 ≠ x := by
        intro hfx
        exact hxg (by rw [← hfx]; exact (f 0).2)
      simp [hne]
    have hsum :
        (∑ ψ : AddChar (Additive G) ℂ,
          lam ψ ^ 1 * ψ (- Additive.ofMul x)) = 1 := by
      have hsingle :
          (Finset.univ : Finset (AddChar (Additive G) ℂ)).sum
            (fun ψ => lam ψ ^ 1 * ψ (- Additive.ofMul x)) =
              lam 0 ^ 1 * (0 : AddChar (Additive G) ℂ) (- Additive.ofMul x) := by
        apply Finset.sum_eq_single (0 : AddChar (Additive G) ℂ)
        · intro ψ hψ hne
          have hz := hallzero ψ hne
          simp [hz]
        · intro hnot
          simp at hnot
      simpa [hlam0] using hsingle
    have hfour := putnam_2011_a6_prob_fourier (G := G) (gset := gset) 1 x
    have : (0 : ℂ) = (Fintype.card G : ℂ)⁻¹ := by
      calc
        (0 : ℂ)
            = (𝔼 f : Fin 1 → gset,
                if (∏ i : Fin 1, (f i).1) = x then (1 : ℂ) else 0) := hprob_zero.symm
        _ = (Fintype.card G : ℂ)⁻¹ *
              ∑ ψ : AddChar (Additive G) ℂ,
                lam ψ ^ 1 * ψ (- Additive.ofMul x) := hfour
        _ = (Fintype.card G : ℂ)⁻¹ := by rw [hsum, mul_one]
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr hGpos.ne')) this.symm
  have hspectral := putnam_2011_a6_finite_spectral_limit
    (X := AddChar (Additive G) ℂ) (r := fun ψ => ‖lam ψ‖)
    (hr0 := fun ψ => norm_nonneg _)
    (hrlt := by
      intro ψ hψ
      exact hlam_lt ψ hψ)
    (hex := hlam_pos)
    (N := (n : ℝ)) (by exact_mod_cast hnpos)
  rcases hspectral with ⟨b, hb, C, hCpos, hlim⟩
  refine ⟨b, hb, C, hCpos, ?_⟩
  have hprobC : ∀ m x,
      (mgprob m x : ℂ) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ ψ : AddChar (Additive G) ℂ,
            lam ψ ^ m * ψ (- Additive.ofMul x) := by
    intro m x
    rw [hmgprob]
    calc
      ((({f : Fin m → gset | (∏ i : Fin m, (f i).1) = x}.ncard : ℝ) /
          k ^ m : ℝ) : ℂ)
          = 𝔼 f : Fin m → gset,
              if (∏ i : Fin m, (f i).1) = x then (1 : ℂ) else 0 :=
            putnam_2011_a6_prob_expect (G := G) (gset := gset) (k := k) hgcard x
      _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ ψ : AddChar (Additive G) ℂ,
            lam ψ ^ m * ψ (- Additive.ofMul x) :=
            putnam_2011_a6_prob_fourier (G := G) (gset := gset) m x
  have hL2 : ∀ m : ℕ,
      (∑ x : G, (mgprob m x - 1 / n) ^ 2)
        = (1 / (n : ℝ)) *
          ∑ ψ : AddChar (Additive G) ℂ,
            if ψ = 0 then 0 else ‖lam ψ‖ ^ (2 * m) := by
    intro m
    let coeff : AddChar (Additive G) ℂ → ℂ :=
      fun ψ => if ψ = 0 then 0 else (Fintype.card G : ℂ)⁻¹ * lam ψ ^ m
    have hfun :
        (fun a : Additive G => ((mgprob m (Additive.toMul a) - 1 / n : ℝ) : ℂ)) =
          ∑ ψ : AddChar (Additive G) ℂ,
            coeff ψ • ((ψ⁻¹ : AddChar (Additive G) ℂ) : Additive G → ℂ) := by
      ext a
      have hK0 : ((0 : AddChar (Additive G) ℂ)⁻¹ : AddChar (Additive G) ℂ) a = 1 := by
        simp
      have hsum := putnam_2011_a6_sum_if_ne_zero_mul
        (F := fun ψ : AddChar (Additive G) ℂ =>
          (Fintype.card G : ℂ)⁻¹ * lam ψ ^ m)
        (K := fun ψ : AddChar (Additive G) ℂ =>
          ((ψ⁻¹ : AddChar (Additive G) ℂ) : Additive G → ℂ) a) hK0
      calc
        ((mgprob m (Additive.toMul a) - 1 / n : ℝ) : ℂ)
            = (mgprob m (Additive.toMul a) : ℂ) - (1 / n : ℂ) := by norm_num
        _ = (Fintype.card G : ℂ)⁻¹ *
              ∑ ψ : AddChar (Additive G) ℂ,
                lam ψ ^ m * ψ (- Additive.ofMul (Additive.toMul a)) -
              (Fintype.card G : ℂ)⁻¹ := by
                rw [hprobC m (Additive.toMul a)]
                simp [hncard]
        _ = ∑ ψ : AddChar (Additive G) ℂ,
              coeff ψ * ((ψ⁻¹ : AddChar (Additive G) ℂ) : Additive G → ℂ) a := by
                rw [hsum]
                simp [hlam0, Finset.mul_sum, mul_left_comm, mul_comm]
        _ = (∑ ψ : AddChar (Additive G) ℂ,
              coeff ψ • ((ψ⁻¹ : AddChar (Additive G) ℂ) : Additive G → ℂ)) a := by
                simp
    have hparse := putnam_2011_a6_parseval_inv (A := Additive G) coeff
    rw [← hfun] at hparse
    have hleft := putnam_2011_a6_winner_real_sum
      (G := G) (r := fun x => mgprob m x - 1 / n)
    have hcomplex :
        (((∑ x : G, (mgprob m x - 1 / n) ^ 2) : ℝ) : ℂ) =
          (((1 / (n : ℝ)) *
            ∑ ψ : AddChar (Additive G) ℂ,
              if ψ = 0 then 0 else ‖lam ψ‖ ^ (2 * m)) : ℂ) := by
      rw [← hleft]
      rw [hparse]
      have hcoeff := putnam_2011_a6_coeff_sum
        (lam := lam) (N := Fintype.card G) (m := m) hGpos.ne'
      simpa [coeff, hncard] using hcoeff
    exact Complex.ofReal_injective (by
      simpa [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_mul] using hcomplex)
  refine Filter.Tendsto.congr' ?_ hlim
  exact Filter.Eventually.of_forall fun m => by
    exact congrArg (fun t : ℝ => 1 / b ^ (2 * m) * t) (hL2 m).symm
