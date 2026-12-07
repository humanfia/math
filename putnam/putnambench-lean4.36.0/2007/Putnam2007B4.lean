import Mathlib

open Set Nat Function
open scoped BigOperators ComplexConjugate

namespace Putnam2007B4

open Polynomial Complex

noncomputable def conjPoly (p : Polynomial ℂ) : Polynomial ℂ :=
  p.map (starRingEnd ℂ)

noncomputable def rePoly (p : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).re

noncomputable def imPoly (p : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).im

@[simp] lemma coeff_conjPoly (p : Polynomial ℂ) (k : ℕ) :
    (conjPoly p).coeff k = (starRingEnd ℂ) (p.coeff k) := by
  simp [conjPoly]

@[simp] lemma coeff_rePoly (p : Polynomial ℂ) (k : ℕ) :
    (rePoly p).coeff k = (p.coeff k).re := by
  classical
  rw [rePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h : p.coeff k = 0 <;> simp [h]

@[simp] lemma coeff_imPoly (p : Polynomial ℂ) (k : ℕ) :
    (imPoly p).coeff k = (p.coeff k).im := by
  classical
  rw [imPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h : p.coeff k = 0 <;> simp [h]

@[simp] lemma conjPoly_add (p q : Polynomial ℂ) :
    conjPoly (p + q) = conjPoly p + conjPoly q := by
  simp [conjPoly]

@[simp] lemma conjPoly_mul (p q : Polynomial ℂ) :
    conjPoly (p * q) = conjPoly p * conjPoly q := by
  simp [conjPoly]

@[simp] lemma conjPoly_neg (p : Polynomial ℂ) :
    conjPoly (-p) = -conjPoly p := by
  simp [conjPoly]

@[simp] lemma conjPoly_C (z : ℂ) :
    conjPoly (Polynomial.C z) = Polynomial.C ((starRingEnd ℂ) z) := by
  simp [conjPoly]

@[simp] lemma conjPoly_X :
    conjPoly (Polynomial.X : Polynomial ℂ) = Polynomial.X := by
  simp [conjPoly]

@[simp] lemma conjPoly_map_real (P : Polynomial ℝ) :
    conjPoly (P.map (algebraMap ℝ ℂ)) = P.map (algebraMap ℝ ℂ) := by
  ext k
  simp [conjPoly]

lemma complex_poly_eq_re_add_im (p : Polynomial ℂ) :
    (rePoly p).map (algebraMap ℝ ℂ) +
        Polynomial.C Complex.I * (imPoly p).map (algebraMap ℝ ℂ) = p := by
  ext k
  simpa [mul_comm] using Complex.re_add_im (p.coeff k)

lemma C_I_sq : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
  rw [pow_two, ← Polynomial.C_mul, Complex.I_mul_I]
  simp

lemma complex_sq_identity (P Q : Polynomial ℝ) :
    ((P.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * Q.map (algebraMap ℝ ℂ)) *
      (P.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * Q.map (algebraMap ℝ ℂ))) =
      (P ^ 2 + Q ^ 2).map (algebraMap ℝ ℂ) := by
  simp [Polynomial.map_add, Polynomial.map_pow]
  ring_nf
  rw [C_I_sq]
  ring

lemma conj_of_complex_pair (P Q : Polynomial ℝ) :
    conjPoly (P.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * Q.map (algebraMap ℝ ℂ)) =
      P.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * Q.map (algebraMap ℝ ℂ) := by
  rw [conjPoly_add, conjPoly_mul, conjPoly_C, conjPoly_map_real, conjPoly_map_real]
  simp [Complex.conj_I, sub_eq_add_neg]

lemma conj_of_re_im (p : Polynomial ℂ) :
    conjPoly p =
      (rePoly p).map (algebraMap ℝ ℂ) -
        Polynomial.C Complex.I * (imPoly p).map (algebraMap ℝ ℂ) := by
  have h := congrArg conjPoly (complex_poly_eq_re_add_im p)
  rw [conj_of_complex_pair] at h
  exact h.symm

lemma re_im_sq_identity (p : Polynomial ℂ) :
    ((rePoly p) ^ 2 + (imPoly p) ^ 2).map (algebraMap ℝ ℂ) =
      p * conjPoly p := by
  rw [← complex_sq_identity (rePoly p) (imPoly p)]
  rw [complex_poly_eq_re_add_im p, conj_of_re_im p]

lemma target_poly_eq_sub (n : ℕ) :
    ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) =
      (Polynomial.X ^ (2 * n) - Polynomial.C (-1 : ℂ)) := by
  simp [sub_eq_add_neg, add_comm]

lemma target_poly_sep (n : ℕ) (npos : n > 0) :
    ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).Separable := by
  rw [target_poly_eq_sub n]
  exact Polynomial.separable_X_pow_sub_C (F := ℂ) (a := (-1 : ℂ))
    (n := 2 * n) (by norm_num [npos.ne']) (by norm_num)

lemma target_poly_natDegree (n : ℕ) :
    ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).natDegree = 2 * n := by
  rw [target_poly_eq_sub n]
  exact Polynomial.natDegree_X_pow_sub_C (R := ℂ) (-1)

lemma target_poly_natDegree_real (n : ℕ) :
    ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).natDegree = 2 * n := by
  rw [show ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1) =
      Polynomial.X ^ (2 * n) - Polynomial.C (-1 : ℝ) by
    simp [sub_eq_add_neg, add_comm]]
  exact Polynomial.natDegree_X_pow_sub_C (R := ℝ) (-1)

lemma target_poly_monic (n : ℕ) (npos : n > 0) :
    ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).Monic := by
  rw [target_poly_eq_sub n]
  exact Polynomial.monic_X_pow_sub_C (-1 : ℂ) (by omega : 2 * n ≠ 0)

lemma target_poly_monic_real (n : ℕ) (npos : n > 0) :
    ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).Monic := by
  rw [show ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1) =
      Polynomial.X ^ (2 * n) - Polynomial.C (-1 : ℝ) by
    simp [sub_eq_add_neg, add_comm]]
  exact Polynomial.monic_X_pow_sub_C (-1 : ℝ) (by omega : 2 * n ≠ 0)

lemma target_poly_ne_zero (n : ℕ) (npos : n > 0) :
    ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) ≠ 0 := by
  rw [target_poly_eq_sub n]
  exact Polynomial.X_pow_sub_C_ne_zero (R := ℂ) (by omega : 0 < 2 * n) (-1 : ℂ)

lemma target_root_no_conj_fixed (n : ℕ) {z : ℂ}
    (hz : z ∈ (((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots.toFinset)) :
    (starRingEnd ℂ) z ≠ z := by
  intro hfix
  have hzroots : z ∈ (((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots) := by
    simpa only [Multiset.mem_toFinset] using hz
  have hroot : Polynomial.IsRoot ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) z :=
    Polynomial.isRoot_of_mem_roots hzroots
  have hroot' : z ^ (2 * n) + 1 = 0 := by
    rw [Polynomial.IsRoot.def] at hroot
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using hroot
  have hzpow : z ^ (2 * n) = -1 := by
    calc
      z ^ (2 * n) = z ^ (2 * n) + 1 - 1 := by ring
      _ = 0 - 1 := by rw [hroot']
      _ = -1 := by ring
  have zim : z.im = 0 := Complex.conj_eq_iff_im.mp hfix
  have z_eq : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact zim
  have hzpow' : ((z.re : ℂ) ^ (2 * n)) = -1 := by
    rw [z_eq] at hzpow
    exact hzpow
  have hreal : (z.re) ^ (2 * n) = (-1 : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    norm_num
    exact hzpow'
  have hnonneg : 0 ≤ (z.re ^ n) ^ 2 := sq_nonneg _
  have hpoweq : (z.re) ^ (2 * n) = (z.re ^ n) ^ 2 := by
    rw [← pow_mul]
    ring_nf
  nlinarith [hreal, hnonneg, hpoweq]

noncomputable def selectors {α : Type*} [DecidableEq α]
    (s : Finset α) (τ : α → α) : Finset (Finset α) :=
  s.powerset.filter fun t => ∀ x, x ∈ s → (x ∈ t ↔ τ x ∉ t)

@[simp] lemma mem_selectors {α : Type*} [DecidableEq α]
    {s t : Finset α} {τ : α → α} :
    t ∈ selectors s τ ↔ t ⊆ s ∧ ∀ x, x ∈ s → (x ∈ t ↔ τ x ∉ t) := by
  simp [selectors]

lemma selectors_pair_step {α : Type*} [DecidableEq α]
    (s : Finset α) (τ : α → α) (x : α) (hx : x ∈ s)
    (hτ_mem : ∀ a ∈ s, τ a ∈ s)
    (hτ_inv : ∀ a ∈ s, τ (τ a) = a)
    (hτ_ne : ∀ a ∈ s, τ a ≠ a) :
    (selectors s τ).card = 2 * (selectors ((s.erase x).erase (τ x)) τ).card := by
  classical
  let y := τ x
  let s' := (s.erase x).erase y
  have hy : y ∈ s := hτ_mem x hx
  have hyx : y ≠ x := hτ_ne x hx
  have hxy : x ≠ y := hyx.symm
  have hτy : τ y = x := by simpa [y] using hτ_inv x hx
  have mem_s' (a : α) : a ∈ s' ↔ a ∈ s ∧ a ≠ x ∧ a ≠ y := by
    simp [s']
    tauto
  have hτ_ne_x_of_mem_s' {a : α} (ha : a ∈ s') : τ a ≠ x := by
    intro h
    have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
    have h2 := hτ_inv a ha_s
    rw [h] at h2
    exact ((mem_s' a).1 ha).2.2 (by simpa [y] using h2.symm)
  have hτ_ne_y_of_mem_s' {a : α} (ha : a ∈ s') : τ a ≠ y := by
    intro h
    have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
    have h2 := hτ_inv a ha_s
    rw [h] at h2
    exact ((mem_s' a).1 ha).2.1 (by simpa [hτy] using h2.symm)
  let left : Finset (Finset α) := (selectors s' τ).image (fun u => insert x u)
  let right : Finset (Finset α) := (selectors s' τ).image (fun u => insert y u)
  have hdecomp : selectors s τ = left ∪ right := by
    ext t
    constructor
    · intro ht
      have hsub : t ⊆ s := (mem_selectors.1 ht).1
      have hprop : ∀ a, a ∈ s → (a ∈ t ↔ τ a ∉ t) := (mem_selectors.1 ht).2
      by_cases hxt : x ∈ t
      · have hyt : y ∉ t := by simpa [y] using (hprop x hx).1 hxt
        refine Finset.mem_union.2 (Or.inl ?_)
        refine Finset.mem_image.2 ?_
        let u := (t.erase x).erase y
        have hu_mem : u ∈ selectors s' τ := by
          rw [mem_selectors]
          constructor
          · intro a ha
            rw [mem_s']
            simp [u] at ha
            exact ⟨hsub ha.2.2, ha.2.1, ha.1⟩
          · intro a ha
            have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
            have hax : a ≠ x := (mem_s' a).1 ha |>.2.1
            have hay : a ≠ y := (mem_s' a).1 ha |>.2.2
            have htax : τ a ≠ x := hτ_ne_x_of_mem_s' ha
            have htay : τ a ≠ y := hτ_ne_y_of_mem_s' ha
            have hp := hprop a ha_s
            simp [u, hax, hay, htax, htay, hp]
        refine ⟨u, hu_mem, ?_⟩
        simp [u, hxt, hyt]
      · have hyt : y ∈ t := by
          by_contra hynt
          exact hxt (by simpa [y] using (hprop x hx).2 hynt)
        refine Finset.mem_union.2 (Or.inr ?_)
        refine Finset.mem_image.2 ?_
        let u := (t.erase x).erase y
        have hu_mem : u ∈ selectors s' τ := by
          rw [mem_selectors]
          constructor
          · intro a ha
            rw [mem_s']
            simp [u] at ha
            exact ⟨hsub ha.2.2, ha.2.1, ha.1⟩
          · intro a ha
            have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
            have hax : a ≠ x := (mem_s' a).1 ha |>.2.1
            have hay : a ≠ y := (mem_s' a).1 ha |>.2.2
            have htax : τ a ≠ x := hτ_ne_x_of_mem_s' ha
            have htay : τ a ≠ y := hτ_ne_y_of_mem_s' ha
            have hp := hprop a ha_s
            simp [u, hax, hay, htax, htay, hp]
        refine ⟨u, hu_mem, ?_⟩
        simp [u, hxt, hyt]
    · intro ht
      rw [Finset.mem_union] at ht
      rcases ht with ht | ht
      · rcases Finset.mem_image.1 ht with ⟨u, hu, rfl⟩
        rw [mem_selectors]
        have husub : u ⊆ s' := (mem_selectors.1 hu).1
        have huprop : ∀ a, a ∈ s' → (a ∈ u ↔ τ a ∉ u) := (mem_selectors.1 hu).2
        have hxnu : x ∉ u := by
          intro hxu
          exact ((mem_s' x).1 (husub hxu)).2.1 rfl
        have hynu : y ∉ u := by
          intro hyu
          exact ((mem_s' y).1 (husub hyu)).2.2 rfl
        constructor
        · intro a ha
          rw [Finset.mem_insert] at ha
          rcases ha with rfl | hau
          · exact hx
          · exact (mem_s' a).1 (husub hau) |>.1
        · intro a ha
          by_cases hax : a = x
          · subst hax
            simpa [y, hynu] using hτ_ne _ hx
          · by_cases hay : a = y
            · subst hay
              simp [hτy, hyx, hynu]
            · have ha' : a ∈ s' := (mem_s' a).2 ⟨ha, hax, hay⟩
              have htax : τ a ≠ x := hτ_ne_x_of_mem_s' ha'
              simpa [hax, htax] using huprop a ha'
      · rcases Finset.mem_image.1 ht with ⟨u, hu, rfl⟩
        rw [mem_selectors]
        have husub : u ⊆ s' := (mem_selectors.1 hu).1
        have huprop : ∀ a, a ∈ s' → (a ∈ u ↔ τ a ∉ u) := (mem_selectors.1 hu).2
        have hxnu : x ∉ u := by
          intro hxu
          exact ((mem_s' x).1 (husub hxu)).2.1 rfl
        have hynu : y ∉ u := by
          intro hyu
          exact ((mem_s' y).1 (husub hyu)).2.2 rfl
        constructor
        · intro a ha
          rw [Finset.mem_insert] at ha
          rcases ha with rfl | hau
          · exact hy
          · exact (mem_s' a).1 (husub hau) |>.1
        · intro a ha
          by_cases hax : a = x
          · subst hax
            simp [y, hxy, hxnu]
          · by_cases hay : a = y
            · subst hay
              simp [hτy, hxy, hxnu]
            · have ha' : a ∈ s' := (mem_s' a).2 ⟨ha, hax, hay⟩
              have htay : τ a ≠ y := hτ_ne_y_of_mem_s' ha'
              simpa [hay, htay] using huprop a ha'
  rw [hdecomp]
  have hleft_card : left.card = (selectors s' τ).card := by
    change ((selectors s' τ).image (fun u => insert x u)).card = (selectors s' τ).card
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb h
    have hax : x ∉ a := by
      intro hxa
      exact ((mem_s' x).1 ((mem_selectors.1 ha).1 hxa)).2.1 rfl
    have hbx : x ∉ b := by
      intro hxb
      exact ((mem_s' x).1 ((mem_selectors.1 hb).1 hxb)).2.1 rfl
    have := congrArg (fun t => t.erase x) h
    simpa [Finset.erase_insert, hax, hbx] using this
  have hright_card : right.card = (selectors s' τ).card := by
    change ((selectors s' τ).image (fun u => insert y u)).card = (selectors s' τ).card
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb h
    have hay' : y ∉ a := by
      intro hya
      exact ((mem_s' y).1 ((mem_selectors.1 ha).1 hya)).2.2 rfl
    have hby : y ∉ b := by
      intro hyb
      exact ((mem_s' y).1 ((mem_selectors.1 hb).1 hyb)).2.2 rfl
    have := congrArg (fun t => t.erase y) h
    simpa [Finset.erase_insert, hay', hby] using this
  have hdisj : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rcases Finset.mem_image.1 htL with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 htR with ⟨v, hv, hv_eq⟩
    have hx_in : x ∈ insert x u := by simp
    have hx_not : x ∉ insert y v := by
      intro hxmem
      rw [Finset.mem_insert] at hxmem
      rcases hxmem with hxy' | hxv
      · exact hxy hxy'
      · exact ((mem_s' x).1 ((mem_selectors.1 hv).1 hxv)).2.1 rfl
    exact hx_not (hv_eq ▸ hx_in)
  rw [Finset.card_union_of_disjoint hdisj, hleft_card, hright_card]
  ring

lemma selectors_card_exists {α : Type*} [DecidableEq α]
    (s : Finset α) (τ : α → α)
    (hτ_mem : ∀ a ∈ s, τ a ∈ s)
    (hτ_inv : ∀ a ∈ s, τ (τ a) = a)
    (hτ_ne : ∀ a ∈ s, τ a ≠ a) :
    ∃ k, s.card = 2 * k ∧ (selectors s τ).card = 2 ^ k := by
  classical
  have H :
      ∀ m, ∀ s : Finset α, s.card = m →
        (∀ a ∈ s, τ a ∈ s) →
        (∀ a ∈ s, τ (τ a) = a) →
        (∀ a ∈ s, τ a ≠ a) →
        ∃ k, s.card = 2 * k ∧ (selectors s τ).card = 2 ^ k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro s hs hτ_mem hτ_inv hτ_ne
        by_cases hs_empty : s = ∅
        · refine ⟨0, ?_, ?_⟩
          · simp [hs_empty]
          · simp [selectors, hs_empty]
        · have hs_nonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
          have hs_pos : 0 < s.card := Finset.card_pos.mpr hs_nonempty
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hs_pos
          let y := τ x
          let s' := (s.erase x).erase y
          have hy : y ∈ s := hτ_mem x hx
          have hyx : y ≠ x := hτ_ne x hx
          have hτy : τ y = x := by simpa [y] using hτ_inv x hx
          have hy_erase : y ∈ s.erase x := by
            simp [hy, hyx]
          have hcard_pair : s'.card + 2 = s.card := by
            change ((s.erase x).erase y).card + 2 = s.card
            have h1 := Finset.card_erase_add_one hx
            have h2 := Finset.card_erase_add_one hy_erase
            omega
          have hs'_lt : s'.card < m := by
            omega
          have mem_s' (a : α) : a ∈ s' ↔ a ∈ s ∧ a ≠ x ∧ a ≠ y := by
            simp [s']
            tauto
          have hτ_ne_x_of_mem_s' {a : α} (ha : a ∈ s') : τ a ≠ x := by
            intro h
            have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
            have h2 := hτ_inv a ha_s
            rw [h] at h2
            exact ((mem_s' a).1 ha).2.2 (by simpa [y] using h2.symm)
          have hτ_ne_y_of_mem_s' {a : α} (ha : a ∈ s') : τ a ≠ y := by
            intro h
            have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
            have h2 := hτ_inv a ha_s
            rw [h] at h2
            exact ((mem_s' a).1 ha).2.1 (by simpa [hτy] using h2.symm)
          have hτ_mem' : ∀ a ∈ s', τ a ∈ s' := by
            intro a ha
            have ha_s : a ∈ s := (mem_s' a).1 ha |>.1
            exact (mem_s' (τ a)).2
              ⟨hτ_mem a ha_s, hτ_ne_x_of_mem_s' ha, hτ_ne_y_of_mem_s' ha⟩
          have hτ_inv' : ∀ a ∈ s', τ (τ a) = a := by
            intro a ha
            exact hτ_inv a ((mem_s' a).1 ha |>.1)
          have hτ_ne' : ∀ a ∈ s', τ a ≠ a := by
            intro a ha
            exact hτ_ne a ((mem_s' a).1 ha |>.1)
          obtain ⟨k, hkcard, hksel⟩ := ih s'.card hs'_lt s' rfl hτ_mem' hτ_inv' hτ_ne'
          refine ⟨k + 1, ?_, ?_⟩
          · omega
          · rw [selectors_pair_step s τ x hx hτ_mem hτ_inv hτ_ne]
            change 2 * (selectors s' τ).card = 2 ^ (k + 1)
            rw [hksel]
            ring
  exact H s.card s rfl hτ_mem hτ_inv hτ_ne

noncomputable def rootSet (n : ℕ) : Finset ℂ :=
  (((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots.toFinset)

noncomputable def selectorPoly (t : Finset ℂ) : Polynomial ℂ :=
  ∏ z ∈ t, (Polynomial.X - Polynomial.C z)

noncomputable def conjEmbedding : ℂ ↪ ℂ :=
  ⟨(starRingEnd ℂ), (show Function.Injective (starRingEnd ℂ) from star_injective)⟩

@[simp] lemma roots_selectorPoly (t : Finset ℂ) :
    (selectorPoly t).roots = t.val := by
  simpa [selectorPoly] using Polynomial.roots_prod_X_sub_C (R := ℂ) t

lemma selectorPoly_monic (t : Finset ℂ) :
    (selectorPoly t).Monic := by
  simpa [selectorPoly] using
    Polynomial.monic_prod_X_sub_C (R := ℂ) (fun z : ℂ => z) t

lemma selectorPoly_natDegree (t : Finset ℂ) :
    (selectorPoly t).natDegree = t.card := by
  rw [selectorPoly, Polynomial.natDegree_prod_of_monic]
  · simp
  · intro z hz
    exact Polynomial.monic_X_sub_C z

lemma eval_conjPoly (p : Polynomial ℂ) (z : ℂ) :
    (conjPoly p).eval z = (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
  rw [conjPoly, Polynomial.eval_map]
  simpa using
    (Polynomial.hom_eval₂ (p := p) (f := RingHom.id ℂ) (g := starRingEnd ℂ)
      ((starRingEnd ℂ) z)).symm

lemma conjPoly_ne_zero_iff (p : Polynomial ℂ) :
    conjPoly p ≠ 0 ↔ p ≠ 0 := by
  rw [conjPoly]
  exact Polynomial.map_ne_zero_iff (show Function.Injective (starRingEnd ℂ) from star_injective)

lemma mem_roots_conjPoly {p : Polynomial ℂ} {z : ℂ} (hp : p ≠ 0) :
    z ∈ (conjPoly p).roots ↔ (starRingEnd ℂ) z ∈ p.roots := by
  rw [Polynomial.mem_roots ((conjPoly_ne_zero_iff p).2 hp),
    Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    eval_conjPoly]
  constructor
  · intro h
    exact (show Function.Injective (starRingEnd ℂ) from star_injective) (by simpa using h)
  · intro h
    simp [h]

lemma conjPoly_selectorPoly (t : Finset ℂ) :
    conjPoly (selectorPoly t) = selectorPoly (t.map conjEmbedding) := by
  classical
  simp [selectorPoly, conjPoly, conjEmbedding, Polynomial.map_prod]

lemma rootSet_conj_mem (n : ℕ) (npos : n > 0) {z : ℂ}
    (hz : z ∈ rootSet n) :
    (starRingEnd ℂ) z ∈ rootSet n := by
  have hzroots : z ∈ (((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots) := by
    simpa [rootSet] using hz
  have hroot : Polynomial.IsRoot ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) z :=
    Polynomial.isRoot_of_mem_roots hzroots
  have hroot' : z ^ (2 * n) + 1 = 0 := by
    rw [Polynomial.IsRoot.def] at hroot
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using hroot
  have hconj : ((starRingEnd ℂ) z) ^ (2 * n) + 1 = 0 := by
    have h := congrArg (starRingEnd ℂ) hroot'
    simpa using h
  have hroot_conj :
      Polynomial.IsRoot ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) ((starRingEnd ℂ) z) := by
    rw [Polynomial.IsRoot.def]
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using hconj
  have hfne : ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) ≠ 0 :=
    target_poly_ne_zero n npos
  exact (by
    rw [rootSet, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hfne).2 hroot_conj)

lemma rootSet_card (n : ℕ) (npos : n > 0) :
    (rootSet n).card = 2 * n := by
  rw [rootSet, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (target_poly_sep n npos)),
    IsAlgClosed.card_roots_eq_natDegree, target_poly_natDegree]

lemma target_selectors_card (n : ℕ) (npos : n > 0) :
    (selectors (rootSet n) (starRingEnd ℂ)).card = 2 ^ n := by
  obtain ⟨k, hkcard, hkselectors⟩ :=
    selectors_card_exists (rootSet n) (starRingEnd ℂ)
      (fun a ha => rootSet_conj_mem n npos ha)
      (fun a _ => by simp)
      (fun a ha => target_root_no_conj_fixed n (by simpa [rootSet] using ha))
  have hcard : (rootSet n).card = 2 * n := rootSet_card n npos
  rw [hcard] at hkcard
  have hk : k = n := by omega
  simpa [hk] using hkselectors

lemma selector_conj_map_eq_sdiff (n : ℕ) (npos : n > 0) {t : Finset ℂ}
    (ht : t ∈ selectors (rootSet n) (starRingEnd ℂ)) :
    t.map conjEmbedding = rootSet n \ t := by
  classical
  ext z
  rw [Finset.mem_map, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hinfo := mem_selectors.1 ht
    have haS : a ∈ rootSet n := hinfo.1 ha
    exact ⟨rootSet_conj_mem n npos haS, (hinfo.2 a haS).1 ha⟩
  · rintro ⟨hzS, hznot⟩
    refine ⟨(starRingEnd ℂ) z, ?_, ?_⟩
    · have hczS : (starRingEnd ℂ) z ∈ rootSet n := rootSet_conj_mem n npos hzS
      have hprop := (mem_selectors.1 ht).2 ((starRingEnd ℂ) z) hczS
      exact hprop.2 (by simpa using hznot)
    · simp [conjEmbedding]

lemma conjPoly_selectorPoly_eq_sdiff (n : ℕ) (npos : n > 0) {t : Finset ℂ}
    (ht : t ∈ selectors (rootSet n) (starRingEnd ℂ)) :
    conjPoly (selectorPoly t) = selectorPoly (rootSet n \ t) := by
  rw [conjPoly_selectorPoly, selector_conj_map_eq_sdiff n npos ht]

lemma selectorPoly_mul_sdiff (n : ℕ) {t : Finset ℂ} (hsub : t ⊆ rootSet n) :
    selectorPoly t * selectorPoly (rootSet n \ t) = selectorPoly (rootSet n) := by
  classical
  rw [selectorPoly, selectorPoly, selectorPoly]
  rw [← Finset.prod_union]
  · congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hz | ⟨hz, _⟩)
      · exact hsub hz
      · exact hz
    · intro hz
      by_cases hzt : z ∈ t
      · exact Or.inl hzt
      · exact Or.inr ⟨hz, hzt⟩
  · exact Finset.disjoint_sdiff

lemma selectorPoly_rootSet (n : ℕ) (npos : n > 0) :
    selectorPoly (rootSet n) = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) := by
  let f : Polynomial ℂ := (Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1
  change selectorPoly (rootSet n) = f
  have hnodup : f.roots.Nodup :=
    Polynomial.nodup_roots (by simpa [f] using target_poly_sep n npos)
  have hcard : f.roots.card = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := f)
    (by simpa [f] using target_poly_monic n npos) hcard
  rw [← hprod]
  simp only [selectorPoly, rootSet, Finset.prod_eq_multiset_prod]
  change (Multiset.map (fun z => X - C z) ((f.roots.toFinset).val)).prod =
    (Multiset.map (fun a => X - C a) f.roots).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

lemma selectorPoly_mul_conjPoly_eq_target (n : ℕ) (npos : n > 0) {t : Finset ℂ}
    (ht : t ∈ selectors (rootSet n) (starRingEnd ℂ)) :
    selectorPoly t * conjPoly (selectorPoly t) =
      ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) := by
  rw [conjPoly_selectorPoly_eq_sdiff n npos ht,
    selectorPoly_mul_sdiff n (mem_selectors.1 ht).1,
    selectorPoly_rootSet n npos]

lemma monic_factor_root_data (n : ℕ) (npos : n > 0) {B : Polynomial ℂ}
    (hBmul : B * conjPoly B = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1)) :
    B.roots + (conjPoly B).roots =
        ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots ∧
      (B.roots + (conjPoly B).roots).Nodup := by
  have hmul_ne : B * conjPoly B ≠ 0 := by
    rw [hBmul]
    exact target_poly_ne_zero n npos
  have hroots : B.roots + (conjPoly B).roots =
      ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots := by
    have h := congrArg Polynomial.roots hBmul
    rw [Polynomial.roots_mul hmul_ne] at h
    exact h
  exact ⟨hroots, by rw [hroots]; exact Polynomial.nodup_roots (target_poly_sep n npos)⟩

lemma selectorPoly_roots_toFinset_of_monic_factor (n : ℕ) (npos : n > 0)
    {B : Polynomial ℂ} (hBmonic : B.Monic)
    (hBmul : B * conjPoly B = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1)) :
    selectorPoly B.roots.toFinset = B := by
  have hdata := monic_factor_root_data n npos hBmul
  have hBnodup : B.roots.Nodup := (Multiset.nodup_add.1 hdata.2).1
  have hcard : B.roots.card = B.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := B) hBmonic hcard
  calc
    selectorPoly B.roots.toFinset =
        (Multiset.map (fun a => X - C a) B.roots).prod := by
      simp only [selectorPoly, Finset.prod_eq_multiset_prod]
      change (Multiset.map (fun z => X - C z) ((B.roots.toFinset).val)).prod =
        (Multiset.map (fun a => X - C a) B.roots).prod
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hBnodup]
    _ = B := hprod

lemma roots_toFinset_mem_selectors_of_monic_factor (n : ℕ) (npos : n > 0)
    {B : Polynomial ℂ} (hBmonic : B.Monic)
    (hBmul : B * conjPoly B = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1)) :
    B.roots.toFinset ∈ selectors (rootSet n) (starRingEnd ℂ) := by
  classical
  have hdata := monic_factor_root_data n npos hBmul
  have hrootseq := hdata.1
  have hdisj : Disjoint B.roots (conjPoly B).roots := (Multiset.nodup_add.1 hdata.2).2.2
  rw [mem_selectors]
  constructor
  · intro z hz
    rw [rootSet, Multiset.mem_toFinset, ← hrootseq]
    exact Multiset.mem_add.2 (Or.inl (by simpa using hz))
  · intro z hzS
    have hzTarget : z ∈ ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).roots := by
      simpa [rootSet] using hzS
    have hzsum : z ∈ B.roots + (conjPoly B).roots := by
      rw [hrootseq]
      exact hzTarget
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset]
    constructor
    · intro hzB hzConjB
      have hzConjPoly : z ∈ (conjPoly B).roots :=
        (mem_roots_conjPoly hBmonic.ne_zero).2 hzConjB
      exact (Multiset.disjoint_left.1 hdisj hzB) hzConjPoly
    · intro hzConjNot
      rw [Multiset.mem_add] at hzsum
      rcases hzsum with hzB | hzConjPoly
      · exact hzB
      · by_contra hzBnot
        exact hzConjNot ((mem_roots_conjPoly hBmonic.ne_zero).1 hzConjPoly)

lemma selector_card (n : ℕ) (npos : n > 0) {t : Finset ℂ}
    (ht : t ∈ selectors (rootSet n) (starRingEnd ℂ)) :
    t.card = n := by
  have hsub : t ⊆ rootSet n := (mem_selectors.1 ht).1
  have hmap : t.map conjEmbedding = rootSet n \ t :=
    selector_conj_map_eq_sdiff n npos ht
  have hsame : (rootSet n \ t).card = t.card := by
    rw [← hmap, Finset.card_map]
  have hsum : (rootSet n \ t).card + t.card = (rootSet n).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hrootcard : (rootSet n).card = 2 * n := rootSet_card n npos
  omega

noncomputable def signedSelectorPoly (b : Bool) (t : Finset ℂ) : Polynomial ℂ :=
  if b then selectorPoly t else -selectorPoly t

noncomputable def selectorPair (b : Bool) (t : Finset ℂ) : (Polynomial ℝ) × (Polynomial ℝ) :=
  (rePoly (signedSelectorPoly b t), imPoly (signedSelectorPoly b t))

noncomputable def selectorIndex (n : ℕ) : Finset (Bool × Finset ℂ) :=
  (Finset.univ : Finset Bool).product (selectors (rootSet n) (starRingEnd ℂ))

noncomputable def complexPair (P Q : Polynomial ℝ) : Polynomial ℂ :=
  P.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * Q.map (algebraMap ℝ ℂ)

@[simp] lemma rePoly_complexPair (P Q : Polynomial ℝ) :
    rePoly (complexPair P Q) = P := by
  ext k
  simp [complexPair, Complex.mul_re]

@[simp] lemma imPoly_complexPair (P Q : Polynomial ℝ) :
    imPoly (complexPair P Q) = Q := by
  ext k
  simp [complexPair, Complex.mul_im]

lemma signedSelector_leadingCoeff (b : Bool) (t : Finset ℂ) :
    (signedSelectorPoly b t).leadingCoeff = if b then (1 : ℂ) else -1 := by
  cases b <;> simp [signedSelectorPoly, (selectorPoly_monic t).leadingCoeff]

lemma signedSelectorPoly_eq_of_selectorPair_eq {b c : Bool} {t u : Finset ℂ}
    (h : selectorPair b t = selectorPair c u) :
    signedSelectorPoly b t = signedSelectorPoly c u := by
  let A : Polynomial ℂ := signedSelectorPoly b t
  let B : Polynomial ℂ := signedSelectorPoly c u
  have hP : rePoly A = rePoly B := by
    simpa [selectorPair, A, B] using congrArg Prod.fst h
  have hQ : imPoly A = imPoly B := by
    simpa [selectorPair, A, B] using congrArg Prod.snd h
  calc
    A = (rePoly A).map (algebraMap ℝ ℂ) +
          Polynomial.C Complex.I * (imPoly A).map (algebraMap ℝ ℂ) := by
        exact (complex_poly_eq_re_add_im A).symm
    _ = (rePoly B).map (algebraMap ℝ ℂ) +
          Polynomial.C Complex.I * (imPoly B).map (algebraMap ℝ ℂ) := by
        rw [hP, hQ]
    _ = B := complex_poly_eq_re_add_im B

lemma selectorPair_injective_on {x y : Bool × Finset ℂ}
    (h : selectorPair x.1 x.2 = selectorPair y.1 y.2) :
    x = y := by
  classical
  rcases x with ⟨b, t⟩
  rcases y with ⟨c, u⟩
  have hA := signedSelectorPoly_eq_of_selectorPair_eq h
  have hlead := congrArg Polynomial.leadingCoeff hA
  rw [signedSelector_leadingCoeff, signedSelector_leadingCoeff] at hlead
  have hb : b = c := by
    cases b <;> cases c
    · rfl
    · norm_num at hlead
    · norm_num at hlead
    · rfl
  subst c
  have htpoly : selectorPoly t = selectorPoly u := by
    cases b <;> simpa [signedSelectorPoly] using hA
  have hroots := congrArg Polynomial.roots htpoly
  simp [roots_selectorPoly] at hroots
  exact Prod.ext rfl hroots

lemma signedSelector_mul_conj (n : ℕ) (npos : n > 0) (b : Bool) {t : Finset ℂ}
    (ht : t ∈ selectors (rootSet n) (starRingEnd ℂ)) :
    signedSelectorPoly b t * conjPoly (signedSelectorPoly b t) =
      ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) := by
  cases b <;> simp [signedSelectorPoly, selectorPoly_mul_conjPoly_eq_target n npos ht]

lemma selectorPair_property (n : ℕ) (npos : n > 0) (b : Bool) {t : Finset ℂ}
    (ht : t ∈ selectors (rootSet n) (starRingEnd ℂ)) :
    (selectorPair b t).1 ^ 2 + (selectorPair b t).2 ^ 2 =
        (Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1 ∧
      (selectorPair b t).1.degree > (selectorPair b t).2.degree := by
  classical
  let A : Polynomial ℂ := signedSelectorPoly b t
  have htn : t.card = n := selector_card n npos ht
  have hAnat : A.natDegree = n := by
    cases b <;> simp [A, signedSelectorPoly, selectorPoly_natDegree, htn, Polynomial.natDegree_neg]
  have hselcoeff : (selectorPoly t).coeff n = 1 := by
    have h := (selectorPoly_monic t).coeff_natDegree
    rw [selectorPoly_natDegree t, htn] at h
    exact h
  have hAcoeff : A.coeff n = if b then (1 : ℂ) else -1 := by
    cases b <;> simp [A, signedSelectorPoly, hselcoeff]
  have hAcoeff_zero {m : ℕ} (hm : n < m) : A.coeff m = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [hAnat] using hm)
  constructor
  · apply Polynomial.map_injective (algebraMap ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    calc
      (((selectorPair b t).1 ^ 2 + (selectorPair b t).2 ^ 2).map (algebraMap ℝ ℂ))
          = A * conjPoly A := by
            simpa [selectorPair, A] using re_im_sq_identity A
      _ = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) :=
            signedSelector_mul_conj n npos b ht
      _ = (((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).map (algebraMap ℝ ℂ)) := by
            simp [Polynomial.map_add, Polynomial.map_pow]
  · have hPcoeff_ne : (rePoly A).coeff n ≠ 0 := by
      cases b <;> simp [hAcoeff]
    have hP_le : (rePoly A).natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp [hAcoeff_zero hm]
    have hP_ge : n ≤ (rePoly A).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hPcoeff_ne
    have hPnat : (rePoly A).natDegree = n := le_antisymm hP_le hP_ge
    have hPne : rePoly A ≠ 0 := by
      intro hzero
      rw [hzero] at hPcoeff_ne
      simp at hPcoeff_ne
    have hPdeg : (rePoly A).degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hPne, hPnat]
    have hQdeg_lt : (imPoly A).degree < (n : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      by_cases hmn : m = n
      · subst m
        cases b <;> simp [hAcoeff]
      · have hlt : n < m := lt_of_le_of_ne hm (Ne.symm hmn)
        simp [hAcoeff_zero hlt]
    simpa [selectorPair, A, hPdeg] using hQdeg_lt

lemma solution_mem_selectorIndex_image (n : ℕ) (npos : n > 0)
    {P Q : Polynomial ℝ}
    (hsol : P ^ 2 + Q ^ 2 = (Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1)
    (hdeg : P.degree > Q.degree) :
    (P, Q) ∈ (selectorIndex n).image (fun x => selectorPair x.1 x.2) := by
  classical
  let A : Polynomial ℂ := complexPair P Q
  have hPne : P ≠ 0 := by
    intro hP
    have h := hdeg
    rw [hP, Polynomial.degree_zero] at h
    exact (not_lt_of_ge bot_le) h
  have hsqdeg : (Q ^ 2).degree < (P ^ 2).degree := by
    by_cases hQ : Q = 0
    · subst Q
      rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), Polynomial.degree_zero]
      rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hPne)]
      exact WithBot.bot_lt_coe _
    · have hQnat : Q.natDegree < P.natDegree :=
        Polynomial.natDegree_lt_natDegree hQ hdeg
      rw [Polynomial.degree_pow, Polynomial.degree_pow,
        Polynomial.degree_eq_natDegree hQ, Polynomial.degree_eq_natDegree hPne]
      rw [nsmul_eq_mul, nsmul_eq_mul]
      norm_num
      exact hQnat
  have hsumdeg : (P ^ 2 + Q ^ 2).degree = (P ^ 2).degree :=
    Polynomial.degree_add_eq_left_of_degree_lt hsqdeg
  have htarget_ne : ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1) ≠ 0 := by
    intro hzero
    have hnat := target_poly_natDegree_real n
    rw [hzero] at hnat
    simp at hnat
    omega
  have htargetdeg :
      ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).degree = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree htarget_ne, target_poly_natDegree_real n]
  have hP2deg : (P ^ 2).degree = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [← hsumdeg, hsol, htargetdeg]
  have hP2ne : P ^ 2 ≠ 0 := pow_ne_zero 2 hPne
  have hP2nat : 2 * P.natDegree = 2 * n := by
    have h := hP2deg
    rw [Polynomial.degree_eq_natDegree hP2ne, Polynomial.natDegree_pow] at h
    exact WithBot.coe_eq_coe.mp h
  have hPnat : P.natDegree = n := by omega
  have hPdeg : P.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hPne, hPnat]
  have hlcsum : (P ^ 2 + Q ^ 2).leadingCoeff = (P ^ 2).leadingCoeff := by
    have h := Polynomial.leadingCoeff_add_of_degree_lt hsqdeg
    simpa [add_comm] using h
  have hlc_sq : P.leadingCoeff ^ 2 = 1 := by
    calc
      P.leadingCoeff ^ 2 = (P ^ 2).leadingCoeff := by
        rw [Polynomial.leadingCoeff_pow]
      _ = (P ^ 2 + Q ^ 2).leadingCoeff := hlcsum.symm
      _ = ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).leadingCoeff := by
        rw [hsol]
      _ = 1 := (target_poly_monic_real n npos).leadingCoeff
  have hlc_cases : P.leadingCoeff = 1 ∨ P.leadingCoeff = -1 := sq_eq_one_iff.mp hlc_sq
  have hAmul : A * conjPoly A = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) := by
    calc
      A * conjPoly A =
          ((P ^ 2 + Q ^ 2).map (algebraMap ℝ ℂ)) := by
            simpa [A, complexPair, sub_eq_add_neg] using complex_sq_identity P Q
      _ = (((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).map (algebraMap ℝ ℂ)) := by
            rw [hsol]
      _ = ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) := by
            simp [Polynomial.map_add, Polynomial.map_pow]
  have hQpart_deg :
      (Polynomial.C Complex.I * Q.map (algebraMap ℝ ℂ)).degree <
        (P.map (algebraMap ℝ ℂ)).degree := by
    rw [Polynomial.degree_C_mul Complex.I_ne_zero, Polynomial.degree_map, Polynomial.degree_map]
    exact hdeg
  have hAlead : A.leadingCoeff = (algebraMap ℝ ℂ) P.leadingCoeff := by
    have h := Polynomial.leadingCoeff_add_of_degree_lt hQpart_deg
    simpa [A, complexPair, add_comm, Polynomial.leadingCoeff_map] using h
  rcases hlc_cases with hlc_one | hlc_neg
  · have hAmonic : A.Monic := by
      rw [Polynomial.Monic, hAlead, hlc_one]
      simp
    let t : Finset ℂ := A.roots.toFinset
    have ht : t ∈ selectors (rootSet n) (starRingEnd ℂ) :=
      roots_toFinset_mem_selectors_of_monic_factor n npos hAmonic hAmul
    have hsel : selectorPoly t = A :=
      selectorPoly_roots_toFinset_of_monic_factor n npos hAmonic hAmul
    refine Finset.mem_image.2 ⟨(true, t), ?_, ?_⟩
    · simp [selectorIndex, ht]
    · apply Prod.ext
      · simpa [selectorPair, signedSelectorPoly, hsel, A, complexPair] using rePoly_complexPair P Q
      · simpa [selectorPair, signedSelectorPoly, hsel, A, complexPair] using imPoly_complexPair P Q
  · have hnegAmonic : (-A).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hAlead, hlc_neg]
      simp
    have hnegAmul : (-A) * conjPoly (-A) =
        ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1) := by
      simpa using hAmul
    let t : Finset ℂ := (-A).roots.toFinset
    have ht : t ∈ selectors (rootSet n) (starRingEnd ℂ) :=
      roots_toFinset_mem_selectors_of_monic_factor n npos hnegAmonic hnegAmul
    have hsel : selectorPoly t = -A :=
      selectorPoly_roots_toFinset_of_monic_factor n npos hnegAmonic hnegAmul
    refine Finset.mem_image.2 ⟨(false, t), ?_, ?_⟩
    · simp [selectorIndex, ht]
    · apply Prod.ext
      · simpa [selectorPair, signedSelectorPoly, hsel, A, complexPair] using rePoly_complexPair P Q
      · simpa [selectorPair, signedSelectorPoly, hsel, A, complexPair] using imPoly_complexPair P Q

end Putnam2007B4

-- fun n ↦ 2 ^ (n + 1)
/--
Let $n$ be a positive integer. Find the number of pairs $P, Q$ of polynomials with real coefficients such that
\[
(P(X))^2 + (Q(X))^2 = X^{2n} + 1
\]
and $\deg P > \deg Q$.
-/
theorem putnam_2007_b4
(n : ℕ) (npos : n > 0) :
({(P, Q) : (Polynomial ℝ) × (Polynomial ℝ) | P ^ 2 + Q ^ 2 = Polynomial.X ^ (2 * n) + 1 ∧ P.degree > Q.degree}.ncard = ((fun n ↦ 2 ^ (n + 1)) : ℕ → ℕ ) n) := by
  classical
  let F := Putnam2007B4.selectorIndex n
  let f : Bool × Finset ℂ → (Polynomial ℝ) × (Polynomial ℝ) :=
    fun x => Putnam2007B4.selectorPair x.1 x.2
  have hset :
      {(P, Q) : (Polynomial ℝ) × (Polynomial ℝ) |
          P ^ 2 + Q ^ 2 = Polynomial.X ^ (2 * n) + 1 ∧ P.degree > Q.degree} =
        ((F.image f : Finset ((Polynomial ℝ) × (Polynomial ℝ))) : Set ((Polynomial ℝ) × (Polynomial ℝ))) := by
    ext R
    constructor
    · intro hR
      rcases R with ⟨P, Q⟩
      exact by
        rw [Finset.mem_coe]
        simpa [F, f] using
          Putnam2007B4.solution_mem_selectorIndex_image n npos hR.1 hR.2
    · intro hR
      rw [Finset.mem_coe] at hR
      rcases Finset.mem_image.1 hR with ⟨x, hx, rfl⟩
      have hx' : x.1 ∈ (Finset.univ : Finset Bool) ∧
          x.2 ∈ Putnam2007B4.selectors (Putnam2007B4.rootSet n) (starRingEnd ℂ) := by
        simpa [F, Putnam2007B4.selectorIndex] using hx
      exact Putnam2007B4.selectorPair_property n npos x.1 hx'.2
  rw [hset]
  simp only [Set.ncard_coe_finset]
  have hcard_image : (F.image f).card = F.card := by
    refine Finset.card_image_of_injOn ?_
    intro x _ y _ hxy
    exact Putnam2007B4.selectorPair_injective_on hxy
  rw [hcard_image]
  simp [F, Putnam2007B4.selectorIndex, Putnam2007B4.target_selectors_card n npos,
    Nat.pow_succ, Nat.mul_comm]
