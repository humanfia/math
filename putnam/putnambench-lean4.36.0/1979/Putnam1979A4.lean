import Mathlib

set_option maxHeartbeats 800000

open Set

private abbrev Pt := Fin 2 → ℝ
private abbrev EPt := EuclideanSpace ℝ (Fin 2)

private abbrev toE (p : Pt) : EPt := (WithLp.linearEquiv 2 ℝ Pt).symm p

private def interp (P Q : Pt) (x : ℝ) : Pt :=
  fun i => x * P i + (1 - x) * Q i

private lemma interp_wbtw_toE {P Q : Pt} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Wbtw (V := EPt) ℝ (toE P) (toE (interp P Q x)) (toE Q) := by
  rw [Wbtw, affineSegment]
  refine ⟨1 - x, ?_, ?_⟩
  · exact ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  · ext i
    simp [interp, toE, AffineMap.lineMap_apply]
    ring

private lemma point_eq_of_sqrt_sq_add_sq_eq_zero {p q : Pt}
    (h : Real.sqrt ((p 0 - q 0)^2 + (p 1 - q 1)^2) = 0) : p = q := by
  have hnonneg : 0 ≤ (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have hsum : (p 0 - q 0)^2 + (p 1 - q 1)^2 = 0 :=
    (Real.sqrt_eq_zero hnonneg).mp h
  have h0sq : (p 0 - q 0)^2 = 0 := by
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1), hsum]
  have h1sq : (p 1 - q 1)^2 = 0 := by
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1), hsum]
  have h0 : p 0 = q 0 := by
    have : p 0 - q 0 = 0 := eq_zero_of_pow_eq_zero h0sq
    linarith
  have h1 : p 1 = q 1 := by
    have : p 1 - q 1 = 0 := eq_zero_of_pow_eq_zero h1sq
    linarith
  ext i
  fin_cases i <;> assumption

private lemma collinear_of_collinear_toE {a b c : Pt}
    (h : Collinear ℝ ({toE a, toE b, toE c} : Set EPt)) :
    Collinear ℝ ({a, b, c} : Set Pt) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  rcases h with ⟨p0, v, hv⟩
  refine ⟨(WithLp.linearEquiv 2 ℝ Pt) p0, (WithLp.linearEquiv 2 ℝ Pt) v, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · subst p
    rcases hv (toE a) (by simp [toE]) with ⟨r, hr⟩
    exact ⟨r, by simpa [toE] using congrArg (WithLp.linearEquiv 2 ℝ Pt) hr⟩
  · subst p
    rcases hv (toE b) (by simp [toE]) with ⟨r, hr⟩
    exact ⟨r, by simpa [toE] using congrArg (WithLp.linearEquiv 2 ℝ Pt) hr⟩
  · subst p
    rcases hv (toE c) (by simp [toE]) with ⟨r, hr⟩
    exact ⟨r, by simpa [toE] using congrArg (WithLp.linearEquiv 2 ℝ Pt) hr⟩

private lemma not_collinear_three_of_finset_hyp
    {R B : Finset Pt}
    (hnocol : ∀ u : Finset Pt, u ⊆ R ∪ B → u.card = 3 →
      ¬Collinear ℝ (u : Set Pt))
    {a b c : Pt}
    (ha : a ∈ R ∪ B) (hb : b ∈ R ∪ B) (hc : c ∈ R ∪ B)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({a, b, c} : Set Pt) := by
  classical
  let u : Finset Pt := {a, b, c}
  have husub : u ⊆ R ∪ B := by
    intro x hx
    simp [u] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : u.card = 3 := by
    simp [u, hab, hac, hbc]
  simpa [u] using hnocol u husub hcard

private lemma not_collinear_toE_three_of_finset_hyp
    {R B : Finset Pt}
    (hnocol : ∀ u : Finset Pt, u ⊆ R ∪ B → u.card = 3 →
      ¬Collinear ℝ (u : Set Pt))
    {a b c : Pt}
    (ha : a ∈ R ∪ B) (hb : b ∈ R ∪ B) (hc : c ∈ R ∪ B)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({toE a, toE b, toE c} : Set EPt) := by
  intro hcol
  exact not_collinear_three_of_finset_hyp hnocol ha hb hc hab hac hbc
    (collinear_of_collinear_toE hcol)

private lemma ne_of_mem_disjoint {R B : Finset Pt} (hdisj : R ∩ B = ∅)
    {a b : Pt} (ha : a ∈ R) (hb : b ∈ B) : a ≠ b := by
  intro hab
  subst a
  have : b ∈ R ∩ B := by
    simp [ha, hb]
  rw [hdisj] at this
  exact (Finset.notMem_empty b) this

private lemma not_wbtw_of_cross_left_E
    {a b c d p : EPt}
    (hnot_abd : ¬Collinear ℝ ({a, b, d} : Set EPt))
    (hnot_cad : ¬Collinear ℝ ({c, a, d} : Set EPt))
    (hpab : Wbtw (V := EPt) ℝ a p b)
    (hpcd : Wbtw (V := EPt) ℝ c p d) :
    ¬ Wbtw (V := EPt) ℝ a p d := by
  intro hpad
  have hp_ne_a : p ≠ a := by
    intro hpa
    have hcol : Collinear ℝ ({c, a, d} : Set EPt) := by
      simpa [hpa] using hpcd.collinear
    exact hnot_cad hcol
  have hbline : b ∈ line[ℝ, a, p] := by
    exact hpab.collinear.mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hp_ne_a.symm
  have hdline : d ∈ line[ℝ, a, p] := by
    exact hpad.collinear.mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hp_ne_a.symm
  have hcol : Collinear ℝ ({a, b, d} : Set EPt) := by
    exact collinear_triple_of_mem_affineSpan_pair
      (left_mem_affineSpan_pair ℝ a p) hbline hdline
  exact hnot_abd hcol

private lemma uncrossing_dist_lt_E
    {a b c d p : EPt}
    (hnot_abd : ¬Collinear ℝ ({a, b, d} : Set EPt))
    (hnot_cad : ¬Collinear ℝ ({c, a, d} : Set EPt))
    (hnot_cdb : ¬Collinear ℝ ({c, d, b} : Set EPt))
    (hnot_acb : ¬Collinear ℝ ({a, c, b} : Set EPt))
    (hpab : Wbtw (V := EPt) ℝ a p b)
    (hpcd : Wbtw (V := EPt) ℝ c p d) :
    dist a d + dist c b < dist a b + dist c d := by
  have hlt_ad : dist a d < dist a p + dist p d := by
    rw [dist_lt_dist_add_dist_iff]
    exact not_wbtw_of_cross_left_E hnot_abd hnot_cad hpab hpcd
  have hlt_cb : dist c b < dist c p + dist p b := by
    rw [dist_lt_dist_add_dist_iff]
    exact not_wbtw_of_cross_left_E (a := c) (b := d) (c := a) (d := b)
      hnot_cdb hnot_acb hpcd hpab
  have hab : dist a p + dist p b = dist a b := hpab.dist_add_dist
  have hcd : dist c p + dist p d = dist c d := hpcd.dist_add_dist
  nlinarith [hlt_ad, hlt_cb, hab, hcd]

private lemma cost_swap_lt
    {R B : Finset Pt} (e : R ≃ B) {r s : R} (hrs : r ≠ s)
    (hlt : dist (toE r.1) (toE (e s).1) + dist (toE s.1) (toE (e r).1)
        < dist (toE r.1) (toE (e r).1) + dist (toE s.1) (toE (e s).1)) :
    (∑ t : R, dist (toE t.1)
        (toE (((e.trans (Equiv.swap (e r) (e s))) t).1)))
      < ∑ t : R, dist (toE t.1) (toE ((e t).1)) := by
  classical
  let e' : R ≃ B := e.trans (Equiv.swap (e r) (e s))
  let f : R → ℝ := fun t => dist (toE t.1) (toE ((e t).1))
  let g : R → ℝ := fun t => dist (toE t.1) (toE ((e' t).1))
  have hgr : g r = dist (toE r.1) (toE (e s).1) := by
    simp [g, e', Equiv.trans_apply, Equiv.swap_apply_left]
  have hgs : g s = dist (toE s.1) (toE (e r).1) := by
    simp [g, e', Equiv.trans_apply]
  have hrest : ∀ t ∈ (Finset.univ.erase r).erase s, g t = f t := by
    intro t ht
    have hts : t ≠ s := (Finset.mem_erase.mp ht).1
    have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htrE : e t ≠ e r := fun h => htr (e.injective h)
    have htsE : e t ≠ e s := fun h => hts (e.injective h)
    simp [g, f, e', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, htrE, htsE]
  have hsumg : (∑ t : R, g t) =
      g r + g s + ∑ t ∈ (Finset.univ.erase r).erase s, g t := by
    have hs_mem : s ∈ Finset.univ.erase r := by simp [hrs.symm]
    calc
      (∑ t : R, g t) = g r + ∑ t ∈ Finset.univ.erase r, g t := by
        exact (Finset.add_sum_erase Finset.univ g (Finset.mem_univ r)).symm
      _ = g r + (g s + ∑ t ∈ (Finset.univ.erase r).erase s, g t) := by
        rw [Finset.add_sum_erase (Finset.univ.erase r) g hs_mem]
      _ = g r + g s + ∑ t ∈ (Finset.univ.erase r).erase s, g t := by abel
  have hsumf : (∑ t : R, f t) =
      f r + f s + ∑ t ∈ (Finset.univ.erase r).erase s, f t := by
    have hs_mem : s ∈ Finset.univ.erase r := by simp [hrs.symm]
    calc
      (∑ t : R, f t) = f r + ∑ t ∈ Finset.univ.erase r, f t := by
        exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ r)).symm
      _ = f r + (f s + ∑ t ∈ (Finset.univ.erase r).erase s, f t) := by
        rw [Finset.add_sum_erase (Finset.univ.erase r) f hs_mem]
      _ = f r + f s + ∑ t ∈ (Finset.univ.erase r).erase s, f t := by abel
  have hrestsum : (∑ t ∈ (Finset.univ.erase r).erase s, g t) =
      ∑ t ∈ (Finset.univ.erase r).erase s, f t := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    exact hrest t ht
  have hlt' : g r + g s < f r + f s := by
    simp [f, hgr, hgs]
    exact hlt
  calc
    (∑ t : R, dist (toE t.1)
        (toE (((e.trans (Equiv.swap (e r) (e s))) t).1)))
        = ∑ t : R, g t := by simp [g, e']
    _ = g r + g s + ∑ t ∈ (Finset.univ.erase r).erase s, g t := hsumg
    _ < f r + f s + ∑ t ∈ (Finset.univ.erase r).erase s, f t := by
      rw [hrestsum]
      linarith
    _ = ∑ t : R, f t := hsumf.symm
    _ = ∑ t : R, dist (toE t.1) (toE ((e t).1)) := by simp [f]

abbrev putnam_1979_a4_solution : Prop := True
-- True
/--
Let $A$ be a set of $2n$ points in the plane, $n$ colored red and $n$ colored blue, such that no three points in $A$ are collinear. Must there exist $n$ closed straight line segments, each connecting one red and one blue point in $A$, such that no two of the $n$ line segments intersect?
-/
theorem putnam_1979_a4
    (A : Finset (Fin 2 → ℝ) × Finset (Fin 2 → ℝ) → Prop)
    (hA : A = fun (R, B) => R.card = B.card ∧ R ∩ B = ∅ ∧
      ∀ u : Finset (Fin 2 → ℝ), u ⊆ R ∪ B → u.card = 3 → ¬Collinear ℝ (u : Set (Fin 2 → ℝ)))
    (w : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (hw : w = fun (P, Q) => fun x : ℝ => fun i : Fin 2 => x * P i + (1 - x) * Q i) :
    putnam_1979_a4_solution ↔
      (∀ R B, A (R, B) →
        ∃ v : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)),
          (∀ L ∈ v, ∀ M ∈ v, L ≠ M → ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
          Real.sqrt ((w (L.1, L.2) x 0 - w (M.1, M.2) y 0)^2 + (w (L.1, L.2) x 1 - w (M.1, M.2) y 1)^2) ≠ 0) ∧
        v.card = R.card ∧ ∀ L ∈ v, L.1 ∈ R ∧ L.2 ∈ B) :=
by
  classical
  constructor
  · intro _ R B hRB
    rw [hA] at hRB
    rcases hRB with ⟨hcard, hdisj, hnocol⟩
    let cost : (R ≃ B) → ℝ :=
      fun e => ∑ r : R, dist (toE r.1) (toE ((e r).1))
    let e0 : R ≃ B := Finset.equivOfCardEq hcard
    have hnonempty : (Finset.univ : Finset (R ≃ B)).Nonempty :=
      ⟨e0, Finset.mem_univ _⟩
    obtain ⟨e, _hemem, hemin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (R ≃ B)) cost hnonempty
    let v : Finset (Pt × Pt) := Finset.univ.image fun r : R => (r.1, (e r).1)
    refine ⟨v, ?_, ?_, ?_⟩
    · intro L hL M hM hLM x hx y hy hzero
      change L ∈ Finset.univ.image (fun r : R => (r.1, (e r).1)) at hL
      change M ∈ Finset.univ.image (fun r : R => (r.1, (e r).1)) at hM
      rcases Finset.mem_image.mp hL with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp hM with ⟨s, _, rfl⟩
      have hrs : r ≠ s := by
        intro hrs
        exact hLM (by subst s; rfl)
      have hp_eq :
          interp r.1 (e r).1 x = interp s.1 (e s).1 y := by
        have hpoint := point_eq_of_sqrt_sq_add_sq_eq_zero hzero
        unfold interp; simpa [hw] using hpoint
      have hpab : Wbtw (V := EPt) ℝ
          (toE r.1) (toE (interp r.1 (e r).1 x)) (toE (e r).1) :=
        interp_wbtw_toE (P := r.1) (Q := (e r).1) hx
      have hpcd : Wbtw (V := EPt) ℝ
          (toE s.1) (toE (interp r.1 (e r).1 x)) (toE (e s).1) := by
        have hpcd0 : Wbtw (V := EPt) ℝ
            (toE s.1) (toE (interp s.1 (e s).1 y)) (toE (e s).1) :=
          interp_wbtw_toE (P := s.1) (Q := (e s).1) hy
        simpa [hp_eq] using hpcd0
      have hab : r.1 ≠ (e r).1 := ne_of_mem_disjoint hdisj r.2 (e r).2
      have hac : r.1 ≠ s.1 := by
        intro h
        exact hrs (Subtype.ext h)
      have had : r.1 ≠ (e s).1 := ne_of_mem_disjoint hdisj r.2 (e s).2
      have hcb : s.1 ≠ (e r).1 := ne_of_mem_disjoint hdisj s.2 (e r).2
      have hcd : s.1 ≠ (e s).1 := ne_of_mem_disjoint hdisj s.2 (e s).2
      have hbd : (e r).1 ≠ (e s).1 := by
        intro h
        exact hrs (e.injective (Subtype.ext h))
      have hnot_abd : ¬Collinear ℝ
          ({toE r.1, toE (e r).1, toE (e s).1} : Set EPt) :=
        not_collinear_toE_three_of_finset_hyp hnocol
          (by simp [r.2]) (by simp [(e r).2]) (by simp [(e s).2])
          hab had hbd
      have hnot_cad : ¬Collinear ℝ
          ({toE s.1, toE r.1, toE (e s).1} : Set EPt) :=
        not_collinear_toE_three_of_finset_hyp hnocol
          (by simp [s.2]) (by simp [r.2]) (by simp [(e s).2])
          hac.symm hcd had
      have hnot_cdb : ¬Collinear ℝ
          ({toE s.1, toE (e s).1, toE (e r).1} : Set EPt) :=
        not_collinear_toE_three_of_finset_hyp hnocol
          (by simp [s.2]) (by simp [(e s).2]) (by simp [(e r).2])
          hcd hcb hbd.symm
      have hnot_acb : ¬Collinear ℝ
          ({toE r.1, toE s.1, toE (e r).1} : Set EPt) :=
        not_collinear_toE_three_of_finset_hyp hnocol
          (by simp [r.2]) (by simp [s.2]) (by simp [(e r).2])
          hac hab hcb
      have hlt := uncrossing_dist_lt_E hnot_abd hnot_cad hnot_cdb hnot_acb hpab hpcd
      have hswap_cost :
          cost (e.trans (Equiv.swap (e r) (e s))) < cost e := by
        simpa [cost] using cost_swap_lt e hrs hlt
      exact (not_lt_of_ge (hemin (e.trans (Equiv.swap (e r) (e s)))
        (Finset.mem_univ _)) hswap_cost)
    · change (Finset.univ.image (fun r : R => (r.1, (e r).1))).card = R.card
      rw [Finset.card_image_of_injective]
      · simp
      · intro r s h
        exact Subtype.ext (congrArg Prod.fst h)
    · intro L hL
      change L ∈ Finset.univ.image (fun r : R => (r.1, (e r).1)) at hL
      rcases Finset.mem_image.mp hL with ⟨r, _, rfl⟩
      exact ⟨r.2, (e r).2⟩
  · intro _
    trivial
