/- Adapted from this LOT tree, o151, session x0553, commit e007368,
Submission/Lib/BR3CoarseBudget/Mass.lean. Original attributions are retained below.
This candidate is not yet in lib; replace with its accepted import when admitted. -/

import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse.Budget

/-!
Part of `Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse` (x0553, from o151 branch x0553).

# The removed incidence mass of the retained relation

The incidences removed by `keptFibre` are of three kinds: those of light levels (each
level of a cell lighter than a fraction `f`), those of sparse groups (holding fewer than
`ϑ #P` points), and the rich labels of the remaining groups. The first two are counted
directly. In a non-sparse group, `rich_cells_few_frac` shows that cells whose fibre has a
fraction `τ` of rich labels hold fewer than `#P_g / Λ` points, and in the other cells the
rich labels carry at most a fraction `2 τ` of the incidences.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

variable {P : Finset Plane} {T : Plane → Finset Plane} {h : ℝ}

/-- Incidences selected by a predicate of the (point cell, line cell) pair, regrouped by
cells and labels. -/
lemma sum_filter_cells_eq (Q : ℤ × ℤ → ℤ × ℤ → Prop) [∀ c c', Decidable (Q c c')] :
    (∑ x ∈ P, ((T x).filter (fun l => Q (cell h x) (cell h l))).card) =
      ∑ c ∈ P.image (cell h), ∑ c' ∈ cellLabels P T h c,
        (if Q c c' then cellInc P T h c c' else 0) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := cell h) (t := P.image (cell h))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_congr rfl
  intro c _
  unfold cellInc
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm]
  have hpts : P.filter (fun x => cell h x = c) = cellPts P h c := by
    unfold cellPts; rfl
  rw [hpts]
  apply Finset.sum_congr rfl
  intro x hx
  have hxc := (mem_cellPts.mp hx).2
  rw [← Finset.card_biUnion]
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hl, hq⟩
      refine ⟨cell h l, ⟨?_, ?_⟩, hl, rfl⟩
      · unfold cellLabels
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hl⟩
      · rw [← hxc]; exact hq
    · rintro ⟨c', ⟨-, hq⟩, hl, hlc⟩
      refine ⟨hl, ?_⟩
      rw [hxc, hlc]; exact hq
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro l _ h1 h2
    exact hne (h1.symm.trans h2)

/-- A level class mass is at most the cell total. -/
lemma levelMass_le_cellTotal (c : ℤ × ℤ) (ℓ : ℕ) :
    levelMass P T h c ℓ ≤ cellTotal P T h c := by
  classical
  unfold levelMass cellTotal
  rw [← sum_cellInc_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · unfold levelClass; exact Finset.filter_subset _ _
  · intro _ _ _; exact Nat.zero_le _

/-- Sum over the labels of a cell, split by level. -/
lemma sum_cellLabels_eq_sum_levels (c : ℤ × ℤ) {J : ℕ}
    (hJ : ∀ c' ∈ cellLabels P T h c, cellInc P T h c c' < 2 ^ J) (g : ℤ × ℤ → ℝ) :
    (∑ c' ∈ cellLabels P T h c, g c') =
      ∑ ℓ ∈ Finset.range J, ∑ c' ∈ levelClass P T h c ℓ, g c' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c' => Nat.log 2 (cellInc P T h c c'))
    (t := Finset.range J)]
  · apply Finset.sum_congr rfl
    intro ℓ _
    unfold levelClass
    rfl
  · intro c' hc'
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow (cellInc_pos hc').ne' (hJ c' hc'))

/-- Cell totals of the group cells satisfying a predicate are the fibre sizes of the
group points in such cells. -/
lemma sum_groupCells_ite (f : ℝ) (ℓ i : ℕ) (B : ℤ × ℤ → Prop) [DecidablePred B] :
    (∑ c ∈ groupCells P T h f ℓ i, (if B c then (cellTotal P T h c : ℝ) else 0)) =
      ∑ x ∈ groupPts P T h f ℓ i, (if B (cell h x) then ((T x).card : ℝ) else 0) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := cell h) (t := groupCells P T h f ℓ i)
    (s := groupPts P T h f ℓ i) (fun x hx => (mem_groupPts.mp hx).2)]
  apply Finset.sum_congr rfl
  intro c hc
  have hfilt : (groupPts P T h f ℓ i).filter (fun x => cell h x = c) = cellPts P h c := by
    ext y
    simp only [Finset.mem_filter, mem_cellPts, mem_groupPts]
    constructor
    · rintro ⟨⟨hyP, -⟩, hyc⟩
      exact ⟨hyP, hyc⟩
    · rintro ⟨hyP, hyc⟩
      exact ⟨⟨hyP, hyc ▸ hc⟩, hyc⟩
  rw [hfilt]
  by_cases hB : B c
  · simp only [hB, ite_true]
    unfold cellTotal
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    rw [(mem_cellPts.mp hx).2]
    simp [hB]
  · simp only [hB, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [(mem_cellPts.mp hx).2]
    simp [hB]

/-- Cell-averaged `s`-ball counts from fibrewise ones. -/
lemma cellnc_of_fibre_nc {δ AT s : ℝ} {m : ℕ}
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hnc : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ AT * r ^ s * m) :
    ∀ c ∈ P.image (cell h), ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (∑ x ∈ cellPts P h c, (((T x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
        AT * r ^ s * cellTotal P T h c := by
  intro c _ z r hr
  unfold cellTotal
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hxP := (mem_cellPts.mp hx).1
  rw [hcard x hxP]
  exact hnc x hxP z r hr

/-- Counting bounds from one global bound `#P m < 2^J`. -/
lemma counts_lt_of_card_mul {J m : ℕ} (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m) (hPm : P.card * m < 2 ^ J) :
    P.card < 2 ^ J ∧ (∀ c ∈ P.image (cell h), ∀ c' ∈ cellLabels P T h c,
      cellInc P T h c c' < 2 ^ J ∧ (cellLabels P T h c).card < 2 ^ J) := by
  classical
  have htot : ∀ c : ℤ × ℤ, cellTotal P T h c ≤ P.card * m := by
    intro c
    unfold cellTotal
    calc (∑ x ∈ cellPts P h c, (T x).card) = ∑ _x ∈ cellPts P h c, m := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hcard x (mem_cellPts.mp hx).1
      _ = (cellPts P h c).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.card * m := by
          apply Nat.mul_le_mul_right
          unfold cellPts
          exact Finset.card_filter_le _ _
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hm) hPm, ?_⟩
  intro c _ c' hc'
  constructor
  · calc cellInc P T h c c' ≤ ∑ c'' ∈ cellLabels P T h c, cellInc P T h c c'' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc'
      _ = cellTotal P T h c := sum_cellInc_eq P T h c
      _ ≤ P.card * m := htot c
      _ < 2 ^ J := hPm
  · calc (cellLabels P T h c).card ≤ ∑ c'' ∈ cellLabels P T h c, cellInc P T h c c'' := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum (fun c'' hc'' => cellInc_pos hc'')
      _ = cellTotal P T h c := sum_cellInc_eq P T h c
      _ ≤ P.card * m := htot c
      _ < 2 ^ J := hPm

set_option maxHeartbeats 1000000 in
/-- **Rich mass of one non-sparse group.** -/
theorem group_rich_mass {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane),
      Cfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ AP AT f ϑ τ Λ M N : ℝ} {J m : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (h5 : 5 * h < ρa)
    (hAP : 1 ≤ AP) (hAT : 1 ≤ AT) (hf : 0 < f) (hf1 : f ≤ 1) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hJ : 1 ≤ J) (hm : 0 < m)
    (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPm : P.card * m < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ AP * r ^ d * P.card)
    (hT : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ))
    (hcellnc : ∀ c ∈ P.image (cell h), ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (∑ x ∈ cellPts P h c, (((T x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
        AT * r ^ s * cellTotal P T h c)
    (hN : ((P.image (cell h)).card : ℝ) ≤ N)
    (hloss : 288 * ((J : ℝ) * J) * ((4 * 3 ^ s * AP * AT / (ϑ * f)) * Λ / τ) ≤
      (5 * h) ^ (-ηa))
    (hMbig : 144 * N < M * (ca * (5 * h) ^ (-b + α) * τ))
    {ℓ i : ℕ} (hsparse : ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ i).card : ℝ)) :
    (∑ c ∈ groupCells P T h f ℓ i,
        ∑ c' ∈ (levelClass P T h c ℓ).filter (fun c' => c' ∈ groupRich P T h f M ℓ i),
          (cellInc P T h c c' : ℝ)) ≤
      (2 * τ + 1 / Λ) * (groupPts P T h f ℓ i).card * m := by
  classical
  have hh : 0 < h := hδ.trans_le hδh
  set K : ℤ × ℤ → Finset (ℤ × ℤ) := fun c => levelClass P T h c ℓ with hK
  set Pg := groupPts P T h f ℓ i with hPg
  set R := groupRich P T h f M ℓ i with hR
  set Ag := 4 * 3 ^ s * AP * AT / (ϑ * f) with hAg
  obtain ⟨hPcard, hcount⟩ := counts_lt_of_card_mul hm (fun x hx => (hT x hx).1) hPm
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  have hPg_ne : Pg.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Pg.card := lt_of_lt_of_le (by positivity) hsparse
    exact_mod_cast this
  have hPgP : Pg ⊆ P := fun x hx => (mem_groupPts.mp hx).1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h3s : (1 : ℝ) ≤ 3 ^ s := Real.one_le_rpow (by norm_num) hs
  have hAg1 : AP / ϑ ≤ Ag := by
    rw [hAg, div_le_div_iff₀ hϑ (by positivity)]
    have : AP * (ϑ * f) ≤ AP * ϑ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    have h2 : AP * ϑ ≤ 4 * 3 ^ s * AP * AT * ϑ := by
      have h1 : 1 ≤ 4 * 3 ^ s * AT := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ AP * ϑ)
      calc AP * ϑ = AP * ϑ * 1 := by ring
        _ ≤ AP * ϑ * (4 * 3 ^ s * AT) := h3
        _ = 4 * 3 ^ s * AP * AT * ϑ := by ring
    linarith
  have hAg2 : 4 * 3 ^ s * AT / f ≤ Ag := by
    rw [hAg, div_le_div_iff₀ hf (by positivity)]
    have : 4 * 3 ^ s * AT * (ϑ * f) ≤ 4 * 3 ^ s * AT * f := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h2 : 4 * 3 ^ s * AT * f ≤ 4 * 3 ^ s * AP * AT * f := by
      have : 0 ≤ 4 * 3 ^ s * AT * f := by positivity
      nlinarith
    nlinarith
  have hAg_one : 1 ≤ Ag := by
    have : 1 ≤ AP / ϑ := by
      rw [le_div_iff₀ hϑ]; nlinarith
    linarith
  -- each class of a group cell is nonempty, with size between `2^i` and `2^(i+1)`
  have hclass : ∀ c ∈ groupCells P T h f ℓ i,
      (2 : ℝ) ^ i ≤ (K c).card ∧ ((K c).card : ℝ) < 2 ^ (i + 1) ∧
        f * (cellTotal P T h c : ℝ) ≤ (levelMass P T h c ℓ : ℝ) ∧
        0 < cellTotal P T h c := by
    intro c hc
    obtain ⟨hcP, hheavy, hsize⟩ := mem_groupCells.mp hc
    obtain ⟨x, hxP, hxc⟩ := Finset.mem_image.mp hcP
    have htot : 0 < cellTotal P T h c := by
      unfold cellTotal
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨x, mem_cellPts.mpr ⟨hxP, hxc⟩, ?_⟩
      rw [(hT x hxP).1]; exact hm
    have hmass : 0 < levelMass P T h c ℓ := by
      have : (0 : ℝ) < levelMass P T h c ℓ := by
        have : (0 : ℝ) < f * cellTotal P T h c := by
          have : (0 : ℝ) < cellTotal P T h c := by exact_mod_cast htot
          positivity
        exact lt_of_lt_of_le this hheavy
      exact_mod_cast this
    have hne : 0 < (K c).card := by
      rw [Finset.card_pos]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      unfold levelMass at hmass
      rw [show levelClass P T h c ℓ = K c from rfl, hemp] at hmass
      simp at hmass
    have h1 := Nat.pow_log_le_self 2 hne.ne'
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (K c).card
    have hsz : Nat.log 2 (K c).card = i := hsize
    rw [hsz] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, hheavy, htot⟩
  -- the rich cells of the group hold few points
  have hRimage : richLabels (Pg.image (cell h)) K M = R := by
    rw [hPg, groupPts_image]
    rfl
  have hbad := rich_cells_few_frac (s := s) (d := d) (b := b) (α := α) hd2 hB hca
    (δ := δ) (h := h) (A := Ag) (μ := (2 : ℝ) ^ i) (Λ := Λ) (M := M) (τ := τ) (J := J)
    hδ hδh h5 hAg_one (by positivity) hJ hΛ hM hτ hτ1 hloss Pg hPg_ne
    (fun x hx => hPbox x (hPgP hx)) ((Finset.card_le_card hPgP).trans_lt hPcard)
    (by
      intro z r hr
      have h1 := hPfrost z r hr
      have h2 : ((Pg.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hPgP)
      have hrd : 0 ≤ r ^ d := Real.rpow_nonneg (hδ.le.trans hr) _
      have h3 : AP * r ^ d * P.card ≤ Ag * r ^ d * Pg.card := by
        have e1 : AP * r ^ d * P.card ≤ AP * r ^ d * (Pg.card / ϑ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hϑ]; linarith
        have e2 : AP * r ^ d * (Pg.card / ϑ) = (AP / ϑ) * r ^ d * Pg.card := by ring
        have e3 : (AP / ϑ) * r ^ d * Pg.card ≤ Ag * r ^ d * Pg.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hAg1 hrd
        linarith
      linarith)
    (P.biUnion T)
    (by
      intro l hl
      obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hl
      exact (hT x hx).2.1 l hlx)
    K
    (by
      intro x hx c' hc'
      have hxP := hPgP hx
      have hlab : c' ∈ cellLabels P T h (cell h x) := by
        have : c' ∈ levelClass P T h (cell h x) ℓ := hc'
        unfold levelClass at this
        exact (Finset.mem_filter.mp this).1
      obtain ⟨y, hyP, hyc, l, hl, hlc⟩ := exists_of_mem_cellLabels hlab
      refine ⟨y, ?_, hyc, l, Finset.mem_biUnion.mpr ⟨y, hyP, hl⟩, hlc,
        (hT y hyP).2.2 l hl⟩
      exact mem_groupPts.mpr ⟨hyP, hyc ▸ (mem_groupPts.mp hx).2⟩)
    (by
      intro x hx
      have hc := (mem_groupPts.mp hx).2
      obtain ⟨hlow, hup, -, -⟩ := hclass (cell h x) hc
      refine ⟨?_, hlow⟩
      have hsub : K (cell h x) ⊆ cellLabels P T h (cell h x) := by
        show levelClass P T h (cell h x) ℓ ⊆ _
        unfold levelClass; exact Finset.filter_subset _ _
      have hcP : cell h x ∈ P.image (cell h) :=
        Finset.mem_image_of_mem _ (hPgP hx)
      rcases (cellLabels P T h (cell h x)).eq_empty_or_nonempty with he | ⟨c₀, hc₀⟩
      · have : K (cell h x) = ∅ := Finset.subset_empty.mp (he ▸ hsub)
        rw [this]; simp
      · exact (Finset.card_le_card hsub).trans_lt (hcount (cell h x) hcP c₀ hc₀).2)
    (by
      intro x hx z r hr
      have hc := (mem_groupPts.mp hx).2
      obtain ⟨hlow, hup, hheavy, htot⟩ := hclass (cell h x) hc
      set c := cell h x with hcdef
      have hrpos : 0 < r := hh.trans_le hr
      have hnear := levelClass_near_mul_le (P := P) (T := T) hh (P.biUnion T)
        (fun y hy => Finset.subset_biUnion_of_mem T hy) c ℓ z r
      -- fibre counts in the larger ball
      have hfib : (∑ y ∈ cellPts P h c,
            (((T y).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ)) ≤
          (cellTotal P T h c : ℝ) * (AT * 3 ^ s * r ^ s) := by
        have hcP : c ∈ P.image (cell h) := Finset.mem_image_of_mem _ (hPgP hx)
        have h1 := hcellnc c hcP z (r + 2 * h) (by linarith)
        have h2 : (r + 2 * h) ^ s ≤ 3 ^ s * r ^ s := by
          rw [← Real.mul_rpow (by norm_num) hrpos.le]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hs
        have htot0 : (0 : ℝ) ≤ cellTotal P T h c := Nat.cast_nonneg _
        calc _ ≤ AT * (r + 2 * h) ^ s * cellTotal P T h c := h1
          _ ≤ AT * (3 ^ s * r ^ s) * cellTotal P T h c := by
              apply mul_le_mul_of_nonneg_right _ htot0
              exact mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = (cellTotal P T h c : ℝ) * (AT * 3 ^ s * r ^ s) := by ring
      -- the level mass is below `|K| 2^(ℓ+1)`
      have hmass_up : (levelMass P T h c ℓ : ℝ) ≤ (K c).card * 2 ^ (ℓ + 1) := by
        unfold levelMass
        push_cast
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro c' hc'
        exact_mod_cast (cellInc_bounds_of_mem_levelClass hc').2.le
      have htotr : (0 : ℝ) < cellTotal P T h c := by exact_mod_cast htot
      have hcell : (cellTotal P T h c : ℝ) ≤ 4 * (2 : ℝ) ^ i * 2 ^ ℓ / f := by
        rw [le_div_iff₀ hf]
        have h4 : (K c).card * (2 : ℝ) ^ (ℓ + 1) ≤ 2 ^ (i + 1) * 2 ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_right hup.le (by positivity)
        have e : (2 : ℝ) ^ (i + 1) * 2 ^ (ℓ + 1) = 4 * 2 ^ i * 2 ^ ℓ := by ring
        calc (cellTotal P T h c : ℝ) * f = f * cellTotal P T h c := by ring
          _ ≤ levelMass P T h c ℓ := hheavy
          _ ≤ (K c).card * 2 ^ (ℓ + 1) := hmass_up
          _ ≤ 2 ^ (i + 1) * 2 ^ (ℓ + 1) := h4
          _ = 4 * 2 ^ i * 2 ^ ℓ := e
      have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
      have hmain : (((K c).filter (fun c' => dist (cellRep (P.biUnion T) h c') z ≤ r)).card
          : ℝ) * 2 ^ ℓ ≤ (Ag * r ^ s * 2 ^ i) * 2 ^ ℓ := by
        calc _ ≤ _ := hnear
          _ ≤ (cellTotal P T h c : ℝ) * (AT * 3 ^ s * r ^ s) := hfib
          _ ≤ (4 * (2 : ℝ) ^ i * 2 ^ ℓ / f) * (AT * 3 ^ s * r ^ s) :=
              mul_le_mul_of_nonneg_right hcell (by positivity)
          _ = (4 * 3 ^ s * AT / f) * r ^ s * 2 ^ i * 2 ^ ℓ := by ring
          _ ≤ (Ag * r ^ s * 2 ^ i) * 2 ^ ℓ := by
              have := mul_le_mul_of_nonneg_right hAg2
                (by positivity : (0 : ℝ) ≤ r ^ s * 2 ^ i * 2 ^ ℓ)
              nlinarith
      exact le_of_mul_le_mul_right hmain h2l)
    (by
      rw [hPg, groupPts_image]
      have hcells : ((groupCells P T h f ℓ i).card : ℝ) ≤ N := by
        refine le_trans ?_ hN
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hsum : (∑ c ∈ groupCells P T h f ℓ i, ((K c).card : ℝ)) ≤
          (groupCells P T h f ℓ i).card * 2 ^ (i + 1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun c hc => (hclass c hc).2.1.le)
      have e : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
      have h2i : (0 : ℝ) < 2 ^ i := by positivity
      have hMpos : 0 < M * (ca * (5 * h) ^ (-b + α) * τ) := by
        have : (0 : ℝ) ≤ 144 * N := by
          have : (0 : ℝ) ≤ ((P.image (cell h)).card : ℝ) := Nat.cast_nonneg _
          linarith
        linarith
      calc 72 * (∑ c ∈ groupCells P T h f ℓ i, ((K c).card : ℝ))
          ≤ 72 * ((groupCells P T h f ℓ i).card * 2 ^ (i + 1)) := by linarith
        _ ≤ 72 * (N * (2 * 2 ^ i)) := by
            rw [e]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hcells (by positivity)
        _ = (144 * N) * 2 ^ i := by ring
        _ < (M * (ca * (5 * h) ^ (-b + α) * τ)) * 2 ^ i :=
            mul_lt_mul_of_pos_right hMbig h2i
        _ = M * (ca * (5 * h) ^ (-b + α) * (τ * 2 ^ i)) := by ring)
  rw [hRimage] at hbad
  -- per-cell bound, then sum
  set Bad : ℤ × ℤ → Prop := fun c => τ * ((K c).card : ℝ) ≤
    (((K c).filter (fun c' => c' ∈ R)).card : ℝ) with hBad
  have hcellbound : ∀ c ∈ groupCells P T h f ℓ i,
      (∑ c' ∈ (K c).filter (fun c' => c' ∈ R), (cellInc P T h c c' : ℝ)) ≤
        2 * τ * cellTotal P T h c + (if Bad c then (cellTotal P T h c : ℝ) else 0) := by
    intro c hc
    have hle_mass : (∑ c' ∈ (K c).filter (fun c' => c' ∈ R), (cellInc P T h c c' : ℝ)) ≤
        levelMass P T h c ℓ := by
      unfold levelMass
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    have hmass_tot : (levelMass P T h c ℓ : ℝ) ≤ cellTotal P T h c := by
      exact_mod_cast levelMass_le_cellTotal c ℓ
    by_cases hb : Bad c
    · simp only [hb, ite_true]
      have : 0 ≤ 2 * τ * (cellTotal P T h c : ℝ) := by positivity
      linarith
    · simp only [hb, ite_false, add_zero]
      have hb' : (((K c).filter (fun c' => c' ∈ R)).card : ℝ) < τ * (K c).card := by
        simp only [hBad] at hb
        exact lt_of_not_ge hb
      have hup : (∑ c' ∈ (K c).filter (fun c' => c' ∈ R), (cellInc P T h c c' : ℝ)) ≤
          ((K c).filter (fun c' => c' ∈ R)).card * 2 ^ (ℓ + 1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro c' hc'
        exact_mod_cast (cellInc_bounds_of_mem_levelClass (Finset.filter_subset _ _ hc')).2.le
      have hlow : ((K c).card : ℝ) * 2 ^ ℓ ≤ levelMass P T h c ℓ := by
        unfold levelMass
        push_cast
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro c' hc'
        exact_mod_cast (cellInc_bounds_of_mem_levelClass hc').1
      have h2l : (0 : ℝ) ≤ 2 ^ ℓ := by positivity
      have hpow : (2 : ℝ) ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
      rw [hpow] at hup
      have := mul_le_mul_of_nonneg_right hb'.le (by positivity : (0 : ℝ) ≤ 2 * 2 ^ ℓ)
      nlinarith
  calc (∑ c ∈ groupCells P T h f ℓ i,
        ∑ c' ∈ (levelClass P T h c ℓ).filter (fun c' => c' ∈ groupRich P T h f M ℓ i),
          (cellInc P T h c c' : ℝ))
      ≤ ∑ c ∈ groupCells P T h f ℓ i,
          (2 * τ * cellTotal P T h c + (if Bad c then (cellTotal P T h c : ℝ) else 0)) :=
        Finset.sum_le_sum hcellbound
    _ = 2 * τ * (∑ c ∈ groupCells P T h f ℓ i, (cellTotal P T h c : ℝ)) +
          ∑ c ∈ groupCells P T h f ℓ i, (if Bad c then (cellTotal P T h c : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * τ * (Pg.card * m) +
          ((Pg.filter (fun x => Bad (cell h x))).card * m) := by
        congr 1
        · congr 1
          have := sum_groupCells_ite (P := P) (T := T) (h := h) f ℓ i (fun _ => True)
          simp only [ite_true] at this
          rw [this, ← hPg]
          rw [Finset.sum_congr rfl (fun x hx => by rw [(hT x (hPgP hx)).1])]
          rw [Finset.sum_const, nsmul_eq_mul]
        · rw [sum_groupCells_ite, ← hPg, ← Finset.sum_filter]
          rw [Finset.sum_congr rfl (fun x hx =>
            by rw [(hT x (hPgP (Finset.mem_filter.mp hx).1)).1])]
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * τ + 1 / Λ) * Pg.card * m := by
        have hΛpos : (0 : ℝ) < Λ := by linarith
        have hb' : ((Pg.filter (fun x => Bad (cell h x))).card : ℝ) ≤ Pg.card / Λ := by
          rw [le_div_iff₀ hΛpos]; linarith
        have := mul_le_mul_of_nonneg_right hb' hmr.le
        have e : (2 * τ + 1 / Λ) * Pg.card * m = 2 * τ * (Pg.card * m) + Pg.card / Λ * m := by
          field_simp
        linarith

/-- The cell totals of all occupied cells add up to all incidences. -/
lemma sum_image_cellTotal :
    (∑ c ∈ P.image (cell h), (cellTotal P T h c : ℝ)) = ∑ x ∈ P, ((T x).card : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := cell h) (t := P.image (cell h))
    (s := P) (fun x hx => Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_congr rfl
  intro c _
  unfold cellTotal cellPts
  push_cast
  rfl

open Classical in
/-- The non-kept part of one level class is bounded by the light mass plus the group
term `G`. -/
lemma level_removed_le (f ϑ M : ℝ) (c : ℤ × ℤ) (ℓ : ℕ) :
    (∑ c' ∈ levelClass P T h c ℓ,
        (if ¬ Kept P T h f ϑ M c c' then (cellInc P T h c c' : ℝ) else 0)) ≤
      (if Heavy P T h f c ℓ then 0 else (levelMass P T h c ℓ : ℝ)) +
      (if Heavy P T h f c ℓ then
        (if ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ (levelSize P T h c ℓ)).card : ℝ) then
          ∑ c' ∈ (levelClass P T h c ℓ).filter
              (fun c' => c' ∈ groupRich P T h f M ℓ (levelSize P T h c ℓ)),
            (cellInc P T h c c' : ℝ)
        else (cellTotal P T h c : ℝ))
      else 0) := by
  classical
  -- on the class, `Kept` only depends on the level `ℓ`
  have hkept : ∀ c' ∈ levelClass P T h c ℓ, (Kept P T h f ϑ M c c' ↔
      Heavy P T h f c ℓ ∧
        ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ (levelSize P T h c ℓ)).card : ℝ) ∧
        c' ∉ groupRich P T h f M ℓ (levelSize P T h c ℓ)) := by
    intro c' hc'
    have hlog : Nat.log 2 (cellInc P T h c c') = ℓ := by
      unfold levelClass at hc'
      exact (Finset.mem_filter.mp hc').2
    unfold Kept
    rw [hlog]
  have hmass : (∑ c' ∈ levelClass P T h c ℓ, (cellInc P T h c c' : ℝ)) =
      (levelMass P T h c ℓ : ℝ) := by
    unfold levelMass; push_cast; rfl
  have hmass_tot : (levelMass P T h c ℓ : ℝ) ≤ cellTotal P T h c := by
    exact_mod_cast levelMass_le_cellTotal c ℓ
  by_cases hH : Heavy P T h f c ℓ
  · simp only [hH, ite_true, add_zero, zero_add]
    by_cases hS : ϑ * (P.card : ℝ) ≤
        ((groupPts P T h f ℓ (levelSize P T h c ℓ)).card : ℝ)
    · simp only [hS, ite_true]
      rw [Finset.sum_filter]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro c' hc'
      rw [hkept c' hc']
      by_cases hr : c' ∈ groupRich P T h f M ℓ (levelSize P T h c ℓ)
      · simp [hH, hS, hr]
      · simp [hH, hS, hr]
    · simp only [hS, ite_false]
      calc (∑ c' ∈ levelClass P T h c ℓ,
            (if ¬ Kept P T h f ϑ M c c' then (cellInc P T h c c' : ℝ) else 0))
          ≤ ∑ c' ∈ levelClass P T h c ℓ, (cellInc P T h c c' : ℝ) := by
            apply Finset.sum_le_sum
            intro c' _
            split_ifs <;> simp
        _ = levelMass P T h c ℓ := hmass
        _ ≤ cellTotal P T h c := hmass_tot
  · simp only [hH, ite_false, add_zero]
    calc (∑ c' ∈ levelClass P T h c ℓ,
          (if ¬ Kept P T h f ϑ M c c' then (cellInc P T h c c' : ℝ) else 0))
        ≤ ∑ c' ∈ levelClass P T h c ℓ, (cellInc P T h c c' : ℝ) := by
          apply Finset.sum_le_sum
          intro c' _
          split_ifs <;> simp
      _ = levelMass P T h c ℓ := hmass

/-- Level sizes are below `J` when all label sets are. -/
lemma levelSize_lt {J : ℕ} (hJ : 1 ≤ J) (c : ℤ × ℤ) (ℓ : ℕ)
    (hlab : (cellLabels P T h c).card < 2 ^ J) : levelSize P T h c ℓ < J := by
  classical
  unfold levelSize
  rcases Nat.eq_zero_or_pos (levelClass P T h c ℓ).card with h0 | h0
  · rw [h0]; simp; omega
  · apply Nat.log_lt_of_lt_pow h0.ne'
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hlab
    unfold levelClass; exact Finset.filter_subset _ _

open Classical in
/-- **Removed incidence mass.** The retained relation `keptFibre` loses at most
`(J f + J^2 ϑ + J (2τ + 1/Λ)) #P m` incidences. -/
theorem removed_mass {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane),
      Cfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ AP AT f ϑ τ Λ M N : ℝ} {J m : ℕ}
    (hδ : 0 < δ) (hδh : δ ≤ h) (h5 : 5 * h < ρa)
    (hAP : 1 ≤ AP) (hAT : 1 ≤ AT) (hf : 0 < f) (hf1 : f ≤ 1) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hJ : 1 ≤ J) (hm : 0 < m)
    (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPm : P.card * m < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ AP * r ^ d * P.card)
    (hT : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ))
    (hcellnc : ∀ c ∈ P.image (cell h), ∀ (z : Plane) (r : ℝ), δ ≤ r →
      (∑ x ∈ cellPts P h c, (((T x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
        AT * r ^ s * cellTotal P T h c)
    (hN : ((P.image (cell h)).card : ℝ) ≤ N)
    (hloss : 288 * ((J : ℝ) * J) * ((4 * 3 ^ s * AP * AT / (ϑ * f)) * Λ / τ) ≤
      (5 * h) ^ (-ηa))
    (hMbig : 144 * N < M * (ca * (5 * h) ^ (-b + α) * τ)) :
    (∑ x ∈ P, (((T x).card : ℝ) - (keptFibre P T h f ϑ M x).card)) ≤
      ((J : ℝ) * f + J * J * ϑ + J * (2 * τ + 1 / Λ)) * P.card * m := by
  obtain ⟨hPcard, hcount⟩ := counts_lt_of_card_mul hm (fun x hx => (hT x hx).1) hPm
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJr : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  -- totals
  have htotal : (∑ c ∈ P.image (cell h), (cellTotal P T h c : ℝ)) = P.card * m := by
    rw [sum_image_cellTotal]
    rw [Finset.sum_congr rfl (fun x hx => by rw [(hT x hx).1])]
    rw [Finset.sum_const, nsmul_eq_mul]
  -- the removed incidences, regrouped by cells, labels and levels
  have hstep1 : (∑ x ∈ P, (((T x).card : ℝ) - (keptFibre P T h f ϑ M x).card)) =
      ∑ c ∈ P.image (cell h), ∑ ℓ ∈ Finset.range J, ∑ c' ∈ levelClass P T h c ℓ,
        (if ¬ Kept P T h f ϑ M c c' then (cellInc P T h c c' : ℝ) else 0) := by
    have h1 : ∀ x ∈ P, ((T x).card : ℝ) - (keptFibre P T h f ϑ M x).card =
        (((T x).filter (fun l => ¬ Kept P T h f ϑ M (cell h x) (cell h l))).card : ℝ) := by
      intro x _
      have := Finset.card_filter_add_card_filter_not (s := T x)
        (fun l => Kept P T h f ϑ M (cell h x) (cell h l))
      unfold keptFibre
      rw [← this]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1]
    have h2 := sum_filter_cells_eq (P := P) (T := T) (h := h)
      (fun c c' => ¬ Kept P T h f ϑ M c c')
    have h2' : (∑ x ∈ P, (((T x).filter
          (fun l => ¬ Kept P T h f ϑ M (cell h x) (cell h l))).card : ℝ)) =
        ∑ c ∈ P.image (cell h), ∑ c' ∈ cellLabels P T h c,
          (if ¬ Kept P T h f ϑ M c c' then (cellInc P T h c c' : ℝ) else 0) := by
      rw [← Nat.cast_sum, h2]
      push_cast
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro c' _
      split_ifs <;> simp
    rw [h2']
    apply Finset.sum_congr rfl
    intro c hc
    exact sum_cellLabels_eq_sum_levels c (fun c' hc' => (hcount c hc c' hc').1) _
  rw [hstep1]
  -- per (cell, level) bound
  set G : ℤ × ℤ → ℕ → ℝ := fun c ℓ =>
    if Heavy P T h f c ℓ then
      (if ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ (levelSize P T h c ℓ)).card : ℝ) then
        ∑ c' ∈ (levelClass P T h c ℓ).filter
            (fun c' => c' ∈ groupRich P T h f M ℓ (levelSize P T h c ℓ)),
          (cellInc P T h c c' : ℝ)
      else (cellTotal P T h c : ℝ))
    else 0 with hG
  have hlight : ∀ c ℓ, (if Heavy P T h f c ℓ then 0 else (levelMass P T h c ℓ : ℝ)) ≤
      f * cellTotal P T h c := by
    intro c ℓ
    by_cases hH : Heavy P T h f c ℓ
    · simp only [hH, ite_true]; positivity
    · simp only [hH, ite_false]
      unfold Heavy at hH
      push Not at hH
      exact hH.le
  have hsplit : (∑ c ∈ P.image (cell h), ∑ ℓ ∈ Finset.range J, ∑ c' ∈ levelClass P T h c ℓ,
        (if ¬ Kept P T h f ϑ M c c' then (cellInc P T h c c' : ℝ) else 0)) ≤
      (∑ c ∈ P.image (cell h), ∑ _ℓ ∈ Finset.range J, f * (cellTotal P T h c : ℝ)) +
        ∑ ℓ ∈ Finset.range J, ∑ c ∈ P.image (cell h), G c ℓ := by
    rw [Finset.sum_comm (s := Finset.range J) (t := P.image (cell h)) (f := fun ℓ c => G c ℓ)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ℓ _
    have h1 := level_removed_le (P := P) (T := T) (h := h) f ϑ M c ℓ
    have h2 := hlight c ℓ
    simp only [hG]
    linarith
  -- the light part
  have hlight_sum : (∑ c ∈ P.image (cell h), ∑ _ℓ ∈ Finset.range J,
      f * (cellTotal P T h c : ℝ)) = J * f * (P.card * m) := by
    rw [Finset.sum_congr rfl (fun c _ => by rw [Finset.sum_const, Finset.card_range,
      nsmul_eq_mul])]
    rw [← htotal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  -- the group part, level by level
  have hgroup : ∀ ℓ ∈ Finset.range J, (∑ c ∈ P.image (cell h), G c ℓ) ≤
      (2 * τ + 1 / Λ) * P.card * m + J * ϑ * P.card * m := by
    intro ℓ _
    have hfib : (∑ c ∈ P.image (cell h), G c ℓ) =
        ∑ i ∈ Finset.range J, ∑ c ∈ groupCells P T h f ℓ i,
          (if ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ i).card : ℝ) then
            ∑ c' ∈ (levelClass P T h c ℓ).filter
                (fun c' => c' ∈ groupRich P T h f M ℓ i), (cellInc P T h c c' : ℝ)
          else (cellTotal P T h c : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (P.image (cell h))
        (fun c => Heavy P T h f c ℓ)]
      have hzero : (∑ c ∈ (P.image (cell h)).filter (fun c => ¬ Heavy P T h f c ℓ), G c ℓ) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        simp [hG, (Finset.mem_filter.mp hc).2]
      rw [hzero, add_zero]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c => levelSize P T h c ℓ)
        (t := Finset.range J)]
      · apply Finset.sum_congr rfl
        intro i _
        have hset : ((P.image (cell h)).filter (fun c => Heavy P T h f c ℓ)).filter
            (fun c => levelSize P T h c ℓ = i) = groupCells P T h f ℓ i := by
          rw [Finset.filter_filter]
          unfold groupCells
          rfl
        rw [hset]
        apply Finset.sum_congr rfl
        intro c hc
        obtain ⟨-, hH, hsz⟩ := mem_groupCells.mp hc
        simp only [hG, hH, ite_true, hsz]
      · intro c hc
        obtain ⟨hcP, -⟩ := Finset.mem_filter.mp hc
        obtain ⟨x, hxP, hxc⟩ := Finset.mem_image.mp hcP
        apply Finset.mem_range.mpr
        apply levelSize_lt hJ
        rcases (cellLabels P T h c).eq_empty_or_nonempty with he | ⟨c₀, hc₀⟩
        · rw [he]; simp
        · exact (hcount c hcP c₀ hc₀).2
    rw [hfib]
    have hper : ∀ i ∈ Finset.range J, (∑ c ∈ groupCells P T h f ℓ i,
          (if ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ i).card : ℝ) then
            ∑ c' ∈ (levelClass P T h c ℓ).filter
                (fun c' => c' ∈ groupRich P T h f M ℓ i), (cellInc P T h c c' : ℝ)
          else (cellTotal P T h c : ℝ))) ≤
        (2 * τ + 1 / Λ) * (groupPts P T h f ℓ i).card * m + ϑ * P.card * m := by
      intro i _
      by_cases hS : ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ i).card : ℝ)
      · simp only [hS, ite_true]
        have := group_rich_mass hs hd2 hB hca hδ hδh h5 hAP hAT hf hf1 hϑ hϑ1 hτ hτ1 hΛ hM
          hJ hm hP hPbox hPm hPfrost hT hcellnc hN hloss hMbig (ℓ := ℓ) (i := i) hS
        have : 0 ≤ ϑ * (P.card : ℝ) * m := by positivity
        linarith
      · simp only [hS, ite_false]
        push Not at hS
        have htot := sum_groupCells_ite (P := P) (T := T) (h := h) f ℓ i (fun _ => True)
        simp only [ite_true] at htot
        rw [htot]
        rw [Finset.sum_congr rfl (fun x hx => by rw [(hT x (mem_groupPts.mp hx).1).1])]
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((groupPts P T h f ℓ i).card : ℝ) * m ≤ ϑ * P.card * m :=
          mul_le_mul_of_nonneg_right hS.le hmr
        have h2 : 0 ≤ (2 * τ + 1 / Λ) * ((groupPts P T h f ℓ i).card : ℝ) * m := by
          have : (0 : ℝ) ≤ 1 / Λ := by positivity
          positivity
        linarith
    calc (∑ i ∈ Finset.range J, ∑ c ∈ groupCells P T h f ℓ i,
          (if ϑ * (P.card : ℝ) ≤ ((groupPts P T h f ℓ i).card : ℝ) then
            ∑ c' ∈ (levelClass P T h c ℓ).filter
                (fun c' => c' ∈ groupRich P T h f M ℓ i), (cellInc P T h c c' : ℝ)
          else (cellTotal P T h c : ℝ)))
        ≤ ∑ i ∈ Finset.range J,
            ((2 * τ + 1 / Λ) * (groupPts P T h f ℓ i).card * m + ϑ * P.card * m) :=
          Finset.sum_le_sum hper
      _ = (2 * τ + 1 / Λ) * (∑ i ∈ Finset.range J, ((groupPts P T h f ℓ i).card : ℝ)) * m +
            J * ϑ * P.card * m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ (2 * τ + 1 / Λ) * P.card * m + J * ϑ * P.card * m := by
          have hsum : (∑ i ∈ Finset.range J, ((groupPts P T h f ℓ i).card : ℝ)) ≤ P.card := by
            exact_mod_cast sum_range_groupPts_card_le (P := P) (T := T) (h := h) f ℓ J
          have hc : (0 : ℝ) ≤ 2 * τ + 1 / Λ := by
            have : (0 : ℝ) ≤ 1 / Λ := by positivity
            positivity
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc) hmr
          linarith
  have hgroup_sum : (∑ ℓ ∈ Finset.range J, ∑ c ∈ P.image (cell h), G c ℓ) ≤
      J * ((2 * τ + 1 / Λ) * P.card * m + J * ϑ * P.card * m) := by
    calc (∑ ℓ ∈ Finset.range J, ∑ c ∈ P.image (cell h), G c ℓ)
        ≤ ∑ _ℓ ∈ Finset.range J, ((2 * τ + 1 / Λ) * P.card * m + J * ϑ * P.card * m) :=
          Finset.sum_le_sum hgroup
      _ = J * ((2 * τ + 1 / Λ) * P.card * m + J * ϑ * P.card * m) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ _ := hsplit
    _ ≤ J * f * (P.card * m) + J * ((2 * τ + 1 / Λ) * P.card * m + J * ϑ * P.card * m) := by
        rw [hlight_sum]
        linarith
    _ = ((J : ℝ) * f + J * J * ϑ + J * (2 * τ + 1 / Λ)) * P.card * m := by ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse
