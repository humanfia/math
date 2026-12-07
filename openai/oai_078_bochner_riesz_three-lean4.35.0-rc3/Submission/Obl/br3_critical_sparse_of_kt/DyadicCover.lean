import Submission.Obl.br3_critical_sparse_of_kt.ContentMinimum
import Submission.Obl.br3_critical_sparse_of_kt.Populations

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset
open scoped BigOperators

abbrev CoverLabel := ℕ × (Fin 2 → ℤ)

noncomputable def coverCandidates (U : Finset Plane) (n : ℕ) : Finset CoverLabel :=
  (Icc 4 n).biUnion (fun k => (U.image (cell 1 k)).image (fun c => (k, c)))

def coverHit (a : CoverLabel) (x : Plane) : Prop := cell 1 a.1 x = a.2

noncomputable def coverWeight (t : ℝ) (a : CoverLabel) : ℝ := scale 1 a.1 ^ t

noncomputable def coverPoint (a : CoverLabel) : Plane :=
  WithLp.toLp 2 (fun i => scale 1 a.1 * (a.2 i : ℝ))

noncomputable def coverLevel (Q : Finset CoverLabel) (k : ℕ) : Finset CoverLabel :=
  Q.filter (fun a => a.1 = k)

noncomputable def coverLines (Q : Finset CoverLabel) (k : ℕ) : Finset Plane :=
  (coverLevel Q k).image coverPoint

theorem coverCandidates_mem {U : Finset Plane} {n : ℕ} {a : CoverLabel} :
    a ∈ coverCandidates U n ↔ 4 ≤ a.1 ∧ a.1 ≤ n ∧ ∃ x ∈ U, coverHit a x := by
  classical
  rcases a with ⟨k, c⟩
  constructor
  · intro ha
    obtain ⟨j, hj, hmem⟩ := mem_biUnion.mp ha
    obtain ⟨d, hd, hdc⟩ := mem_image.mp hmem
    have he : j = k ∧ d = c := Prod.mk.inj hdc
    rcases he with ⟨rfl, rfl⟩
    obtain ⟨x, hx, hxc⟩ := mem_image.mp hd
    exact ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2, x, hx, hxc⟩
  · rintro ⟨hk, hkn, x, hx, hxc⟩
    apply mem_biUnion.mpr
    refine ⟨k, mem_Icc.mpr ⟨hk, hkn⟩, ?_⟩
    exact mem_image.mpr ⟨c, mem_image.mpr ⟨x, hx, hxc⟩, rfl⟩

theorem coverPoint_cell (a : CoverLabel) : cell 1 a.1 (coverPoint a) = a.2 := by
  funext i
  simp only [cell, Submission.Obl.br3_rw_regularize.blockGrid, coverPoint, scale,
    WithLp.toLp_ofLp]
  have hp : (2 : ℝ) ^ (1 * a.1) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hp, one_mul, Int.floor_intCast]

theorem coverPoint_of_hit {a : CoverLabel} {x : Plane} (h : coverHit a x) :
    coverPoint a = roundPoint 1 a.1 x := by
  apply PiLp.ext
  intro i
  change scale 1 a.1 * (a.2 i : ℝ) = scale 1 a.1 * (cell 1 a.1 x i : ℝ)
  rw [h]

theorem coverPoint_injective_level (Q : Finset CoverLabel) (k : ℕ) :
    Set.InjOn coverPoint (↑(coverLevel Q k) : Set CoverLabel) := by
  classical
  intro a ha b hb he
  have hak : a.1 = k := (mem_filter.mp ha).2
  have hbk : b.1 = k := (mem_filter.mp hb).2
  apply Prod.ext (hak.trans hbk.symm)
  have hh := congrArg (cell 1 k) he
  have ha' : cell 1 k (coverPoint a) = a.2 := by simpa only [hak] using coverPoint_cell a
  have hb' : cell 1 k (coverPoint b) = b.2 := by simpa only [hbk] using coverPoint_cell b
  rwa [ha', hb'] at hh

theorem coverLines_card (Q : Finset CoverLabel) (k : ℕ) :
    (coverLines Q k).card = (coverLevel Q k).card := by
  classical
  exact card_image_of_injOn (coverPoint_injective_level Q k)

theorem coverLines_inBox {U : Finset Plane} {n : ℕ} {Q : Finset CoverLabel}
    (hQ : Q ⊆ coverCandidates U n) (hU : InBox U) (k : ℕ) : InBox (coverLines Q k) := by
  classical
  intro q hq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
  obtain ⟨_, _, x, hx, hax⟩ := coverCandidates_mem.mp (hQ (mem_filter.mp ha).1)
  rw [coverPoint_of_hit hax]
  exact roundPoint_inBox (hU x hx)

theorem coverLines_cover {U : Finset Plane} {n : ℕ} {Q : Finset CoverLabel}
    (hQ : Q ⊆ coverCandidates U n) (hc : ContentCovers U coverHit Q) :
    ∀ x ∈ U, ∃ k ∈ Icc 4 n, ∃ q ∈ coverLines Q k,
      dist x q ≤ (8 * scale 1 k) / 4 := by
  classical
  intro x hx
  obtain ⟨a, ha, hax⟩ := hc x hx
  have hb := coverCandidates_mem.mp (hQ ha)
  refine ⟨a.1, mem_Icc.mpr ⟨hb.1, hb.2.1⟩, coverPoint a, ?_, ?_⟩
  · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩, rfl⟩
  · rw [coverPoint_of_hit hax]
    have hh := roundPoint_dist 1 a.1 x
    linarith

theorem coverCandidates_cover (U : Finset Plane) {n : ℕ} (hn : 4 ≤ n) :
    ContentCovers U coverHit (coverCandidates U n) := by
  intro x hx
  refine ⟨(n, cell 1 n x), coverCandidates_mem.mpr ?_, rfl⟩
  exact ⟨hn, le_rfl, x, hx, rfl⟩

theorem dyadic_content_minimum (U : Finset Plane) (t : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∃ Q ⊆ coverCandidates U n, ContentCovers U coverHit Q ∧
      ∀ R ⊆ coverCandidates U n, ContentCovers U coverHit R →
        (∑ a ∈ Q, coverWeight t a) ≤ ∑ a ∈ R, coverWeight t a :=
  exists_content_minimum U (coverCandidates U n) coverHit (coverWeight t)
    (coverCandidates_cover U hn)

theorem dyadic_content_cost {U : Finset Plane} {t : ℝ} {n : ℕ} (hn : 4 ≤ n)
    {Q : Finset CoverLabel}
    (hmin : ∀ R ⊆ coverCandidates U n, ContentCovers U coverHit R →
      (∑ a ∈ Q, coverWeight t a) ≤ ∑ a ∈ R, coverWeight t a) :
    (∑ a ∈ Q, coverWeight t a) ≤ (U.card : ℝ) * scale 1 n ^ t := by
  classical
  let R := (U.image (cell 1 n)).image (fun c => (n, c))
  have hR : R ⊆ coverCandidates U n := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact coverCandidates_mem.mpr ⟨hn, le_rfl, x, hx, rfl⟩
  have hcov : ContentCovers U coverHit R := by
    intro x hx
    exact ⟨(n, cell 1 n x), mem_image.mpr ⟨cell 1 n x, mem_image_of_mem _ hx, rfl⟩, rfl⟩
  have hcard : R.card ≤ U.card := card_image_le.trans card_image_le
  calc
    _ ≤ ∑ a ∈ R, coverWeight t a := hmin R hR hcov
    _ = (R.card : ℝ) * scale 1 n ^ t := by
      have he : ∀ a ∈ R, coverWeight t a = scale 1 n ^ t := by
        intro a ha
        obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
        rfl
      rw [sum_congr rfl he]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (Real.rpow_nonneg (scale_pos 1 n).le t)

theorem coverLevel_cost (Q : Finset CoverLabel) (k : ℕ) (t : ℝ) :
    (∑ a ∈ coverLevel Q k, coverWeight t a) =
      ((coverLines Q k).card : ℝ) * scale 1 k ^ t := by
  classical
  rw [coverLines_card]
  have he : ∀ a ∈ coverLevel Q k, coverWeight t a = scale 1 k ^ t := by
    intro a ha
    simp only [coverWeight, (mem_filter.mp ha).2]
  rw [sum_congr rfl he]
  simp

theorem coverLevel_cost_le (Q : Finset CoverLabel) (k : ℕ) (t : ℝ) :
    ((coverLines Q k).card : ℝ) * scale 1 k ^ t ≤ ∑ a ∈ Q, coverWeight t a := by
  classical
  rw [← coverLevel_cost]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha hnot =>
    Real.rpow_nonneg (scale_pos 1 a.1).le t)

theorem dyadic_level_cost {U : Finset Plane} {t ρ : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (ht : 0 ≤ t) (ht2 : t ≤ 2) (hρ : 0 ≤ ρ)
    (hscale : scale 1 n ≤ ρ) {Q : Finset CoverLabel}
    (hmin : ∀ R ⊆ coverCandidates U n, ContentCovers U coverHit R →
      (∑ a ∈ Q, coverWeight t a) ≤ ∑ a ∈ R, coverWeight t a) (k : ℕ) :
    ((coverLines Q k).card : ℝ) * (8 * scale 1 k) ^ t ≤
      64 * (U.card : ℝ) * ρ ^ t := by
  have hcost : ((coverLines Q k).card : ℝ) * scale 1 k ^ t ≤ (U.card : ℝ) * ρ ^ t := by
    exact (coverLevel_cost_le Q k t).trans ((dyadic_content_cost hn hmin).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (scale_pos 1 n).le hscale ht)
        (Nat.cast_nonneg _)))
  have h8 : (8 : ℝ) ^ t ≤ 64 := by
    calc
      _ ≤ (8 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 64 := by norm_num
  calc
    _ = (8 : ℝ) ^ t * (((coverLines Q k).card : ℝ) * scale 1 k ^ t) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (scale_pos 1 k).le]
      ring
    _ ≤ 64 * ((U.card : ℝ) * ρ ^ t) :=
      mul_le_mul h8 hcost (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (scale_pos 1 k).le t))
        (by norm_num)
    _ = _ := by ring

theorem dyadic_parent_exists {lo hi : ℕ} {r : ℝ} (hlohi : lo ≤ hi)
    (hr : 0 ≤ r) (hlo : r ≤ scale 1 lo) (hhi : scale 1 hi ≤ r) :
    ∃ l : ℕ, lo ≤ l ∧ l ≤ hi ∧ r ≤ scale 1 l ∧ scale 1 l ≤ 2 * r := by
  classical
  let S := (Icc lo hi).filter (fun l => r ≤ scale 1 l)
  have hS : S.Nonempty := ⟨lo, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hlohi⟩, hlo⟩⟩
  obtain ⟨l, hl, hmax⟩ := S.exists_max_image id hS
  obtain ⟨hlI, hrl⟩ := mem_filter.mp hl
  obtain ⟨hll, hlh⟩ := mem_Icc.mp hlI
  refine ⟨l, hll, hlh, hrl, ?_⟩
  by_cases hlast : l = hi
  · subst l
    linarith
  · have hnext : l + 1 ≤ hi := by omega
    have hnextr : scale 1 (l + 1) < r := by
      by_contra hnot
      have hm := hmax (l + 1) (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hnext⟩, le_of_not_gt hnot⟩)
      change l + 1 ≤ l at hm
      omega
    have hstep : 2 * scale 1 (l + 1) = scale 1 l := by
      simpa using scale_pow 1 (l + 1) 1 (by omega)
    linarith

theorem cover_parent_group_bound {U : Finset Plane} {t : ℝ} {n k l : ℕ}
    {Q D : Finset CoverLabel} (hQ : Q ⊆ coverCandidates U n)
    (hcov : ContentCovers U coverHit Q)
    (hmin : ∀ R ⊆ coverCandidates U n, ContentCovers U coverHit R →
      (∑ a ∈ Q, coverWeight t a) ≤ ∑ a ∈ R, coverWeight t a)
    (hD : D ⊆ coverLevel Q k) (hl : 4 ≤ l) (hlk : l ≤ k) (hkn : k ≤ n) :
    (D.card : ℝ) * scale 1 k ^ t ≤
      ((D.image (fun a => cell 1 l (coverPoint a))).card : ℝ) * scale 1 l ^ t := by
  classical
  apply content_minimum_group_bound U (coverCandidates U n) Q D coverHit (coverWeight t)
    hQ hcov hmin (hD.trans (filter_subset _ _))
    (fun a => cell 1 l (coverPoint a)) (fun c => (l, c))
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    obtain ⟨_, _, x, hx, hax⟩ := coverCandidates_mem.mp (hQ (mem_filter.mp (hD ha)).1)
    have hak : a.1 = k := (mem_filter.mp (hD ha)).2
    apply coverCandidates_mem.mpr
    refine ⟨hl, hlk.trans hkn, x, hx, ?_⟩
    change cell 1 l x = cell 1 l (coverPoint a)
    rw [coverPoint_of_hit hax]
    exact (cell_roundPoint 1 l a.1 (by simpa only [hak] using hlk) x).symm
  · intro c hc
    exact Real.rpow_nonneg (scale_pos 1 l).le t
  · intro a ha x hx hax
    have hak : a.1 = k := (mem_filter.mp (hD ha)).2
    change cell 1 l x = cell 1 l (coverPoint a)
    rw [coverPoint_of_hit hax]
    exact (cell_roundPoint 1 l a.1 (by simpa only [hak] using hlk) x).symm
  · intro a ha
    simp only [coverWeight, (mem_filter.mp (hD ha)).2]
  · intro c hc
    exact le_rfl

theorem coverLines_ball_card (Q : Finset CoverLabel) (k : ℕ) (z : Plane) (r : ℝ) :
    ((coverLines Q k).filter (fun x => dist x z ≤ r)).card =
      ((coverLevel Q k).filter (fun a => dist (coverPoint a) z ≤ r)).card := by
  classical
  have he : (coverLines Q k).filter (fun x => dist x z ≤ r) =
      ((coverLevel Q k).filter (fun a => dist (coverPoint a) z ≤ r)).image coverPoint := by
    ext x
    simp only [coverLines, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hd⟩
      exact ⟨a, ⟨ha, hd⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hd⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hd⟩
  rw [he]
  exact card_image_of_injOn ((coverPoint_injective_level Q k).mono (filter_subset _ _))

theorem cover_parent_ball_card {D : Finset CoverLabel} {l : ℕ} {z : Plane} {r : ℝ}
    (hdist : ∀ a ∈ D, dist (coverPoint a) z ≤ r) (hr : r ≤ scale 1 l) :
    ((D.image (fun a => cell 1 l (coverPoint a))).card : ℝ) ≤ 16 := by
  classical
  let S := D.image coverPoint
  have he : S.filter (fun x => dist x z ≤ scale 1 l) = S := by
    apply filter_eq_self.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (hdist a ha).trans hr
  have hh := cell_ball_card 1 l 1 (by norm_num) S z
  have hh' : ((D.image (fun a => cell 1 l (coverPoint a))).card : ℝ) ≤ (2 * (1 : ℝ) + 2) ^ 2 := by
    simpa only [one_mul, he, S, image_image, Function.comp_def] using hh
  norm_num at hh'
  exact_mod_cast hh'

theorem cover_parent_root_card {U : Finset Plane} {n k : ℕ} {Q D : Finset CoverLabel}
    (hQ : Q ⊆ coverCandidates U n) (hU : InBox U) (hD : D ⊆ coverLevel Q k) :
    ((D.image (fun a => cell 1 4 (coverPoint a))).card : ℝ) ≤ 4356 := by
  classical
  let S := D.image coverPoint
  have hbox : InBox S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact coverLines_inBox hQ hU k (coverPoint a) (mem_image.mpr ⟨a, hD ha, rfl⟩)
  have he : S.filter (fun x => dist x 0 ≤ 32 * scale 1 4) = S := by
    apply filter_eq_self.mpr
    intro x hx
    have hd : dist x 0 ≤ |x 0| + |x 1| := by
      simpa using Submission.Lib.BR3Incidence.plane_dist_le x 0
    have hs : 32 * scale 1 4 = 2 := by norm_num [scale]
    rw [hs]
    linarith [(hbox x hx).1, (hbox x hx).2]
  have hh := cell_ball_card 1 4 32 (by norm_num) S 0
  have hh' : ((D.image (fun a => cell 1 4 (coverPoint a))).card : ℝ) ≤ (2 * (32 : ℝ) + 2) ^ 2 := by
    simpa only [he, S, image_image, Function.comp_def] using hh
  norm_num at hh'
  exact_mod_cast hh'

theorem dyadic_level_packing {U : Finset Plane} {t : ℝ} {n k : ℕ}
    {Q : Finset CoverLabel} (hQ : Q ⊆ coverCandidates U n) (hU : InBox U)
    (hcov : ContentCovers U coverHit Q)
    (hmin : ∀ R ⊆ coverCandidates U n, ContentCovers U coverHit R →
      (∑ a ∈ Q, coverWeight t a) ≤ ∑ a ∈ R, coverWeight t a)
    (hk : 4 ≤ k) (hkn : k ≤ n) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (z : Plane) (r : ℝ) (hr : 8 * scale 1 k ≤ r) :
    (((coverLines Q k).filter (fun x => dist x z ≤ r)).card : ℝ) * scale 1 k ^ t ≤
      4356 * r ^ t := by
  classical
  let D := (coverLevel Q k).filter (fun a => dist (coverPoint a) z ≤ r)
  have hD : D ⊆ coverLevel Q k := filter_subset _ _
  have hdist : ∀ a ∈ D, dist (coverPoint a) z ≤ r := fun a ha => (mem_filter.mp ha).2
  rw [coverLines_ball_card]
  change (D.card : ℝ) * scale 1 k ^ t ≤ _
  have hr0 : 0 < r := by have := scale_pos 1 k; linarith
  by_cases hroot : scale 1 4 ≤ r
  · have hp := cover_parent_group_bound hQ hcov hmin hD (by omega : 4 ≤ 4) hk hkn
    have hc := cover_parent_root_card hQ hU hD
    have hw : scale 1 4 ^ t ≤ r ^ t := Real.rpow_le_rpow (scale_pos 1 4).le hroot ht
    exact hp.trans (mul_le_mul hc hw (Real.rpow_nonneg (scale_pos 1 4).le t) (by norm_num))
  · obtain ⟨l, hl, hlk, hrl, hlr⟩ := dyadic_parent_exists hk hr0.le
      (le_of_not_ge hroot) (by have := scale_pos 1 k; linarith : scale 1 k ≤ r)
    have hp := cover_parent_group_bound hQ hcov hmin hD hl hlk hkn
    have hc := cover_parent_ball_card hdist hrl
    have h2 : (2 : ℝ) ^ t ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
        _ = 4 := by norm_num
    have hw : scale 1 l ^ t ≤ 4 * r ^ t := by
      calc
        _ ≤ (2 * r) ^ t := Real.rpow_le_rpow (scale_pos 1 l).le hlr ht
        _ = (2 : ℝ) ^ t * r ^ t := Real.mul_rpow (by norm_num) hr0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le t)
    calc
      _ ≤ ((D.image (fun a => cell 1 l (coverPoint a))).card : ℝ) * scale 1 l ^ t := hp
      _ ≤ 16 * (4 * r ^ t) :=
        mul_le_mul hc hw (Real.rpow_nonneg (scale_pos 1 l).le t) (by norm_num)
      _ ≤ _ := by nlinarith [Real.rpow_nonneg hr0.le t]

theorem dyadic_level_ball_bound {U : Finset Plane} {t : ℝ} {n k : ℕ}
    {Q : Finset CoverLabel} (hQ : Q ⊆ coverCandidates U n) (hU : InBox U)
    (hcov : ContentCovers U coverHit Q)
    (hmin : ∀ R ⊆ coverCandidates U n, ContentCovers U coverHit R →
      (∑ a ∈ Q, coverWeight t a) ≤ ∑ a ∈ R, coverWeight t a)
    (hk : 4 ≤ k) (hkn : k ≤ n) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∀ z r, 8 * scale 1 k ≤ r →
      (((coverLines Q k).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        1000000 * (r / (8 * scale 1 k)) ^ t := by
  intro z r hr
  have hr0 : 0 < r := by have := scale_pos 1 k; linarith
  have hp := dyadic_level_packing hQ hU hcov hmin hk hkn ht ht2 z r hr
  have hscale : 0 < scale 1 k ^ t := Real.rpow_pos_of_pos (scale_pos 1 k) t
  have h80 : 0 < (8 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have h8 : (8 : ℝ) ^ t ≤ 64 := by
    calc
      _ ≤ (8 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 64 := by norm_num
  have hC : (4356 : ℝ) ≤ 1000000 / (8 : ℝ) ^ t := by
    apply (le_div_iff₀ h80).mpr
    nlinarith
  have he : (r / (8 * scale 1 k)) ^ t * scale 1 k ^ t = r ^ t / (8 : ℝ) ^ t := by
    rw [Real.div_rpow hr0.le (mul_nonneg (by norm_num) (scale_pos 1 k).le),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (scale_pos 1 k).le]
    field_simp
  apply (mul_le_mul_iff_left₀ hscale).mp
  calc
    _ ≤ 4356 * r ^ t := hp
    _ ≤ (1000000 / (8 : ℝ) ^ t) * r ^ t :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr0.le t)
    _ = _ := by rw [mul_assoc, he]; ring

end Submission.Obl.br3_critical_sparse_of_kt
