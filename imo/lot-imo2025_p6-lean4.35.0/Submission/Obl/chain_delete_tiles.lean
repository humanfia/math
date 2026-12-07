import Mathlib
import ChallengeDeps

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Submission.Obl.chain_delete_tiles

open Finset
open Submission.Obl.chain_delete_tiles

variable {n : ℕ}

/-! ## Order facts for a map that is strictly monotone off a point -/

section OrderFacts

variable {x : Fin n} {f : Fin n → Fin (n - 1)}

theorem emb_lt_of_lt
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    {i i' : Fin n} (hi : i ≠ x) (hi' : i' ≠ x) (h : i < i') : f i < f i' :=
  (hf i i' hi hi').2 h

theorem lt_of_emb_lt
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    {i i' : Fin n} (hi : i ≠ x) (hi' : i' ≠ x) (h : f i < f i') : i < i' :=
  (hf i i' hi hi').1 h

theorem emb_inj
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    {i i' : Fin n} (hi : i ≠ x) (hi' : i' ≠ x) (h : f i = f i') : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h' := emb_lt_of_lt hf hi hi' hlt
    rw [h] at h'
    exact lt_irrefl _ h'
  · have h' := emb_lt_of_lt hf hi' hi hgt
    rw [h] at h'
    exact lt_irrefl _ h'

theorem emb_le_of_le
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    {i i' : Fin n} (hi : i ≠ x) (hi' : i' ≠ x) (h : i ≤ i') : f i ≤ f i' := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (emb_lt_of_lt hf hi hi' hlt)
  · subst heq; exact le_rfl

theorem le_of_emb_le
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    {i i' : Fin n} (hi : i ≠ x) (hi' : i' ≠ x) (h : f i ≤ f i') : i ≤ i' := by
  by_contra hle
  have hlt : i' < i := lt_of_not_ge hle
  exact absurd (emb_lt_of_lt hf hi' hi hlt) (not_lt_of_ge h)

theorem emb_surj
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    (k : Fin (n - 1)) : ∃ i : Fin n, i ≠ x ∧ f i = k := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => i ≠ x)
  have hs_card : s.card = n - 1 := by
    have hs : s = Finset.univ.erase x := by
      ext i
      simp [s, Finset.mem_erase, eq_comm]
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn f (s : Set (Fin n)) := by
    intro i hi i' hi' h
    have hi1 : i ≠ x := by simpa [s] using hi
    have hi2 : i' ≠ x := by simpa [s] using hi'
    exact emb_inj hf hi1 hi2 h
  have hcard : (s.image f).card = n - 1 := by
    rw [Finset.card_image_of_injOn hinj, hs_card]
  have heq : s.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard, Fintype.card_fin]
  have hk : k ∈ s.image f := by
    rw [heq]
    exact Finset.mem_univ k
  obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
  exact ⟨i, by simpa [s] using hi, hik⟩

end OrderFacts

/-! ## Rows and columns of a tile -/

section Tiles

variable [NeZero n] [NeZero (n - 1)]

variable {B : Finset (Imo2025P6.Point n)}

theorem mem_unfold (M : Imo2025P6.Matilda n B) (p : Imo2025P6.Point n) :
    M.mem p ↔
      M.x_min ≤ p.1.val ∧ p.1.val ≤ M.x_max ∧ M.y_min ≤ p.2.val ∧ p.2.val ≤ M.y_max :=
  Iff.rfl

def thinRow (M : Imo2025P6.Matilda n B) (r : Fin n) : Prop :=
  M.x_min = r.val ∧ M.x_max = r.val

def thinCol (M : Imo2025P6.Matilda n B) (c : Fin n) : Prop :=
  M.y_min = c.val ∧ M.y_max = c.val

def rowIcc (M : Imo2025P6.Matilda n B) : Finset (Fin n) :=
  Finset.Icc ⟨M.x_min, lt_of_le_of_lt M.h_x_le M.h_x_bound⟩ ⟨M.x_max, M.h_x_bound⟩

def colIcc (M : Imo2025P6.Matilda n B) : Finset (Fin n) :=
  Finset.Icc ⟨M.y_min, lt_of_le_of_lt M.h_y_le M.h_y_bound⟩ ⟨M.y_max, M.h_y_bound⟩

theorem mem_rowIcc (M : Imo2025P6.Matilda n B) (i : Fin n) :
    i ∈ rowIcc M ↔ M.x_min ≤ i.val ∧ i.val ≤ M.x_max := by
  rw [rowIcc, Finset.mem_Icc]
  exact Iff.rfl

theorem mem_colIcc (M : Imo2025P6.Matilda n B) (j : Fin n) :
    j ∈ colIcc M ↔ M.y_min ≤ j.val ∧ j.val ≤ M.y_max := by
  rw [colIcc, Finset.mem_Icc]
  exact Iff.rfl

def survRows (M : Imo2025P6.Matilda n B) (r : Fin n) : Finset (Fin n) :=
  (rowIcc M).filter (fun i => i ≠ r)

def survCols (M : Imo2025P6.Matilda n B) (c : Fin n) : Finset (Fin n) :=
  (colIcc M).filter (fun j => j ≠ c)

theorem exists_surv_row (M : Imo2025P6.Matilda n B) (r : Fin n)
    (h : ¬ thinRow M r) :
    ∃ i : Fin n, i ≠ r ∧ M.x_min ≤ i.val ∧ i.val ≤ M.x_max := by
  by_cases hmin : M.x_min = r.val
  · refine ⟨⟨M.x_max, M.h_x_bound⟩, ?_, M.h_x_le, le_rfl⟩
    intro heq
    exact h ⟨hmin, congrArg Fin.val heq⟩
  · exact ⟨⟨M.x_min, lt_of_le_of_lt M.h_x_le M.h_x_bound⟩,
      (fun heq => hmin (congrArg Fin.val heq)), le_rfl, M.h_x_le⟩

theorem exists_surv_col (M : Imo2025P6.Matilda n B) (c : Fin n)
    (h : ¬ thinCol M c) :
    ∃ j : Fin n, j ≠ c ∧ M.y_min ≤ j.val ∧ j.val ≤ M.y_max := by
  by_cases hmin : M.y_min = c.val
  · refine ⟨⟨M.y_max, M.h_y_bound⟩, ?_, M.h_y_le, le_rfl⟩
    intro heq
    exact h ⟨hmin, congrArg Fin.val heq⟩
  · exact ⟨⟨M.y_min, lt_of_le_of_lt M.h_y_le M.h_y_bound⟩,
      (fun heq => hmin (congrArg Fin.val heq)), le_rfl, M.h_y_le⟩

theorem survRows_nonempty (M : Imo2025P6.Matilda n B) (r : Fin n)
    (h : ¬ thinRow M r) : (survRows M r).Nonempty := by
  obtain ⟨i, hi, h1, h2⟩ := exists_surv_row M r h
  exact ⟨i, Finset.mem_filter.mpr ⟨(mem_rowIcc M i).mpr ⟨h1, h2⟩, hi⟩⟩

theorem survCols_nonempty (M : Imo2025P6.Matilda n B) (c : Fin n)
    (h : ¬ thinCol M c) : (survCols M c).Nonempty := by
  obtain ⟨j, hj, h1, h2⟩ := exists_surv_col M c h
  exact ⟨j, Finset.mem_filter.mpr ⟨(mem_colIcc M j).mpr ⟨h1, h2⟩, hj⟩⟩

noncomputable def compRowLo (f : Fin n → Fin (n - 1)) (M : Imo2025P6.Matilda n B)
    (r : Fin n) (h : ¬ thinRow M r) : Fin (n - 1) :=
  f ((survRows M r).min' (survRows_nonempty M r h))

noncomputable def compRowHi (f : Fin n → Fin (n - 1)) (M : Imo2025P6.Matilda n B)
    (r : Fin n) (h : ¬ thinRow M r) : Fin (n - 1) :=
  f ((survRows M r).max' (survRows_nonempty M r h))

noncomputable def compColLo (f : Fin n → Fin (n - 1)) (M : Imo2025P6.Matilda n B)
    (c : Fin n) (h : ¬ thinCol M c) : Fin (n - 1) :=
  f ((survCols M c).min' (survCols_nonempty M c h))

noncomputable def compColHi (f : Fin n → Fin (n - 1)) (M : Imo2025P6.Matilda n B)
    (c : Fin n) (h : ¬ thinCol M c) : Fin (n - 1) :=
  f ((survCols M c).max' (survCols_nonempty M c h))

theorem row_mem_iff {f : Fin n → Fin (n - 1)} {x : Fin n}
    (hf : ∀ (i i' : Fin n), i ≠ x → i' ≠ x → (f i < f i' ↔ i < i'))
    (M : Imo2025P6.Matilda n B) (h : ¬ thinRow M x) {i : Fin n} (hi : i ≠ x) :
    (M.x_min ≤ i.val ∧ i.val ≤ M.x_max) ↔
      ((compRowLo f M x h).val ≤ (f i).val ∧ (f i).val ≤ (compRowHi f M x h).val) := by
  have hne := survRows_nonempty M x h
  have hlo_mem : (survRows M x).min' hne ∈ survRows M x := Finset.min'_mem _ _
  have hhi_mem : (survRows M x).max' hne ∈ survRows M x := Finset.max'_mem _ _
  have hlo_ne : (survRows M x).min' hne ≠ x := (Finset.mem_filter.mp hlo_mem).2
  have hhi_ne : (survRows M x).max' hne ≠ x := (Finset.mem_filter.mp hhi_mem).2
  constructor
  · rintro ⟨h1, h2⟩
    have hi_mem : i ∈ survRows M x :=
      Finset.mem_filter.mpr ⟨(mem_rowIcc M i).mpr ⟨h1, h2⟩, hi⟩
    have hle1 : (survRows M x).min' hne ≤ i := Finset.min'_le _ i hi_mem
    have hle2 : i ≤ (survRows M x).max' hne := Finset.le_max' _ i hi_mem
    exact ⟨emb_le_of_le hf hlo_ne hi hle1, emb_le_of_le hf hi hhi_ne hle2⟩
  · rintro ⟨h1, h2⟩
    have hle1 : (survRows M x).min' hne ≤ i := le_of_emb_le hf hlo_ne hi h1
    have hle2 : i ≤ (survRows M x).max' hne := le_of_emb_le hf hi hhi_ne h2
    have hloI : (survRows M x).min' hne ∈ rowIcc M := (Finset.mem_filter.mp hlo_mem).1
    have hhiI : (survRows M x).max' hne ∈ rowIcc M := (Finset.mem_filter.mp hhi_mem).1
    have hb1 := (mem_rowIcc M _).mp hloI
    have hb2 := (mem_rowIcc M _).mp hhiI
    exact ⟨le_trans hb1.1 hle1, le_trans hle2 hb2.2⟩

theorem col_mem_iff {f : Fin n → Fin (n - 1)} {x : Fin n}
    (hf : ∀ (j j' : Fin n), j ≠ x → j' ≠ x → (f j < f j' ↔ j < j'))
    (M : Imo2025P6.Matilda n B) (h : ¬ thinCol M x) {j : Fin n} (hj : j ≠ x) :
    (M.y_min ≤ j.val ∧ j.val ≤ M.y_max) ↔
      ((compColLo f M x h).val ≤ (f j).val ∧ (f j).val ≤ (compColHi f M x h).val) := by
  have hne := survCols_nonempty M x h
  have hlo_mem : (survCols M x).min' hne ∈ survCols M x := Finset.min'_mem _ _
  have hhi_mem : (survCols M x).max' hne ∈ survCols M x := Finset.max'_mem _ _
  have hlo_ne : (survCols M x).min' hne ≠ x := (Finset.mem_filter.mp hlo_mem).2
  have hhi_ne : (survCols M x).max' hne ≠ x := (Finset.mem_filter.mp hhi_mem).2
  constructor
  · rintro ⟨h1, h2⟩
    have hi_mem : j ∈ survCols M x :=
      Finset.mem_filter.mpr ⟨(mem_colIcc M j).mpr ⟨h1, h2⟩, hj⟩
    have hle1 : (survCols M x).min' hne ≤ j := Finset.min'_le _ j hi_mem
    have hle2 : j ≤ (survCols M x).max' hne := Finset.le_max' _ j hi_mem
    exact ⟨emb_le_of_le hf hlo_ne hj hle1, emb_le_of_le hf hj hhi_ne hle2⟩
  · rintro ⟨h1, h2⟩
    have hle1 : (survCols M x).min' hne ≤ j := le_of_emb_le hf hlo_ne hj h1
    have hle2 : j ≤ (survCols M x).max' hne := le_of_emb_le hf hj hhi_ne h2
    have hloI : (survCols M x).min' hne ∈ colIcc M := (Finset.mem_filter.mp hlo_mem).1
    have hhiI : (survCols M x).max' hne ∈ colIcc M := (Finset.mem_filter.mp hhi_mem).1
    have hb1 := (mem_colIcc M _).mp hloI
    have hb2 := (mem_colIcc M _).mp hhiI
    exact ⟨le_trans hb1.1 hle1, le_trans hle2 hb2.2⟩

noncomputable def compTile (n : ℕ) [NeZero n] [NeZero (n - 1)]
    {B : Finset (Imo2025P6.Point n)} {B' : Finset (Imo2025P6.Point (n - 1))}
    (M : Imo2025P6.Matilda n B) (r c : Fin n)
    (rho gam : Fin n → Fin (n - 1))
    (hrho : ∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i'))
    (hgam : ∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j'))
    (hBmem : ∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B'))
    (hR : ¬ thinRow M r) (hC : ¬ thinCol M c) :
    Imo2025P6.Matilda (n - 1) B' where
  x_min := (compRowLo rho M r hR).val
  x_max := (compRowHi rho M r hR).val
  y_min := (compColLo gam M c hC).val
  y_max := (compColHi gam M c hC).val
  h_x_le := emb_le_of_le hrho
    (Finset.mem_filter.mp (Finset.min'_mem (survRows M r) (survRows_nonempty M r hR))).2
    (Finset.mem_filter.mp (Finset.max'_mem (survRows M r) (survRows_nonempty M r hR))).2
    (Finset.min'_le_max' (survRows M r) (survRows_nonempty M r hR))
  h_y_le := emb_le_of_le hgam
    (Finset.mem_filter.mp (Finset.min'_mem (survCols M c) (survCols_nonempty M c hC))).2
    (Finset.mem_filter.mp (Finset.max'_mem (survCols M c) (survCols_nonempty M c hC))).2
    (Finset.min'_le_max' (survCols M c) (survCols_nonempty M c hC))
  h_x_bound := (compRowHi rho M r hR).isLt
  h_y_bound := (compColHi gam M c hC).isLt
  h_disjoint := by
    intro p' hp' hrect
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hrect
    obtain ⟨i, hi, hri⟩ := emb_surj hrho p'.1
    obtain ⟨j, hj, hgj⟩ := emb_surj hgam p'.2
    have hrow : M.x_min ≤ i.val ∧ i.val ≤ M.x_max := by
      refine (row_mem_iff (f := rho) (x := r) hrho M hR hi).mpr ⟨?_, ?_⟩
      · rw [hri]; exact hx1
      · rw [hri]; exact hx2
    have hcol : M.y_min ≤ j.val ∧ j.val ≤ M.y_max := by
      refine (col_mem_iff (f := gam) (x := c) hgam M hC hj).mpr ⟨?_, ?_⟩
      · rw [hgj]; exact hy1
      · rw [hgj]; exact hy2
    have hBmem' : (i, j) ∈ B := by
      apply (hBmem i j hi hj).mpr
      have hpeq : p' = (rho i, gam j) := Prod.ext hri.symm hgj.symm
      rw [hpeq] at hp'
      exact hp'
    exact M.h_disjoint (i, j) hBmem' ⟨hrow.1, hrow.2, hcol.1, hcol.2⟩

theorem mem_compTile {B' : Finset (Imo2025P6.Point (n - 1))}
    {M : Imo2025P6.Matilda n B} {r c : Fin n}
    {rho gam : Fin n → Fin (n - 1)}
    {hrho : ∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i')}
    {hgam : ∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j')}
    {hBmem : ∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B')}
    {hR : ¬ thinRow M r} {hC : ¬ thinCol M c}
    {i j : Fin n} (hi : i ≠ r) (hj : j ≠ c) :
    M.mem (i, j) ↔ (compTile n M r c rho gam hrho hgam hBmem hR hC).mem (rho i, gam j) := by
  simp only [Imo2025P6.Matilda.mem]
  have hr := row_mem_iff (f := rho) (x := r) hrho M hR hi
  have hc := col_mem_iff (f := gam) (x := c) hgam M hC hj
  exact ⟨fun h => ⟨hr.mp ⟨h.1, h.2.1⟩ |>.1, (hr.mp ⟨h.1, h.2.1⟩).2,
                  hc.mp ⟨h.2.2.1, h.2.2.2⟩ |>.1, (hc.mp ⟨h.2.2.1, h.2.2.2⟩).2⟩,
         fun h => ⟨hr.mpr ⟨h.1, h.2.1⟩ |>.1, (hr.mpr ⟨h.1, h.2.1⟩).2,
                  hc.mpr ⟨h.2.2.1, h.2.2.2⟩ |>.1, (hc.mpr ⟨h.2.2.1, h.2.2.2⟩).2⟩⟩

theorem compTile_inj {B' : Finset (Imo2025P6.Point (n - 1))}
    {P : Finset (Imo2025P6.Matilda n B)}
    (hP : Imo2025P6.IsValidConfiguration n B P)
    {r c : Fin n}
    {rho gam : Fin n → Fin (n - 1)}
    {hrho : ∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i')}
    {hgam : ∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j')}
    {hBmem : ∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B')}
    {M1 M2 : Imo2025P6.Matilda n B} (hP1 : M1 ∈ P) (hP2 : M2 ∈ P)
    (hR1 : ¬ thinRow M1 r) (hC1 : ¬ thinCol M1 c)
    (hR2 : ¬ thinRow M2 r) (hC2 : ¬ thinCol M2 c)
    (heq : compTile n M1 r c rho gam hrho hgam hBmem hR1 hC1 =
           compTile n M2 r c rho gam hrho hgam hBmem hR2 hC2) : M1 = M2 := by
  obtain ⟨hBcard, hrow, hcol, hcover⟩ := hP
  obtain ⟨i, hi, hi1, hi2⟩ := exists_surv_row M1 r hR1
  obtain ⟨j, hj, hj1, hj2⟩ := exists_surv_col M1 c hC1
  have hM1mem : M1.mem (i, j) := (mem_unfold M1 (i, j)).mpr ⟨hi1, hi2, hj1, hj2⟩
  have hp'mem : (compTile n M1 r c rho gam hrho hgam hBmem hR1 hC1).mem (rho i, gam j) :=
    (mem_compTile hi hj).mp hM1mem
  have hp'notB' : (rho i, gam j) ∉ B' := by
    intro hp'
    exact (compTile n M1 r c rho gam hrho hgam hBmem hR1 hC1).h_disjoint (rho i, gam j) hp' hp'mem
  have hnotB : (i, j) ∉ B := by
    intro hB
    exact hp'notB' ((hBmem i j hi hj).mp hB)
  obtain ⟨m, ⟨hmP, hmmem⟩, huniq⟩ := hcover (i, j) hnotB
  have hM2mem : M2.mem (i, j) := by
    have h2 : (compTile n M2 r c rho gam hrho hgam hBmem hR2 hC2).mem (rho i, gam j) := by
      rw [← heq]
      exact hp'mem
    exact (mem_compTile (M := M2) (hR := hR2) (hC := hC2) hi hj).mpr h2
  have h1 : M1 = m := huniq M1 ⟨hP1, hM1mem⟩
  have h2 : M2 = m := huniq M2 ⟨hP2, hM2mem⟩
  rw [h1, h2]

end Tiles

end Submission.Obl.chain_delete_tiles

open Submission.Obl.chain_delete_tiles in
theorem Submission.chain_delete_tiles : ∀ (n : ℕ) [NeZero n] [NeZero (n - 1)], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (P : Finset (Imo2025P6.Matilda n B)), Imo2025P6.IsValidConfiguration n B P → ∀ (B' : Finset (Imo2025P6.Point (n - 1))) (rho : Fin n → Fin (n - 1)) (gam : Fin n → Fin (n - 1)) (r c : Fin n), (r, c) ∈ B → B'.card = n - 1 → (∀ (p : Imo2025P6.Point (n - 1)), p ∈ B' → ∀ (q : Imo2025P6.Point (n - 1)), q ∈ B' → p.1.val = q.1.val → p = q) → (∀ (p : Imo2025P6.Point (n - 1)), p ∈ B' → ∀ (q : Imo2025P6.Point (n - 1)), q ∈ B' → p.2.val = q.2.val → p = q) → (∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i')) → (∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j')) → (∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B')) → ∃ (P' : Finset (Imo2025P6.Matilda (n - 1) B')), Imo2025P6.IsValidConfiguration (n - 1) B' P' ∧ P'.card + (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) P).card + (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) P).card = P.card := by
  intro n _ _ hn B P hP B' rho gam r c hrB hB'card hB'row hB'col hrho hgam hBmem
  classical
  have hcover := hP.2.2.2
  -- the surviving tiles
  let S : Finset (Imo2025P6.Matilda n B) := P.filter (fun M => ¬ thinRow M r ∧ ¬ thinCol M c)
  let f : {M // M ∈ S} → Imo2025P6.Matilda (n - 1) B' :=
    fun M => compTile n M.1 r c rho gam hrho hgam hBmem
      (Finset.mem_filter.mp M.2).2.1 (Finset.mem_filter.mp M.2).2.2
  let P' : Finset (Imo2025P6.Matilda (n - 1) B') := S.attach.image f
  have hf_inj : Set.InjOn f (S.attach : Set {M // M ∈ S}) := by
    intro M1 _ M2 _ heq
    apply Subtype.ext
    exact compTile_inj hP (Finset.mem_filter.mp M1.2).1 (Finset.mem_filter.mp M2.2).1
      (Finset.mem_filter.mp M1.2).2.1 (Finset.mem_filter.mp M1.2).2.2
      (Finset.mem_filter.mp M2.2).2.1 (Finset.mem_filter.mp M2.2).2.2 heq
  have hP'card : P'.card = S.card := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_attach]
  -- coverage of the white cells of the reduced board
  have hcover' : ∀ p' : Imo2025P6.Point (n - 1), p' ∉ B' → ∃! m ∈ P', m.mem p' := by
    intro p' hp'
    obtain ⟨i, hi, hri⟩ := emb_surj hrho p'.1
    obtain ⟨j, hj, hgj⟩ := emb_surj hgam p'.2
    have hp'eq : p' = (rho i, gam j) := Prod.ext hri.symm hgj.symm
    have hnotB : (i, j) ∉ B := by
      intro hB
      apply hp'
      rw [hp'eq]
      exact (hBmem i j hi hj).mp hB
    obtain ⟨m, ⟨hmP, hmmem⟩, huniq⟩ := hcover (i, j) hnotB
    have hmmemU : m.x_min ≤ i.val ∧ i.val ≤ m.x_max ∧ m.y_min ≤ j.val ∧ j.val ≤ m.y_max :=
      (mem_unfold m (i, j)).mp hmmem
    have hmSurvR : ¬ thinRow m r := by
      intro h
      have hi_eq : i = r := by
        have h1' : r.val ≤ i.val := by simpa [h.1] using hmmemU.1
        have h2' : i.val ≤ r.val := by simpa [h.2] using hmmemU.2.1
        exact Fin.ext (le_antisymm h2' h1')
      exact hi hi_eq
    have hmSurvC : ¬ thinCol m c := by
      intro h
      have hj_eq : j = c := by
        have h1' : c.val ≤ j.val := by simpa [h.1] using hmmemU.2.2.1
        have h2' : j.val ≤ c.val := by simpa [h.2] using hmmemU.2.2.2
        exact Fin.ext (le_antisymm h2' h1')
      exact hj hj_eq
    have hMS : m ∈ S := by
      change m ∈ P.filter (fun M => ¬ thinRow M r ∧ ¬ thinCol M c)
      rw [Finset.mem_filter]
      exact ⟨hmP, hmSurvR, hmSurvC⟩
    have hmmem' : (compTile n m r c rho gam hrho hgam hBmem hmSurvR hmSurvC).mem (rho i, gam j) :=
      (mem_compTile (M := m) (hR := hmSurvR) (hC := hmSurvC) hi hj).mp hmmem
    refine ⟨compTile n m r c rho gam hrho hgam hBmem hmSurvR hmSurvC, ⟨?_, ?_⟩, ?_⟩
    · -- it lies in P'
      exact Finset.mem_image.mpr ⟨⟨m, hMS⟩, Finset.mem_attach _ _, rfl⟩
    · -- it covers p'
      rw [hp'eq]
      exact hmmem'
    · -- uniqueness
      intro y hy
      obtain ⟨M1, _hM1S, hM1eq⟩ := Finset.mem_image.mp hy.1
      have hM1P : M1.1 ∈ P := (Finset.mem_filter.mp M1.2).1
      have hM1R : ¬ thinRow M1.1 r := (Finset.mem_filter.mp M1.2).2.1
      have hM1C : ¬ thinCol M1.1 c := (Finset.mem_filter.mp M1.2).2.2
      have hy2 : y.mem (rho i, gam j) := by
        rw [← hp'eq]
        exact hy.2
      have hM1mem : M1.1.mem (i, j) := by
        apply (mem_compTile (M := M1.1) (hR := hM1R) (hC := hM1C) hi hj).mpr
        change (f M1).mem (rho i, gam j)
        rw [hM1eq]
        exact hy2
      have hM1eqm : M1.1 = m := huniq M1.1 ⟨hM1P, hM1mem⟩
      have hsub : M1 = ⟨m, hMS⟩ := Subtype.ext hM1eqm
      calc y = f M1 := hM1eq.symm
        _ = f ⟨m, hMS⟩ := by rw [hsub]
        _ = compTile n m r c rho gam hrho hgam hBmem hmSurvR hmSurvC := rfl
  -- cardinality of the surviving tiles
  have hS_eq : S = P.filter (fun M => ¬ (thinRow M r ∨ thinCol M c)) := by
    change P.filter (fun M => ¬ thinRow M r ∧ ¬ thinCol M c)
      = P.filter (fun M => ¬ (thinRow M r ∨ thinCol M c))
    ext M
    simp only [Finset.mem_filter, not_or]
  have hdecomp : (P.filter (fun M => thinRow M r ∨ thinCol M c)).card + S.card = P.card := by
    rw [hS_eq]
    exact Finset.card_filter_add_card_filter_not (s := P)
      (p := fun M => thinRow M r ∨ thinCol M c)
  have hdisj : Disjoint (P.filter (fun M => thinRow M r)) (P.filter (fun M => thinCol M c)) := by
    rw [Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_filter] at h1 h2
    have hm : M.mem (r, c) := by
      rw [mem_unfold]
      exact ⟨le_of_eq h1.2.1, le_of_eq h1.2.2.symm, le_of_eq h2.2.1, le_of_eq h2.2.2.symm⟩
    exact M.h_disjoint (r, c) hrB hm
  have hk12 : (P.filter (fun M => thinRow M r ∨ thinCol M c)).card
      = (P.filter (fun M => thinRow M r)).card + (P.filter (fun M => thinCol M c)).card := by
    rw [Finset.filter_or (fun M => thinRow M r) (fun M => thinCol M c) P,
        Finset.card_union_of_disjoint hdisj]
  have hmain : P'.card + (P.filter (fun M => thinRow M r)).card
      + (P.filter (fun M => thinCol M c)).card = P.card := by
    rw [hP'card]
    omega
  refine ⟨P', ?_, ?_⟩
  · exact ⟨hB'card, hB'row, hB'col, hcover'⟩
  · exact hmain
