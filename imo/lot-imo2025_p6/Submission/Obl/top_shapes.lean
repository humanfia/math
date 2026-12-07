import Mathlib
import ChallengeDeps
import Submission.Obl.boundary_order
import Submission.Lib.BoundaryThin
set_option linter.unusedVariables false

/-!
# `Submission.top_shapes`

Shapes of the four forced tiles of rows `0` and `n-1` (see `.lot/split/PROOF.md`,
section 2). Writing `s r` for the black column of row `r` (so `s 0 = c1` and
`s (n-1) = c2`), and `H_t`, `H_b` for the unique height-1 tiles of rows `0`, `n-1`:

* `H_t = [0,0] x [c1+1, ...]` and contains the black cell `(1, s 1)` of row `1`;
* the tile `S1` of `(1,c1)` is `[1,...] x [c1, e]` with `c1 < e < s 1`, and every black
  cell in a column `(c1, e]` has row `> S1.x_max`;
* `H_b = [n-1,n-1] x [..., c2-1]` and contains the black cell `(n-2, s (n-2))` of row
  `n-2`;
* the tile `S3` of `(n-2,c2)` is `[...,n-2] x [d, c2]` with `s (n-2) < d < c2`, and every
  black cell in a column `[d, c2)` has row `< S3.x_min`.

All four are proved by the pinning lemma, the count `0` of the line through the boundary
black cell, and the uniqueness of the height-1 tile of the boundary row.
-/

namespace Submission.Obl.top_shapes

open Imo2025P6

variable {n : ℕ} [NeZero n]
variable {B : Finset (Point n)} {P : Finset (Matilda n B)}

/-! ## Membership of a tile -/

theorem mem_xmin {B : Finset (Point n)} {M : Matilda n B} {r c : Fin n}
    (h : M.mem (r, c)) : M.x_min ≤ r.val := h.1

theorem mem_xmax {B : Finset (Point n)} {M : Matilda n B} {r c : Fin n}
    (h : M.mem (r, c)) : r.val ≤ M.x_max := h.2.1

theorem mem_ymin {B : Finset (Point n)} {M : Matilda n B} {r c : Fin n}
    (h : M.mem (r, c)) : M.y_min ≤ c.val := h.2.2.1

theorem mem_ymax {B : Finset (Point n)} {M : Matilda n B} {r c : Fin n}
    (h : M.mem (r, c)) : c.val ≤ M.y_max := h.2.2.2

/-- Membership of a tile from numerical bounds on its sides. -/
theorem mem_of_val {B : Finset (Point n)} {M : Matilda n B} {r c : Fin n} {rv cv : ℕ}
    (hrv : r.val = rv) (hcv : c.val = cv) (h1 : M.x_min ≤ rv) (h2 : rv ≤ M.x_max)
    (h3 : M.y_min ≤ cv) (h4 : cv ≤ M.y_max) : M.mem (r, c) := by
  rw [← hrv] at h1 h2
  rw [← hcv] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ## Counting arguments -/

/-- A predicate satisfied by one tile of `P` only (count `1`) is satisfied by at most one
tile. -/
theorem uniq_of_card_one {B : Finset (Point n)} {P : Finset (Matilda n B)}
    {p : Matilda n B → Prop} [inst : DecidablePred p]
    (h : (@Finset.filter (Matilda n B) p inst P).card = 1) {a b : Matilda n B} (ha : a ∈ P)
    (hb : b ∈ P) (hpa : p a) (hpb : p b) : a = b :=
  Finset.card_le_one.mp (le_of_eq h) a (Finset.mem_filter.mpr ⟨ha, hpa⟩) b
    (Finset.mem_filter.mpr ⟨hb, hpb⟩)

/-- Nothing satisfies a predicate with count `0`. -/
theorem false_of_card_zero {B : Finset (Point n)} {P : Finset (Matilda n B)}
    {p : Matilda n B → Prop} [inst : DecidablePred p]
    (h : (@Finset.filter (Matilda n B) p inst P).card = 0) {a : Matilda n B} (ha : a ∈ P)
    (hpa : p a) : False := by
  have hm : a ∈ P.filter p := Finset.mem_filter.mpr ⟨ha, hpa⟩
  rw [Finset.card_eq_zero.mp h] at hm
  exact absurd hm (by simp)

/-- Two tiles of `P` that both cover a white cell are equal. -/
theorem eq_of_mem_white {B : Finset (Point n)} {P : Finset (Matilda n B)}
    (hv : IsValidConfiguration n B P) {p : Point n} (hp : p ∉ B) {M M' : Matilda n B}
    (hM : M ∈ P) (hM' : M' ∈ P) (hm : M.mem p) (hm' : M'.mem p) : M = M' :=
  (hv.2.2.2 p hp).unique ⟨hM, hm⟩ ⟨hM', hm'⟩

/-! ## The pinning lemma -/

/-- A tile containing the cell directly right of a black cell starts at the black cell's
column plus one. -/
theorem pin_y_min {B : Finset (Point n)} {M : Matilda n B} {r r' c c' : Fin n}
    (hmem : M.mem (r', c')) (hr : r'.val = r.val) (hc : c'.val = c.val + 1)
    (hb : (r, c) ∈ B) : M.y_min = c.val + 1 := by
  have h1 := mem_ymin hmem
  have h2 := mem_ymax hmem
  have h3 := mem_xmin hmem
  have h4 := mem_xmax hmem
  have hle : M.y_min ≤ c.val + 1 := by omega
  have hnot : ¬ M.y_min ≤ c.val := by
    intro hy
    exact M.h_disjoint (r, c) hb
      (mem_of_val (rv := r.val) (cv := c.val) rfl rfl (by omega) (by omega) hy (by omega))
  omega

/-- A tile containing the cell directly left of a black cell ends at the black cell's
column minus one. -/
theorem pin_y_max {B : Finset (Point n)} {M : Matilda n B} {r r' c c' : Fin n}
    (hmem : M.mem (r', c')) (hr : r'.val = r.val) (hc : c'.val + 1 = c.val)
    (hb : (r, c) ∈ B) : M.y_max = c.val - 1 := by
  have h1 := mem_ymin hmem
  have h2 := mem_ymax hmem
  have h3 := mem_xmin hmem
  have h4 := mem_xmax hmem
  have hge : c.val - 1 ≤ M.y_max := by omega
  have hnot : ¬ c.val ≤ M.y_max := by
    intro hy
    exact M.h_disjoint (r, c) hb
      (mem_of_val (rv := r.val) (cv := c.val) rfl rfl (by omega) (by omega) (by omega) hy)
  omega

/-- A tile containing the cell directly below a black cell starts at the black cell's row
plus one. -/
theorem pin_x_min {B : Finset (Point n)} {M : Matilda n B} {r r' c c' : Fin n}
    (hmem : M.mem (r', c')) (hr : r'.val = r.val + 1) (hc : c'.val = c.val)
    (hb : (r, c) ∈ B) : M.x_min = r.val + 1 := by
  have h1 := mem_ymin hmem
  have h2 := mem_ymax hmem
  have h3 := mem_xmin hmem
  have h4 := mem_xmax hmem
  have hle : M.x_min ≤ r.val + 1 := by omega
  have hnot : ¬ M.x_min ≤ r.val := by
    intro hx
    exact M.h_disjoint (r, c) hb
      (mem_of_val (rv := r.val) (cv := c.val) rfl rfl hx (by omega) (by omega) (by omega))
  omega

/-- A tile containing the cell directly above a black cell ends at the black cell's row
minus one. -/
theorem pin_x_max {B : Finset (Point n)} {M : Matilda n B} {r r' c c' : Fin n}
    (hmem : M.mem (r', c')) (hr : r'.val + 1 = r.val) (hc : c'.val = c.val)
    (hb : (r, c) ∈ B) : M.x_max = r.val - 1 := by
  have h1 := mem_ymin hmem
  have h2 := mem_ymax hmem
  have h3 := mem_xmin hmem
  have h4 := mem_xmax hmem
  have hge : r.val - 1 ≤ M.x_max := by omega
  have hnot : ¬ r.val ≤ M.x_max := by
    intro hx
    exact M.h_disjoint (r, c) hb
      (mem_of_val (rv := r.val) (cv := c.val) rfl rfl (by omega) hx (by omega) (by omega))
  omega

/-! ## The shadow lemma for row `0` -/

/-- If `S` is a tile with `S.x_min = 1` whose column interval contains `j`, then the tile
`T` of the white cell `(0,j)` is a height-1 tile of row `0` (`T.x_max = 0`): otherwise it
would meet row `1` in the cell `(1,j)`, which is in `S`. -/
theorem thin_row_zero_of_below (hn : 2 ≤ n) {B : Finset (Point n)} {P : Finset (Matilda n B)}
    (hv : IsValidConfiguration n B P) {S : Matilda n B} (hSP : S ∈ P)
    (hSx : S.x_min = 1) {j : Fin n} (hj1 : S.y_min ≤ j.val) (hj2 : j.val ≤ S.y_max)
    {T : Matilda n B} (hTP : T ∈ P) (hTm : T.mem ((⟨0, by omega⟩ : Fin n), j)) :
    T.x_max = 0 := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have hTxmin : T.x_min = 0 := by
    have h := mem_xmin hTm
    rw [h0v] at h
    omega
  by_contra hx
  have hx1 : 1 ≤ T.x_max := by omega
  have hTm1 : T.mem ((⟨1, by omega⟩ : Fin n), j) :=
    mem_of_val (rv := 1) (cv := j.val) rfl rfl (by omega) (by omega) (mem_ymin hTm)
      (mem_ymax hTm)
  by_cases hwb : ((⟨1, by omega⟩ : Fin n), j) ∈ B
  · exact T.h_disjoint _ hwb hTm1
  · have hxx : S.x_min ≤ S.x_max := S.h_x_le
    have hSm1 : S.mem ((⟨1, by omega⟩ : Fin n), j) :=
      mem_of_val (rv := 1) (cv := j.val) rfl rfl (by omega) (by omega) hj1 hj2
    have heq : T = S := eq_of_mem_white hv hwb hTP hSP hTm1 hSm1
    rw [heq, hSx] at hTxmin
    omega

/-! ## The shape of the two tiles at the top -/

theorem top_pair {B : Finset (Point n)} {P : Finset (Matilda n B)} (hn : 2 ≤ n)
    (hv : IsValidConfiguration n B P) {r1 c1 : Fin n} (hr1 : r1.val = 0)
    (hB1 : (r1, c1) ∈ B)
    (hrow0 : ∀ (r c : Fin n), (r, c) ∈ B → r.val = 0 → c = c1)
    (hc1ne0 : c1.val ≠ 0) (hc1nen : c1.val ≠ n - 1)
    (hblock1 : ∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → c1.val < c.val)
    (huniq0 : ∀ (M M' : Matilda n B), M ∈ P → M' ∈ P → M.x_min = 0 → M.x_max = 0 →
      M'.x_min = 0 → M'.x_max = 0 → M = M')
    (hzc1 : ∀ (M : Matilda n B), M ∈ P → M.y_min = c1.val → M.y_max = c1.val → False) :
    (∃ M : Matilda n B, M ∈ P ∧ M.x_min = 0 ∧ M.x_max = 0 ∧ M.y_min = c1.val + 1 ∧
      (∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → c.val ≤ M.y_max)) ∧
    (∃ M : Matilda n B, M ∈ P ∧ M.x_min = 1 ∧ M.y_min = c1.val ∧ c1.val < M.y_max ∧
      (∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → M.y_max < c.val) ∧
      (∀ (r c : Fin n), (r, c) ∈ B → c1.val < c.val → c.val ≤ M.y_max → M.x_max < r.val)) := by
  have h0v : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  have h1v : ((⟨1, by omega⟩ : Fin n) : ℕ) = 1 := rfl
  -- the black cell of row `1`
  obtain ⟨s1, hs1B, hs1uniq⟩ :=
    Submission.Lib.BoundaryThin.existsUnique_black_row hv (⟨1, by omega⟩ : Fin n)
  have hs1gt : c1.val < s1.val := hblock1 _ s1 hs1B h1v
  -- `H_t`, the unique height-1 tile of row `0`
  obtain ⟨Ht, hHtP, hHtxmin, hHtxmax⟩ :=
    Submission.Lib.BoundaryThin.exists_height_one_tile_row_zero hn hv
  -- `H_t` is the tile of `(0, s1)`
  have hw0s1 : ((⟨0, by omega⟩ : Fin n), s1) ∉ B := by
    intro h
    have hc := hrow0 _ s1 h h0v
    rw [hc] at hs1gt
    omega
  obtain ⟨S, ⟨hSP, hSmem⟩, -⟩ := hv.2.2.2 _ hw0s1
  have hSxmin : S.x_min = 0 := by
    have h := mem_xmin hSmem
    rw [h0v] at h
    omega
  have hSxmax : S.x_max = 0 := by
    by_contra hx
    have hx1 : 1 ≤ S.x_max := by omega
    have hSm : S.mem ((⟨1, by omega⟩ : Fin n), s1) :=
      mem_of_val (rv := 1) (cv := s1.val) rfl rfl (by omega) (by omega) (mem_ymin hSmem)
        (mem_ymax hSmem)
    exact S.h_disjoint _ hs1B hSm
  have hSHt : S = Ht := huniq0 S Ht hSP hHtP hSxmin hSxmax hHtxmin hHtxmax
  have hHts1 : Ht.mem ((⟨0, by omega⟩ : Fin n), s1) := hSHt ▸ hSmem
  have hHtymin_s1 : Ht.y_min ≤ s1.val := mem_ymin hHts1
  have hHtymax_s1 : s1.val ≤ Ht.y_max := mem_ymax hHts1
  -- `H_t` avoids the black cell `(r1, c1)`
  have hHtexcl : ¬ (Ht.y_min ≤ c1.val ∧ c1.val ≤ Ht.y_max) := by
    rintro ⟨ha, hb⟩
    exact Ht.h_disjoint (r1, c1) hB1
      (mem_of_val (rv := r1.val) (cv := c1.val) rfl rfl (by omega) (by omega) ha hb)
  -- `S1`, the tile of `(1, c1)`
  have hw1 : ((⟨1, by omega⟩ : Fin n), c1) ∉ B := by
    intro h
    have hc := hblock1 _ c1 h h1v
    omega
  obtain ⟨S1, ⟨hS1P, hS1mem⟩, -⟩ := hv.2.2.2 _ hw1
  have hS1xmin : S1.x_min = 1 := by
    have h := pin_x_min (M := S1) (r := r1) (c := c1)
      (r' := (⟨1, by omega⟩ : Fin n)) (c' := c1) hS1mem (by rw [h1v, hr1]) rfl hB1
    omega
  have hS1yle : S1.y_min ≤ c1.val := mem_ymin hS1mem
  have hS1yge : c1.val ≤ S1.y_max := mem_ymax hS1mem
  -- `S1.y_min = c1`
  have hS1ymin : S1.y_min = c1.val := by
    refine le_antisymm hS1yle ?_
    by_contra hne
    have hlt : S1.y_min < c1.val := lt_of_not_ge hne
    have hjv : ((⟨c1.val - 1, by omega⟩ : Fin n) : ℕ) = c1.val - 1 := rfl
    have hw0 : ((⟨0, by omega⟩ : Fin n), (⟨c1.val - 1, by omega⟩ : Fin n)) ∉ B := by
      intro h
      have hc := hrow0 _ _ h h0v
      have hvaleq : ((⟨c1.val - 1, by omega⟩ : Fin n) : ℕ) = c1.val := congrArg Fin.val hc
      rw [hjv] at hvaleq
      omega
    obtain ⟨T, ⟨hTP, hTm⟩, -⟩ := hv.2.2.2 _ hw0
    have hj1 : S1.y_min ≤ ((⟨c1.val - 1, by omega⟩ : Fin n) : ℕ) := by rw [hjv]; omega
    have hj2 : ((⟨c1.val - 1, by omega⟩ : Fin n) : ℕ) ≤ S1.y_max := by rw [hjv]; omega
    have hTxmax : T.x_max = 0 :=
      thin_row_zero_of_below hn hv hS1P hS1xmin hj1 hj2 hTP hTm
    have hTxmin : T.x_min = 0 := by
      have h := mem_xmin hTm
      rw [h0v] at h
      omega
    have hTHt : T = Ht := huniq0 T Ht hTP hHtP hTxmin hTxmax hHtxmin hHtxmax
    have hHtymin_j : Ht.y_min ≤ c1.val - 1 := by
      have h := mem_ymin hTm
      rw [hTHt, hjv] at h
      exact h
    have hHtymax_j : c1.val - 1 ≤ Ht.y_max := by
      have h := mem_ymax hTm
      rw [hTHt, hjv] at h
      exact h
    have hHtymax_lt : Ht.y_max < c1.val := by
      by_contra hcon
      exact hHtexcl ⟨by omega, by omega⟩
    omega
  -- `c1 < S1.y_max` (otherwise `S1` is a width-1 tile of column `c1`)
  have hS1ymax_gt : c1.val < S1.y_max := by
    rcases lt_or_eq_of_le hS1yge with h | h
    · exact h
    · exact (hzc1 S1 hS1P hS1ymin h.symm).elim
  -- the black cell `(1, s1)` is to the right of `S1`
  have hS1ymax_lt : S1.y_max < s1.val := by
    by_contra hcon
    have hs1le : s1.val ≤ S1.y_max := by omega
    have hxx : S1.x_min ≤ S1.x_max := S1.h_x_le
    have hSm : S1.mem ((⟨1, by omega⟩ : Fin n), s1) :=
      mem_of_val (rv := 1) (cv := s1.val) rfl rfl (by omega) (by omega) (by omega) hs1le
    exact S1.h_disjoint _ hs1B hSm
  refine ⟨?_, ?_⟩
  · -- (T1): the tile `Q` of `(0, c1+1)` is `H_t`
    refine ⟨Ht, hHtP, hHtxmin, hHtxmax, ?_, ?_⟩
    · have hjpv : ((⟨c1.val + 1, by omega⟩ : Fin n) : ℕ) = c1.val + 1 := rfl
      have hw0 : ((⟨0, by omega⟩ : Fin n), (⟨c1.val + 1, by omega⟩ : Fin n)) ∉ B := by
        intro h
        have hc := hrow0 _ _ h h0v
        have hvaleq : ((⟨c1.val + 1, by omega⟩ : Fin n) : ℕ) = c1.val := congrArg Fin.val hc
        rw [hjpv] at hvaleq
        omega
      obtain ⟨Q, ⟨hQP, hQmem⟩, -⟩ := hv.2.2.2 _ hw0
      have hQymin : Q.y_min = c1.val + 1 := by
        have h := pin_y_min (M := Q) (r := r1) (c := c1)
          (r' := (⟨0, by omega⟩ : Fin n)) (c' := (⟨c1.val + 1, by omega⟩ : Fin n)) hQmem
          (by rw [h0v, hr1]) (by rw [hjpv]) hB1
        omega
      have hQeq : Q = Ht := by
        by_cases hx : 1 ≤ Q.x_max
        · exfalso
          have hQxmin : Q.x_min = 0 := by
            have h := mem_xmin hQmem
            rw [h0v] at h
            omega
          have hQm1 : Q.mem ((⟨1, by omega⟩ : Fin n), (⟨c1.val + 1, by omega⟩ : Fin n)) :=
            mem_of_val (rv := 1) (cv := c1.val + 1) rfl (by rw [hjpv]) (by omega) (by omega)
              (mem_ymin hQmem) (mem_ymax hQmem)
          have hxx : S1.x_min ≤ S1.x_max := S1.h_x_le
          have hS1m1 : S1.mem ((⟨1, by omega⟩ : Fin n), (⟨c1.val + 1, by omega⟩ : Fin n)) :=
            mem_of_val (rv := 1) (cv := c1.val + 1) rfl (by rw [hjpv]) (by omega) (by omega)
              (by rw [hS1ymin]; omega) (by omega)
          by_cases hwb : ((⟨1, by omega⟩ : Fin n), (⟨c1.val + 1, by omega⟩ : Fin n)) ∈ B
          · exact Q.h_disjoint _ hwb hQm1
          · have heq : Q = S1 := eq_of_mem_white hv hwb hQP hS1P hQm1 hS1m1
            rw [heq, hS1xmin] at hQxmin
            omega
        · have hQxmax : Q.x_max = 0 := by omega
          have hQxmin : Q.x_min = 0 := by
            have h := mem_xmin hQmem
            rw [h0v] at h
            omega
          exact huniq0 Q Ht hQP hHtP hQxmin hQxmax hHtxmin hHtxmax
      rw [← hQeq]
      exact hQymin
    · intro r c hrc hr1v
      have hro : r = (⟨1, by omega⟩ : Fin n) := Fin.ext (by rw [h1v, hr1v])
      rw [hro] at hrc
      have hc : c = s1 := hs1uniq c hrc
      rw [hc]
      exact hHtymax_s1
  · -- (T2): `S1`
    refine ⟨S1, hS1P, hS1xmin, hS1ymin, hS1ymax_gt, ?_, ?_⟩
    · intro r c hrc hr1v
      have hro : r = (⟨1, by omega⟩ : Fin n) := Fin.ext (by rw [h1v, hr1v])
      rw [hro] at hrc
      have hc : c = s1 := hs1uniq c hrc
      rw [hc]
      exact hS1ymax_lt
    · intro r c hrc hcgt hcle
      by_contra hcon
      have hxle : r.val ≤ S1.x_max := by omega
      have hrge : 1 ≤ r.val := by
        rcases Nat.eq_zero_or_pos r.val with h0 | hpos
        · exfalso
          have hc := hrow0 r c hrc h0
          rw [hc] at hcgt
          omega
        · exact hpos
      exact S1.h_disjoint (r, c) hrc
        (mem_of_val (rv := r.val) (cv := c.val) rfl rfl (by omega) hxle (by omega) hcle)

/-! ## The shape of the two tiles at the bottom -/

theorem bottom_pair {B : Finset (Point n)} {P : Finset (Matilda n B)} (hn : 2 ≤ n)
    (hv : IsValidConfiguration n B P) {r2 c2 : Fin n} (hr2 : r2.val = n - 1)
    (hB2 : (r2, c2) ∈ B)
    (hrowlast : ∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 1 → c = c2)
    (hc2ne0 : c2.val ≠ 0) (hc2nen : c2.val ≠ n - 1)
    (hblock2 : ∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → c.val < c2.val)
    (huniqlast : ∀ (M M' : Matilda n B), M ∈ P → M' ∈ P → M.x_min = n - 1 →
      M.x_max = n - 1 → M'.x_min = n - 1 → M'.x_max = n - 1 → M = M')
    (hzc2 : ∀ (M : Matilda n B), M ∈ P → M.y_min = c2.val → M.y_max = c2.val → False) :
    (∃ M : Matilda n B, M ∈ P ∧ M.x_min = n - 1 ∧ M.x_max = n - 1 ∧ M.y_max = c2.val - 1 ∧
      (∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → M.y_min ≤ c.val)) ∧
    (∃ M : Matilda n B, M ∈ P ∧ M.x_max = n - 2 ∧ M.y_max = c2.val ∧ M.y_min < c2.val ∧
      (∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → c.val < M.y_min) ∧
      (∀ (r c : Fin n), (r, c) ∈ B → M.y_min ≤ c.val → c.val < c2.val → r.val < M.x_min)) := by
  have hlastv : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) = n - 1 := rfl
  have hnp2v : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) = n - 2 := rfl
  -- the black cell of row `n-2`
  obtain ⟨s2, hs2B, hs2uniq⟩ :=
    Submission.Lib.BoundaryThin.existsUnique_black_row hv (⟨n - 2, by omega⟩ : Fin n)
  have hs2lt : s2.val < c2.val := hblock2 _ s2 hs2B hnp2v
  -- `H_b`, the unique height-1 tile of row `n-1`
  obtain ⟨Hb, hHbP, hHbxmin, hHbxmax⟩ :=
    Submission.Lib.BoundaryThin.exists_height_one_tile_row_last hn hv
  -- `H_b` is the tile of `(n-1, s2)`
  have hwls : ((⟨n - 1, by omega⟩ : Fin n), s2) ∉ B := by
    intro h
    have hc := hrowlast _ s2 h hlastv
    rw [hc] at hs2lt
    omega
  obtain ⟨S', ⟨hS'P, hS'mem⟩, -⟩ := hv.2.2.2 _ hwls
  have hS'xmax : S'.x_max = n - 1 := by
    have h := mem_xmax hS'mem
    rw [hlastv] at h
    have hb := S'.h_x_bound
    omega
  have hS'xmin : S'.x_min = n - 1 := by
    by_contra hx
    have hxx : S'.x_min ≤ S'.x_max := S'.h_x_le
    have hxle : S'.x_min ≤ n - 2 := by omega
    have hSm : S'.mem ((⟨n - 2, by omega⟩ : Fin n), s2) :=
      mem_of_val (rv := n - 2) (cv := s2.val) rfl rfl (by omega) (by omega)
        (mem_ymin hS'mem) (mem_ymax hS'mem)
    exact S'.h_disjoint _ hs2B hSm
  have hS'Hb : S' = Hb := huniqlast S' Hb hS'P hHbP hS'xmin hS'xmax hHbxmin hHbxmax
  have hHbs2 : Hb.mem ((⟨n - 1, by omega⟩ : Fin n), s2) := hS'Hb ▸ hS'mem
  have hHbyle_s2 : Hb.y_min ≤ s2.val := mem_ymin hHbs2
  have hHbyge_s2 : s2.val ≤ Hb.y_max := mem_ymax hHbs2
  -- `H_b` avoids the black cell `(r2, c2)`
  have hHbexcl : ¬ (Hb.y_min ≤ c2.val ∧ c2.val ≤ Hb.y_max) := by
    rintro ⟨ha, hb⟩
    exact Hb.h_disjoint (r2, c2) hB2
      (mem_of_val (rv := r2.val) (cv := c2.val) rfl rfl (by omega) (by omega) ha hb)
  -- `S3`, the tile of `(n-2, c2)`
  have hw3 : ((⟨n - 2, by omega⟩ : Fin n), c2) ∉ B := by
    intro h
    have hc := hblock2 _ c2 h hnp2v
    omega
  obtain ⟨S3, ⟨hS3P, hS3mem⟩, -⟩ := hv.2.2.2 _ hw3
  have hS3xmax : S3.x_max = n - 2 := by
    have h := pin_x_max (M := S3) (r := r2) (c := c2)
      (r' := (⟨n - 2, by omega⟩ : Fin n)) (c' := c2) hS3mem (by rw [hnp2v, hr2]; omega) rfl hB2
    omega
  have hS3yle : S3.y_min ≤ c2.val := mem_ymin hS3mem
  have hS3yge : c2.val ≤ S3.y_max := mem_ymax hS3mem
  -- `S3.y_max = c2`
  have hS3ymax : S3.y_max = c2.val := by
    refine le_antisymm ?_ hS3yge
    by_contra hcon
    have hgt : c2.val < S3.y_max := by omega
    have hjv : ((⟨c2.val + 1, by omega⟩ : Fin n) : ℕ) = c2.val + 1 := rfl
    have hw : ((⟨n - 1, by omega⟩ : Fin n), (⟨c2.val + 1, by omega⟩ : Fin n)) ∉ B := by
      intro h
      have hc := hrowlast _ _ h hlastv
      have hvaleq : ((⟨c2.val + 1, by omega⟩ : Fin n) : ℕ) = c2.val := congrArg Fin.val hc
      rw [hjv] at hvaleq
      omega
    obtain ⟨T, ⟨hTP, hTm⟩, -⟩ := hv.2.2.2 _ hw
    have hTxmax : T.x_max = n - 1 := by
      have h := mem_xmax hTm
      rw [hlastv] at h
      have hb := T.h_x_bound
      omega
    have hTxmin : T.x_min = n - 1 := by
      by_contra hx
      have hxxT : T.x_min ≤ T.x_max := T.h_x_le
      have hxle : T.x_min ≤ n - 2 := by omega
      have hTm' : T.mem ((⟨n - 2, by omega⟩ : Fin n), (⟨c2.val + 1, by omega⟩ : Fin n)) :=
        mem_of_val (rv := n - 2) (cv := c2.val + 1) rfl (by rw [hjv]) (by omega) (by omega)
          (mem_ymin hTm) (mem_ymax hTm)
      have hxx : S3.x_min ≤ S3.x_max := S3.h_x_le
      have hS3m' : S3.mem ((⟨n - 2, by omega⟩ : Fin n), (⟨c2.val + 1, by omega⟩ : Fin n)) :=
        mem_of_val (rv := n - 2) (cv := c2.val + 1) rfl (by rw [hjv]) (by omega) (by omega)
          (by omega) (by omega)
      by_cases hwb : ((⟨n - 2, by omega⟩ : Fin n), (⟨c2.val + 1, by omega⟩ : Fin n)) ∈ B
      · exact T.h_disjoint _ hwb hTm'
      · have heq : T = S3 := eq_of_mem_white hv hwb hTP hS3P hTm' hS3m'
        rw [heq, hS3xmax] at hTxmax
        omega
    have hTHb : T = Hb := huniqlast T Hb hTP hHbP hTxmin hTxmax hHbxmin hHbxmax
    have hHbj : c2.val + 1 ≤ Hb.y_max := by
      have h := mem_ymax hTm
      rw [hTHb] at h
      rw [hjv] at h
      exact h
    exact hHbexcl ⟨by omega, by omega⟩
  -- `S3.y_min < c2` (otherwise `S3` is a width-1 tile of column `c2`)
  have hS3ymin : S3.y_min < c2.val := by
    rcases lt_or_eq_of_le hS3yle with h | h
    · exact h
    · exact (hzc2 S3 hS3P h hS3ymax).elim
  refine ⟨?_, ?_⟩
  · -- (T3): the tile `Q` of `(n-1, c2-1)` is `H_b`
    refine ⟨Hb, hHbP, hHbxmin, hHbxmax, ?_, ?_⟩
    · have hjmv : ((⟨c2.val - 1, by omega⟩ : Fin n) : ℕ) = c2.val - 1 := rfl
      have hw : ((⟨n - 1, by omega⟩ : Fin n), (⟨c2.val - 1, by omega⟩ : Fin n)) ∉ B := by
        intro h
        have hc := hrowlast _ _ h hlastv
        have hvaleq : ((⟨c2.val - 1, by omega⟩ : Fin n) : ℕ) = c2.val := congrArg Fin.val hc
        rw [hjmv] at hvaleq
        omega
      obtain ⟨Q, ⟨hQP, hQmem⟩, -⟩ := hv.2.2.2 _ hw
      have hQymax : Q.y_max = c2.val - 1 := by
        have h := pin_y_max (M := Q) (r := r2) (c := c2)
          (r' := (⟨n - 1, by omega⟩ : Fin n)) (c' := (⟨c2.val - 1, by omega⟩ : Fin n)) hQmem
          (by rw [hlastv, hr2]) (by rw [hjmv]; omega) hB2
        omega
      have hQeq : Q = Hb := by
        by_cases hx : Q.x_min ≤ n - 2
        · exfalso
          have hQxmax : Q.x_max = n - 1 := by
            have h := mem_xmax hQmem
            rw [hlastv] at h
            have hb := Q.h_x_bound
            omega
          have hQm : Q.mem ((⟨n - 2, by omega⟩ : Fin n), (⟨c2.val - 1, by omega⟩ : Fin n)) :=
            mem_of_val (rv := n - 2) (cv := c2.val - 1) rfl (by rw [hjmv]) (by omega) (by omega)
              (mem_ymin hQmem) (mem_ymax hQmem)
          have hxx : S3.x_min ≤ S3.x_max := S3.h_x_le
          have hS3m : S3.mem ((⟨n - 2, by omega⟩ : Fin n), (⟨c2.val - 1, by omega⟩ : Fin n)) :=
            mem_of_val (rv := n - 2) (cv := c2.val - 1) rfl (by rw [hjmv]) (by omega) (by omega)
              (by omega) (by omega)
          by_cases hwb : ((⟨n - 2, by omega⟩ : Fin n), (⟨c2.val - 1, by omega⟩ : Fin n)) ∈ B
          · exact Q.h_disjoint _ hwb hQm
          · have heq : Q = S3 := eq_of_mem_white hv hwb hQP hS3P hQm hS3m
            rw [heq] at hQxmax
            omega
        · have hb := Q.h_x_bound
          have hxxq : Q.x_min ≤ Q.x_max := Q.h_x_le
          have hQxmin : Q.x_min = n - 1 := by omega
          have hQxmax : Q.x_max = n - 1 := by
            have h := mem_xmax hQmem
            rw [hlastv] at h
            omega
          exact huniqlast Q Hb hQP hHbP hQxmin hQxmax hHbxmin hHbxmax
      rw [← hQeq]
      exact hQymax
    · intro r c hrc hr2v
      have hrn : r = (⟨n - 2, by omega⟩ : Fin n) := Fin.ext (by rw [hnp2v, hr2v])
      rw [hrn] at hrc
      have hc : c = s2 := hs2uniq c hrc
      rw [hc]
      exact hHbyle_s2
  · -- (T4): `S3`
    refine ⟨S3, hS3P, hS3xmax, hS3ymax, hS3ymin, ?_, ?_⟩
    · intro r c hrc hr2v
      have hrn : r = (⟨n - 2, by omega⟩ : Fin n) := Fin.ext (by rw [hnp2v, hr2v])
      rw [hrn] at hrc
      have hc : c = s2 := hs2uniq c hrc
      rw [hc]
      by_contra hcon
      have hle : S3.y_min ≤ s2.val := by omega
      have hxx : S3.x_min ≤ S3.x_max := S3.h_x_le
      have hS3m : S3.mem ((⟨n - 2, by omega⟩ : Fin n), s2) :=
        mem_of_val (rv := n - 2) (cv := s2.val) rfl rfl (by omega) (by omega) hle (by omega)
      exact S3.h_disjoint _ hs2B hS3m
    · intro r c hrc hcy hclt
      by_contra hcon
      have hxge : S3.x_min ≤ r.val := by omega
      have hrlt := r.isLt
      have hrle : r.val ≤ n - 2 := by
        by_contra hgt
        have hrv : r.val = n - 1 := by omega
        have hc := hrowlast r c hrc hrv
        rw [hc] at hclt
        omega
      exact S3.h_disjoint (r, c) hrc
        (mem_of_val (rv := r.val) (cv := c.val) rfl rfl hxge (by omega) hcy (by omega))

end Submission.Obl.top_shapes

open Imo2025P6
open Submission.Obl.top_shapes

theorem Submission.top_shapes : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (P : Finset (Imo2025P6.Matilda n B)), Imo2025P6.IsValidConfiguration n B P → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → ∀ (r1 r2 r3 r4 c1 c2 c3 c4 : Fin n), r1.val = 0 → r2.val = n - 1 → c3.val = 0 → c4.val = n - 1 → (r1, c1) ∈ B → (r2, c2) ∈ B → (r3, c3) ∈ B → (r4, c4) ∈ B → (∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r1 ∧ col' i = c1) → (∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r2 ∧ col' i = c2) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r3 ∧ col' i = c3) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r4 ∧ col' i = c4) → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r1.val ∧ M.x_max = r1.val) (Classical.decPred _) P).card = 1 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c1.val ∧ M.y_max = c1.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r2.val ∧ M.x_max = r2.val) (Classical.decPred _) P).card = 1 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c2.val ∧ M.y_max = c2.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r3.val ∧ M.x_max = r3.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c3.val ∧ M.y_max = c3.val) (Classical.decPred _) P).card = 1 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r4.val ∧ M.x_max = r4.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c4.val ∧ M.y_max = c4.val) (Classical.decPred _) P).card = 1 → (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.x_min = 0 ∧ M.x_max = 0 ∧ M.y_min = c1.val + 1 ∧ (∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → c.val ≤ M.y_max)) ∧ (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.x_min = 1 ∧ M.y_min = c1.val ∧ c1.val < M.y_max ∧ (∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → M.y_max < c.val) ∧ (∀ (r c : Fin n), (r, c) ∈ B → c1.val < c.val → c.val ≤ M.y_max → M.x_max < r.val)) ∧ (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.x_min = n - 1 ∧ M.x_max = n - 1 ∧ M.y_max = c2.val - 1 ∧ (∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → M.y_min ≤ c.val)) ∧ (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.x_max = n - 2 ∧ M.y_max = c2.val ∧ M.y_min < c2.val ∧ (∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → c.val < M.y_min) ∧ (∀ (r c : Fin n), (r, c) ∈ B → M.y_min ≤ c.val → c.val < c2.val → r.val < M.x_min)) := by
  intro n _inst hn B P hv L row col hrc hrmono hcmono D row2 col2 hrc2 hrmono2 hcmono2
    r1 r2 r3 r4 c1 c2 c3 c4 hr1 hr2 hc3 hc4 hB1 hB2 hB3 hB4 hi1 hi2 hd3 hd4
    hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
  have bo := Submission.boundary_order n hn B P hv L row col hrc hrmono hcmono D row2 col2
    hrc2 hrmono2 hcmono2 r1 r2 r3 r4 c1 c2 c3 c4 hr1 hr2 hc3 hc4 hB1 hB2 hB3 hB4
    hi1 hi2 hd3 hd4
  obtain ⟨-, -, -, -, hc1ne0, hc1nen, hc2ne0, hc2nen, -, -, -, -, hblock1, hblock2, -, -⟩ := bo
  -- the black cell of a boundary row
  have hrow0 : ∀ (r c : Fin n), (r, c) ∈ B → r.val = 0 → c = c1 := by
    intro r c hrc0 hr0
    have hpx : Imo2025P6.px (r, c) = Imo2025P6.px (r1, c1) := by
      show r.val = r1.val
      rw [hr0, hr1]
    exact congrArg Prod.snd (hv.2.1 (r, c) hrc0 (r1, c1) hB1 hpx)
  have hrowlast : ∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 1 → c = c2 := by
    intro r c hrc0 hr0
    have hpx : Imo2025P6.px (r, c) = Imo2025P6.px (r2, c2) := by
      show r.val = r2.val
      rw [hr0, hr2]
    exact congrArg Prod.snd (hv.2.1 (r, c) hrc0 (r2, c2) hB2 hpx)
  -- uniqueness of the height-1 tile of rows `0` and `n-1`
  have huniq0 : ∀ (M M' : Matilda n B), M ∈ P → M' ∈ P → M.x_min = 0 → M.x_max = 0 →
      M'.x_min = 0 → M'.x_max = 0 → M = M' := by
    intro M M' hM hM' h1 h2 h1' h2'
    refine uniq_of_card_one (p := fun M => M.x_min = r1.val ∧ M.x_max = r1.val)
      (inst := Classical.decPred _) hC1 hM hM' ⟨?_, ?_⟩ ⟨?_, ?_⟩
    all_goals omega
  have huniqlast : ∀ (M M' : Matilda n B), M ∈ P → M' ∈ P → M.x_min = n - 1 →
      M.x_max = n - 1 → M'.x_min = n - 1 → M'.x_max = n - 1 → M = M' := by
    intro M M' hM hM' h1 h2 h1' h2'
    refine uniq_of_card_one (p := fun M => M.x_min = r2.val ∧ M.x_max = r2.val)
      (inst := Classical.decPred _) hC3 hM hM' ⟨?_, ?_⟩ ⟨?_, ?_⟩
    all_goals omega
  -- no width-1 tile in the columns of the two boundary black cells
  have hzc1 : ∀ (M : Matilda n B), M ∈ P → M.y_min = c1.val → M.y_max = c1.val → False := by
    intro M hM h1 h2
    exact false_of_card_zero (p := fun M => M.y_min = c1.val ∧ M.y_max = c1.val)
      (inst := Classical.decPred _) hC2 hM ⟨h1, h2⟩
  have hzc2 : ∀ (M : Matilda n B), M ∈ P → M.y_min = c2.val → M.y_max = c2.val → False := by
    intro M hM h1 h2
    exact false_of_card_zero (p := fun M => M.y_min = c2.val ∧ M.y_max = c2.val)
      (inst := Classical.decPred _) hC4 hM ⟨h1, h2⟩
  have ht := top_pair hn hv hr1 hB1 hrow0 hc1ne0 hc1nen hblock1 huniq0 hzc1
  have hb := bottom_pair hn hv hr2 hB2 hrowlast hc2ne0 hc2nen hblock2 huniqlast hzc2
  exact ⟨ht.1, ht.2, hb.1, hb.2⟩
