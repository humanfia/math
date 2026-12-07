import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Combinatorics of the orbit portrait (angles in `ZMod 1023`)

External angles fixed by `θ ↦ 1024 θ` are `m / 1023`; we encode them by `m : ZMod 1023`.
The antiholomorphic quadratic map acts on angles by `μ u = -2 u`; note `μ^[10] = id` on
`ZMod 1023` since `(-2)^10 = 1024 ≡ 1`.

For a finite set `L` of angles and `s ∈ L`, `gap L s ∈ [1, 1023]` is the length (in units of
`1/1023`) of the complementary arc of `L` starting at `s` (counterclockwise), and
`next L s = s + gap L s` is its other endpoint.

`lev A j = (-2)^j • A` is the angle set at the `j`-th point of the cycle.

## The statement

Hypotheses (all supplied by the dynamics, see `Portrait.lean`):
* `hx` (semicircle property): at each level `j < 5` the arc starting at `x j` is *long*
  (`gap ≥ 512`, i.e. longer than half a turn). It contains the critical point.
* `hd` (nesting): for `1 ≤ j < 5`, every angle of level `0` lies in the open arc `CV j`
  of level `j` that is the image of the long arc of level `j-1`; this arc starts at
  `-2 * next (lev A (j-1)) (x (j-1))` and has length `2 * gap - 1023`.
* `he`: the half-return `g = f^5` (acting by `u ↦ -32 u`) maps the arc `CV 0` to itself,
  equivalently `next (lev A 4) (x 4) = -32 * x 4`.
* `hA32`: `A` is invariant under `u ↦ -32 u`.

Conclusion: `A` has at most two elements, and if exactly two they are not both fixed by
`u ↦ -32 u`.

## Proof sketch

Arc map. If `gap (lev A j) (x j) ≥ 512` then every other arc of level `j` is short, and the
arc of level `j` starting at `s` maps to the arc of level `j+1` starting at `-2 * next s`,
ending at `-2 * s`, of length `2 * gap s` if `s ≠ x j` and `2 * gap s - 1023` if `s = x j`
(the critical arc; its image is `CV (j+1)`). Levels are periodic with period 5 by `hA32`.
Write `f_*` for this arc map on start points; then `f_*^[10] s = 1024 * s = s` and
`f_*^[5] s = -32 * next s`.

For an arc `Y` of level 0 let `P Y = {k < 10 | f_*^[k] Y = x (k % 5)}` (steps at which it is
critical). If `P Y = ∅` then `gap Y = 1024 * gap Y`, absurd. If `9 ∈ P Y` then
`Y = f_*^[10] Y = CV 0`. If `4 ∈ P Y` then `f_*^[5] Y = CV 0` and by `he`, `f_*^[5] CV 0 = CV 0`,
so `Y = CV 0`. Otherwise let `k = max P Y ∈ {0,…,8} \ {4}`; then
`gap Y = 2^(9-k) * gap (CV ((k+1) % 5))` with `(k+1) % 5 ≠ 0`, and `hd` gives
`gap (CV j) > 1023 - gap (x 0)` for `j = 1..4` (all of `A` fits in the open arc `CV j`, while
the complement of the long arc `x 0` is the shortest arc containing `A`).

If `card A ≥ 3` pick an arc `Y ∉ {x 0, CV 0}`; then `gap Y < 1023 - gap (x 0)` but the above
gives `gap Y > 2 (1023 - gap (x 0))`: contradiction. If `A = {s, t}` with both fixed by
`-32`, then `f_*^[5]` swaps the two arcs, contradicting `he`.

## Formal proof

The arithmetic on arcs is done on the representatives `(u - s).val ∈ [0, 1023)` (positions
relative to a base point) and closed by `omega`; congruences modulo `1023` between bounded
naturals are first turned into explicit disjunctions (`cong_cases`).

In `portrait_combinatorics` we show that every `Y ∈ A` equals `x 0` or `CV 0`: otherwise
`gap A Y ≤ 511`, and a downward induction along the orbit `orbit A Y k` (`k = 10, …, 0`) shows
that no step is critical (a critical step `k ≢ 4 (mod 5)` would produce an arc of length
`≤ gap A Y` containing all of `A`, which is impossible; a critical step `k = 4` or `k = 9`
forces `Y = CV 0`), whence `gap A Y = 1024 * gap A Y`. For the second statement,
`next A (CV 0) = -2 * x 4` and `-32 * (-2 * x 4) = CV 0`, so if `-32` fixes `A` pointwise then
`next A (CV 0) = CV 0`, i.e. `A = {CV 0}`.
-/

namespace Submission.Obl.root_essential_loop_component_classification

/-- Length of the complementary arc of `L` starting at `s` (least `d > 0` with `s + d ∈ L`). -/
noncomputable def gap (L : Finset (ZMod 1023)) (s : ZMod 1023) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ s + (d : ZMod 1023) ∈ L}

/-- The other endpoint of the complementary arc of `L` starting at `s`. -/
noncomputable def next (L : Finset (ZMod 1023)) (s : ZMod 1023) : ZMod 1023 :=
  s + (gap L s : ZMod 1023)

/-- `u` lies in the open arc starting at `s` of length `g`. -/
def inOpenArc (s : ZMod 1023) (g : ℕ) (u : ZMod 1023) : Prop :=
  0 < (u - s).val ∧ (u - s).val < g

/-- The angle set at level `j`. -/
def lev (A : Finset (ZMod 1023)) (j : ℕ) : Finset (ZMod 1023) :=
  A.image (fun u => (-2 : ZMod 1023) ^ j * u)

/-! ### Basic API on arcs (used by `Portrait.lean` as well) -/

/-- `1023` is always admissible in the definition of `gap L s` when `s ∈ L`. -/
private theorem gap_mem_set {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) :
    1023 ∈ {d : ℕ | 0 < d ∧ s + (d : ZMod 1023) ∈ L} := by
  refine ⟨by norm_num, ?_⟩
  have : ((1023 : ℕ) : ZMod 1023) = 0 := by decide
  rw [this, add_zero]; exact hs

private theorem gap_spec {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) :
    0 < gap L s ∧ s + (gap L s : ZMod 1023) ∈ L :=
  Nat.sInf_mem ⟨_, gap_mem_set hs⟩

theorem gap_pos {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) : 0 < gap L s :=
  (gap_spec hs).1

theorem gap_le {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) : gap L s ≤ 1023 :=
  Nat.sInf_le (gap_mem_set hs)

theorem next_mem {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) : next L s ∈ L :=
  (gap_spec hs).2

private theorem gap_le_of {L : Finset (ZMod 1023)} {s : ZMod 1023} {d : ℕ} (hd : 0 < d)
    (hmem : s + (d : ZMod 1023) ∈ L) : gap L s ≤ d :=
  Nat.sInf_le ⟨hd, hmem⟩

/-- No element of `L` lies strictly inside the arc starting at `s`. -/
theorem not_mem_of_inOpenArc {L : Finset (ZMod 1023)} {s u : ZMod 1023} (hs : s ∈ L)
    (hu : inOpenArc s (gap L s) u) : u ∉ L := by
  intro huL
  have h := gap_le_of (L := L) (s := s) (d := (u - s).val) hu.1 (by
    rw [ZMod.natCast_zmod_val]; simpa using huL)
  exact absurd hu.2 (not_lt.2 h)

/-- Characterisation of `gap` as a least element. -/
private theorem gap_eq_of {L : Finset (ZMod 1023)} {t : ZMod 1023} {G : ℕ} (hG : 0 < G)
    (hmem : t + (G : ZMod 1023) ∈ L)
    (hmin : ∀ d : ℕ, 0 < d → d < G → t + (d : ZMod 1023) ∉ L) : gap L t = G := by
  apply le_antisymm (gap_le_of hG hmem)
  have hS := Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ t + (d : ZMod 1023) ∈ L}) ⟨G, hG, hmem⟩
  by_contra hlt
  exact hmin _ hS.1 (not_le.1 hlt) hS.2

/-- `(a - b).val` in terms of `a.val` and `b.val`. -/
private theorem val_sub_eq (a b : ZMod 1023) :
    (a - b).val = (a.val + 1023 - b.val) % 1023 := by
  have hb : b.val < 1023 := ZMod.val_lt b
  have h : a - b = ((a.val + 1023 - b.val : ℕ) : ZMod 1023) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have : (1023 : ZMod 1023) = 0 := by decide
    rw [this]; ring
  rw [h, ZMod.val_natCast]

/-- `(a - b).val` in terms of `a.val` and `b.val`, without `%`. -/
private theorem val_sub_cases (a b : ZMod 1023) :
    (b.val ≤ a.val ∧ (a - b).val = a.val - b.val) ∨
      (a.val < b.val ∧ (a - b).val = a.val + 1023 - b.val) := by
  rcases le_or_gt b.val a.val with h | h
  · exact Or.inl ⟨h, ZMod.val_sub h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [val_sub_eq, Nat.mod_eq_of_lt (by have := ZMod.val_lt a; omega)]

/-- An equality of casts of two naturals `< 4092` in `ZMod 1023`, made explicit. -/
private theorem cong_cases {a b : ℕ} (h : (a : ZMod 1023) = b) (ha : a < 4092)
    (hb : b < 4092) :
    a = b ∨ a = b + 1023 ∨ a = b + 2046 ∨ a = b + 3069 ∨ b = a + 1023 ∨ b = a + 2046 ∨
      b = a + 3069 := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  omega

/-- Positions of the elements of `L` relative to `s ∈ L`. -/
private theorem val_sub_of_mem {L : Finset (ZMod 1023)} {s u : ZMod 1023} (hs : s ∈ L)
    (hu : u ∈ L) : (u - s).val = 0 ∨ gap L s ≤ (u - s).val := by
  by_contra h
  push Not at h
  exact not_mem_of_inOpenArc hs ⟨Nat.pos_of_ne_zero h.1, h.2⟩ hu

/-- Two open complementary arcs containing the same point coincide. -/
private theorem eq_of_inOpenArc {L : Finset (ZMod 1023)} {s t u : ZMod 1023} (hs : s ∈ L)
    (ht : t ∈ L) (hsu : inOpenArc s (gap L s) u) (htu : inOpenArc t (gap L t) u) :
    s = t := by
  have h1 := val_sub_of_mem hs ht
  have h2 := val_sub_of_mem ht hs
  have e1 : (t - s).val = ((u - s).val + 1023 - (u - t).val) % 1023 := by
    rw [← val_sub_eq]; congr 1; ring
  have e2 : (s - t).val = ((u - t).val + 1023 - (u - s).val) % 1023 := by
    rw [← val_sub_eq]; congr 1; ring
  have hlt1 := ZMod.val_lt (u - s)
  have hlt2 := ZMod.val_lt (u - t)
  unfold inOpenArc at hsu htu
  have : (t - s).val = 0 := by omega
  rw [ZMod.val_eq_zero, sub_eq_zero] at this
  exact this.symm

/-- Every point off `L` lies in exactly one open complementary arc. -/
theorem existsUnique_inOpenArc {L : Finset (ZMod 1023)} (hL : L.Nonempty) {u : ZMod 1023}
    (hu : u ∉ L) : ∃! s, s ∈ L ∧ inOpenArc s (gap L s) u := by
  obtain ⟨t, ht⟩ := hL
  set S : Set ℕ := {d : ℕ | 0 < d ∧ u - (d : ZMod 1023) ∈ L} with hS
  have htS : (u - t).val ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
      rintro rfl; exact hu ht
    · rw [ZMod.natCast_zmod_val]; simpa using ht
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, htS⟩
  have hle : sInf S ≤ (u - t).val := Nat.sInf_le htS
  have hlt1023 : sInf S < 1023 := lt_of_le_of_lt hle (ZMod.val_lt _)
  set d0 := sInf S with hd0
  have hex : u - (d0 : ZMod 1023) ∈ L ∧ inOpenArc (u - d0) (gap L (u - d0)) u := by
    refine ⟨hmem.2, ?_, ?_⟩
    · rw [sub_sub_cancel, ZMod.val_natCast_of_lt hlt1023]; exact hmem.1
    · rw [sub_sub_cancel, ZMod.val_natCast_of_lt hlt1023]
      by_contra hge
      push Not at hge
      obtain ⟨hgpos, hgmem⟩ := gap_spec hmem.2
      rcases Nat.lt_or_eq_of_le hge with hlt | heq
      · have hS' : d0 - gap L (u - d0) ∈ S := by
          refine ⟨by omega, ?_⟩
          rw [Nat.cast_sub hlt.le]
          convert hgmem using 1; ring
        have := Nat.sInf_le hS'
        omega
      · apply hu
        rw [heq] at hgmem
        simpa using hgmem
  exact ⟨u - d0, hex, fun s hs => eq_of_inOpenArc hs.1 hex.1 hs.2 hex.2⟩

/-- Every point lies in exactly one half-open complementary arc `[s, next s)`. -/
private theorem existsUnique_le {L : Finset (ZMod 1023)} (hL : L.Nonempty) (u : ZMod 1023) :
    ∃! s, s ∈ L ∧ (u - s).val < gap L s := by
  by_cases hu : u ∈ L
  · refine ⟨u, ⟨hu, by simp [gap_pos hu]⟩, ?_⟩
    rintro s ⟨hs, hlt⟩
    by_contra hne
    have : 0 < (u - s).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]; exact fun h => hne h.symm
    exact not_mem_of_inOpenArc hs ⟨this, hlt⟩ hu
  · obtain ⟨s, ⟨hs, harc⟩, huniq⟩ := existsUnique_inOpenArc hL hu
    refine ⟨s, ⟨hs, harc.2⟩, ?_⟩
    rintro t ⟨ht, hlt⟩
    have : 0 < (u - t).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]; rintro rfl; exact hu ht
    exact huniq t ⟨ht, this, hlt⟩

/-- A half-open arc of length `g ≤ 1023` has `g` points. -/
private theorem card_arc (s : ZMod 1023) {g : ℕ} (hg : g ≤ 1023) :
    (Finset.univ.filter (fun u : ZMod 1023 => (u - s).val < g)).card = g := by
  have : (Finset.univ.filter (fun u : ZMod 1023 => (u - s).val < g)) =
      (Finset.range g).image (fun i : ℕ => s + (i : ZMod 1023)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨(u - s).val, h, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨i, hi, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]; exact hi
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have := congrArg ZMod.val (add_left_cancel hij)
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this

theorem sum_gap {L : Finset (ZMod 1023)} (hL : L.Nonempty) : ∑ s ∈ L, gap L s = 1023 := by
  have h1 : ∀ s ∈ L, gap L s = ∑ u : ZMod 1023, if (u - s).val < gap L s then 1 else 0 := by
    intro s hs
    rw [Finset.sum_boole, card_arc s (gap_le hs)]
    rfl
  have h2 : ∀ u : ZMod 1023, ∑ s ∈ L, (if (u - s).val < gap L s then 1 else 0) = 1 := by
    intro u
    rw [Finset.sum_boole]
    obtain ⟨s, hs, huniq⟩ := existsUnique_le hL u
    have : L.filter (fun s => (u - s).val < gap L s) = {s} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h; exact huniq t h
      · rintro rfl; exact hs
    rw [this, Finset.card_singleton]; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun u _ => h2 u)]
  simp

/-- The length of the image arc (the core of `arc_image`). Positions are measured from `x`:
elements of `L` sit at `0` or at `≥ gap L x ≥ 512`. -/
private theorem arc_gap {L : Finset (ZMod 1023)} {x : ZMod 1023} (hx : x ∈ L)
    (hlong : 512 ≤ gap L x) {s : ZMod 1023} (hs : s ∈ L) :
    gap (L.image (fun u => -2 * u)) (-2 * next L s) =
        (if s = x then 2 * gap L s - 1023 else 2 * gap L s) := by
  have h1023 : (1023 : ZMod 1023) = 0 := by decide
  have hgs := gap_pos hs
  have hgs' := gap_le hs
  have hgx' := gap_le hx
  have hPs := val_sub_of_mem hx hs
  have hPslt := ZMod.val_lt (s - x)
  have hXs := val_sub_of_mem hs hx
  have cXs := val_sub_cases 0 (s - x)
  rw [zero_sub, neg_sub, ZMod.val_zero] at cXs
  have hsx : s = x ↔ (s - x).val = 0 := by
    rw [ZMod.val_eq_zero, sub_eq_zero]
  apply gap_eq_of
  · split_ifs with h
    · subst h; omega
    · omega
  · have : -2 * next L s + ((if s = x then 2 * gap L s - 1023 else 2 * gap L s : ℕ) : ZMod 1023)
        = -2 * s := by
      unfold next
      split_ifs with h
      · subst h
        rw [Nat.cast_sub (by omega)]
        push_cast; rw [h1023]; ring
      · push_cast; ring
    rw [this]; exact Finset.mem_image_of_mem _ hs
  · intro d hd0 hdG hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 hmem
    have hcast : ((2 * (s - x).val + 2 * gap L s : ℕ) : ZMod 1023) =
        ((2 * (u - x).val + d : ℕ) : ZMod 1023) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      unfold next at heq
      linear_combination heq
    have hPu := val_sub_of_mem hx hu
    have hPult := ZMod.val_lt (u - x)
    have hYs := val_sub_of_mem hs hu
    have cYs := val_sub_cases (u - x) (s - x)
    rw [sub_sub_sub_cancel_right] at cYs
    have hdlt : d < 2046 := by split_ifs at hdG <;> omega
    have hcc := cong_cases hcast (by omega) (by omega)
    split_ifs at hdG with h
    · have hP0 : (s - x).val = 0 := hsx.1 h
      subst h
      rcases hcc with h | h | h | h | h | h | h <;> omega
    · have hP0 : (s - x).val ≠ 0 := fun h0 => h (hsx.2 h0)
      rcases hcc with h | h | h | h | h | h | h <;> omega

/-- The image of an arc under `u ↦ -2 u`, when the arc starting at `x` is long. -/
theorem arc_image {L : Finset (ZMod 1023)} {x : ZMod 1023} (hx : x ∈ L)
    (hlong : 512 ≤ gap L x) {s : ZMod 1023} (hs : s ∈ L) :
    -2 * next L s ∈ L.image (fun u => -2 * u) ∧
      next (L.image (fun u => -2 * u)) (-2 * next L s) = -2 * s ∧
      gap (L.image (fun u => -2 * u)) (-2 * next L s) =
        (if s = x then 2 * gap L s - 1023 else 2 * gap L s) := by
  have hgap := arc_gap hx hlong hs
  refine ⟨Finset.mem_image_of_mem _ (next_mem hs), ?_, hgap⟩
  have e : next (L.image (fun u => -2 * u)) (-2 * next L s) =
      -2 * next L s + (gap (L.image (fun u => -2 * u)) (-2 * next L s) : ZMod 1023) := rfl
  rw [e, hgap]
  have h1023 : (1023 : ZMod 1023) = 0 := by decide
  unfold next
  split_ifs with h
  · subst h
    rw [Nat.cast_sub (by omega)]
    push_cast; rw [h1023]; ring
  · push_cast; ring

/-- Two distinct arcs have total length at most `1023`. -/
private theorem gap_add_gap_le {L : Finset (ZMod 1023)} {x y : ZMod 1023} (hx : x ∈ L)
    (hy : y ∈ L) (hxy : x ≠ y) : gap L x + gap L y ≤ 1023 := by
  have hsub : ({x, y} : Finset (ZMod 1023)) ⊆ L := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset (f := gap L) hsub
  rw [Finset.sum_pair hxy, sum_gap ⟨x, hx⟩] at this
  exact this

/-- At most one arc is long. -/
theorem eq_of_long {L : Finset (ZMod 1023)} {x y : ZMod 1023} (hx : x ∈ L) (hy : y ∈ L)
    (hgx : 512 ≤ gap L x) (hgy : 512 ≤ gap L y) : x = y := by
  by_contra hxy
  have := gap_add_gap_le hx hy hxy
  omega

theorem lev_succ (A : Finset (ZMod 1023)) (j : ℕ) :
    lev A (j + 1) = (lev A j).image (fun u => -2 * u) := by
  unfold lev
  rw [Finset.image_image]
  congr 1
  funext u
  simp only [Function.comp]
  ring

/-! ### The orbit of an arc and the main statement -/

/-- The start points of the images of the arc of level `0` starting at `Y` under the arc map:
the arc of level `k` starting at `orbit A Y k` is mapped onto the arc of level `k + 1` starting
at `orbit A Y (k + 1)`. -/
private noncomputable def orbit (A : Finset (ZMod 1023)) (Y : ZMod 1023) : ℕ → ZMod 1023
  | 0 => Y
  | k + 1 => -2 * next (lev A k) (orbit A Y k)

private theorem lev_zero (A : Finset (ZMod 1023)) : lev A 0 = A := by
  unfold lev; simp

private theorem lev_add_five {A : Finset (ZMod 1023)} (hA32 : A.image (fun u => -32 * u) = A)
    (j : ℕ) : lev A (j + 5) = lev A j := by
  unfold lev
  conv_rhs => rw [← hA32]
  rw [Finset.image_image]
  congr 1
  funext u
  simp only [Function.comp]
  ring

private theorem lev_mod {A : Finset (ZMod 1023)} (hA32 : A.image (fun u => -32 * u) = A)
    (j : ℕ) : lev A j = lev A (j % 5) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j 5 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
      rw [lev_add_five hA32, ih k (by omega), Nat.add_mod_right]

theorem portrait_combinatorics (A : Finset (ZMod 1023)) (hA : A.Nonempty)
    (hA32 : A.image (fun u => -32 * u) = A)
    (x : ℕ → ZMod 1023)
    (hx : ∀ j, j < 5 → x j ∈ lev A j ∧ 512 ≤ gap (lev A j) (x j))
    (hd : ∀ j, 1 ≤ j → j < 5 → ∀ a ∈ A,
      inOpenArc (-2 * next (lev A (j - 1)) (x (j - 1)))
        (2 * gap (lev A (j - 1)) (x (j - 1)) - 1023) a)
    (he : next (lev A 4) (x 4) = -32 * x 4) :
    A.card ≤ 2 ∧ (A.card = 2 → ∃ a ∈ A, -32 * a ≠ a) := by
  -- levels are `5`-periodic, and the arc map is described by `arc_image` at every level
  have hlev0 : lev A 0 = A := lev_zero A
  have hlevm := lev_mod hA32
  have hlev5 : lev A 5 = A := by rw [hlevm 5]; simpa using hlev0
  have hlev10 : lev A 10 = A := by rw [hlevm 10]; simpa using hlev0
  have hlev9 : lev A 9 = lev A 4 := by rw [hlevm 9]
  have hX : ∀ j, x (j % 5) ∈ lev A j ∧ 512 ≤ gap (lev A j) (x (j % 5)) := by
    intro j
    rw [hlevm j]
    exact hx (j % 5) (Nat.mod_lt _ (by norm_num))
  have hstep : ∀ j, ∀ s ∈ lev A j,
      -2 * next (lev A j) s ∈ lev A (j + 1) ∧
      next (lev A (j + 1)) (-2 * next (lev A j) s) = -2 * s ∧
      gap (lev A (j + 1)) (-2 * next (lev A j) s) =
        (if s = x (j % 5) then 2 * gap (lev A j) s - 1023 else 2 * gap (lev A j) s) := by
    intro j s hs
    rw [lev_succ]
    exact arc_image (hX j).1 (hX j).2 hs
  have hx0 : x 0 ∈ A ∧ 512 ≤ gap A (x 0) := by
    have := hx 0 (by norm_num)
    rwa [hlev0] at this
  have hx4 : x 4 ∈ lev A 4 := (hx 4 (by norm_num)).1
  -- the arc `CV 0` of level `0`, image of the long arc of level `4`
  obtain ⟨CV0, hCV0def⟩ : ∃ c, c = -2 * next (lev A 4) (x 4) := ⟨_, rfl⟩
  have hCV0 : CV0 = 64 * x 4 := by rw [hCV0def, he]; ring
  have hCV0mem : CV0 ∈ A := by
    have := (hstep 4 (x 4) hx4).1
    rw [show (4 : ℕ) + 1 = 5 from rfl, hlev5] at this
    rw [hCV0def]; exact this
  have hCV0next : next A CV0 = -2 * x 4 := by
    have := (hstep 4 (x 4) hx4).2.1
    rw [show (4 : ℕ) + 1 = 5 from rfl, hlev5] at this
    rw [hCV0def]; exact this
  -- arcs of level `0` other than the long one are short
  have hsmall : ∀ Y ∈ A, Y ≠ x 0 → gap A Y ≤ 511 := by
    intro Y hY hne
    have := gap_add_gap_le hY hx0.1 hne
    omega
  -- an open arc containing all of `A` is longer than every short arc of level `0`
  have hbig : ∀ (c : ZMod 1023) (ℓ : ℕ), (∀ a ∈ A, inOpenArc c ℓ a) →
      ∀ Y ∈ A, gap A Y ≤ 511 → gap A Y < ℓ := by
    intro c ℓ hc Y hY hYs
    have hcA : c ∉ A := by
      intro hcA
      have := (hc c hcA).1
      simp at this
    obtain ⟨s, ⟨hs, hsc⟩, -⟩ := existsUnique_inOpenArc hA hcA
    have hcs := hc s hs
    have cv := val_sub_cases 0 (s - c)
    rw [zero_sub, neg_sub, ZMod.val_zero] at cv
    unfold inOpenArc at hsc hcs
    by_cases hsY : s = Y
    · subst hsY
      omega
    · have := gap_add_gap_le hs hY hsY
      omega
  -- every arc of level `0` starts at `x 0` or at `CV0`
  have hmain : ∀ Y ∈ A, Y = x 0 ∨ Y = CV0 := by
    intro Y hY
    by_contra hcon
    push Not at hcon
    obtain ⟨hY0, hYCV⟩ := hcon
    have hYsmall := hsmall Y hY hY0
    have omem : ∀ k, orbit A Y k ∈ lev A k := by
      intro k
      induction k with
      | zero => show Y ∈ lev A 0; rw [hlev0]; exact hY
      | succ k ih => exact (hstep k _ ih).1
    have otwo : ∀ k, orbit A Y (k + 2) = 4 * orbit A Y k := by
      intro k
      have h := (hstep k _ (omem k)).2.1
      show -2 * next (lev A (k + 1)) (-2 * next (lev A k) (orbit A Y k)) = 4 * orbit A Y k
      rw [h]; ring
    have ogap : ∀ k, gap (lev A (k + 1)) (orbit A Y (k + 1)) =
        (if orbit A Y k = x (k % 5) then 2 * gap (lev A k) (orbit A Y k) - 1023
          else 2 * gap (lev A k) (orbit A Y k)) :=
      fun k => (hstep k _ (omem k)).2.2
    have o4 : orbit A Y 4 = 16 * Y := by
      have h2 : orbit A Y 2 = 4 * Y := otwo 0
      have h4 : orbit A Y 4 = 4 * orbit A Y 2 := otwo 2
      rw [h4, h2]; ring
    have o10 : orbit A Y 10 = Y := by
      have h6 : orbit A Y 6 = 4 * orbit A Y 4 := otwo 4
      have h8 : orbit A Y 8 = 4 * orbit A Y 6 := otwo 6
      have h10 : orbit A Y 10 = 4 * orbit A Y 8 := otwo 8
      rw [h10, h8, h6, o4]
      have : (1024 : ZMod 1023) = 1 := by decide
      linear_combination Y * this
    -- going backwards along the orbit, no step is critical, so the length doubles each time
    have key : ∀ n, n ≤ 10 →
        2 ^ n * gap (lev A (10 - n)) (orbit A Y (10 - n)) = gap A Y := by
      intro n
      induction n with
      | zero => intro _; simp [hlev10, o10]
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        obtain ⟨m, hm⟩ : ∃ m, m = 9 - n := ⟨_, rfl⟩
        have e1 : 10 - n = m + 1 := by omega
        have e2 : 10 - (n + 1) = m := by omega
        rw [e1] at ih'
        rw [e2]
        have hnc : orbit A Y m ≠ x (m % 5) := by
          intro hc
          by_cases h4 : m % 5 = 4
          · have : m = 4 ∨ m = 9 := by omega
            rcases this with rfl | rfl
            · apply hYCV
              rw [o4] at hc
              norm_num at hc
              rw [hCV0, ← hc]
              have : (64 * 16 : ZMod 1023) = 1 := by decide
              linear_combination (-Y) * this
            · apply hYCV
              have h10 : orbit A Y 10 = -2 * next (lev A 9) (orbit A Y 9) := rfl
              norm_num at hc
              rw [o10, hc, hlev9] at h10
              rw [h10, hCV0def]
          · have hj := hd (m % 5 + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hj
            have horb : orbit A Y (m + 1) = -2 * next (lev A m) (orbit A Y m) := rfl
            have hgap' : gap (lev A (m + 1)) (orbit A Y (m + 1)) =
                2 * gap (lev A m) (orbit A Y m) - 1023 := by
              rw [ogap m, ite_eq_left hc]
            have harc : ∀ a ∈ A, inOpenArc (orbit A Y (m + 1))
                (gap (lev A (m + 1)) (orbit A Y (m + 1))) a := by
              rw [hgap', horb, hc, hlevm m]
              exact hj
            have hlt := hbig _ _ harc Y hY hYsmall
            have hle : gap (lev A (m + 1)) (orbit A Y (m + 1)) ≤
                2 ^ n * gap (lev A (m + 1)) (orbit A Y (m + 1)) :=
              Nat.le_mul_of_pos_left _ (by positivity)
            omega
        rw [ogap m, ite_eq_right hnc] at ih'
        rw [pow_succ, mul_assoc]
        exact ih'
    have h10 := key 10 le_rfl
    have hpos := gap_pos hY
    have h0 : orbit A Y 0 = Y := rfl
    simp only [Nat.sub_self, hlev0, h0] at h10
    omega
  constructor
  · have hsub : A ⊆ {x 0, CV0} := by
      intro Y hY
      rcases hmain Y hY with h | h <;> simp [h]
    calc A.card ≤ ({x 0, CV0} : Finset (ZMod 1023)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · -- if both points are fixed by `-32`, then `next A CV0 = CV0`, so `A = {CV0}`
    intro hcard
    by_contra hcon
    push Not at hcon
    have h1 := hcon _ (next_mem hCV0mem)
    rw [hCV0next] at h1
    have hnext : next A CV0 = CV0 := by
      rw [hCV0next, hCV0]
      linear_combination -h1
    have hg : gap A CV0 = 1023 := by
      have h0 : ((gap A CV0 : ℕ) : ZMod 1023) = 0 := by
        unfold next at hnext
        linear_combination hnext
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := gap_pos hCV0mem
      have := gap_le hCV0mem
      omega
    obtain ⟨t, ht, htne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) CV0
    apply not_mem_of_inOpenArc hCV0mem _ ht
    rw [hg]
    refine ⟨?_, ZMod.val_lt _⟩
    rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
    exact htne

end Submission.Obl.root_essential_loop_component_classification
