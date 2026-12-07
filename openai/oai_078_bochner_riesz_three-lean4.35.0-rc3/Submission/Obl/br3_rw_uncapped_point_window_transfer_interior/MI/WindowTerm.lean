/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/WindowTerm.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Bridge

/-!
# The window term of the multiscale chain

Under exact point regularity at level `b`, the window term
`information (incLaw P T m) gLab bLab cLab` is at least `Lr * (1 - β₀) - 1`
whenever, in the window configuration of every level-`a` cell, the pairs
`(y, L)` with `exp (-Lr) * wν y L < νbar L` carry at most `β₀` of the mass.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_div)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh cell windowPoint)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
  (pointChart pencilChart pointOrigin windowCorner windowCorner_apply)
open scoped Classical

section Helpers

variable {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

theorem wν_eq_zero_of_not_mem {x₀ y L : Plane} (hL : L ∉ wSp N a b P T x₀ y) :
    wν N a b P T m x₀ y L = 0 := by
  unfold wν
  have : ∑ z ∈ wfib N a b P x₀ y, (((T z).filter (fun l => wline N a b x₀ l = L)).card : ℝ) =
      0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have h0 : (T z).filter (fun l => wline N a b x₀ l = L) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl hlL
      apply hL
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨l, hl, hlL⟩⟩
    rw [h0, Finset.card_empty, Nat.cast_zero]
  rw [this, zero_div]

theorem sum_fib_eq_wν (hm : 0 < m) {x₀ y : Plane} (hne : (wfib N a b P x₀ y).Nonempty)
    (L : Plane) :
    ∑ z ∈ wfib N a b P x₀ y, (((T z).filter (fun l => wline N a b x₀ l = L)).card : ℝ) =
      (wfib N a b P x₀ y).card * m * wν N a b P T m x₀ y L := by
  unfold wν
  have hden : ((wfib N a b P x₀ y).card : ℝ) * m ≠ 0 := by
    have h1 : (0 : ℝ) < (wfib N a b P x₀ y).card := by exact_mod_cast hne.card_pos
    have h2 : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  field_simp

/-- Exact regularity at level `b`: every subcell has the same population. -/
def RegAt (N b : ℕ) (P : Finset Plane) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, (cell P (blockGrid N b) x).card = (cell P (blockGrid N b) y).card

theorem wfib_card {hab : a ≤ b} {x₀ y : Plane} (hy : y ∈ wY N a b P x₀) {z : Plane}
    (hz : z ∈ P) (hreg : RegAt N b P) :
    (wfib N a b P x₀ y).card = (cell P (blockGrid N b) z).card := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hxP, hxc⟩ := Finset.mem_filter.mp hx
  rw [wfib_of_mem hab hxc]
  exact hreg x hxP z hz

theorem cell_card_eq_wY_mul {hab : a ≤ b} {x₀ : Plane} (hx₀ : x₀ ∈ P) (hreg : RegAt N b P) :
    (cell P (blockGrid N a) x₀).card =
      (wY N a b P x₀).card * (cell P (blockGrid N b) x₀).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := windowCorner N a b x₀)
    (s := cell P (blockGrid N a) x₀) (t := wY N a b P x₀)
    (fun z hz => Finset.mem_image_of_mem _ hz)
  rw [hfib]
  have : ∀ y ∈ wY N a b P x₀, ((cell P (blockGrid N a) x₀).filter
      (fun z => windowCorner N a b x₀ z = y)).card = (cell P (blockGrid N b) x₀).card := by
    intro y hy
    exact wfib_card (hab := hab) hy hx₀ hreg
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]

/-- The mean window law in terms of fibre sums. -/
theorem sum_cell_eq_νbar {hab : a ≤ b} (hm : 0 < m) {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (hreg : RegAt N b P) (L : Plane) :
    ∑ z ∈ cell P (blockGrid N a) x₀, (((T z).filter (fun l => wline N a b x₀ l = L)).card : ℝ) =
      (cell P (blockGrid N b) x₀).card * m * ((wY N a b P x₀).card *
        νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) L) := by
  have hYpos : (0 : ℝ) < (wY N a b P x₀).card := by
    have : (wY N a b P x₀).Nonempty :=
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx₀, rfl⟩)⟩
    exact_mod_cast this.card_pos
  rw [← Finset.sum_fiberwise_of_maps_to (g := windowCorner N a b x₀) (t := wY N a b P x₀)
    (fun z hz => Finset.mem_image_of_mem _ hz)]
  unfold νbar
  rw [mul_div_cancel₀ _ hYpos.ne', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hne := wfib_nonempty hy
  have hfeq : (cell P (blockGrid N a) x₀).filter (fun z => windowCorner N a b x₀ z = y) =
      wfib N a b P x₀ y := rfl
  rw [hfeq, sum_fib_eq_wν hm hne L, wfib_card (hab := hab) hy hx₀ hreg]
  split_ifs with hL
  · ring
  · simp [wν_eq_zero_of_not_mem hL]

end Helpers

section Term

variable {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The cell label at level `a`. -/
noncomputable def cLab (N a : ℕ) (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] : IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => blockGrid N a ω.1.1)

/-- The window line label of the window from level `a` to level `b`. -/
noncomputable def gLab (N a b : ℕ) (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] : IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => (blockGrid N a ω.1.1, wline N a b ω.1.1 ω.1.2))

/-- The geometric bad event of an incidence. -/
def BadAt (N a b : ℕ) (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) (θ : ℝ)
    (q : Plane × Plane) : Prop :=
  θ * wν N a b P T m q.1 (windowCorner N a b q.1 q.1) (wline N a b q.1 q.2) <
    νbar (wY N a b P q.1) (wSp N a b P T q.1) (wν N a b P T m q.1) (wline N a b q.1 q.2)

/-- The good event of the pointwise bound is the complement of the geometric bad
event, under point regularity at level `b`. -/
theorem good_iff [Nonempty (IΩ P T)] (hab : a ≤ b) (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (hreg : RegAt N b P) (Lr : ℝ) (ω : IΩ P T) :
    (Real.exp Lr * (fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N a P T v)) ω *
        fm (fun _ => unif P m) (fun v => (cLab N b P T v, cLab N a P T v)) ω) ≤
      fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N b P T v, cLab N a P T v)) ω *
        fm (fun _ => unif P m) (cLab N a P T) ω) ↔
      ¬ BadAt N a b P T m (Real.exp (-Lr)) ω.1 := by
  obtain ⟨⟨x, l⟩, hω⟩ := ω
  have hxl := mem_incPairs.mp hω
  simp only at hxl
  have hupos : 0 < unif P m := unif_pos hP hm
  -- the four fibre masses
  have hF1 : fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N a P T v))
      ⟨(x, l), hω⟩ =
      (∑ z ∈ cell P (blockGrid N a) x,
        (((T z).filter (fun l' => wline N a b x l' = wline N a b x l)).card : ℝ)) *
        unif P m := by
    unfold fm
    rw [fiberMass_uniform (fun q : Plane × Plane => (blockGrid N a q.1, wline N a b q.1 q.2))
      (fun v => (gLab N a b P T v, cLab N a P T v)) (fun ω₁ ω₂ => by
        simp only [gLab, cLab, Prod.mk.injEq, lab_eq_iff]
        constructor
        · rintro ⟨h1, -⟩; exact h1
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1⟩)]
    dsimp only
    have hc := card_inc_cell_line (N := N) (a := a) (b := b) (P := P) (T := T) x
      (wline N a b x l)
    have hfil : (incPairs P T).filter (fun q => (blockGrid N a q.1, wline N a b q.1 q.2) =
        (blockGrid N a x, wline N a b x l)) = (incPairs P T).filter (fun q =>
        blockGrid N a q.1 = blockGrid N a x ∧ wline N a b q.1 q.2 = wline N a b x l) := by
      apply Finset.filter_congr
      intro q _
      exact Prod.ext_iff
    rw [hfil, hc]
    push_cast
    rfl
  have hF2 : fm (fun _ => unif P m) (fun v => (cLab N b P T v, cLab N a P T v))
      ⟨(x, l), hω⟩ = ((cell P (blockGrid N b) x).card * m : ℝ) * unif P m := by
    unfold fm
    rw [fiberMass_uniform (fun q : Plane × Plane => blockGrid N b q.1)
      (fun v => (cLab N b P T v, cLab N a P T v)) (fun ω₁ ω₂ => by
        simp only [cLab, Prod.mk.injEq, lab_eq_iff]
        constructor
        · rintro ⟨h1, -⟩; exact h1
        · intro h1; exact ⟨h1, blockGrid_coarse_of_fine hab h1⟩)]
    dsimp only
    rw [card_inc_subcell (N := N) (b := b) (P := P) (T := T) hT x]
    push_cast
    rfl
  have hF3 : fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N b P T v,
      cLab N a P T v)) ⟨(x, l), hω⟩ =
      (∑ z ∈ cell P (blockGrid N b) x,
        (((T z).filter (fun l' => wline N a b x l' = wline N a b x l)).card : ℝ)) *
        unif P m := by
    unfold fm
    rw [fiberMass_uniform (fun q : Plane × Plane => (blockGrid N b q.1, wline N a b q.1 q.2))
      (fun v => (gLab N a b P T v, cLab N b P T v, cLab N a P T v)) (fun ω₁ ω₂ => by
        simp only [gLab, cLab, Prod.mk.injEq, lab_eq_iff]
        constructor
        · rintro ⟨⟨-, h2⟩, h3, -⟩; exact ⟨h3, h2⟩
        · rintro ⟨h3, h2⟩
          have hc := blockGrid_coarse_of_fine hab h3
          exact ⟨⟨hc, h2⟩, h3, hc⟩)]
    dsimp only
    have hc := card_inc_subcell_line (N := N) (a := a) (b := b) (P := P) (T := T) hab x
      (wline N a b x l)
    have hfil : (incPairs P T).filter (fun q => (blockGrid N b q.1, wline N a b q.1 q.2) =
        (blockGrid N b x, wline N a b x l)) = (incPairs P T).filter (fun q =>
        blockGrid N b q.1 = blockGrid N b x ∧ wline N a b q.1 q.2 = wline N a b x l) := by
      apply Finset.filter_congr
      intro q _
      exact Prod.ext_iff
    rw [hfil, hc]
    push_cast
    rfl
  have hF4 : fm (fun _ => unif P m) (cLab N a P T) ⟨(x, l), hω⟩ =
      ((cell P (blockGrid N a) x).card * m : ℝ) * unif P m := by
    unfold fm
    rw [fiberMass_uniform (fun q : Plane × Plane => blockGrid N a q.1) (cLab N a P T)
      (fun ω₁ ω₂ => by simp only [cLab, lab_eq_iff])]
    dsimp only
    rw [card_inc_cell (N := N) (a := a) (P := P) (T := T) hT x]
    push_cast
    rfl
  rw [hF1, hF2, hF3, hF4]
  -- express everything through the window configuration of the cell of `x`
  have hy : windowCorner N a b x x ∈ wY N a b P x :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxl.1, rfl⟩)
  have hne := wfib_nonempty hy
  rw [sum_cell_eq_νbar (hab := hab) hm hxl.1 hreg (wline N a b x l)]
  rw [← wfib_self hab P x, sum_fib_eq_wν hm hne (wline N a b x l), wfib_self hab P x]
  rw [cell_card_eq_wY_mul (hab := hab) hxl.1 hreg]
  unfold BadAt
  simp only
  rw [not_lt]
  push_cast
  have hpb : (0 : ℝ) < (cell P (blockGrid N b) x).card := by
    have : (cell P (blockGrid N b) x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxl.1, rfl⟩⟩
    exact_mod_cast this.card_pos
  have hnY : (0 : ℝ) < (wY N a b P x).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hy⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  generalize hV : νbar (wY N a b P x) (wSp N a b P T x) (wν N a b P T m x) (wline N a b x l) = V
  generalize hW : wν N a b P T m x (windowCorner N a b x x) (wline N a b x l) = W
  generalize hpb' : ((cell P (blockGrid N b) x).card : ℝ) = pb at hpb
  generalize hnY' : ((wY N a b P x).card : ℝ) = nY at hnY
  generalize hu : unif P m = u at hupos
  have hpos : 0 < pb * m * nY * (pb * m) * u * u := by positivity
  have hexp := Real.exp_pos Lr
  have hkey : Real.exp (-Lr) * W = W / Real.exp Lr := by
    rw [Real.exp_neg, inv_mul_eq_div]
  rw [hkey, le_div_iff₀ hexp]
  constructor
  · intro h
    have h' : Real.exp Lr * V * (pb * m * nY * (pb * m) * u * u) ≤
        W * (pb * m * nY * (pb * m) * u * u) := by nlinarith
    have h'' := le_of_mul_le_mul_right h' hpos
    linarith
  · intro h
    have h' : Real.exp Lr * V * (pb * m * nY * (pb * m) * u * u) ≤
        W * (pb * m * nY * (pb * m) * u * u) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    nlinarith

end Term

section Count

variable {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The bad incidences inside one parent cell. -/
theorem bad_cell_le (hab : a ≤ b) (hm : 0 < m) (hreg : RegAt N b P) (θ β₀ : ℝ)
    {x₀ : Plane} (hx₀ : x₀ ∈ P)
    (hβ : ∑ y ∈ wY N a b P x₀, ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
        θ * wν N a b P T m x₀ y L < νbar (wY N a b P x₀) (wSp N a b P T x₀)
          (wν N a b P T m x₀) L), wν N a b P T m x₀ y L ≤ β₀ * (wY N a b P x₀).card) :
    ∑ x ∈ cell P (blockGrid N a) x₀,
        (((T x).filter (fun l => BadAt N a b P T m θ (x, l))).card : ℝ) ≤
      β₀ * (cell P (blockGrid N a) x₀).card * m := by
  set bad : Plane → Plane → Prop := fun y L => θ * wν N a b P T m x₀ y L <
    νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) L with hbad
  -- bad incidences of one point, counted through their window lines
  have hrow : ∀ x ∈ cell P (blockGrid N a) x₀,
      (((T x).filter (fun l => BadAt N a b P T m θ (x, l))).card : ℝ) =
        ∑ L ∈ (wSp N a b P T x₀ (windowCorner N a b x₀ x)).filter (bad (windowCorner N a b x₀ x)),
          (((T x).filter (fun l => wline N a b x₀ l = L)).card : ℝ) := by
    intro x hx
    have hxc : blockGrid N a x = blockGrid N a x₀ := (Finset.mem_filter.mp hx).2
    have hfilter : (T x).filter (fun l => BadAt N a b P T m θ (x, l)) =
        (T x).filter (fun l => bad (windowCorner N a b x₀ x) (wline N a b x₀ l)) := by
      apply Finset.filter_congr
      intro l _
      have hSp : wSp N a b P T x = wSp N a b P T x₀ := funext (wSp_congr hxc)
      have hν : wν N a b P T m x = wν N a b P T m x₀ :=
        funext fun y => funext (wν_congr hxc y)
      simp only [BadAt, hSp, hν, windowCorner_congr hxc, wline_congr hxc, wY_congr hxc]
      exact Iff.rfl
    rw [hfilter]
    have hmaps : ∀ l ∈ (T x).filter (fun l => bad (windowCorner N a b x₀ x) (wline N a b x₀ l)),
        wline N a b x₀ l ∈ (wSp N a b P T x₀ (windowCorner N a b x₀ x)).filter
          (bad (windowCorner N a b x₀ x)) := by
      intro l hl
      obtain ⟨hlT, hlb⟩ := Finset.mem_filter.mp hl
      refine Finset.mem_filter.mpr ⟨?_, hlb⟩
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩,
        Finset.mem_image_of_mem _ hlT⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    apply Finset.sum_congr rfl
    intro L hL
    have hLb := (Finset.mem_filter.mp hL).2
    congr 2
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hlT, _⟩, hlL⟩; exact ⟨hlT, hlL⟩
    · rintro ⟨hlT, hlL⟩; exact ⟨⟨hlT, by rw [hlL]; exact hLb⟩, hlL⟩
  rw [Finset.sum_congr rfl hrow]
  -- group the parent cell by subcells
  rw [← Finset.sum_fiberwise_of_maps_to (g := windowCorner N a b x₀) (t := wY N a b P x₀)
    (fun z hz => Finset.mem_image_of_mem _ hz)]
  have hsub : ∀ y ∈ wY N a b P x₀,
      ∑ x ∈ (cell P (blockGrid N a) x₀).filter (fun z => windowCorner N a b x₀ z = y),
        ∑ L ∈ (wSp N a b P T x₀ (windowCorner N a b x₀ x)).filter (bad (windowCorner N a b x₀ x)),
          (((T x).filter (fun l => wline N a b x₀ l = L)).card : ℝ) =
        (cell P (blockGrid N b) x₀).card * m *
          ∑ L ∈ (wSp N a b P T x₀ y).filter (bad y), wν N a b P T m x₀ y L := by
    intro y hy
    have hne := wfib_nonempty hy
    have hfeq : (cell P (blockGrid N a) x₀).filter (fun z => windowCorner N a b x₀ z = y) =
        wfib N a b P x₀ y := rfl
    rw [hfeq]
    have hcongr : ∀ x ∈ wfib N a b P x₀ y,
        ∑ L ∈ (wSp N a b P T x₀ (windowCorner N a b x₀ x)).filter (bad (windowCorner N a b x₀ x)),
          (((T x).filter (fun l => wline N a b x₀ l = L)).card : ℝ) =
        ∑ L ∈ (wSp N a b P T x₀ y).filter (bad y),
          (((T x).filter (fun l => wline N a b x₀ l = L)).card : ℝ) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    rw [sum_fib_eq_wν hm hne L, wfib_card (hab := hab) hy hx₀ hreg]
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  have hcard := cell_card_eq_wY_mul (hab := hab) hx₀ hreg
  have hpb : (0 : ℝ) ≤ (cell P (blockGrid N b) x₀).card := Nat.cast_nonneg _
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  calc (cell P (blockGrid N b) x₀).card * (m : ℝ) *
        ∑ y ∈ wY N a b P x₀, ∑ L ∈ (wSp N a b P T x₀ y).filter (bad y), wν N a b P T m x₀ y L
      ≤ (cell P (blockGrid N b) x₀).card * m * (β₀ * (wY N a b P x₀).card) :=
        mul_le_mul_of_nonneg_left hβ (mul_nonneg hpb hm')
    _ = β₀ * (cell P (blockGrid N a) x₀).card * m := by
        rw [hcard]; push_cast; ring

/-- All bad incidences. -/
theorem bad_count_le (hab : a ≤ b) (hm : 0 < m) (hreg : RegAt N b P) (θ β₀ : ℝ)
    (hβ : ∀ x₀ ∈ P, ∑ y ∈ wY N a b P x₀, ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
        θ * wν N a b P T m x₀ y L < νbar (wY N a b P x₀) (wSp N a b P T x₀)
          (wν N a b P T m x₀) L), wν N a b P T m x₀ y L ≤ β₀ * (wY N a b P x₀).card) :
    (((incPairs P T).filter (BadAt N a b P T m θ)).card : ℝ) ≤ β₀ * P.card * m := by
  rw [card_filter_incPairs]
  push_cast
  rw [← Finset.sum_fiberwise_of_maps_to (g := blockGrid N a) (t := P.image (blockGrid N a))
    (fun z hz => Finset.mem_image_of_mem _ hz)]
  have hcell : ∀ c ∈ P.image (blockGrid N a),
      ∑ x ∈ P.filter (fun z => blockGrid N a z = c),
        (((T x).filter (fun l => BadAt N a b P T m θ (x, l))).card : ℝ) ≤
        β₀ * (P.filter (fun z => blockGrid N a z = c)).card * m := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    exact bad_cell_le hab hm hreg θ β₀ hx₀ (hβ x₀ hx₀)
  calc ∑ c ∈ P.image (blockGrid N a), ∑ x ∈ P.filter (fun z => blockGrid N a z = c),
        (((T x).filter (fun l => BadAt N a b P T m θ (x, l))).card : ℝ)
      ≤ ∑ c ∈ P.image (blockGrid N a), β₀ * (P.filter (fun z => blockGrid N a z = c)).card * m :=
        Finset.sum_le_sum hcell
    _ = β₀ * P.card * m := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        congr 2
        have := Finset.card_eq_sum_card_fiberwise (f := blockGrid N a) (s := P)
          (t := P.image (blockGrid N a)) (fun z hz => Finset.mem_image_of_mem _ hz)
        exact_mod_cast this.symm

end Count

section Information

variable {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The window term of the multiscale chain is large when every parent cell has
small bad mass. -/
theorem window_information_ge [Nonempty (IΩ P T)] (hab : a ≤ b) (hP : P.Nonempty)
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) (hreg : RegAt N b P) {Lr β₀ : ℝ}
    (hLr : 0 ≤ Lr)
    (hβ : ∀ x₀ ∈ P, ∑ y ∈ wY N a b P x₀, ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
        Real.exp (-Lr) * wν N a b P T m x₀ y L < νbar (wY N a b P x₀) (wSp N a b P T x₀)
          (wν N a b P T m x₀) L), wν N a b P T m x₀ y L ≤ β₀ * (wY N a b P x₀).card) :
    Lr * (1 - β₀) - 1 ≤
      information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  have hu := unif_pos hP hm
  have hgood := information_ge_good (fun _ : IΩ P T => unif P m) (fun _ => hu.le)
    (sum_unif hP hm hT) (gLab N a b P T) (cLab N b P T) (cLab N a P T) Lr
  have hsum : ∑ ω : IΩ P T, (if Real.exp Lr * (fm (fun _ => unif P m)
        (fun v => (gLab N a b P T v, cLab N a P T v)) ω *
        fm (fun _ => unif P m) (fun v => (cLab N b P T v, cLab N a P T v)) ω) ≤
        fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N b P T v,
          cLab N a P T v)) ω * fm (fun _ => unif P m) (cLab N a P T) ω
      then unif P m else 0) =
      1 - (((incPairs P T).filter (BadAt N a b P T m (Real.exp (-Lr)))).card : ℝ) * unif P m := by
    have h1 : ∀ ω : IΩ P T, (if Real.exp Lr * (fm (fun _ => unif P m)
        (fun v => (gLab N a b P T v, cLab N a P T v)) ω *
        fm (fun _ => unif P m) (fun v => (cLab N b P T v, cLab N a P T v)) ω) ≤
        fm (fun _ => unif P m) (fun v => (gLab N a b P T v, cLab N b P T v,
          cLab N a P T v)) ω * fm (fun _ => unif P m) (cLab N a P T) ω
      then unif P m else 0) =
        unif P m - (if BadAt N a b P T m (Real.exp (-Lr)) ω.1 then unif P m else 0) := by
      intro ω
      rw [if_congr (good_iff hab hP hm hT hreg Lr ω) rfl rfl]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl (fun ω _ => h1 ω), Finset.sum_sub_distrib, sum_unif hP hm hT]
    congr 1
    rw [Finset.sum_coe_sort (incPairs P T)
      (fun q => if BadAt N a b P T m (Real.exp (-Lr)) q then unif P m else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hgood
  have hbad := bad_count_le (T := T) hab hm hreg (Real.exp (-Lr)) β₀ hβ
  have hPm : (0 : ℝ) < P.card * m := by
    have h1 : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    have h2 : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hfrac : (((incPairs P T).filter (BadAt N a b P T m (Real.exp (-Lr)))).card : ℝ) *
      unif P m ≤ β₀ := by
    unfold unif
    rw [mul_one_div, div_le_iff₀ hPm]
    linarith
  have : Lr * (1 - β₀) ≤ Lr * (1 - (((incPairs P T).filter
      (BadAt N a b P T m (Real.exp (-Lr)))).card : ℝ) * unif P m) :=
    mul_le_mul_of_nonneg_left (by linarith) hLr
  unfold incLaw
  linarith

end Information

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
