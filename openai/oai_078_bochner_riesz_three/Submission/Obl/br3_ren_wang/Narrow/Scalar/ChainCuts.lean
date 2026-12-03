-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/ChainCuts.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/ChainCuts.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Lib.BR3ChartChainCuts
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Profiles

/-!
# From an actual monotone chain to the min-over-cuts window cost

Own code of session x0827 (o209). This is the scalar step of realizing `FinGain`'s cut form,
items (i) and (ii) of the realization. Take an actual chain of windows with lengths `l i > 0` and
nondecreasing certified point slopes `D i ≥ 0`, all at the coarse pencil exponent `s`. Assume its
prefix heights dominate the profile increments up to `ν` per unit length. Then the chain value
`∑ l i · rate s γ (D i)` is at least the window cost `windowCost h (s/2 - γ)` at one cut pair of
the chain's breakpoints, minus `ν` times the window length.

The proof applies the accepted `BR3ChartChainCuts.inherited_cut_bound` and keeps the central
branch of `cutCost`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Finset
open Submission.Lib.BR3ChartChainCuts

/-- The central branch bounds `cutCost` below at a positive pencil exponent. -/
theorem central_le_cutCost {p γ L A B tail : ℝ} (hp : 0 < p) :
    (A + B) / 2 + (p / 2 - γ) * L + tail ≤ cutCost p γ L A B tail := by
  unfold cutCost
  simp only [hp.ne', ite_false]
  have e1 : (A + B + p * L) / 2 - γ * L = (A + B) / 2 + (p / 2 - γ) * L := by ring
  have h3 : (A + B + p * L) / 2 - γ * L ≤
      max (A + p * L) (max ((A + B) / 2) (max ((A + B + p * L) / 2 - γ * L)
        (B + (p - 1) * L))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith

theorem depth_mono {l : ℕ → ℝ} {J : ℕ} (hl : ∀ i < J, 0 < l i) {a b : ℕ} (hab : a ≤ b)
    (hbJ : b ≤ J) : depth l a ≤ depth l b := by
  unfold depth
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
  intro i hi _
  exact (hl i (lt_of_lt_of_le (Finset.mem_range.mp hi) hbJ)).le

/-- A monotone chain at coarse exponent `s` dominates the central cut cost of its heights at one
pair of its own breakpoints. -/
theorem chain_central_cut {J : ℕ} (l D H : ℕ → ℝ) {s γ ν : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hl : ∀ i < J, 0 < l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hH : ∀ k, k ≤ J → H k - ν * depth l k ≤ height l D k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      (H a + H b) / 2 + (s / 2 - γ) * (depth l b - depth l a) + (depth l J - depth l b) -
        ν * depth l J ≤ chainCost (fun _ => s) γ l D J := by
  obtain ⟨a, b, hab, hbJ, hcut⟩ := inherited_cut_bound (fun _ => s) γ l D
    (fun k => H k - ν * depth l k) J hγ hl hD hmono
    (fun _ _ => ⟨hs.le, hs1⟩) (fun _ _ _ _ => le_rfl) hH
  refine ⟨a, b, hab, hbJ, ?_⟩
  have hc := central_le_cutCost (γ := γ) (L := depth l b - depth l a)
    (A := H a - ν * depth l a) (B := H b - ν * depth l b) (tail := depth l J - depth l b) hs
  have hda : depth l a ≤ depth l J := depth_mono hl (hab.trans hbJ) le_rfl
  have hdb : depth l b ≤ depth l J := depth_mono hl hbJ le_rfl
  have h1 : ν * depth l a ≤ ν * depth l J := mul_le_mul_of_nonneg_left hda hν
  have h2 : ν * depth l b ≤ ν * depth l J := mul_le_mul_of_nonneg_left hdb hν
  linarith

/-- The natural window cost on a finite profile, in block units. -/
noncomputable def windowCostNat (h : ℕ → ℝ) (k : ℝ) (x y u v : ℕ) : ℝ :=
  (h u + h v) / 2 - h x + k * ((v : ℝ) - u) + ((y : ℝ) - v)

theorem depth_breakpoints (b : ℕ → ℕ) (_hb : ∀ i, b i ≤ b (i + 1)) (k : ℕ) :
    depth (fun i => ((b (i + 1) : ℕ) : ℝ) - b i) k = (b k : ℝ) - b 0 := by
  unfold depth
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem breakpoints_mono (b : ℕ → ℕ) (hb : ∀ i, b i ≤ b (i + 1)) {i j : ℕ} (hij : i ≤ j) :
    b i ≤ b j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hb _)

/-- Realization of the window cut form by an actual chain with natural breakpoints
`b 0 < b 1 < … < b J`. -/
theorem chain_ge_windowCostNat {J : ℕ} (b : ℕ → ℕ) (D : ℕ → ℝ) (h : ℕ → ℝ) {s γ ν : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ) (hν : 0 ≤ ν)
    (hb : ∀ i, b i ≤ b (i + 1)) (hbstrict : ∀ i < J, b i < b (i + 1))
    (hD : ∀ i < J, 0 ≤ D i) (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hH : ∀ k, k ≤ J → h (b k) - h (b 0) - ν * ((b k : ℝ) - b 0) ≤
      ∑ i ∈ range k, (((b (i + 1) : ℕ) : ℝ) - b i) * D i) :
    ∃ oP oQ : ℕ, b 0 ≤ oP ∧ oP ≤ oQ ∧ oQ ≤ b J ∧
      windowCostNat h (s / 2 - γ) (b 0) (b J) oP oQ - ν * ((b J : ℝ) - b 0) ≤
        ∑ i ∈ range J, (((b (i + 1) : ℕ) : ℝ) - b i) * rate s γ (D i) := by
  set l : ℕ → ℝ := fun i => ((b (i + 1) : ℕ) : ℝ) - b i with hl_def
  have hl : ∀ i < J, 0 < l i := by
    intro i hi
    simp only [hl_def, sub_pos, Nat.cast_lt]
    exact hbstrict i hi
  have hdepth := depth_breakpoints b hb
  obtain ⟨a, c, hac, hcJ, hcut⟩ := chain_central_cut l D (fun k => h (b k) - h (b 0)) hs hs1 hγ hν
    hl hD hmono (by
      intro k hk
      rw [hdepth k]
      exact hH k hk)
  refine ⟨b a, b c, breakpoints_mono b hb (Nat.zero_le a), breakpoints_mono b hb hac,
    breakpoints_mono b hb hcJ, ?_⟩
  rw [hdepth, hdepth, hdepth] at hcut
  have hchain : chainCost (fun _ => s) γ l D J =
      ∑ i ∈ range J, (((b (i + 1) : ℕ) : ℝ) - b i) * rate s γ (D i) := rfl
  rw [hchain] at hcut
  unfold windowCostNat
  linarith

/-- The finite cost splits into the head window cost and the central chart cost of the inner
floors `X(u) = h(a+u) - h(a) + windowCostNat (inner window at u)`. -/
theorem finCost_split (n : ℕ) (h : ℕ → ℝ) (kO kC kF : ℝ) (a c oP oQ u v p q r z : ℕ) :
    finCost n h kO kC kF a c oP oQ u v p q r z =
      windowCostNat h kO 0 a oP oQ +
        ((h (a + u) - h a + windowCostNat h kC (a + u) (a + u + c) (a + p) (a + q)) +
          (h (a + v) - h a + windowCostNat h kC (a + v) (a + v + c) (a + r) (a + z))) / 2 +
        kF * ((v : ℝ) - u) + (((n : ℝ) - a - c) - v) := by
  unfold finCost windowCostNat
  push_cast
  ring

/-- The scalar floor for the chart. Suppose:
* `FinGain` holds at every natural cut;
* an actual head chain realizes the head cut cost up to `ν a`;
* actual inner floors realize the inner cut costs up to `ν c`.
Then `Imin = (T0 + e) n - ν (a + c) - head` is at most the central branch of the chart cost of
the floors, hence at most `cutCost` at every chart cut pair. -/
theorem chart_floor_of_cuts {n : ℕ} {h : ℕ → ℝ} {s d γ e α β ν : ℝ} {a c : ℕ}
    (hall : ∀ oP oQ u v p q r z : ℕ, FinCutsIn n a c oP oQ u v p q r z →
      ((d + s) / 2 - γ + e) * n ≤
        finCost n h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z)
    {head : ℝ}
    (hhead : ∃ oP oQ : ℕ, oP ≤ oQ ∧ oQ ≤ a ∧
      windowCostNat h (s / 2 - γ) 0 a oP oQ - ν * a ≤ head)
    (X : ℕ → ℝ)
    (hX : ∀ u : ℕ, a + c + u ≤ n → ∃ p q : ℕ, u ≤ p ∧ p ≤ q ∧ q ≤ u + c ∧
      h (a + u) - h a + windowCostNat h (α / 2 - γ) (a + u) (a + u + c) (a + p) (a + q) -
        ν * c ≤ X u) :
    ∀ u v : ℕ, u ≤ v → a + c + v ≤ n →
      ((d + s) / 2 - γ + e) * n - ν * (a + c) - head ≤
        (X u + X v) / 2 + (β / 2 - γ) * ((v : ℝ) - u) + (((n : ℝ) - a - c) - v) := by
  intro u v huv hv
  obtain ⟨oP, oQ, hPQ, hQa, hhd⟩ := hhead
  obtain ⟨p, q, hup, hpq, hq, hXu⟩ := hX u (by omega)
  obtain ⟨r, z, hvr, hrz, hz, hXv⟩ := hX v hv
  have hc := hall oP oQ u v p q r z ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩
  rw [finCost_split] at hc
  linarith

/-- The same floor bounds `cutCost` at every chart cut pair, for a positive fine exponent. -/
theorem chart_cutCost_floor {n : ℕ} {h : ℕ → ℝ} {s d γ e α β ν : ℝ} {a c : ℕ} (hβ : 0 < β)
    (hall : ∀ oP oQ u v p q r z : ℕ, FinCutsIn n a c oP oQ u v p q r z →
      ((d + s) / 2 - γ + e) * n ≤
        finCost n h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z)
    {head : ℝ}
    (hhead : ∃ oP oQ : ℕ, oP ≤ oQ ∧ oQ ≤ a ∧
      windowCostNat h (s / 2 - γ) 0 a oP oQ - ν * a ≤ head)
    (X : ℕ → ℝ)
    (hX : ∀ u : ℕ, a + c + u ≤ n → ∃ p q : ℕ, u ≤ p ∧ p ≤ q ∧ q ≤ u + c ∧
      h (a + u) - h a + windowCostNat h (α / 2 - γ) (a + u) (a + u + c) (a + p) (a + q) -
        ν * c ≤ X u) :
    ∀ u v : ℕ, u ≤ v → a + c + v ≤ n →
      ((d + s) / 2 - γ + e) * n - ν * (a + c) - head ≤
        cutCost β γ ((v : ℝ) - u) (X u) (X v) (((n : ℝ) - a - c) - v) := by
  intro u v huv hv
  have h1 := chart_floor_of_cuts hall hhead X hX u v huv hv
  have h2 := central_le_cutCost (γ := γ) (L := (v : ℝ) - u) (A := X u) (B := X v)
    (tail := ((n : ℝ) - a - c) - v) hβ
  linarith

end Submission.Obl.br3_ren_wang.Narrow.Scalar
