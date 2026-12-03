/-
Prepared reverse incidence graphs and dual epsilon gains.

Adapted from: here:o206
Own proofs by x0762, developed in the Duality, DegreeLayer, GraphBounds and
DirectEpsilon modules of br3_rw_prepared_fibre_gain_small_dual_gap.
The standard finite selection and incidence primitives are imported.
-/

import Submission.Lib.BR3Incidence
import Submission.Lib.BR3CloudSelection.CloudGraph
import Submission.Lib.BR3SparseDegrees.Layers
import Submission.Lib.BR3UnseparatedSampling
import Submission.Lib.BR3TwoSided.Basic
import Submission.Lib.BR3AffineGain.Affine.EpsilonRanges

namespace Submission.Lib.BR3PreparedDualGain

open Submission.Lib.BR3Incidence

/-- Reflection of the intercept coordinate exchanges points and line parameters. -/
noncomputable def dual (x : Plane) : Plane := WithLp.toLp 2 ![x 0, -x 1]

theorem dual_zero (x : Plane) : dual x 0 = x 0 := rfl

theorem dual_one (x : Plane) : dual x 1 = -x 1 := rfl

theorem dual_dual (x : Plane) : dual (dual x) = x := by
  ext i
  fin_cases i <;> simp [dual]

theorem dual_injective : Function.Injective dual :=
  Function.LeftInverse.injective dual_dual

theorem dual_dist (x y : Plane) : dist (dual x) (dual y) = dist x y := by
  have h := plane_dist_sq (dual x) (dual y)
  have h' := plane_dist_sq x y
  simp only [dual_zero, dual_one] at h
  nlinarith [dist_nonneg (x := dual x) (y := dual y), dist_nonneg (x := x) (y := y)]

theorem dual_residual (x l : Plane) : residual (dual l) (dual x) = residual x l := by
  simp only [Submission.Lib.BR3Incidence.residual, dual_zero, dual_one]
  ring

theorem dual_card (P : Finset Plane) : (P.image dual).card = P.card :=
  Finset.card_image_of_injective P dual_injective

theorem dual_ball_card (P : Finset Plane) (z : Plane) (r : ℝ) :
    (((P.image dual).filter (fun x => dist x z ≤ r)).card : ℝ) =
    (P.filter (fun x => dist x (dual z) ≤ r)).card := by
  classical
  rw [Finset.filter_image, dual_card]
  congr 2
  ext x
  simp only [Finset.mem_filter]
  rw [show dist (dual x) z = dist x (dual z) by
    simpa only [dual_dual] using dual_dist x (dual z)]

theorem dual_nonconcentrated {ρ d C : ℝ} {P : Finset Plane}
    (h : Nonconcentrated ρ d C P) : Nonconcentrated ρ d C (P.image dual) := by
  intro z r hρr hr1
  rw [dual_ball_card, dual_card]
  exact h (dual z) r hρr hr1

noncomputable def reverseFibre (P : Finset Plane) (G : Plane → Finset Plane)
    (l : Plane) : Finset Plane := P.filter (fun x => l ∈ G x)

noncomputable def dualFamily (P : Finset Plane) (G : Plane → Finset Plane)
    (l : Plane) : Finset Plane := (reverseFibre P G (dual l)).image dual

/-- Near-uniform reverse degrees give a genuine configuration after reflection.
Every reverse fibre consists of actual original points. -/
theorem reverse_configuration {ρ η σ Δ M : ℝ}
    (P W : Finset Plane) (G : Plane → Finset Plane)
    (hW : W.Nonempty)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hWb : ∀ l ∈ W, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hWs : ∀ l ∈ W, ∀ l' ∈ W, l ≠ l' → ρ ≤ dist l l')
    (hWnc : Nonconcentrated ρ Δ (ρ ^ (-η)) W)
    (hdeg : ∀ l ∈ W,
      M ≤ ((reverseFibre P G l).card : ℝ) ∧ ((reverseFibre P G l).card : ℝ) ≤ 2 * M)
    (hRnc : ∀ l ∈ W, Nonconcentrated ρ σ (ρ ^ (-η)) (reverseFibre P G l))
    (hinc : ∀ x ∈ P, ∀ l ∈ G x, |residual x l| ≤ ρ) :
    Configuration ρ η σ Δ M (W.image dual) (dualFamily P G) := by
  classical
  refine ⟨hW.image dual, ?_, ?_, dual_nonconcentrated hWnc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simpa only [dual_zero, dual_one, abs_neg] using hWb l hl
  · intro y hy y' hy' hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hy'
    rw [dual_dist]
    exact hWs l hl l' hl' (fun heq => hne (congrArg dual heq))
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simpa only [dualFamily, dual_dual, dual_card] using (hdeg l hl).1
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simpa only [dualFamily, dual_dual, dual_card] using (hdeg l hl).2
  · intro y hy v hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simp only [dualFamily, dual_dual] at hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    simpa only [dual_zero, dual_one, abs_neg] using hPb x (Finset.mem_filter.mp hx).1
  · intro y hy v hv v' hv' hne
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simp only [dualFamily, dual_dual] at hv hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hv'
    rw [dual_dist]
    exact hPs x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1
      (fun heq => hne (congrArg dual heq))
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simpa only [dualFamily, dual_dual] using dual_nonconcentrated (hRnc l hl)
  · intro y hy v hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    simp only [dualFamily, dual_dual] at hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    change |Submission.Lib.BR3Incidence.residual (dual l) (dual x)| ≤ ρ
    rw [dual_residual]
    exact hinc x (Finset.mem_filter.mp hx).1 l (Finset.mem_filter.mp hx).2

theorem dual_union_card_le (P W : Finset Plane) (G : Plane → Finset Plane) :
    (((W.image dual).biUnion (dualFamily P G)).card : ℝ) ≤ P.card := by
  classical
  rw [← dual_card P]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  obtain ⟨l, hl, hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image_of_mem dual (Finset.mem_filter.mp hx).1

end Submission.Lib.BR3PreparedDualGain

namespace Submission.Lib.BR3PreparedDualGain

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3CloudSelection
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
  (Balanced leafFiber)

/-- Select whole reverse fibres with a fixed degree ratio, while retaining
an arbitrarily prescribed small power of the original assigned mass. -/
theorem exists_reverse_degree_layer (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∀ (P : Finset Plane) (G : Plane → Finset Plane),
      0 < (∑ x ∈ P, ((G x).card : ℝ)) →
      (∑ x ∈ P, ((G x).card : ℝ)) ≤ ρ ^ (-7 : ℝ) →
      ∃ (W : Finset Plane) (M : ℝ), W ⊆ P.biUnion G ∧ W.Nonempty ∧ 0 < M ∧
        ρ ^ ε * (∑ x ∈ P, ((G x).card : ℝ)) ≤
          ∑ l ∈ W, ((reverseFibre P G l).card : ℝ) ∧
        ∀ l ∈ W, M ≤ ((reverseFibre P G l).card : ℝ) ∧
          ((reverseFibre P G l).card : ℝ) ≤ 2 * M := by
  classical
  obtain ⟨D, hD, hD1, hselect⟩ := exists_whole_fiber_degree_layer ε hε
  refine ⟨D, hD, hD1, ?_⟩
  intro ρ hρ hρD P G hmass hpoly
  let H := (P ×ˢ P.biUnion G).filter (fun p => p.2 ∈ G p.1)
  have hmem (x l : Plane) : (x, l) ∈ H ↔ x ∈ P ∧ l ∈ G x := by
    simp only [H, Finset.mem_filter, Finset.mem_product]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, Finset.mem_biUnion.mpr ⟨x, h.1, h.2⟩⟩, h.2⟩
  have hcloud (l : Plane) : labelCloud H l = reverseFibre P G l := by
    ext x
    rw [mem_labelCloud, hmem]
    simp only [reverseFibre, Finset.mem_filter]
  have hcard : (H.card : ℝ) = ∑ x ∈ P, ((G x).card : ℝ) := by
    have hrow (x : Plane) (hx : x ∈ P) :
        ((P.biUnion G).filter (fun l => x ∈ labelCloud H l)) = G x := by
      ext l
      simp only [Finset.mem_filter, mem_labelCloud, hmem]
      constructor
      · exact fun h => h.2.2
      · exact fun hl => ⟨Finset.mem_biUnion.mpr ⟨x, hx, hl⟩, hx, hl⟩
    have hlabels : H.image Prod.snd = P.biUnion G := by
      ext l
      constructor
      · intro hl
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_biUnion.mpr ⟨p.1, (hmem p.1 p.2).mp hp⟩
      · intro hl
        obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
        exact Finset.mem_image.mpr ⟨(x, l), (hmem x l).mpr ⟨hx, hl⟩, rfl⟩
    rw [← sum_card_labelCloud, hlabels]
    have hswap := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.sum_finite_relation_card
      P (P.biUnion G) (fun x l => x ∈ labelCloud H l)
    have hcol (l : Plane) : P.filter (fun x => x ∈ labelCloud H l) = labelCloud H l := by
      rw [hcloud]
      ext x
      simp [reverseFibre]
    simp only [hcol] at hswap
    rw [← hswap]
    exact Finset.sum_congr rfl (fun x hx => by rw [hrow x hx])
  have hH : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hcard.symm ▸ hmass))
  have hHcap : (H.card : ℝ) ≤ ρ ^ (-7 : ℝ) := hcard.symm ▸ hpoly
  obtain ⟨U, hUH, hU, hret, hbal, hwhole⟩ :=
    hselect ρ hρ hρD H Prod.snd hH hHcap
  let W := U.image Prod.snd
  have hWU : W ⊆ P.biUnion G := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_biUnion.mpr ⟨p.1, (hmem p.1 p.2).mp (hUH hp)⟩
  have hsource (p : Plane × Plane) (hp : p ∈ U) :
      U.filter (fun z => z.2 = p.2) = H.filter (fun z => z.2 = p.2) := by
    calc
      _ = leafFiber U Prod.snd p := by ext z; simp [leafFiber]
      _ = leafFiber H Prod.snd p := hwhole p hp
      _ = _ := by ext z; simp [leafFiber]
  have hdegree (p : Plane × Plane) (hp : p ∈ U) :
      ((leafFiber U Prod.snd p).card : ℝ) = (reverseFibre P G p.2).card := by
    have heq : leafFiber U Prod.snd p = U.filter (fun z => z.2 = p.2) := by
      ext z
      simp [leafFiber]
    rw [heq, hsource p hp, ← card_labelCloud, hcloud]
  have hret' : ρ ^ ε * (∑ x ∈ P, ((G x).card : ℝ)) ≤
      ∑ l ∈ W, ((reverseFibre P G l).card : ℝ) := by
    rw [← hcard]
    apply hret.trans_eq
    rw [← sum_card_labelCloud]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    rw [card_labelCloud, hsource p hp, ← card_labelCloud, hcloud]
  obtain ⟨p₀, hp₀⟩ := hU
  let M : ℝ := (3 / 4) * (reverseFibre P G p₀.2).card
  have hbase : 0 < ((reverseFibre P G p₀.2).card : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    exact ⟨p₀.1, Finset.mem_filter.mpr ((hmem p₀.1 p₀.2).mp (hUH hp₀))⟩
  refine ⟨W, M, hWU, Finset.Nonempty.image ⟨p₀, hp₀⟩ Prod.snd,
    by dsimp [M]; positivity, hret', ?_⟩
  intro l hl
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
  have hupper := hbal p hp p₀ hp₀
  have hlower := hbal p₀ hp₀ p hp
  rw [hdegree p hp, hdegree p₀ hp₀] at hupper hlower
  dsimp [M]
  constructor <;> nlinarith

end Submission.Lib.BR3PreparedDualGain

namespace Submission.Lib.BR3PreparedDualGain

open scoped BigOperators
open Submission.Lib.BR3Incidence

/-- A terminal-cell support cap controls each actual reverse fibre without
rounding or identifying any of the original line parameters. -/
theorem reverse_bound_of_cell_bound {B : Type*} [DecidableEq B] {ρ : ℝ}
    (P : Finset Plane) (G : Plane → Finset Plane) (q : Plane → B)
    (K : Plane → ℝ → ℝ)
    (hcell : ∀ (b : B) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => (∃ l ∈ G x, q l = b) ∧ dist x z ≤ r)).card : ℝ) ≤ K z r) :
    ∀ (l z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((reverseFibre P G l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ K z r := by
  classical
  intro l z r hρr hr1
  apply le_trans (b := ((P.filter
    (fun x => (∃ v ∈ G x, q v = q l) ∧ dist x z ≤ r)).card : ℝ)) ?_
    (hcell (q l) z r hρr hr1)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, hdist⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxP, hl⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxP, ⟨l, hl, rfl⟩, hdist⟩

/-- Double counting for the actual reverse fibres, including an arbitrary
restriction on the line support. -/
theorem reverse_mass_eq (P W : Finset Plane) (G : Plane → Finset Plane) :
    (∑ l ∈ W, ((reverseFibre P G l).card : ℝ)) =
      ∑ x ∈ P, ((G x ∩ W).card : ℝ) := by
  simpa only [reverseFibre, Submission.Lib.BR3SparseDegrees.attachedDegree] using
    Submission.Lib.BR3SparseDegrees.attachedDegree_mass P G W

theorem reverse_mass_in_ball_le (P W : Finset Plane) (G : Plane → Finset Plane)
    (z : Plane) (r : ℝ) :
    (∑ l ∈ W.filter (fun l => dist l z ≤ r), ((reverseFibre P G l).card : ℝ)) ≤
      ∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ) := by
  classical
  rw [reverse_mass_eq]
  apply Finset.sum_le_sum
  intro x hx
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hl).1,
    (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2⟩

/-- Forward incidence mass bounds become normalized point bounds on any
reverse-degree layer retaining enough original mass. -/
theorem reverse_layer_nonconcentrated
    {ρ Δ C L M I : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hC : 0 ≤ C) (P W : Finset Plane) (G : Plane → Finset Plane)
    (hdegree : ∀ l ∈ W, M ≤ ((reverseFibre P G l).card : ℝ))
    (hmass : I ≤ L * M * W.card)
    (hball : ∀ z r, ρ ≤ r → r ≤ 1 →
      (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
        C * r ^ Δ * I) :
    Nonconcentrated ρ Δ (C * L) W := by
  classical
  intro z r hρr hr1
  have hr : 0 < r := hρ.trans_le hρr
  have hlow : M * ((W.filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      ∑ l ∈ W.filter (fun l => dist l z ≤ r), ((reverseFibre P G l).card : ℝ) := by
    calc
      _ = ∑ _l ∈ W.filter (fun l => dist l z ≤ r), M := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun l hl => hdegree l (Finset.mem_filter.mp hl).1)
  have hupper := (reverse_mass_in_ball_le P W G z r).trans (hball z r hρr hr1)
  have hmass' := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hC (Real.rpow_nonneg hr.le Δ))
  have hmain : M * ((W.filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      M * (C * L * r ^ Δ * W.card) := by
    calc
      _ ≤ C * r ^ Δ * I := hlow.trans hupper
      _ ≤ C * r ^ Δ * (L * M * W.card) := hmass'
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmain hM

/-- The prepared reverse support bound survives division by the actual
degree, with its precise normalization cost. -/
theorem reverse_fibre_nonconcentrated
    {ρ σ C L M R : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (P : Finset Plane) (G : Plane → Finset Plane) (l : Plane)
    (hdegree : M ≤ ((reverseFibre P G l).card : ℝ)) (hR : R ≤ L * M)
    (hball : ∀ z r, ρ ≤ r → r ≤ 1 →
      (((reverseFibre P G l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        C * r ^ σ * R) (hL : 0 ≤ L) :
    Nonconcentrated ρ σ (C * L) (reverseFibre P G l) := by
  intro z r hρr hr1
  have hr : 0 < r := hρ.trans_le hρr
  calc
    _ ≤ C * r ^ σ * R := hball z r hρr hr1
    _ ≤ C * r ^ σ * (L * M) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = C * L * r ^ σ * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdegree (by positivity)

end Submission.Lib.BR3PreparedDualGain

namespace Submission.Lib.BR3PreparedDualGain

set_option maxHeartbeats 1000000

open scoped BigOperators
open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Affine.NormalChart (DimensionGain)
open Submission.Lib.BR3AffineGain.SamplingCore (exists_small_power)

/-- The union gain furnished by the two prepared ball bounds. -/
def PreparedGain (s d t : ℝ) : Prop :=
    ∃ ε e η D c : ℝ, 0 < ε ∧ 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane),
      Submission.Lib.BR3TwoSided.Configuration ρ η s d P m T →
      (P.card : ℝ) ≤ ρ ^ (-d - η) → (m : ℝ) ≤ ρ ^ (-s - η) →
      (∀ x ∈ P, G x ⊆ T x) →
      ((P.card : ℝ) * m) / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ) →
      (∀ z r, ρ ≤ r → r ≤ 1 →
        (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
          ρ ^ (-ε) * r ^ (s + t) * P.card * m) →
      (∀ l ∈ P.biUnion G, ∀ z r, ρ ≤ r → r ≤ 1 →
        (((reverseFibre P G l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ρ ^ (-ε) * r ^ (d - t) * ρ ^ t * P.card) →
      c * ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ)

/-- A dual epsilon estimate improves the original union whenever its actual
gain exceeds the difference between the target and reverse-fibre dimensions.
Only the two prepared ball bounds are needed in this regime. -/
theorem prepared_gain_of_dual_dimension_gain {s d t g : ℝ}
    (hs2 : s ≤ 2) (hd2 : d ≤ 2) (hΔ : 0 ≤ s + t) (hΔ2 : s + t ≤ 2)
    (hgain : DimensionGain (d - t) (s + t) g) (hgap : t < d - t + g) :
    PreparedGain s d t := by
  classical
  obtain ⟨η₀, D₀, c₀, hη₀, hD₀, hc₀, hest⟩ := hgain
  let a := min 1 (min (η₀ / 16) ((d - t + g - t) / 16))
  have ha : 0 < a := lt_min zero_lt_one (lt_min (by positivity) (by linarith))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haη : 16 * a ≤ η₀ := by
    have hb : a ≤ η₀ / 16 :=
      (min_le_right 1 (min (η₀ / 16) ((d - t + g - t) / 16))).trans (min_le_left _ _)
    linarith
  have hagap : 16 * a ≤ d - t + g - t := by
    have hb : a ≤ (d - t + g - t) / 16 :=
      (min_le_right 1 (min (η₀ / 16) ((d - t + g - t) / 16))).trans (min_le_right _ _)
    linarith
  obtain ⟨D₁, hD₁, hD₁1, hlayer⟩ := exists_reverse_degree_layer a ha
  obtain ⟨D₂, hD₂, hsmall⟩ := exists_small_power
    (t := a) (C := 42541056) ha (by norm_num)
  let D := min (1 / 4) (min D₀ (min D₁ D₂))
  let c := min 1 (c₀ / 8)
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcc : 8 * c ≤ c₀ := by
    have := min_le_right (1 : ℝ) (c₀ / 8)
    linarith
  refine ⟨a, a, a, D, c, ha, ha, ha, by dsimp [D]; positivity, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T G hcfg hPcap hmcap hsub hret hforward hreverse
  have hρ4 : ρ ≤ 1 / 4 := (hρD.trans_le (min_le_left _ _)).le
  have hρD₀ : ρ < D₀ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₁ : ρ ≤ D₁ := (hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hρD₂ : ρ < D₂ := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmallρ := hsmall ρ hρ hρD₂
  have hcost : (42541056 : ℝ) ≤ ρ ^ (-a) := by
    have hh := mul_le_mul_of_nonneg_right hsmallρ (Real.rpow_nonneg hρ.le (-a))
    rwa [mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero,
      mul_one, one_mul] at hh
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hcfg.1.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hcfg.2.2.2.2.1
  let I : ℝ := ∑ x ∈ P, ((G x).card : ℝ)
  have hI : 0 < I := (by positivity : 0 < ((P.card : ℝ) * m) / 2).trans_le hret
  have hIupper : I ≤ (P.card : ℝ) * m := by
    calc
      _ ≤ ∑ x ∈ P, ((T x).card : ℝ) :=
        Finset.sum_le_sum (fun x hx => Nat.cast_le.mpr (Finset.card_le_card (hsub x hx)))
      _ = _ := by
        exact (Finset.sum_congr rfl (fun x hx => by rw [(hcfg.2.2.2.2.2 x hx).1])).trans
          (by simp)
  have hIpoly : I ≤ ρ ^ (-7 : ℝ) := by
    calc
      _ ≤ (P.card : ℝ) * m := hIupper
      _ ≤ ρ ^ (-d - a) * ρ ^ (-s - a) := mul_le_mul hPcap hmcap (by positivity) (by positivity)
      _ = ρ ^ (-d - s - 2 * a) := by rw [← Real.rpow_add hρ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  obtain ⟨W, M, hWU, hW, hM, hlayerMass, hdeg⟩ := hlayer ρ hρ hρD₁ P G hI hIpoly
  have hMmass : I ≤ (2 * ρ ^ (-a)) * M * W.card := by
    have hup : (∑ l ∈ W, ((reverseFibre P G l).card : ℝ)) ≤ 2 * M * W.card := by
      calc
        _ ≤ ∑ _l ∈ W, 2 * M := Finset.sum_le_sum (fun l hl => (hdeg l hl).2)
        _ = _ := by simp [mul_comm]
    have hh := mul_le_mul_of_nonneg_left (hlayerMass.trans hup) (Real.rpow_nonneg hρ.le (-a))
    have hid : ρ ^ (-a) * (ρ ^ a * I) = I := by
      rw [← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hid] at hh
    convert hh using 1 <;> ring
  have hMmass₀ : (P.card : ℝ) * m ≤ (4 * ρ ^ (-a)) * M * W.card := by
    calc
      _ ≤ 2 * I := by linarith only [hret]
      _ ≤ 2 * ((2 * ρ ^ (-a)) * M * W.card) :=
        mul_le_mul_of_nonneg_left hMmass (by norm_num)
      _ = _ := by ring
  have hWnc : Nonconcentrated ρ (s + t) (4 * ρ ^ (-2 * a)) W := by
    have hnc := reverse_layer_nonconcentrated hρ hM (Real.rpow_nonneg hρ.le (-a))
      P W G (fun l hl => (hdeg l hl).1) hMmass₀ (by
        intro z r hρr hr1
        simpa only [mul_assoc] using hforward z r hρr hr1)
    convert hnc using 1
    rw [show ρ ^ (-a) * (4 * ρ ^ (-a)) = 4 * ρ ^ (-2 * a) by
      calc
        _ = 4 * (ρ ^ (-a) * ρ ^ (-a)) := by ring
        _ = _ := by rw [← Real.rpow_add hρ]; congr 1; ring]
  obtain ⟨V, hVW, hV, _, hVnc, hVs⟩ :=
    Submission.Lib.BR3UnseparatedSampling.separated_frostman_selection hρ hρ4 hΔ hΔ2
      (by
        have : 1 ≤ ρ ^ (-2 * a) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
        linarith) W hW hWnc
  have hVnc' : Nonconcentrated ρ (s + t) (ρ ^ (-η₀)) V := by
    apply hVnc.mono_constant hρ
    calc
      _ = 42541056 * ρ ^ (-2 * a) := by ring
      _ ≤ ρ ^ (-a) * ρ ^ (-2 * a) :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = ρ ^ (-3 * a) := by rw [← Real.rpow_add hρ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  by_contra hfail
  have hUcap : ((P.biUnion T).card : ℝ) < c * ρ ^ (-(t + a)) * m := lt_of_not_ge hfail
  have hUG : P.biUnion G ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hx, hsub x hx hl⟩
  have hWcard : (W.card : ℝ) ≤ (P.biUnion T).card :=
    Nat.cast_le.mpr (Finset.card_le_card (hWU.trans hUG))
  have hMl : ρ ^ a * ((P.card : ℝ) * m) / 2 <
      2 * M * (c * ρ ^ (-(t + a)) * m) := by
    calc
      _ ≤ ρ ^ a * I := by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hret
          (Real.rpow_nonneg hρ.le a)
      _ ≤ ∑ l ∈ W, ((reverseFibre P G l).card : ℝ) := hlayerMass
      _ ≤ 2 * M * W.card := by
        calc
          _ ≤ ∑ _l ∈ W, 2 * M := Finset.sum_le_sum (fun l hl => (hdeg l hl).2)
          _ = _ := by simp [mul_comm]
      _ ≤ 2 * M * (P.biUnion T).card := mul_le_mul_of_nonneg_left hWcard (by positivity)
      _ < _ := mul_lt_mul_of_pos_left hUcap (by positivity)
  have hMR : ρ ^ (t + 2 * a) * P.card < 4 * c * M := by
    have hmul := mul_lt_mul_of_pos_left hMl (Real.rpow_pos_of_pos hρ (t + a))
    have hid : ρ ^ (t + a) * ρ ^ a = ρ ^ (t + 2 * a) := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    have hinv : ρ ^ (t + a) * ρ ^ (-(t + a)) = 1 := by
      rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    have heq : ρ ^ (t + 2 * a) * P.card * m / 2 < 2 * M * c * m := by
      convert hmul using 1
      · rw [← hid]; ring
      · calc
          _ = (2 * M * c * m) * 1 := by ring
          _ = _ := by rw [← hinv]; ring
    have hh : (ρ ^ (t + 2 * a) * P.card / 2) * m < (2 * M * c) * m := by
      nlinarith only [heq]
    have hh' := (mul_lt_mul_iff_left₀ hmpos).mp hh
    linarith only [hh']
  have hR : ρ ^ t * P.card ≤ (4 * ρ ^ (-2 * a)) * M := by
    have hh := mul_le_mul_of_nonneg_left hMR.le (Real.rpow_nonneg hρ.le (-2 * a))
    have hid : ρ ^ (-2 * a) * ρ ^ (t + 2 * a) = ρ ^ t := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    rw [← mul_assoc, hid] at hh
    calc
      _ ≤ ρ ^ (-2 * a) * (4 * c * M) := hh
      _ = (4 * ρ ^ (-2 * a) * M) * c := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hc1
  have hRnc : ∀ l ∈ V, Nonconcentrated ρ (d - t) (ρ ^ (-η₀)) (reverseFibre P G l) := by
    intro l hl
    have hnc := reverse_fibre_nonconcentrated hρ (Real.rpow_nonneg hρ.le (-a))
      P G l (hdeg l (hVW hl)).1 hR (by
        intro z r hρr hr1
        simpa only [mul_assoc] using hreverse l (hWU (hVW hl)) z r hρr hr1)
      (by positivity : 0 ≤ 4 * ρ ^ (-2 * a))
    apply hnc.mono_constant hρ
    calc
      _ = 4 * ρ ^ (-3 * a) := by
        rw [show ρ ^ (-a) * (4 * ρ ^ (-2 * a)) =
          4 * (ρ ^ (-a) * ρ ^ (-2 * a)) by ring, ← Real.rpow_add hρ]
        congr 1
        ring
      _ ≤ ρ ^ (-a) * ρ ^ (-3 * a) := by gcongr; linarith
      _ = ρ ^ (-4 * a) := by rw [← Real.rpow_add hρ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hVb : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp (hWU (hVW hl))
    exact (hcfg.2.2.2.2.2 x hx).2.1 l (hsub x hx hl)
  have hinc : ∀ x ∈ P, ∀ l ∈ G x, |Submission.Lib.BR3Incidence.residual x l| ≤ ρ :=
    fun x hx l hl => (hcfg.2.2.2.2.2 x hx).2.2.2.2 l (hsub x hx hl)
  have hdual := reverse_configuration P V G hV hcfg.2.1 hcfg.2.2.1 hVb hVs hVnc'
    (fun l hl => hdeg l (hVW hl)) hRnc hinc
  have hbound := (hest ρ hρ hρD₀ M (V.image dual) (dualFamily P G) hdual).trans
    (dual_union_card_le P V G)
  have hdualM : c₀ * M ≤ ρ ^ (d - t + g) * P.card := by
    have hh := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hρ.le (d - t + g))
    have hid : ρ ^ (d - t + g) * ρ ^ (-(d - t) - g) = 1 := by
      rw [← Real.rpow_add hρ, show d - t + g + (-(d - t) - g) = 0 by ring,
        Real.rpow_zero]
    calc
      _ = c₀ * M * 1 := by ring
      _ = ρ ^ (d - t + g) * (c₀ * ρ ^ (-(d - t) - g) * M) := by rw [← hid]; ring
      _ ≤ _ := hh
  have hpower : ρ ^ (d - t + g) ≤ ρ ^ (t + 2 * a) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hlast := hdualM.trans (mul_le_mul_of_nonneg_right hpower hPpos.le)
  have hlt : c₀ * M < 4 * c * M := hlast.trans_lt hMR
  have hh := mul_le_mul_of_nonneg_right hcc hM.le
  nlinarith only [hlt, hh, hM, hc]

end Submission.Lib.BR3PreparedDualGain
