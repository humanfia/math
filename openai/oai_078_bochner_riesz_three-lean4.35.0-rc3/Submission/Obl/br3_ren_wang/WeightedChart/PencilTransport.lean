-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PencilTransport.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 028dcf8400f2aa2126ef54c04435bef51b4b8bda.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartRegular/PencilTransport.lean.
-- Original attribution and proof retained; owned namespaces/imports adapted.
import Submission.Obl.br3_ren_wang.Supercritical.Model
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness
import Submission.Obl.br3_ren_wang.WeightedChart.CountTransfer
import Submission.Obl.br3_ren_wang.WeightedChart.PrefixBallProfile

/-!
Transport ALL original conditional pencil upper laws through the same
actual chart regularization. No single power exponent is selected in
advance. The extra input is the original point-fibre spread certificate
already provided by the weighted chart graph regularizer.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Obl.br3_ren_wang.Supercritical (RegularSource)
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open scoped Classical

/-- Multiplicity retention transfers any conditional line event, not
just a ball at one fixed Frostman exponent. -/
theorem line_event_count_transfer {X : Type*} [DecidableEq X]
    (G : Finset X) (pt ln : X → Plane) (Q : Finset Plane)
    (W : Plane → Finset Plane) (K : ℕ)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card)
    {y : Plane} (hy : y ∈ Q) (V : Plane → Prop) :
    K * ((W y).filter V).card ≤
      (G.filter (fun x => pt x = y ∧ V (ln x))).card := by
  let E := ((W y).filter V).image (fun l => (y, l))
  have hh := lower_preimage_count G (fun x => (pt x, ln x)) E
    (fun x => pt x = y ∧ V (ln x)) K (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := mem_image.mp he
      exact hmin y hy l (mem_filter.mp hl).1) (by
      intro x _ hx
      obtain ⟨l, hl, he⟩ := mem_image.mp hx
      have hpt : pt x = y := (congrArg Prod.fst he).symm
      have hln : ln x = l := (congrArg Prod.snd he).symm
      exact ⟨hpt, by rw [hln]; exact (mem_filter.mp hl).2⟩)
  have he : E.card = ((W y).filter V).card :=
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  rwa [he] at hh

/-- Point-fibre spread and total retention preserve every ORIGINAL
conditional line event with the SAME factor B/theta. -/
theorem line_event_cap_of_spread {X : Type*} [DecidableEq X]
    (G : Finset X) (pt ln : X → Plane) (Q : Finset Plane)
    (W : Plane → Finset Plane) (m K : ℕ) {θ B A : ℝ}
    (hQ : Q.Nonempty) (hm : 0 < m) (hK : 0 < K) (hθ : 0 < θ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card)
    (hret : θ * G.card ≤ K * m * (Q.card : ℝ))
    (hspread : ∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤ B * G.card)
    {y : Plane} (hy : y ∈ Q) (V : Plane → Prop)
    (hcap : ((G.filter (fun x => pt x = y ∧ V (ln x))).card : ℝ) ≤
      A * (G.filter (fun x => pt x = y)).card) :
    (((W y).filter V).card : ℝ) ≤ (B * A / θ) * m := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hQ' : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
  have hc : (K : ℝ) * ((W y).filter V).card ≤
      (G.filter (fun x => pt x = y ∧ V (ln x))).card := by
    exact_mod_cast line_event_count_transfer G pt ln Q W K hmin hy V
  apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos hθ hK') hQ')).mp
  calc
    _ = θ * Q.card * (K * (((W y).filter V).card : ℝ)) := by ring
    _ ≤ θ * Q.card * ((G.filter (fun x => pt x = y ∧ V (ln x))).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ θ * Q.card * (A * (G.filter (fun x => pt x = y)).card) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = (θ * A) * (Q.card * ((G.filter (fun x => pt x = y)).card : ℝ)) := by ring
    _ ≤ (θ * A) * (B * G.card) :=
      mul_le_mul_of_nonneg_left (hspread y hy) (mul_nonneg hθ.le hA)
    _ = (B * A) * (θ * G.card) := by ring
    _ ≤ (B * A) * (K * m * (Q.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hret (mul_nonneg hB hA)
    _ = _ := by field_simp

/-- Each old conditional pencil ball cap gives the actual new pencil
prefix lower count at that level. Different levels may use arbitrary
different caps, so the FULL original tail profile is preserved. -/
theorem log_pencil_prefix_ge_of_original_ball_bound
    {X : Type*} [DecidableEq X] (G : Finset X) (pt ln : X → Plane)
    {ρ η s d θ B A : ℝ} {J n j m K : ℕ} {Q : Finset Plane} {W : Plane → Finset Plane}
    (hsrc : RegularSource ρ η s d J n Q m W) (hj : j ≤ n)
    (hK : 0 < K) (hθ : 0 < θ) (hB : 0 < B) (hA : 0 < A)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card)
    (hret : θ * G.card ≤ K * m * (Q.card : ℝ))
    (hspread : ∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤ B * G.card)
    (hball : ∀ y ∈ Q, ∀ z : Plane,
      ((G.filter (fun x => pt x = y ∧ dist (ln x) z ≤ 2 * mesh J j)).card : ℝ) ≤
        A * (G.filter (fun x => pt x = y)).card) :
    ∀ y ∈ Q, Real.log θ - Real.log B - Real.log A ≤
      Real.log (((W y).image (blockGrid J j)).card : ℝ) := by
  intro y hy
  have hm := hsrc.cfg.2.2.2.2.1
  have hcard : (W y).card = m := (hsrc.cfg.2.2.2.2.2 y hy).1
  have hW : (W y).Nonempty := card_pos.mp (by rw [hcard]; exact hm)
  have hcap : ∀ l ∈ W y,
      (((W y).filter (fun l' => dist l' l ≤ 2 * mesh J j)).card : ℝ) ≤
        (B * A / θ) * (W y).card := by
    intro l _
    rw [hcard]
    exact line_event_cap_of_spread G pt ln Q W m K hsrc.cfg.1 hm hK hθ hB.le hA.le
      hmin hret hspread hy (fun l' => dist l' l ≤ 2 * mesh J j) (hball y hy l)
  have hh := log_prefix_card_ge_of_ball_cap J j (W y) hW
    (fun l hl l' hl' => hsrc.pencil_regular j hj y hy y hy l hl l' hl')
    (div_pos (mul_pos hB hA) hθ) hcap
  rw [Real.log_div (mul_pos hB hA).ne' hθ.ne', Real.log_mul hB.ne' hA.ne'] at hh
  linarith only [hh]

/-- Original conditional ball caps provide the actual prefix certificate
used by a later chart window. The same retained chart supports a different
certified dimension at every window length. -/
theorem pencil_prefix_certificate_of_original_ball_bounds
    {X : Type*} [DecidableEq X] (G : Finset X) (pt ln : X → Plane)
    {ρ η s d θ B η' σ : ℝ} {J n b m K : ℕ}
    {Q : Finset Plane} {W : Plane → Finset Plane}
    (hsrc : RegularSource ρ η s d J n Q m W) (hb : b ≤ n)
    (hK : 0 < K) (hθ : 0 < θ) (hB : 0 ≤ B) (A : ℕ → ℝ)
    (hA : ∀ j ≤ b, 0 ≤ A j)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card)
    (hret : θ * G.card ≤ K * m * (Q.card : ℝ))
    (hspread : ∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤ B * G.card)
    (hball : ∀ j ≤ b, ∀ y ∈ Q, ∀ z : Plane,
      ((G.filter (fun x => pt x = y ∧ dist (ln x) z ≤ 2 * mesh J j)).card : ℝ) ≤
        A j * (G.filter (fun x => pt x = y)).card)
    (hbudget : ∀ j ≤ b, 16 * (B * A j / θ) ≤ ρ ^ (-η') * (mesh J j) ^ σ) :
    ∀ y ∈ Q, ∀ j ≤ b,
      (((W y).image (blockGrid J 0)).card : ℝ) ≤
        ρ ^ (-η') * (mesh J j) ^ σ * ((W y).image (blockGrid J j)).card := by
  intro y hy j hj
  have hm := hsrc.cfg.2.2.2.2.1
  have hcard : (W y).card = m := (hsrc.cfg.2.2.2.2.2 y hy).1
  have hW : (W y).Nonempty := card_pos.mp (by rw [hcard]; exact hm)
  have hcap : ∀ l ∈ W y,
      (((W y).filter (fun l' => dist l' l ≤ 2 * mesh J j)).card : ℝ) ≤
        (B * A j / θ) * (W y).card := by
    intro l _
    rw [hcard]
    exact line_event_cap_of_spread G pt ln Q W m K hsrc.cfg.1 hm hK hθ hB (hA j hj)
      hmin hret hspread hy (fun l' => dist l' l ≤ 2 * mesh J j) (hball j hj y hy l)
  have hh := one_le_prefix_card_of_ball_cap J j (W y) hW
    (fun l hl l' hl' => hsrc.pencil_regular j (hj.trans hb) y hy y hy l hl l' hl') hcap
  have hr := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.blockGrid_image_card_le
    J 0 (W y) (hsrc.cfg.2.2.2.2.2 y hy).2.1
  norm_num only [Nat.mul_zero, pow_zero, one_pow, mul_one] at hr
  calc
    _ ≤ 16 := hr
    _ ≤ 16 * ((B * A j / θ) * ((W y).image (blockGrid J j)).card) := by linarith only [hh]
    _ = (16 * (B * A j / θ)) * ((W y).image (blockGrid J j)).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbudget j hj) (Nat.cast_nonneg _)

end Submission.Obl.br3_ren_wang.WeightedChart
