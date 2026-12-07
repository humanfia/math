-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, FinitePenaltyWindow.lean.
-- Adapted from this LOT tree, o060/x0148 at 4242adb, FinitePenaltyWindow.lean.
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic
import Submission.Lib.FloerMinmax

/-! A penalty interval chosen before the spatial Galerkin approximation. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FinitePenaltyWindow

open Set Filter MeasureTheory
open scoped Interval Topology

/-- At a differentiability point of a selector, even when several critical
values coincide, one of the active finite branches realizes its derivative. -/
theorem branch_at_differentiable {ι : Type*} [Finite ι] {t : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f t) (v : ι → ℝ → ℝ) (d : ι → ℝ)
    (hv : ∀ i, HasDerivAt (v i) (d i) t)
    (hs : ∀ᶠ x in 𝓝 t, ∃ i, f x = v i x) : ∃ i, f t = v i t ∧ HasDerivAt f (d i) t := by
  have he : ∃ i, ∃ᶠ x in 𝓝[≠] t, f x = v i x := by
    by_contra! hn
    have hn' : ∀ᶠ x in 𝓝[≠] t, ∀ i, f x ≠ v i x := eventually_all.mpr hn
    obtain ⟨x,h₁,h₂⟩ := (hn'.and (hs.filter_mono nhdsWithin_le_nhds)).exists
    exact h₂.elim fun i hi => h₁ i hi
  obtain ⟨i,hi⟩ := he
  have heq : f t = v i t := by
    by_contra hn
    have h := (hf.continuousAt.sub (hv i).continuousAt).eventually_ne (sub_ne_zero.mpr hn)
    exact hi (h.filter_mono nhdsWithin_le_nhds |>.mono fun _ hx => sub_ne_zero.mp hx)
  let A := {x | f x = v i x}
  have hu : UniqueDiffWithinAt ℝ A t := (accPt_iff_frequently_nhdsNE.mpr hi).uniqueDiffWithinAt
  have h₁ := hf.hasDerivAt.hasDerivWithinAt.derivWithin hu
  have h₂ := (hv i).hasDerivWithinAt.derivWithin hu
  have same := derivWithin_congr (show EqOn f (v i) A from fun _ h => h) heq
  exact ⟨i,heq,(same ▸ h₁).symm.trans h₂ ▸ hf.hasDerivAt⟩

/-- Differentiation along a critical branch measures only the explicit
coefficient of the harmonic penalty. -/
theorem critical_slope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q H : V → ℝ)
    {u : ℝ → V} {t : ℝ} (hu : DifferentiableAt ℝ u t) (hH : DifferentiableAt ℝ H (u t))
    (hc : HasFDerivAt (fun x => Q x + t*H x) (0 : V →L[ℝ] ℝ) (u t)) :
    HasDerivAt (fun s => Q (u s) + s*H (u s)) (H (u t)) t := by
  have hid (s : ℝ) (x : V) : Q x - s/2*(-2*H x) = Q x + s*H x := by ring
  have h := Submission.Lib.FloerMinmax.critical_value_derivative Q (fun x => -2*H x) hu
    (hH.const_mul (-2)) (by simpa only [hid] using hc)
  convert h using 1
  · funext s
    exact (hid _ _).symm
  · ring

/-- The lower endpoint depends only on the action oscillation, the upper
parameter, and the target error. It works for every finite-stage selector. -/
theorem dyadic_window {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (C : ℝ) :
    ∃ b, 0 < b ∧ b < a ∧ ∀ f : ℝ → ℝ, f a-f b ≤ C →
      ∃ t, b ≤ t ∧ 2*t ≤ a ∧ f (2*t)-f t < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (C/ε) 0)
  have hm' : C < (m:ℝ)*ε := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hm)
  have hmpos : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right (C/ε) 0) hm)
  let t (j : ℕ) : ℝ := a / 2^j
  have tpos (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have double (j : ℕ) : 2*t (j+1) = t j := by dsimp [t]; rw [pow_succ]; field_simp
  have dec : StrictAnti t := strictAnti_nat_of_succ_lt fun j => by linarith [double j,tpos (j+1)]
  have tzero : t 0 = a := by simp [t]
  refine ⟨t m,tpos m,tzero ▸ dec hmpos,?_⟩
  intro f hf
  by_contra! hn
  have bound (n : ℕ) (h : n ≤ m) : (n:ℝ)*ε ≤ f a - f (t n) := by
    induction n with
    | zero => simp [tzero]
    | succ n ih =>
      have hlo := dec.antitone h
      have hhi : 2*t (n+1) ≤ a := (double n).trans_le (tzero ▸ dec.antitone (Nat.zero_le n))
      have hg := hn (t (n+1)) hlo hhi
      rw [double] at hg
      push_cast
      linarith [ih (by omega)]
  linarith [bound m le_rfl]

private theorem slope_on_dyadic {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (f : ℝ → ℝ) (hm : MonotoneOn f (Icc t (2*t))) (hinc : f (2*t)-f t < ε/2)
    (P : ℝ → Prop) (hP : ∀ᵐ x : ℝ ∂volume, x ∈ Icc t (2*t) → P x) :
    ∃ x ∈ Icc t (2*t), P x ∧ x * deriv f x < ε := by
  have hle : t ≤ 2*t := by linarith
  have hm' : MonotoneOn f (uIcc t (2*t)) := uIcc_of_le hle ▸ hm
  by_contra h
  have lower : (fun _ : ℝ => ε/(2*t)) ≤ᵐ[volume.restrict (Icc t (2*t))] deriv f := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hP] with x hx hxI
    have hx' : ε ≤ x*deriv f x := le_of_not_gt fun hh => h ⟨x,hxI,hx hxI,hh⟩
    have hn : 0 ≤ deriv f x := nonneg_of_mul_nonneg_right (hε.le.trans hx') (ht.trans_le hxI.1)
    exact (div_le_iff₀ (by linarith : 0 < 2*t)).mpr <|
      hx' |>.trans <| (mul_le_mul_of_nonneg_right hxI.2 hn).trans_eq (mul_comm _ _)
  have lo := intervalIntegral.integral_mono_ae_restrict hle intervalIntegrable_const hm'.intervalIntegrable_deriv lower
  have hi := hm'.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hm' (by simp) (by simp) hle))] at hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo
  have hh : (2*t-t)*(ε/(2*t)) = ε/2 := by field_simp; ring
  linarith [hi.2]

/-- Select a single small-penalty parameter on a predetermined compact
positive interval. No convergence or identification between indices taken
at two different Galerkin cutoffs is required. -/
theorem finite_selectors {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (C : ℝ) :
    ∃ b, 0 < b ∧ b < a ∧ ∀ {Q : Type*} [Fintype Q] {Y : Q → Type*}
      (c : Q → ℝ → ℝ) (H : (q : Q) → Y q → ℝ) (witness : (q : Q) → ℝ → Y q → Prop),
      (∀ q, MonotoneOn (c q) (Icc b a)) → (∑ q, c q a) - (∑ q, c q b) ≤ C →
      (∀ q y, 0 ≤ H q y) →
      (∀ᵐ t : ℝ ∂volume, t ∈ Icc b a → ∀ q, ∃ y, witness q t y ∧ HasDerivAt (c q) (H q y) t) →
      ∃ t ∈ Icc b a, ∃ ys : (q : Q) → Y q, ∀ q, witness q t (ys q) ∧ t*H q (ys q) < ε := by
  obtain ⟨b,hb,hba,hwindow⟩ := dyadic_window ha (half_pos hε) C
  refine ⟨b,hb,hba,?_⟩
  intro Q _ Y c H witness hm hC hH hgood
  let f (t : ℝ) := ∑ q, c q t
  obtain ⟨s,hbs,hsa,hinc⟩ := hwindow f hC
  have sub : Icc s (2*s) ⊆ Icc b a := Icc_subset_Icc hbs hsa
  have mono : MonotoneOn f (Icc s (2*s)) :=
    fun _ hx _ hy h => Finset.sum_le_sum fun q _ => hm q (sub hx) (sub hy) h
  have hreg := hgood.mono (fun _ h x => h (sub x))
  obtain ⟨t,ht,hcrit,hd⟩ := slope_on_dyadic (hb.trans_le hbs) hε f mono hinc _ hreg
  choose y hy hdy using hcrit
  have he := (HasDerivAt.fun_sum (u := Finset.univ) (fun q _ => hdy q)).deriv
  change deriv f t = ∑ q, H q (y q) at he
  rw [he] at hd
  refine ⟨t,sub ht,y,fun q => ⟨hy q,?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hH j _) (Finset.mem_univ q))
    (hb.le.trans (sub ht).1)).trans_lt hd

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FinitePenaltyWindow
