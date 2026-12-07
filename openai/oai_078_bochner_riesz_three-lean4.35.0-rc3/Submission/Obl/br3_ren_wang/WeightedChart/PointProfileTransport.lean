-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PointProfileTransport.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformImageLaw
import Submission.Obl.br3_ren_wang.WeightedChart.AtomLaw
import Submission.Obl.br3_ren_wang.Supercritical.RegularPointEntropy
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open scoped Classical

/-- A law supported on a selected subset remains dominated by that
subset's uniform law with the SAME constant, even when its available
domination certificate uses a larger reference set. -/
theorem domination_on_supported_subset {Ω : Type*} [Fintype Ω]
    (G F : Finset Ω) (hFG : F ⊆ G) (hF : F.Nonempty)
    (q : Ω → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hdom : ∀ ω, q ω ≤ A * atomLaw G ω)
    (hsupport : ∀ ω, 0 < q ω → ω ∈ F) :
    ∀ ω, q ω ≤ A * atomLaw F ω := by
  intro ω
  by_cases hω : ω ∈ F
  · have hωG := hFG hω
    have hh := hdom ω
    simp only [atomLaw, hω, hωG, ite_true] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hF.card_pos)
        (Nat.cast_le.mpr (card_le_card hFG))) hA)
  · rw [atomLaw, if_neg hω, mul_zero]
    exact le_of_not_gt (fun hpos => hω (hsupport ω hpos))

/-- A simultaneous cap expressed using canonical finite labels is a
literal raw point-prefix cap inside every original tube fiber. -/
theorem point_cap_of_canonical_joint_cap
    {Ω B C : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq B] [DecidableEq C]
    (R : Finset Ω) (g : Ω → B) (κ : Ω → C) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ ω ∈ R,
      ((R.filter (fun v => lab κ v = lab κ ω ∧ g v = g ω)).card : ℝ) ≤
        δ * (R.filter (fun v => g v = g ω)).card) :
    ∀ b c, (((R.filter (fun v => g v = b)).filter (fun v => κ v = c)).card : ℝ) ≤
      δ * (R.filter (fun v => g v = b)).card := by
  intro b c
  let F := R.filter (fun v => g v = b)
  by_cases hF : (F.filter (fun v => κ v = c)).Nonempty
  · obtain ⟨ω, hω⟩ := hF
    obtain ⟨hωF, hκ⟩ := mem_filter.mp hω
    obtain ⟨hωR, hg⟩ := mem_filter.mp hωF
    have heq : F.filter (fun v => κ v = c) =
        R.filter (fun v => lab κ v = lab κ ω ∧ g v = g ω) := by
      ext v
      simp only [F, mem_filter, lab_eq_iff, hg, hκ, and_assoc, and_comm, and_left_comm]
    change ((F.filter (fun v => κ v = c)).card : ℝ) ≤ _
    rw [heq]
    simpa only [hg] using hcap ω hωR
  · have heq : F.filter (fun v => κ v = c) = ∅ := not_nonempty_iff_eq_empty.mp hF
    change ((F.filter (fun v => κ v = c)).card : ℝ) ≤ _
    rw [heq, card_empty, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg _)

/-- Exact uniform pair transport and a dominated ORIGINAL atom law
preserve every original conditional point-prefix cap. This works even
when a regularizer exposes its multiplicity floor only on a larger
reference set. The actual selected subset supplies the count cap. -/
theorem regular_point_profile_of_dominated_law
    {Ω : Type*} [Fintype Ω] (F : Finset Ω) (hF : F.Nonempty)
    (pt ln : Ω → Plane) (q : Ω → ℝ)
    {ρ η s d A δ : ℝ} {J n j : ℕ} {Q : Finset Plane} {m : ℕ}
    {W : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d J n Q m W) (hj : j ≤ n)
    (hA : 0 < A) (hδ : 0 < δ)
    (himage : incPairs Q W ⊆ univ.image (fun ω => (pt ω, ln ω)))
    (hpush : ∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
      if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0)
    (hdom : ∀ ω, q ω ≤ A * atomLaw F ω)
    (hcap : ∀ b : Fin 2 → ℤ,
      ((F.filter (fun ω => blockGrid J j (pt ω) = b)).card : ℝ) ≤ δ * F.card) :
    -Real.log δ - Real.log A ≤ Real.log ((Q.image (blockGrid J j)).card : ℝ) := by
  have hm := src.cfg.2.2.2.2.1
  have hcard : ∀ y ∈ Q, (W y).card = m := fun y hy => (src.cfg.2.2.2.2.2 y hy).1
  haveI := incΩ_nonempty src.cfg.1 hm hcard
  let e : IΩ Q W := Classical.choice (inferInstance : Nonempty (IΩ Q W))
  let b := blockGrid J j e.1.1
  have hpush' : ∀ v : Plane × Plane, fiberMass q (fun ω => (pt ω, ln ω)) v =
      if v ∈ incPairs Q W then 1 / ((incPairs Q W).card : ℝ) else 0 := by
    intro v
    simpa only [mem_incPairs, card_incPairs hcard, Nat.cast_mul, mul_comm] using hpush v.1 v.2
  have hmass := uniform_image_fiberMass (Ω := Ω) (A := Plane × Plane) (B := Fin 2 → ℤ)
    q (fun ω => (pt ω, ln ω)) (incPairs Q W)
    (by
      intro v hv
      simpa only [Finset.mem_image] using himage hv)
    (by
      intro v
      have hh := hpush' v
      by_cases hv : v ∈ incPairs Q W <;> simpa only [hv, ite_true, ite_false] using hh)
    (fun v => blockGrid J j v.1) b
  have hunif : (fun _ : IΩ Q W => 1 / ((incPairs Q W).card : ℝ)) =
      (fun _ : IΩ Q W => unif Q m) := by
    funext v
    simp only [card_incPairs hcard, Nat.cast_mul, unif]
  rw [hunif] at hmass
  have hlabel : fiberMass (fun _ : IΩ Q W => unif Q m) (cLab J j Q W) (cLab J j Q W e) =
      fiberMass (fun _ : IΩ Q W => unif Q m) (fun v => blockGrid J j v.1.1) b := by
    unfold fiberMass
    apply sum_congr rfl
    intro v _
    simp only [cLab, lab_eq_iff]
    rfl
  have hnative : fiberMass (fun _ : IΩ Q W => unif Q m)
      (fun v => blockGrid J j v.1.1) b = 1 / ((Q.image (blockGrid J j)).card : ℝ) :=
    hlabel.symm.trans (src.point_prefix_atom hj e)
  rw [hnative] at hmass
  have hdomMass := @Submission.Obl.br3_isotropic_uniform_rate_gap.Obs.fiberMass_le_mul_of_le
    Ω inferInstance (atomLaw F) q A hdom (Fin 2 → ℤ)
    (fun x y => Classical.propDecidable (x = y)) (fun ω => blockGrid J j (pt ω)) b
  change fiberMass q (fun ω => blockGrid J j (pt ω)) b ≤
    A * fiberMass (atomLaw F) (fun ω => blockGrid J j (pt ω)) b at hdomMass
  have hF' : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hcapMass : fiberMass (atomLaw F) (fun ω => blockGrid J j (pt ω)) b ≤ δ := by
    rw [fiberMass_atomLaw]
    apply (div_le_iff₀ hF').mpr
    convert hcap b using 1 <;> congr 2 <;> ext ω <;> simp only [Finset.mem_filter]
  have hbound : 1 / ((Q.image (blockGrid J j)).card : ℝ) ≤ A * δ := by
    rw [← hmass]
    exact hdomMass.trans (mul_le_mul_of_nonneg_left hcapMass hA.le)
  have hQ : (0 : ℝ) < (Q.image (blockGrid J j)).card :=
    Nat.cast_pos.mpr (src.cfg.1.image _).card_pos
  have hh := Real.log_le_log (one_div_pos.mpr hQ) hbound
  rw [one_div, Real.log_inv, Real.log_mul hA.ne' hδ.ne'] at hh
  linarith only [hh]

/-- Direct bridge from the simultaneous ORIGINAL joint caps to every
actual regularized point prefix, using the larger-reference domination
and exact pair law returned by the spread-preserving regularizer. -/
theorem regular_point_profile_of_original_joint_cap
    {Ω B : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq B]
    (R G : Finset Ω) (g : Ω → B) (b : B)
    (hF : (R.filter (fun ω => g ω = b)).Nonempty)
    (hFG : R.filter (fun ω => g ω = b) ⊆ G)
    (pt ln : Ω → Plane) (q : Ω → ℝ)
    {ρ η s d A δ : ℝ} {J n j : ℕ} {Q : Finset Plane} {m : ℕ}
    {W : Plane → Finset Plane}
    (src : Supercritical.RegularSource ρ η s d J n Q m W) (hj : j ≤ n)
    (hA : 0 < A) (hδ : 0 < δ)
    (himage : incPairs Q W ⊆ univ.image (fun ω => (pt ω, ln ω)))
    (hpush : ∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
      if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0)
    (hdom : ∀ ω, q ω ≤ A * atomLaw G ω)
    (hsupport : ∀ ω, 0 < q ω → ω ∈ R.filter (fun v => g v = b))
    (hcap : ∀ ω ∈ R,
      ((R.filter (fun v => lab (fun t => blockGrid J j (pt t)) v =
          lab (fun t => blockGrid J j (pt t)) ω ∧ g v = g ω)).card : ℝ) ≤
        δ * (R.filter (fun v => g v = g ω)).card) :
    -Real.log δ - Real.log A ≤ Real.log ((Q.image (blockGrid J j)).card : ℝ) := by
  have hdomF := domination_on_supported_subset G (R.filter (fun ω => g ω = b))
    hFG hF q hA.le hdom hsupport
  have hcapF := point_cap_of_canonical_joint_cap R g (fun ω => blockGrid J j (pt ω)) hδ.le hcap b
  exact regular_point_profile_of_dominated_law (R.filter (fun ω => g ω = b)) hF
    pt ln q src hj hA hδ
    (by intro e he; simpa only [Finset.mem_image] using himage he)
    hpush hdomF hcapF

end Submission.Obl.br3_ren_wang.WeightedChart
