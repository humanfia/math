import Submission.Port.RealIrreducible
import Mathlib

/-!
# Rigidity of asymptotic external angles

The stable set of `1` for the fourth-power map consists of its iterated
preimages. It is countable, so a continuous family of asymptotically matching
external angles is constant on a connected parameter set.
-/

open Set Filter Topology

namespace Submission.Obl.attachment_periodic_access_height

/-- An orbit of the fourth-power map converging to its repelling fixed point
`1` must eventually equal `1`. -/
theorem power_four_eventually_one {w : ℂ}
    (hw : Tendsto (fun n : ℕ => w ^ (4 ^ n)) atTop (𝓝 1)) :
    ∃ n : ℕ, w ^ (4 ^ n) = 1 := by
  let v : ℕ → ℂ := fun n => w ^ (4 ^ n)
  have hv : Tendsto v atTop (𝓝 1) := hw
  have hfactor : Tendsto (fun n => ‖v n ^ 3 + v n ^ 2 + v n + 1‖) atTop (𝓝 4) := by
    convert (((hv.pow 3).add (hv.pow 2)).add hv).add tendsto_const_nhds |>.norm using 1
    norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfactor.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < 4)))
  have hstep (n : ℕ) (hn : N ≤ n) : ‖v n - 1‖ ≤ ‖v (n + 1) - 1‖ := by
    have heq : v (n + 1) - 1 = (v n - 1) * (v n ^ 3 + v n ^ 2 + v n + 1) := by
      dsimp [v]
      rw [pow_succ, pow_mul]
      ring
    rw [heq, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (hN n hn).le
  have hbound : ∀ n, N ≤ n → ‖v N - 1‖ ≤ ‖v n - 1‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hstep n hn)
  have hlim : Tendsto (fun n => ‖v n - 1‖) atTop (𝓝 0) := by
    simpa using (hv.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  have heq : ‖v N - 1‖ = 0 := le_antisymm
    (ge_of_tendsto hlim ((eventually_ge_atTop N).mono fun n hn => hbound n hn))
    (norm_nonneg _)
  exact ⟨N, sub_eq_zero.mp (norm_eq_zero.mp heq)⟩

/-- The stable set of `1` under repeated fourth powers is countable. -/
theorem countable_power_four_stable :
    {w : ℂ | Tendsto (fun n : ℕ => w ^ (4 ^ n)) atTop (𝓝 1)}.Countable := by
  have hfin (n : ℕ) : {w : ℂ | w ^ (4 ^ n) = 1}.Finite := by
    let p : Polynomial ℂ := Polynomial.X ^ (4 ^ n) - 1
    have hp : p ≠ 0 := by
      intro he
      have := congrArg (Polynomial.eval 0) he
      simp [p] at this
    refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
    intro w hw
    change w ^ (4 ^ n) = 1 at hw
    simp [Polynomial.IsRoot, p, hw]
  refine (countable_iUnion fun n => (hfin n).countable).mono ?_
  intro w hw
  obtain ⟨n, hn⟩ := power_four_eventually_one hw
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- Continuous asymptotically matching external angles cannot vary on a
preconnected parameter set. -/
theorem power_four_stable_constant {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {f : X → ℂ} (hf : ContinuousOn f S)
    (hlim : ∀ x ∈ S, Tendsto (fun n : ℕ => f x ^ (4 ^ n)) atTop (𝓝 1)) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  have hsub : f '' S ⊆ {w : ℂ | Tendsto (fun n : ℕ => w ^ (4 ^ n)) atTop (𝓝 1)} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hlim x hx
  have hsingle := countable_power_four_stable.isTotallyDisconnected _ hsub (hS.image f hf)
  intro x hx y hy
  exact hsingle ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Two asymptotic models of the same nonzero sequence have asymptotically
equal fourth-power angles. -/
theorem power_four_ratio_tendsto_one {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    {a : ℕ → ℂ}
    (hU : Tendsto (fun n => a n / u ^ (4 ^ n)) atTop (𝓝 1))
    (hV : Tendsto (fun n => a n / v ^ (4 ^ n)) atTop (𝓝 1)) :
    Tendsto (fun n => (u / v) ^ (4 ^ n)) atTop (𝓝 1) := by
  have hnz : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [hU.eventually (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0))] with n hn
    intro he
    exact hn (by simp [he])
  have hquot := hV.div hU (by norm_num : (1 : ℂ) ≠ 0)
  simp only [div_self (by norm_num : (1 : ℂ) ≠ 0)] at hquot
  apply hquot.congr'
  filter_upwards [hnz] with n hn
  dsimp only [Pi.div_apply]
  rw [div_pow]
  field_simp

/-- Normalization at infinity fixes the constant phase of a continuous
asymptotically compatible coordinate on a connected exterior. -/
theorem normalized_coordinate_eqOn {S : Set ℂ} (hS : IsPreconnected S)
    (hSinfty : S ∈ cocompact ℂ) {P Q : ℂ → ℂ}
    (hP : ContinuousOn P S) (hQ : ContinuousOn Q S)
    (hQ0 : ∀ c ∈ S, Q c ≠ 0)
    (hPinfty : Tendsto (fun c => P c / c) (cocompact ℂ) (𝓝 1))
    (hQinfty : Tendsto (fun c => Q c / c) (cocompact ℂ) (𝓝 1))
    (hmatch : ∀ c ∈ S,
      Tendsto (fun n : ℕ => (P c / Q c) ^ (4 ^ n)) atTop (𝓝 1)) :
    EqOn P Q S := by
  have hconstant := power_four_stable_constant hS (hP.div hQ hQ0) hmatch
  have hratio : Tendsto (fun c => P c / Q c) (cocompact ℂ) (𝓝 1) := by
    have hquot := hPinfty.div hQinfty (by norm_num : (1 : ℂ) ≠ 0)
    simp only [div_self (by norm_num : (1 : ℂ) ≠ 0)] at hquot
    apply hquot.congr'
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with c hc
    have hc0 : c ≠ 0 := hc
    dsimp only [Pi.div_apply]
    field_simp
  intro c hc
  have hcst : Tendsto (fun _ : ℂ => P c / Q c) (cocompact ℂ) (𝓝 1) := by
    apply hratio.congr'
    filter_upwards [hSinfty] with d hd
    exact hconstant d hd c hc
  exact (div_eq_one_iff_eq (hQ0 c hc)).mp (tendsto_nhds_unique tendsto_const_nhds hcst)

end Submission.Obl.attachment_periodic_access_height
