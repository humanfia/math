/-
Adapted from: here:o088

Original-law simultaneous cell preparation, x0331, using accepted
BR3FiniteCore and the event-mass lemmas of same-obligation x0509/09af234.
-/
import Submission.Lib.BR3ABCTools.LikelihoodNC

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Keep reference-mass floors for two observations simultaneously. The first
observation supplies conditional NC; the second may record the spatial cells
used by local robust projections. All mass charges use the original laws. -/
theorem exists_two_cell_likelihood_nc {Ω Y Z : Type*}
    [Fintype Ω] [DecidableEq Y] [DecidableEq Z]
    (p q u f : Ω → ℝ) (c : Ω → Y) (d : Ω → Z)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (hu : ∀ ω, 0 ≤ u ω)
    (hup : ∀ ω, u ω ≤ p ω) (hqmass : (∑ ω, q ω) ≤ 1)
    (hpmass : (∑ ω, p ω) ≤ 1) (hac : ∀ ω, q ω = 0 → p ω = 0)
    {δ A v θ L b : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hv : 0 < v)
    (hθ : 0 < θ) (hL : 0 ≤ L)
    (hNC : ∀ (i : Y) (z R : ℝ), δ ≤ R → R ≤ 1 →
      (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i ∧ |f ω - z| ≤ R), u ω) ≤
        L * R ^ b * (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i), u ω)) :
    ∃ G : Finset Ω,
      (∑ ω, u ω) -
        ((∑ ω, p ω * (Real.log (p ω) - Real.log (q ω))) + 1) / v -
          1 / A - 2 * Real.exp v * θ ≤ ∑ ω ∈ G, u ω ∧
      (∀ ω ∈ G, u ω ≤ Real.exp v * q ω ∧ q ω ≤ A * u ω) ∧
      (∀ i : Y, (∑ ω ∈ G.filter (fun ω => c ω = i), q ω) = 0 ∨
        θ * (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i), u ω) ≤
          ∑ ω ∈ G.filter (fun ω => c ω = i), q ω) ∧
      (∀ i : Z, (∑ ω ∈ G.filter (fun ω => d ω = i), q ω) = 0 ∨
        θ * (∑ ω ∈ Finset.univ.filter (fun ω => d ω = i), p ω) ≤
          ∑ ω ∈ G.filter (fun ω => d ω = i), q ω) ∧
      ∀ (i : Y) (z R : ℝ), δ ≤ R → R ≤ 1 →
        (∑ ω ∈ G.filter (fun ω => c ω = i ∧ |f ω - z| ≤ R), q ω) ≤
          (A * L / θ) * R ^ b * (∑ ω ∈ G.filter (fun ω => c ω = i), q ω) := by
  classical
  obtain ⟨F, hF, hFmass, hlike⟩ := exists_retained_likelihood_cut Finset.univ p q u
    (fun ω _ => hp ω) (fun ω _ => hq ω) (fun ω _ => hu ω)
    (fun ω _ => hup ω) hqmass (fun ω _ => hac ω) hA hv
  let obs : Bool → Ω → Y ⊕ Z := fun j ω => if j then Sum.inl (c ω) else Sum.inr (d ω)
  let ref : Bool → Ω → ℝ := fun j ω => if j then u ω else p ω
  have href : ∀ j ω, 0 ≤ ref j ω := by
    intro j ω
    cases j
    · simpa [ref] using hp ω
    · simpa [ref] using hu ω
  have huref : (∑ ω, u ω) ≤ 1 :=
    (Finset.sum_le_sum (fun ω _ => hup ω)).trans hpmass
  have hrefmass : ∀ j, (∑ ω, ref j ω) ≤ 1 := by
    intro j
    cases j
    · simpa [ref] using hpmass
    · simpa [ref] using huref
  let w : Bool → Y ⊕ Z → ℝ := fun j a =>
    ∑ ω ∈ Finset.univ.filter (fun ω => obs j ω = a), ref j ω
  have hw : ∀ j a, 0 ≤ w j a := fun j a => Finset.sum_nonneg (fun ω _ => href j ω)
  have hw1 : ∀ j (S : Finset (Y ⊕ Z)), (∑ a ∈ S, w j a) ≤ 1 := by
    intro j S
    change (∑ a ∈ S, ∑ ω ∈ Finset.univ.filter (fun ω => obs j ω = a), ref j ω) ≤ 1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply le_trans _ (hrefmass j)
    apply Finset.sum_le_sum
    intro ω _
    have heq : (∑ a ∈ S, if obs j ω = a then ref j ω else 0) =
        if obs j ω ∈ S then ref j ω else 0 := by simp [eq_comm]
    rw [heq]
    split_ifs
    · rfl
    · exact href j ω
  obtain ⟨G, hGF, hfloors, hcost⟩ :=
    Submission.Lib.BR3FiniteCore.exists_floor_restriction q hq obs w hw hw1 hθ.le F
  have hc (i : Y) : (∑ ω ∈ G.filter (fun ω => c ω = i), q ω) = 0 ∨
      θ * (∑ ω ∈ Finset.univ.filter (fun ω => c ω = i), u ω) ≤
        ∑ ω ∈ G.filter (fun ω => c ω = i), q ω := by
    simpa [Submission.Lib.BR3FiniteCore.fiberIn, obs, w, ref] using
      hfloors true (Sum.inl i)
  have hd (i : Z) : (∑ ω ∈ G.filter (fun ω => d ω = i), q ω) = 0 ∨
      θ * (∑ ω ∈ Finset.univ.filter (fun ω => d ω = i), p ω) ≤
        ∑ ω ∈ G.filter (fun ω => d ω = i), q ω := by
    simpa [Submission.Lib.BR3FiniteCore.fiberIn, obs, w, ref] using
      hfloors false (Sum.inr i)
  have hcost' : (∑ ω ∈ F, q ω) - (∑ ω ∈ G, q ω) ≤ 2 * θ := by
    simpa only [Submission.Lib.BR3FiniteCore.setMass, Fintype.card_bool,
      Nat.cast_ofNat, mul_comm] using hcost
  have hqpart := Finset.sum_sdiff hGF (f := q)
  have hupart := Finset.sum_sdiff hGF (f := u)
  have hdifference : (∑ ω ∈ F \ G, q ω) ≤ 2 * θ := by
    linarith only [hcost', hqpart]
  have hdeleted : (∑ ω ∈ F \ G, u ω) ≤ Real.exp v * (2 * θ) := by
    calc
      _ ≤ ∑ ω ∈ F \ G, Real.exp v * q ω := Finset.sum_le_sum
        (fun ω hω => (hlike ω (Finset.mem_sdiff.mp hω).1).1)
      _ = Real.exp v * (∑ ω ∈ F \ G, q ω) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdifference (Real.exp_pos v).le
  refine ⟨G, ?_, (fun ω hω => hlike ω (hGF hω)), hc, hd, ?_⟩
  · nlinarith only [hFmass, hupart, hdeleted]
  · intro i z R hδR hR1
    obtain hz | hf := hc i
    · have hsub : G.filter (fun ω => c ω = i ∧ |f ω - z| ≤ R) ⊆
          G.filter (fun ω => c ω = i) := by
        intro ω hω
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1⟩
      have hn := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hq ω)
      simpa only [hz, mul_zero] using hn
    · have hn := cell_bound_of_dominated_retention Finset.univ G
        (Finset.subset_univ _) q u c (fun ω => |f ω - z| ≤ R) hA.le
        (mul_nonneg hL (Real.rpow_nonneg (hδ.trans_le hδR).le b)) hθ
        (fun ω _ => hu ω) (fun ω hω => (hlike ω (hGF hω)).2) i
        (hNC i z R hδR hR1) hf
      convert hn using 1 <;> ring

end Submission.Lib.BR3ABCTools
