-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/MergedMixture.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.SigmaTables
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PhysicalMerge
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ScoreReindex

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

theorem coarsen_sigma_mixture {I O : Type*} {A : I → Type*}
    [Fintype I] [Fintype O] [DecidableEq O] [∀ j, Fintype (A j)]
    (μ : I → ℝ) (p : ∀ j, O → A j → ℝ) (o : O) (a : (j : I) × A j) :
    coarsenTable (fun z : (j : I) × O => z.2)
      (mixtureTable μ (fun j => sigmaTable (O := fun _ : I => O) (A := A) j (p j))) o a =
      μ a.1 * p a.1 o a.2 := by
  classical
  rcases a with ⟨j, a⟩
  simp only [coarsenTable, mixtureTable, Finset.sum_filter]
  simp [Fintype.sum_sigma, sigmaTable, mul_ite]

/-- Mixing auxiliary class queries and then forgetting the class copy of
each observation costs only the auxiliary alphabet. The physical sites
and their masses are retained once. -/
theorem merged_sigma_mixture_lower
    {I O : Type*} {A : I → Type*} [Fintype I] [Nonempty I]
    [Fintype O] [DecidableEq O] [∀ j, Fintype (A j)]
    (μ : I → ℝ) (p : ∀ j, O → A j → ℝ) (m : O → ℝ)
    (w : ∀ j, A j → ℝ) (ℓ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1)
    (hm : ∀ o, 0 ≤ m o) (hpos : ∀ j, μ j ≠ 0 → ∀ o a, 0 < p j o a → 0 < m o)
    (hℓ : 0 ≤ ℓ) :
    let q := mixtureTable μ (fun j => sigmaTable (O := fun _ : I => O) (A := A) j (p j))
    (∑ j, Real.negMulLog (μ j)) +
        (∑ j, μ j * packetScoreNat (p j) m (w j) ℓ) ≤
      packetScoreNat (coarsenTable (fun z : (j : I) × O => z.2) q) m
        (fun a => w a.1 a.2) ℓ + (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  classical
  dsimp only
  let q := mixtureTable μ (fun j => sigmaTable (O := fun _ : I => O) (A := A) j (p j))
  have hq : ∀ o a, 0 ≤ q o a := fun o a =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hμ j) (sigmaTable_nonneg (O := fun _ : I => O) (A := A) j (p j) (hp j) o a))
  have hqs : (∑ o, ∑ a, q o a) = 1 :=
    (mixtureTable_probability μ (fun j => sigmaTable (O := fun _ : I => O) (A := A) j (p j)) hμ hμsum
      (fun j => sigmaTable_nonneg (O := fun _ : I => O) (A := A) j (p j) (hp j))
      (fun j hj => (sigmaTable_sum (O := fun _ : I => O) (A := A) j (p j)).trans
        (hprob j hj))).2
  have hqpos (o : (j : I) × O) (a : (j : I) × A j) (hoa : 0 < q o a) : 0 < m o.2 := by
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_nonneg (hμ j) (sigmaTable_nonneg (O := fun _ : I => O) (A := A) j (p j) (hp j) o a))).mp hoa
    have hμj : μ j ≠ 0 := (mul_ne_zero_iff.mp hj.ne').1
    obtain ⟨o', a', rfl, rfl, hpa⟩ := sigmaTable_positive (O := fun _ : I => O) (A := A) j (p j) o a
      (pos_of_mul_pos_right hj (hμ j))
    exact hpos j hμj o' a' hpa
  have hfiber (o : O) :
      ((Finset.univ.filter (fun z : (j : I) × O => z.2 = o)).card : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (show (Finset.univ.filter (fun z : (j : I) × O => z.2 = o)).card ≤
        (Finset.univ : Finset I).card from
      Finset.card_le_card_of_injOn Sigma.fst (fun _ _ => Finset.mem_univ _) (by
        intro x hx y hy hxy
        rcases x with ⟨j, x⟩
        rcases y with ⟨j', y⟩
        dsimp only at hxy
        subst j'
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        exact congrArg (Sigma.mk j) (hx'.trans hy'.symm)))
  have hmerge := packetScoreNat_le_physical_merge (fun z : (j : I) × O => z.2)
    q (fun z => m z.2) m (fun a => w a.1 a.2) ℓ (Fintype.card I)
    hq hqs (fun z => hm z.2) hm hqpos (fun _ => le_rfl) hℓ (by positivity) hfiber
  rw [packetScoreNat_sigma_mixture μ p hμ hp hprob (fun _ => m) w ℓ] at hmerge
  exact hmerge

/-- The merged class mixture is an actual endpoint law on the original
physical observation family, even with varying aperture alphabets. -/
theorem PacketSystem.exists_merged_class_mixture (S : PacketSystem)
    {I : Type*} [Fintype I] [Nonempty I] (k : I → ℕ)
    (μ : I → ℝ) (p : ∀ j, Fin S.m → Fin (k j) → ℝ)
    (D : ∀ j, Fin (k j) → Aperture) (γ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hp : ∀ j o a, 0 ≤ p j o a)
    (hlaw : ∀ j, μ j ≠ 0 → S.EndpointLaw (p j) (D j))
    (hℓ : 0 ≤ S.ℓ) :
    ∃ (L : ℕ) (q : Fin S.m → Fin L → ℝ) (E : Fin L → Aperture),
      S.EndpointLaw q E ∧
      (∀ O, (∑ a, q O a) = ∑ j, μ j * (∑ a, p j O a)) ∧
      (∀ O a, 0 < q O a → ∃ (j : I) (b : Fin (k j)),
        μ j ≠ 0 ∧ 0 < p j O b ∧ E a = D j b) ∧
      (∑ j, Real.negMulLog (μ j)) +
          (∑ j, μ j * S.scoreNat γ (p j) (D j)) ≤
        S.scoreNat γ q E + (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  classical
  let A := (j : I) × Fin (k j)
  let e := (Fintype.equivFin A).symm
  let q₀ : Fin S.m → A → ℝ := fun O a => μ a.1 * p a.1 O a.2
  let q := fun O a => q₀ O (e a)
  let E := fun a => D (e a).1 (e a).2
  have hprob (j : I) (hj : μ j ≠ 0) : (∑ O, ∑ a, p j O a) = 1 := (hlaw j hj).2.1
  have hq : ∀ O a, 0 ≤ q O a := fun O a => mul_nonneg (hμ _) (hp _ _ _)
  have hrow (O : Fin S.m) : (∑ a, q O a) = ∑ j, μ j * (∑ a, p j O a) := by
    change (∑ a, q₀ O (e a)) = _
    rw [e.sum_comp, Fintype.sum_sigma]
    simp only [q₀, Finset.mul_sum]
  have hqs : (∑ O, ∑ a, q O a) = 1 := by
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ = ∑ j, μ j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : μ j = 0
        · simp [hj]
        · rw [hprob j hj, mul_one]
      _ = 1 := hμsum
  have hsupport (O : Fin S.m) (a : Fin (Fintype.card A)) (ha : 0 < q O a) :
      μ (e a).1 ≠ 0 ∧ 0 < p (e a).1 O (e a).2 := by
    exact ⟨(mul_ne_zero_iff.mp ha.ne').1, pos_of_mul_pos_right ha (hμ _)⟩
  have hendpoint : S.EndpointLaw q E := ⟨hq, hqs, fun O a ha =>
    (hlaw (e a).1 (hsupport O a ha).1).2.2 O (e a).2 (hsupport O a ha).2⟩
  have hs := merged_sigma_mixture_lower μ p S.mass
    (fun j a => apWeight γ (D j a).b (D j a).a) S.ℓ hμ hμsum hp hprob
    (fun O => sq_nonneg _) (fun j hj O a ha => (hlaw j hj).2.2 O a ha |>.2.2) hℓ
  dsimp only at hs
  have hcoarsen : coarsenTable (fun z : (j : I) × Fin S.m => z.2)
      (mixtureTable μ (fun j => sigmaTable (O := fun _ : I => Fin S.m) (A := fun j => Fin (k j)) j (p j))) = q₀ := by
    funext O a
    exact coarsen_sigma_mixture μ p O a
  rw [hcoarsen] at hs
  have hlocal (j : I) : packetScoreNat (p j) S.mass
      (fun a => apWeight γ (D j a).b (D j a).a) S.ℓ = S.scoreNat γ (p j) (D j) :=
    packetScoreNat_eq_frozen (p j) (hp j) _ _ _
  have hglobal : packetScoreNat q₀ S.mass
      (fun a => apWeight γ (D a.1 a.2).b (D a.1 a.2).a) S.ℓ = S.scoreNat γ q E := by
    have hr := packetScoreNat_reindex (Equiv.refl (Fin S.m)) e q₀ S.mass
      (fun a => apWeight γ (D a.1 a.2).b (D a.1 a.2).a) S.ℓ
    exact hr.symm.trans (packetScoreNat_eq_frozen q hq S.mass
      (fun a => apWeight γ (E a).b (E a).a) S.ℓ)
  simp_rw [hlocal] at hs
  rw [hglobal] at hs
  exact ⟨_, q, E, hendpoint, hrow, fun O a ha =>
    ⟨(e a).1, (e a).2, (hsupport O a ha).1, (hsupport O a ha).2, rfl⟩, hs⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
