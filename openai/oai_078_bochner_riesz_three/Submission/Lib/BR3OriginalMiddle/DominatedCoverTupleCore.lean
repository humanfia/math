/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/DominatedCoverTupleCore.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.FiniteCoverPushWeights
import Submission.Lib.BR3OriginalMiddle.SimultaneousTupleCores
import Submission.Lib.BR3OriginalMiddle.NamedProductFloors
import Submission.Lib.BR3OriginalMiddle.GroupWindowMass

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

universe u

/-- Named products from several dominated reference point laws and
finite coordinate prediction lists yield one actual positive point
core, with all products expressed using its own normalized marginals.
No new divergence or homogeneity premise is imposed after pinning. -/
theorem exists_dominated_cover_tuple_core {Ω ι I : Type*}
    [Fintype Ω] [Fintype ι] [Fintype I]
    {S T : Type u} [DecidableEq S] [DecidableEq T]
    {V : I → Type u} [∀ i, DecidableEq (V i)] {k : ℕ} (hk : 0 < k)
    (p : ι → Ω → ℝ) (q : Ω → ℝ)
    (hp : ∀ i ω, 0 ≤ p i ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) (hq1 : ∑ ω, q ω = 1)
    (old : ι → Fin k → Ω → S) (new : ι → Fin k → Ω → T)
    (cover : ι → Fin k → S → Finset T)
    (hpredict : ∀ i j ω, new i j ω ∈ cover i j (old i j ω))
    (K L : ι → ℝ) (N : ι → Fin k → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hL : ∀ i, 0 ≤ L i) (hN : ∀ i j, 0 < N i j)
    (hcard : ∀ i j a, ((cover i j a).card : ℝ) ≤ N i j)
    (hdom : ∀ i ω, q ω ≤ L i * p i ω)
    (hprod : ∀ i a, fiberIn (p i) univ (fun ω => fun j => old i j ω) a ≤
      K i * ∏ j, fiberIn (p i) univ (old i j) (a j))
    (F : ∀ i, Ω → V i) (v : ∀ i, V i → ℝ)
    (hv : ∀ i a, 0 ≤ v i a)
    (hv1 : ∀ i (B : Finset (V i)), ∑ a ∈ B, v i a ≤ 1)
    (H : Finset Ω) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : 1 / 2 ≤ setMass q H - δ * (Fintype.card ι * k + Fintype.card I)) :
    ∃ E : Finset Ω, E ⊆ H ∧ 1 / 2 ≤ setMass q E ∧
      (∀ ω, finiteCoreNormalizedLaw q E ω ≤ 2 * q ω) ∧
      (∀ i a, fiberIn (finiteCoreNormalizedLaw q E) univ (fun ω => fun j => new i j ω) a ≤
        ((L i * K i * ∏ j, N i j) / δ ^ k) *
          ∏ j, fiberIn (finiteCoreNormalizedLaw q E) univ (new i j) (a j)) ∧
      (∀ i a, fiberIn q E (F i) a = 0 ∨ δ * v i a ≤ fiberIn q E (F i) a) := by
  let w : ι → Fin k → T → ℝ := fun i j a =>
    finiteCoverPushWeight (univ.image (old i j)) (fiberIn (p i) univ (old i j))
      (cover i j) a / N i j
  let A : ι → ℝ := fun i => L i * K i * ∏ j, N i j
  have hw : ∀ i j a, 0 ≤ w i j a := by
    intro i j a
    exact div_nonneg (finiteCoverPushWeight_nonneg _ _ _
      (fun _ => fiberIn_nonneg (hp i) _ _ _) a) (hN i j).le
  have hw1 : ∀ i j (B : Finset T), ∑ a ∈ B, w i j a ≤ 1 := by
    intro i j B
    exact finiteCoverPushWeight_div_sum_le_one _ _ _
      (fun _ => fiberIn_nonneg (hp i) _ _ _)
      (by rw [sum_fiberIn_univ_image, hp1]) (hN i j) (fun a _ => hcard i j a) B
  have hA : ∀ i, 0 ≤ A i := fun i =>
    mul_nonneg (mul_nonneg (hL i) (hK i)) (prod_nonneg fun j _ => (hN i j).le)
  have hcomp : ∀ i ω, ω ∈ H → 0 < q ω →
      fiberIn q univ (fun ω => fun j => new i j ω) (fun j => new i j ω) ≤
        A i * ∏ j, w i j (new i j ω) := by
    intro i ω _ _
    calc
      _ ≤ L i * fiberIn (p i) univ (fun ω => fun j => new i j ω) (fun j => new i j ω) :=
        finiteCore_fiber_domination (p i) q hq (hdom i) univ _ _
      _ ≤ L i * ((K i * ∏ j, N i j) * ∏ j,
          finiteCoverPushWeight (univ.image (old i j)) (fiberIn (p i) univ (old i j))
            (cover i j) (new i j ω) / N i j) :=
        mul_le_mul_of_nonneg_left (tuple_product_finite_cover_normalized (p i) (hp i)
          (old i) (new i) (cover i) (hpredict i) (hprod i) (N i) (hN i) _) (hL i)
      _ = _ := by dsimp only [A, w]; ring
  obtain ⟨E, hEH, hmass, hproducts, _, hF⟩ := exists_simultaneous_tuple_core
    q hq univ H (subset_univ H) new w hw hw1 F v hv hv1 A hA hδ hcomp
  have hMhalf : 1 / 2 ≤ setMass q E := hbudget.trans hmass
  have hM : 0 < setMass q E := lt_of_lt_of_le (by norm_num) hMhalf
  have hM1 : setMass q E ≤ 1 := by
    calc
      _ ≤ ∑ ω, q ω := sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun ω _ _ => hq ω)
      _ = 1 := hq1
  refine ⟨E, hEH, hMhalf, ?_, ?_, hF⟩
  · intro ω
    have hinv : (setMass q E)⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀' hM).mpr
      linarith only [hMhalf]
    exact (finiteCoreNormalizedLaw_domination q hq E hM ω).trans
      (mul_le_mul_of_nonneg_right hinv (hq ω))
  · intro i a
    exact finiteCoreNormalizedLaw_tuple_product_le hk q hq E hM hM1 (new i)
      (div_nonneg (hA i) (pow_nonneg hδ.le _)) (hproducts i) a

end Submission.Lib.BR3OriginalMiddle
