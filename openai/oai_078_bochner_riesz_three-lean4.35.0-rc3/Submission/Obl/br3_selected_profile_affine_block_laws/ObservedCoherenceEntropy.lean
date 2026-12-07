/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservedCoherenceEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Conditional copies may use an arbitrarily large raw label alphabet.
Only the number of OBSERVED normal prefixes in each near neighborhood
needs to be bounded. -/
theorem conditional_observed_entropy_tendsto_zero_of_copy_agreement
    {I D X : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (D n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (D n)] [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (D n)] [∀ n, DecidableEq (X n)]
    (p : ∀ n, I n → D n → ℝ) (hp : ∀ n i x, 0 ≤ p n i x)
    (hp1 : ∀ n, ∑ i, ∑ x, p n i x = 1)
    (observe : ∀ n, D n → X n)
    (near : ∀ n, D n → D n → Prop) [∀ n, DecidableRel (near n)]
    (C : ℕ) (hC : 1 ≤ C)
    (hdegree : ∀ n x, ((univ.filter (near n x)).image (observe n)).card ≤ C)
    (precision : ℕ → ℝ) (hprec : ∀ n, 0 < precision n)
    (hprec_lim : Tendsto precision atTop atTop) (A : ℝ)
    (halphabet : ∀ n, Real.log (Fintype.card (X n)) ≤ A * precision n)
    (hcopies : Tendsto (fun n => ∑ i, ∑ x, ∑ y,
      if near n x y then p n i x * p n i y / (∑ z, p n i z) else 0)
      atTop (𝓝 1)) :
    Tendsto (fun n => Obs.condEnt (fun q : I n × D n => p n q.1 q.2)
      (fun q => observe n q.2) Prod.fst / precision n) atTop (𝓝 0) := by
  classical
  have hprediction (n : ℕ) :=
    Submission.Lib.BR3PacketPreparation.exists_predictor_of_conditional_copies (p n) (hp n) (near n)
  choose predict hpredict using hprediction
  let bad := fun n (q : I n × D n) => if near n (predict n q.1) q.2 then false else true
  let list := fun n i => (univ.filter (near n (predict n i))).image (observe n)
  have hmass (n : ℕ) :
      (∑ i, ∑ x, if near n (predict n i) x then p n i x else 0) +
        (∑ q : I n × D n, if bad n q then p n q.1 q.2 else 0) = 1 := by
    calc
      _ = ∑ i, ∑ x, p n i x := by
        rw [Fintype.sum_prod_type, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hnear : near n (predict n i) x <;> simp [bad, hnear]
      _ = 1 := hp1 n
  have hbad_nonneg (n : ℕ) : 0 ≤ ∑ q : I n × D n, if bad n q then p n q.1 q.2 else 0 := by
    apply sum_nonneg
    intro q _
    split_ifs
    · exact hp n _ _
    · exact le_rfl
  have hbad_bound (n : ℕ) : (∑ q : I n × D n, if bad n q then p n q.1 q.2 else 0) ≤
      1 - (∑ i, ∑ x, ∑ y, if near n x y then p n i x * p n i y / (∑ z, p n i z) else 0) := by
    linarith [hmass n, hpredict n]
  have hbad : Tendsto (fun n => ∑ q : I n × D n, if bad n q then p n q.1 q.2 else 0)
      atTop (𝓝 0) := by
    apply squeeze_zero hbad_nonneg hbad_bound
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcopies
  apply conditional_entropy_tendsto_zero_of_lists
    (fun n (q : I n × D n) => p n q.1 q.2) (fun n q => hp n q.1 q.2)
    (fun n => by simpa only [Fintype.sum_prod_type] using hp1 n)
    (fun n q => observe n q.2) (fun _ => Prod.fst) bad list C hC
    (fun n i => hdegree n (predict n i)) _ precision hprec hprec_lim A halphabet hbad
  intro n q _ hfalse
  apply mem_image.mpr
  refine ⟨q.2, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  by_contra hnot
  simp [bad, hnot] at hfalse

end Submission.Obl.br3_selected_profile_affine_block_laws
