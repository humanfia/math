import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Retention

/-!
# Monotonicity of the chain states

A state with credit `k` and tolerance `η` is also a state with any smaller credit and any
larger tolerance: the pointwise bound `ε^(k - η)` and the tag count `C ε^(-η)` only weaken.
A prepared step may therefore produce a numerical credit (a subdivision tag) at least the
required one, at every precision.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Lib.BR3PacketFinite.Information (fiberMass)

theorem HasGeometricCredit.mono {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) {k η k' η' h C : ℝ} (hC : 0 ≤ C) (hk : k' ≤ k) (hη : η ≤ η')
    (hg : HasGeometricCredit T k η h C) : HasGeometricCredit T k' η' h C := by
  obtain ⟨Ω, hΩ, x, j, Key, hKey, key, keyGeo, frame, hphys, hframe, hgeo, hangle, htag,
    hpoint⟩ := hg
  have hε : 0 < T.system.ε := hT.1.1
  have hε1 : T.system.ε ≤ 1 := hT.1.2.1.le
  refine ⟨Ω, hΩ, x, j, Key, hKey, key, keyGeo, frame, hphys, hframe, hgeo, hangle, ?_, ?_⟩
  · intro ω₀
    refine (htag ω₀).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  · intro ω hω
    refine (hpoint ω hω).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
    · exact Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact x.nonneg v
        · exact le_rfl

theorem HasCredit.mono {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) {k η k' η' h C : ℝ} (hC : 0 ≤ C) (hk : k' ≤ k) (hη : η ≤ η')
    (hc : HasCredit T k η h C) : HasCredit T k' η' h C := by
  rcases hc with hk0 | hg
  · exact Or.inl (hk.trans hk0)
  · exact Or.inr (hg.mono hT hC hk hη)

theorem Attainable.mono {γ β α κ h t η k η' k' : ℝ} (hA : Attainable γ β α κ h t η k)
    (hη : η ≤ η') (hk : k' ≤ k) : Attainable γ β α κ h t η' k' := by
  obtain ⟨B, hB, C, hC, hfam⟩ := hA
  refine ⟨B, hB, C, hC, ?_⟩
  intro ε₀ hε₀
  obtain ⟨T, hT, hε, ht, hcan, hdef, hgap, hcredit⟩ := hfam ε₀ hε₀
  exact ⟨T, hT, hε, ht, hcan, hdef.trans hη, hgap,
    hcredit.mono hT (by linarith) hk hη⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
