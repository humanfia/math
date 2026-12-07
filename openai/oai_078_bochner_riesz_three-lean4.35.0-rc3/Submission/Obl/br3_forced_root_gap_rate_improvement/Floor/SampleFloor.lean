/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568 at
c3daf35, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/SampleFloor.lean.
Only the namespace and the module paths were changed.
-/
import Submission.Obl.br3_forced_root_gap_rate_improvement.Floor.SampleConditioning
import Submission.Obl.br3_forced_root_gap_rate_improvement.Floor.SampleRetention

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Floor

open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Obl.br3_packet_preliminary_rate

/-- The fixed factor from credit retention costs arbitrarily little
depth, uniformly before every old credit and error parameter. -/
theorem exists_credit_retention_precision {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
      ∀ k α : ℝ, 4 * ε ^ (k - α) ≤ ε ^ (k - (α + η)) := by
  obtain ⟨ε₀, hε₀, H⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log 4) hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hsmall k α
  have hε1 : ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hcost := (div_lt_iff₀ hell).mp (H ε hε hsmall)
  have hlog : Real.log 4 ≤ Real.log (ε ^ (-η)) := by
    rw [Real.log_rpow hε]
    simp only [one_div, Real.log_inv] at hcost
    linarith
  have hfour : 4 ≤ ε ^ (-η) := (Real.log_le_log_iff
    (by norm_num : (0 : ℝ) < 4) (Real.rpow_pos_of_pos hε _)).mp hlog
  have hpow : ε ^ (k - (α + η)) = ε ^ (-η) * ε ^ (k - α) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hfour (Real.rpow_pos_of_pos hε _).le

/-- High-mass restriction of a nearly saturated FULL sample with incoming
credit. All sample labels and physical maps survive. The retained event
has probability at least 1/4, the deficit grows by at most a fixed factor,
and pointwise conditional credit loses only the fixed multiplier four. -/
theorem exists_high_floor_sample_credit_restriction {γ β δ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδsmall : δ ≤ β / 6) (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K → ∀ (k : ℕ) (D : Fin k → Aperture)
      (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (site : Ω → Fin S.m) (label : Ω → Fin k),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      S.EndpointLaw (FiniteObservations.table p site label) D →
      (K + β * S.t) * S.ℓ - δ * S.t * S.ℓ ≤
        S.scoreNat γ (FiniteObservations.table p site label) D →
      ∀ (P W : Type) [Fintype P] [Fintype W] (key : Ω → P) (fine : Ω → W)
      (u : ℝ), 0 ≤ u →
      (∀ κ w, FiniteObservations.table p key fine κ w ≤
        u * ∑ v, FiniteObservations.table p key fine κ v) →
      ∃ (E : Ω → Prop) (q : Ω → ℝ),
        (1 / 4 : ℝ) ≤ (∑ ω, if E ω then p ω else 0) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω = (if E ω then p ω else 0) / (∑ ω, if E ω then p ω else 0)) ∧
        (∀ ω, 0 < q ω → 0 < p ω ∧
          S.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (site ω)) ∧
        S.EndpointLaw (FiniteObservations.table q site label) D ∧
        (K + β * S.t) * S.ℓ - 12 * δ * S.t * S.ℓ ≤
          S.scoreNat γ (FiniteObservations.table q site label) D ∧
        ∀ κ w, FiniteObservations.table q key fine κ w ≤
          (4 * u) * ∑ v, FiniteObservations.table q key fine κ v := by
  classical
  obtain ⟨ef, hef, Hfloor⟩ := exists_duration_normalized_floor_restriction
    hγ0 hγ1 hG hδ hδsmall B hB le_rfl
  obtain ⟨es, hes, Hsample⟩ := exists_saturated_sample_event_restriction hG hδ B hB
  refine ⟨min ef es, lt_min hef hes, ?_⟩
  intro S hS hε K hK k D Ω _ p site label hp hprob hphysical hsat P W _ _ key fine u hu hcredit
  let A : Ω → Prop := fun ω =>
    S.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (site ω)
  have hfloor := Hfloor S hS (hε.trans_le (min_le_left _ _)) K hK k
    (FiniteObservations.table p site label) D hphysical hsat
  have hA : (1 / 2 : ℝ) ≤ ∑ ω, if A ω then p ω else 0 := by
    have hmass := hfloor.1
    change (1 / 2 : ℝ) ≤ Submission.Lib.BR3PacketScore.tagMass
      (FiniteObservations.table p site label)
      (fun o _ => decide (S.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass o)) true at hmass
    unfold Submission.Lib.BR3PacketScore.tagMass at hmass
    simp only [decide_eq_true_eq] at hmass
    rw [FiniteObservations.table_event] at hmass
    exact hmass
  have hApos : 0 < ∑ ω, if A ω then p ω else 0 := lt_of_lt_of_le (by norm_num) hA
  obtain ⟨good, hret⟩ := exists_sample_retained_credit_event p hp hprob key fine A
    hApos hu (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hcredit
  let E : Ω → Prop := fun ω => A ω ∧ good (key ω)
  let rawE : Ω → ℝ := fun ω => if E ω then p ω else 0
  let (ω : Ω) : Decidable (E ω) := Classical.propDecidable (E ω)
  have hrawE : rawE = (fun ω => if E ω then p ω else 0) := by
    funext ω
    exact congrArg (fun d : Decidable (E ω) => @ite ℝ (E ω) d (p ω) 0)
      (Subsingleton.elim _ _)
  have hE : (1 / 4 : ℝ) ≤ ∑ ω, if E ω then p ω else 0 := by
    have hbound := hret.1
    change (∑ ω, if A ω then p ω else 0) * (1 - 1 / 2) ≤
      ∑ ω, rawE ω at hbound
    rw [hrawE] at hbound
    linarith
  have hEpos : 0 < ∑ ω, if E ω then p ω else 0 := lt_of_lt_of_le (by norm_num) hE
  obtain ⟨q, hq, hqtotal, hqformula, hqphysical, hqscore⟩ :=
    Hsample S hS (hε.trans_le (min_le_right _ _)) K hK k D Ω p site label
      hp hprob hphysical hsat E hE
  have hqfun : q = fun ω => (if E ω then p ω else 0) / (∑ ω, if E ω then p ω else 0) :=
    funext hqformula
  have hretcredit : ∀ κ w, FiniteObservations.table q key fine κ w ≤
      (u / ((∑ ω, if A ω then p ω else 0) * (1 / 2))) *
        ∑ v, FiniteObservations.table q key fine κ v := by
    rw [hqfun]
    have hcreditraw : ∀ κ w,
        FiniteObservations.table (fun ω => rawE ω / ∑ v, rawE v) key fine κ w ≤
          (u / ((∑ ω, if A ω then p ω else 0) * (1 / 2))) *
            ∑ v, FiniteObservations.table (fun ω => rawE ω / ∑ v, rawE v) key fine κ v :=
      hret.2.2.2.2
    rw [hrawE] at hcreditraw
    exact hcreditraw
  have hfactor : u / ((∑ ω, if A ω then p ω else 0) * (1 / 2)) ≤ 4 * u := by
    apply (div_le_iff₀ (mul_pos hApos (by norm_num : (0 : ℝ) < 1 / 2))).mpr
    have h := mul_le_mul_of_nonneg_left hA hu
    nlinarith only [h]
  refine ⟨E, q, hE, hq, hqtotal, hqformula, ?_, hqphysical, hqscore, ?_⟩
  · intro ω hω
    rw [hqformula] at hω
    have hpos := (div_pos_iff_of_pos_right hEpos).mp hω
    split_ifs at hpos with hωE
    · exact ⟨hpos, hωE.1⟩
    · exact (lt_irrefl 0 hpos).elim
  · intro κ w
    exact (hretcredit κ w).trans (mul_le_mul_of_nonneg_right hfactor
      (Finset.sum_nonneg fun v _ => FiniteObservations.table_nonneg hq key fine κ v))

end Submission.Obl.br3_forced_root_gap_rate_improvement.Floor
