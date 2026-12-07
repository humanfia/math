import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.IncomingGeometric
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw
import Submission.Lib.BR3SigmaCandidates

/-!
# The global Σ-candidate law and its before-credit data

On the current law `x` with winners `W`, every localizer `J = (geo, aux)` (positive or not)
carries the uniform law of its literal local candidates `cand J (site)` over the actual current
row `W.laws J` (zero rows on localizers without current mass).  Their mixture with weights
`W.currentProb J` is one probability law `sigmaLaw W cand` on `Σ J, Ω × Fin n_J` whose old
marginal is exactly `x.probability` (accepted `BR3SigmaCandidates`).  The atom maps are completed
off their own localizer by a fixed root (`sigmaAtom`), the common old observation is the covered
parent label `R.equivalence geo (R.label geo ω)` (`sigmaOld`).

`exists_sigma_before_credit` runs the parent's `exists_partition_line_repayment_data` on this law
(local systems `winningSystem (F.localSystem geo) (prep geo) aux`, depths `b = 0`,
`a = (HP - t)/2 - h - b*`) and `incoming_information_geometric_parent` on the SAME law, so both
statements concern one and the same information `I(partitionAtom; sigmaOld | partitionCell)`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3SigmaCandidates

section SigmaLaw

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  (cand : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
    Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
      Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))

/-- The candidate row of a localizer: uniform over the literal candidates of the local site,
on the actual current row; zero on localizers without current mass. -/
noncomputable def candRow (J : Cut.GeometricIndex S r bstar × Fin q)
    (z : Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) : ℝ := by
  classical
  exact if 0 < W.currentProb J then
    Submission.Lib.BR3PacketCredit.uniformCandidateLaw (W.laws J)
      (fun ω => Cut.geometricSite S r bstar J.1 (x.site ω)) (cand J) z.1 z.2
  else 0

/-- The row of the joint `(Ω, J)` law used by the mixture. -/
noncomputable def candRowMass (J : Cut.GeometricIndex S r bstar × Fin q) (ω : Ω) : ℝ := by
  classical
  exact if 0 < W.currentProb J then W.laws J ω else 0

/-- **The global Σ-candidate law.** -/
noncomputable def sigmaLaw (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
    Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) : ℝ :=
  sigmaMixture W.currentProb (candRow W cand) z

/-- The covered parent label of a sample, in the common old alphabet. -/
noncomputable def sigmaOld (R : F.CurrentRefinement x)
    (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :
    Fin k × (Fin 4 × (Bool × Bool)) :=
  R.equivalence z.1.1 (R.label z.1.1 z.2.1)

/-- The atom of a sample in the local system of localizer `J` (a fixed root off `J`). -/
noncomputable def sigmaAtom
    (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
      Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (J : Cut.GeometricIndex S r bstar × Fin q)
    (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :
    Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n := by
  classical
  exact if h : z.1 = J then h ▸ z.2.2 else Classical.choice (hpop J)

theorem sigmaAtom_self
    (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
      Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :
    sigmaAtom hpop z.1 z = z.2.2 := by
  unfold sigmaAtom
  simp

theorem candRow_nonneg (J : Cut.GeometricIndex S r bstar × Fin q)
    (z : Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :
    0 ≤ candRow W cand J z := by
  classical
  unfold candRow Submission.Lib.BR3PacketCredit.uniformCandidateLaw
  split_ifs
  · exact div_nonneg (W.nonneg J z.1) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact le_rfl

theorem candRow_sum
    (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
      (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty)
    (J : Cut.GeometricIndex S r bstar × Fin q) (ω : Ω) :
    ∑ t, candRow W cand J (ω, t) = candRowMass W J ω := by
  classical
  unfold candRow candRowMass
  by_cases hJ : 0 < W.currentProb J
  · simp only [if_pos hJ]
    exact (Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec (W.laws J)
      (fun ω => Cut.geometricSite S r bstar J.1 (x.site ω)) (cand J) (W.nonneg J) (W.total J)
      (hne J hJ)).2.1 ω
  · simp only [if_neg hJ, Finset.sum_const_zero]

/-- The joint `(Ω, J)` row (in the classical form of the accepted Σ-candidate library). -/
theorem candRowMass_joint (ω : Ω) (J : Cut.GeometricIndex S r bstar × Fin q) :
    @ite ℝ (F.jointWinnerTag x W.win ω = J) (Classical.propDecidable _) (x.probability ω) 0 =
      W.currentProb J * candRowMass W J ω := by
  classical
  unfold candRowMass
  by_cases hJ : 0 < W.currentProb J
  · simp only [if_pos hJ]
    have hj := W.joint ω J
    by_cases ht : F.jointWinnerTag x W.win ω = J
    · rw [if_pos ht] at hj ⊢
      exact hj
    · rw [if_neg ht] at hj ⊢
      exact hj
  · simp only [if_neg hJ, mul_zero]
    by_cases ht : F.jointWinnerTag x W.win ω = J
    · rw [if_pos ht]
      have hle : x.probability ω ≤ W.currentProb J := by
        unfold Cut.GeometricCutFamily.CurrentWinnerData.currentProb fiberMass
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun v _ => ?_) (Finset.mem_univ ω))
        · rw [if_pos ht]
        · split_ifs <;> simp [x.nonneg v]
      have h0 : W.currentProb J = 0 := le_antisymm (not_lt.mp hJ)
        (Finset.sum_nonneg fun v _ => by split_ifs <;> simp [x.nonneg v])
      linarith [x.nonneg ω]
    · rw [if_neg ht]

theorem sigmaLaw_nonneg (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
    Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :
    0 ≤ sigmaLaw W cand z :=
  sigmaMixture_nonneg (fun J => Finset.sum_nonneg fun v _ => by
      split_ifs <;> simp [x.nonneg v])
    (fun J z => candRow_nonneg W cand J z) z

theorem sigmaLaw_total
    (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
      (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty) :
    ∑ z, sigmaLaw W cand z = 1 :=
  sigmaCandidate_total x.probability (F.jointWinnerTag x W.win) W.currentProb
    (candRowMass W) (candRow W cand) (candRowMass_joint W) (candRow_sum W cand hne) x.total

/-- The old marginal of the Σ-candidate law is exactly the current law. -/
theorem sigmaLaw_marginal
    (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
      (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty) (ω : Ω) :
    x.probability ω = ∑ z ∈ Finset.univ.filter (fun z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n => z.2.1 = ω),
      sigmaLaw W cand z := by
  have h := sigmaCandidate_fiberMass_old x.probability (F.jointWinnerTag x W.win) W.currentProb
    (candRowMass W) (candRow W cand) (candRowMass_joint W) (candRow_sum W cand hne) id ω
  have e1 : fiberMass (sigmaMixture W.currentProb (candRow W cand))
      (fun z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n => id z.2.1) ω =
      ∑ z ∈ Finset.univ.filter (fun z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n => z.2.1 = ω),
        sigmaLaw W cand z := by
    unfold fiberMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z.2.1 = ω
    · simp [hz, sigmaLaw]
    · simp [hz]
  have e2 : fiberMass x.probability id ω = x.probability ω := by
    unfold fiberMass
    rw [Finset.sum_eq_single ω]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  rw [← e1, h, e2]

/-- Positive samples of the Σ-candidate law: an occupied current localizer, its actual current
row, and a literal candidate of the local site. -/
theorem sigmaLaw_support
    (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
      (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty)
    (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)
    (hz : 0 < sigmaLaw W cand z) :
    0 < x.probability z.2.1 ∧ F.jointWinnerTag x W.win z.2.1 = z.1 ∧
      0 < W.currentProb z.1 ∧ 0 < W.laws z.1 z.2.1 ∧
      z.2.2 ∈ cand z.1 (Cut.geometricSite S r bstar z.1.1 (x.site z.2.1)) := by
  classical
  have hπ : ∀ J, 0 ≤ W.currentProb J := fun J => Finset.sum_nonneg fun v _ => by
    split_ifs <;> simp [x.nonneg v]
  obtain ⟨hp, htag, hpc⟩ := sigmaCandidate_support x.probability (F.jointWinnerTag x W.win)
    W.currentProb (candRowMass W) (candRow W cand) (candRowMass_joint W)
    (candRow_sum W cand hne) hπ (fun J z => candRow_nonneg W cand J z) z hz
  have hJ : 0 < W.currentProb z.1 := by
    by_contra hJ
    unfold candRow at hpc
    simp only [if_neg hJ] at hpc
    exact lt_irrefl 0 hpc
  unfold candRow at hpc
  simp only [if_pos hJ] at hpc
  unfold Submission.Lib.BR3PacketCredit.uniformCandidateLaw at hpc
  split_ifs at hpc with hmem
  · refine ⟨hp, htag, hJ, ?_, hmem⟩
    rcases (W.nonneg z.1 z.2.1).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_div] at hpc
      exact (lt_irrefl 0 hpc).elim
  · exact (lt_irrefl 0 hpc).elim

end SigmaLaw

/-! ## The before-credit data and the incoming information on the Σ-candidate law -/

open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
open scoped Submission.Lib.BR3SigmaCandidates

/-- **The native before-credit data on the Σ-candidate law** (any system `S`, apertures `D`).  After one precision choice `ε₀`
(that of `exists_partition_line_repayment_data` for the local class `B'`), on every current law `x`
with a geometric cut of duration `t - r ≤ 2h`, current winners `W` and literal candidate sets
`cand` (nonempty on the current rows, nonzero coefficients, sharp velocity `Rv ε^(a+h)` and line
displacement `K ε^-θ ε^(a+t-r)/2`, `a = (HP-t)/2 - h - b*`), the Σ-candidate law
`sigmaLaw W cand` carries the parent's literal line transport data with its before-credit bound.
No incoming geometry is used (first step, credit `≤ 0`). -/
theorem exists_sigma_before_credit_data_sys
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η Cv K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B),
      S.ε < min ε₀ 1 →
    ∀ {k : ℕ} {D : Fin k → Aperture}
      {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (x : ExtendedLaw S D Ω) {h s : ℝ},
      (∀ ω, 0 < x.probability ω →
        (S.HP - S.t) / 2 - s ≤ (D (x.label ω)).a) →
    ∀ {r bstar : ℝ}, 0 ≤ h → bstar ≤ (S.HP - S.t) / 2 - h →
      S.t - r ≤ 2 * h → s ≤ h →
    ∀ {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
      (F : Cut.GeometricCutFamily S B B' r bstar floorPower C' Q E Kenergy H)
      {q : ℕ}
      (prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q)
      (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep)
      (cand : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
        Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
          Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        (cand J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty)
      (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
        Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (g : Cut.GeometricIndex S r bstar × Fin q → ℝ),
      (∀ (J : Cut.GeometricIndex S r bstar × Fin q) (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
        (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ (winningSystem (F.localSystem J.1) (prep J.1) J.2).HP / 2 →
        ((PacketSystem.activeRootCap (winningSystem (F.localSystem J.1) (prep J.1) J.2) U z w b₀ a₀).card :
            ℝ) ≤
          (1 / (winningSystem (F.localSystem J.1) (prep J.1) J.2).ε) ^
            (g J - apWeight γ b₀ a₀)) →
    ∀ {θ Rv : ℝ}, 0 ≤ θ → θ ≤ η / 8 → Rv ≤ Cv →
      (∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        ∀ i ∈ cand J (Cut.geometricSite S r bstar J.1 (x.site ω)),
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).co i ≠ 0 ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V i -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).W
              (Cut.geometricSite S r bstar J.1 (x.site ω))‖ ≤
            Rv * S.ε ^ ((S.HP - S.t) / 2 - h - bstar + h) ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y
              (Cut.geometricSite S r bstar J.1 (x.site ω)) -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).X i -
            ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c
              (Cut.geometricSite S r bstar J.1 (x.site ω)) - (1 / 2 : ℝ)) •
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).V i‖ ≤
            K * S.ε ^ (-θ) *
              (S.ε ^ ((S.HP - S.t) / 2 - h - bstar +
                (S.t - r)) / 2)) →
    ∀ (ov ox : Cut.GeometricIndex S r bstar × Fin q → ℤ → E2),
    ∃ (qlaw : Cut.GeometricIndex S r bstar × Fin q →
        (Σ J : Cut.GeometricIndex S r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) → ℝ)
      (data : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
        PacketSystem.LineTransportData (winningSystem (F.localSystem J.1) (prep J.1) J.2)
          (Σ J : Cut.GeometricIndex S r bstar × Fin q,
            Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)),
      (∀ J z, 0 ≤ qlaw J z) ∧ (∀ J, ∑ z, qlaw J z = 1) ∧
      (∀ (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)
          (J : Cut.GeometricIndex S r bstar × Fin q),
        (if z.1 = J then sigmaLaw W cand z else 0) =
        fiberMass (sigmaLaw W cand) Sigma.fst J * qlaw J z) ∧
      (∀ J, 0 < fiberMass (sigmaLaw W cand) Sigma.fst J →
        (data J).NativeCoding (fun z => Cut.geometricSite S r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) ((S.HP - S.t) / 2 - h - bstar) (ov J) (ox J) ∧
        conditional (tableMeasure (qlaw J)) (data J).coarse (sigmaOld R) ≤
          η * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ℓ ∧
        (data J).FaithfulGeometry (qlaw J)
          (fun z => Cut.geometricSite S r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) 0 ((S.HP - S.t) / 2 - h - bstar)) ∧
      (∑ z, sigmaLaw W cand z *
          apWeight γ 0 ((S.HP - S.t) / 2 - h - bstar)) +
        (conditional (tableMeasure (sigmaLaw W cand))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex S r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (fun z => (z.1, sigmaOld R z)) +
          2 * conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst)
            (fun z => (z.1, Cut.partitionAtom (fun J : Cut.GeometricIndex S r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop) z)) +
          information (tableMeasure (sigmaLaw W cand))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex S r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (sigmaOld R) (Cut.partitionCell data Sigma.fst)) / Real.log (1 / S.ε) ≤
        (∑ z, sigmaLaw W cand z * g z.1) + γ * (S.t - r) + 2 * η := by
  classical
  obtain ⟨ε₀, hε₀, hfac⟩ :=
    PacketSystem.exists_partition_line_repayment_data htransport B' hB' hγ hγ1 hη hCv hK
  refine ⟨ε₀, hε₀, ?_⟩
  intro S B hS hsmall k D Ω _ _ _ _ x h s hdepth r bstar hh hbu hdur hsh floorPower C' Q E
    Kenergy H F q prep R W cand hne hpop g hcounts θ Rv hθ0 hθη hRvCv hprox ov ox
  have hε : 0 < S.ε := hS.1
  have hε1 : S.ε < 1 := hS.2.1
  -- the local depths `b = 0`, `a = (HP - t)/2 - h - b*`
  have hdepths : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
      0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (S.HP - S.t) / 2 - h - bstar ∧
      (S.HP - S.t) / 2 - h - bstar +
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).t ≤
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).HP / 2 ∧
      0 ≤ θ ∧ θ ≤ η / 8 := by
    intro J
    have hHP : (winningSystem (F.localSystem J.1) (prep J.1) J.2).HP =
        S.HP - r - 2 * bstar := F.localSystem_HP hS J.1
    have ht : (winningSystem (F.localSystem J.1) (prep J.1) J.2).t = S.t - r := rfl
    refine ⟨le_rfl, by linarith, ?_, hθ0, hθη⟩
    rw [hHP, ht]
    linarith
  -- the literal per-sample facts on the Σ-candidate law
  have hsource : ∀ (J : Cut.GeometricIndex S r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      (winningSystem (F.localSystem J.1) (prep J.1) J.2).co (sigmaAtom hpop J z) ≠ 0 := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨-, -, hJ, hlaw, hmem⟩ := sigmaLaw_support W cand hne z hz
    rw [sigmaAtom_self]
    exact (hprox z.1 hJ z.2.1 hlaw z.2.2 hmem).1
  have hcomp : ∀ (J : Cut.GeometricIndex S r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      (winningSystem (F.localSystem J.1) (prep J.1) J.2).Compat
        (Cut.geometricSite S r bstar J.1 (x.site z.2.1))
        (R.aperture J.1 ((R.equivalence J.1).symm (sigmaOld R z))) := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨-, -, hJ, hlaw, -⟩ := sigmaLaw_support W cand hne z hz
    have hsup := (W.localLaw z.1 hJ).support z.2.1
      (by rw [W.localLaw_probability]; exact hlaw)
    rw [W.localLaw_label, W.localLaw_site] at hsup
    unfold sigmaOld
    rw [Equiv.symm_apply_apply]
    exact hsup.2.1
  have hap : ∀ (J : Cut.GeometricIndex S r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      (0 : ℝ) ≤ (R.aperture J.1 ((R.equivalence J.1).symm (sigmaOld R z))).b ∧
      (S.HP - S.t) / 2 - h - bstar ≤
        (R.aperture J.1 ((R.equivalence J.1).symm (sigmaOld R z))).a := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨hp, -, hJ, hlaw, -⟩ := sigmaLaw_support W cand hne z hz
    have hsup := (W.localLaw z.1 hJ).support z.2.1
      (by rw [W.localLaw_probability]; exact hlaw)
    have hshape := W.localLaw_shape z.1 hJ z.2.1
    rw [W.localLaw_label] at hsup hshape
    unfold sigmaOld
    rw [Equiv.symm_apply_apply]
    refine ⟨hsup.1.1, ?_⟩
    rw [hshape.2.1]
    have := hdepth z.2.1 hp
    linarith
  have hnear : ∀ (J : Cut.GeometricIndex S r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V (sigmaAtom hpop J z) -
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).W
          (Cut.geometricSite S r bstar J.1 (x.site z.2.1))‖ ≤
        Rv * S.ε ^ ((S.HP - S.t) / 2 - h - bstar + h) := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨-, -, hJ, hlaw, hmem⟩ := sigmaLaw_support W cand hne z hz
    rw [sigmaAtom_self]
    exact (hprox z.1 hJ z.2.1 hlaw z.2.2 hmem).2.1
  have hmove : ∀ (J : Cut.GeometricIndex S r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex S r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y
          (Cut.geometricSite S r bstar J.1 (x.site z.2.1)) -
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).X (sigmaAtom hpop J z) -
        ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c
          (Cut.geometricSite S r bstar J.1 (x.site z.2.1)) - (1 / 2 : ℝ)) •
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).V (sigmaAtom hpop J z)‖ ≤
        K * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ε ^ (-θ) *
          ((winningSystem (F.localSystem J.1) (prep J.1) J.2).ε ^
            ((S.HP - S.t) / 2 - h - bstar +
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).t) / 2) := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨-, -, hJ, hlaw, hmem⟩ := sigmaLaw_support W cand hne z hz
    rw [sigmaAtom_self]
    exact (hprox z.1 hJ z.2.1 hlaw z.2.2 hmem).2.2
  -- the parent's repayment on the Σ-candidate law
  obtain ⟨qlaw, hq0, hqsum, hqjoint, data, hdata, hbound⟩ := hfac
    (J := Cut.GeometricIndex S r bstar × Fin q)
    (Ω := Σ J : Cut.GeometricIndex S r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)
    (D := Fin k × (Fin 4 × (Bool × Bool)))
    (fun J => winningSystem (F.localSystem J.1) (prep J.1) J.2) S.ε (S.t - r)
    (fun J => winningSystem_inClass (F.valid J.1) (prep J.1) J.2) (fun _ => rfl) (fun _ => rfl)
    hsmall (fun _ => 0) (fun _ => (S.HP - S.t) / 2 - h - bstar) g
    (fun _ => θ) hdepths hcounts
    (sigmaLaw W cand) Sigma.fst
    (fun J z => Cut.geometricSite S r bstar J.1 (x.site z.2.1))
    (sigmaAtom hpop) (sigmaOld R) (fun J d => R.aperture J.1 ((R.equivalence J.1).symm d)) ov ox
    (sigmaLaw_nonneg W cand) (sigmaLaw_total W cand hne) hsource hcomp hap
    (fun J z hz hzJ => (hnear J z hz hzJ).trans (mul_le_mul hRvCv
      (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)) (by positivity) hCv))
    hmove
  refine ⟨qlaw, data, hq0, hqsum, ?_, hdata, le_trans (le_of_eq rfl) hbound⟩
  intro z J
  rw [← hqjoint z J]
  by_cases hzJ : z.1 = J
  · rw [if_pos hzJ, if_pos hzJ]
  · rw [if_neg hzJ, if_neg hzJ]

/-- **The native before-credit data on the Σ-candidate law.**  After one precision choice `ε₀`
(that of `exists_partition_line_repayment_data` for the local class `B'`), on every current law `x`
with a geometric cut of duration `t - r ≤ 2h`, current winners `W` and literal candidate sets
`cand` (nonempty on the current rows, nonzero coefficients, sharp velocity `Rv ε^(a+h)` and line
displacement `K ε^-θ ε^(a+t-r)/2`, `a = (HP-t)/2 - h - b*`), the Σ-candidate law
`sigmaLaw W cand` carries the parent's literal line transport data with its before-credit bound.
No incoming geometry is used (first step, credit `≤ 0`). -/
theorem exists_sigma_before_credit_data
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η Cv K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Tst : ScoreTest} {B : ClassBounds} (hT : Tst.Valid B γ),
      Tst.system.ε < min ε₀ 1 →
    ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (x : ExtendedLaw Tst.system Tst.aperture Ω) {h s : ℝ},
      (∀ ω, 0 < x.probability ω →
        (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a) →
    ∀ {r bstar : ℝ}, 0 ≤ h → bstar ≤ (Tst.system.HP - Tst.system.t) / 2 - h →
      Tst.system.t - r ≤ 2 * h → s ≤ h →
    ∀ {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
      (F : Cut.GeometricCutFamily Tst.system B B' r bstar floorPower C' Q E Kenergy H)
      {q : ℕ}
      (prep : ∀ j : Cut.GeometricIndex Tst.system r bstar, Fin (F.localSystem j).n → Fin q)
      (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep)
      (cand : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
          Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        (cand J (Cut.geometricSite Tst.system r bstar J.1 (x.site ω))).Nonempty)
      (hpop : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (g : Cut.GeometricIndex Tst.system r bstar × Fin q → ℝ),
      (∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q) (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
        (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ (winningSystem (F.localSystem J.1) (prep J.1) J.2).HP / 2 →
        ((PacketSystem.activeRootCap (winningSystem (F.localSystem J.1) (prep J.1) J.2) U z w b₀ a₀).card :
            ℝ) ≤
          (1 / (winningSystem (F.localSystem J.1) (prep J.1) J.2).ε) ^
            (g J - apWeight γ b₀ a₀)) →
    ∀ {θ Rv : ℝ}, 0 ≤ θ → θ ≤ η / 8 → Rv ≤ Cv →
      (∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        ∀ i ∈ cand J (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)),
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).co i ≠ 0 ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V i -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).W
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω))‖ ≤
            Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar + h) ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)) -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).X i -
            ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)) - (1 / 2 : ℝ)) •
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).V i‖ ≤
            K * Tst.system.ε ^ (-θ) *
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar +
                (Tst.system.t - r)) / 2)) →
    ∀ (ov ox : Cut.GeometricIndex Tst.system r bstar × Fin q → ℤ → E2),
    ∃ (qlaw : Cut.GeometricIndex Tst.system r bstar × Fin q →
        (Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) → ℝ)
      (data : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        PacketSystem.LineTransportData (winningSystem (F.localSystem J.1) (prep J.1) J.2)
          (Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
            Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)),
      (∀ J z, 0 ≤ qlaw J z) ∧ (∀ J, ∑ z, qlaw J z = 1) ∧
      (∀ (z : Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)
          (J : Cut.GeometricIndex Tst.system r bstar × Fin q),
        (if z.1 = J then sigmaLaw W cand z else 0) =
        fiberMass (sigmaLaw W cand) Sigma.fst J * qlaw J z) ∧
      (∀ J, 0 < fiberMass (sigmaLaw W cand) Sigma.fst J →
        (data J).NativeCoding (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) ((Tst.system.HP - Tst.system.t) / 2 - h - bstar) (ov J) (ox J) ∧
        conditional (tableMeasure (qlaw J)) (data J).coarse (sigmaOld R) ≤
          η * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ℓ ∧
        (data J).FaithfulGeometry (qlaw J)
          (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) 0 ((Tst.system.HP - Tst.system.t) / 2 - h - bstar)) ∧
      (∑ z, sigmaLaw W cand z *
          apWeight γ 0 ((Tst.system.HP - Tst.system.t) / 2 - h - bstar)) +
        (conditional (tableMeasure (sigmaLaw W cand))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (fun z => (z.1, sigmaOld R z)) +
          2 * conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst)
            (fun z => (z.1, Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop) z)) +
          information (tableMeasure (sigmaLaw W cand))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (sigmaOld R) (Cut.partitionCell data Sigma.fst)) / Real.log (1 / Tst.system.ε) ≤
        (∑ z, sigmaLaw W cand z * g z.1) + γ * (Tst.system.t - r) + 2 * η := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_sigma_before_credit_data_sys htransport B' hB' hγ hγ1 hη hCv hK
  exact ⟨ε₀, hε₀, fun hT hsmall => H hT.1 hsmall⟩

/-- **The incoming information on the Σ-candidate law.**  For ANY line transport data with the
literal native coding on the localizers of positive Σ-mass (e.g. that of
`exists_sigma_before_credit_data`), the chain state's incoming credit bounds the information
`I(partitionAtom; sigmaOld | partitionCell data)` of the Σ-candidate law from below. -/
theorem sigma_incoming_lower {Tst : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : Tst.Valid B γ) {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (x : ExtendedLaw Tst.system Tst.aperture Ω) (j₀ : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {kin ηin h Cs s : ℝ}
    (hCs : 1 ≤ Cs) {Ntag : ℕ} (hNtag : 0 < Ntag) (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey Tst.system Cs Tst.system.t
        ((Tst.system.HP - Tst.system.t) / 2 - h) j₀ (Tst.system.c (x.site ω))
        (Tst.system.W (x.site ω)) (Tst.system.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (Tst.aperture (x.label ω)) / frame (key ω)).im| ≤
        Cs * Tst.system.ε ^ h)
    (htag : ∀ ω₀, ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ Ntag)
    (hpoint : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site ω)), key ω) ≤
        Tst.system.ε ^ (kin - ηin) * fiberMass x.probability key (key ω))
    (hdepth : ∀ ω, 0 < x.probability ω →
      (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a)
    {r bstar : ℝ} (hr : 0 ≤ r) (hrt : r ≤ Tst.system.t) (hb : 0 ≤ bstar) (hh : 0 ≤ h)
    (hbu : bstar ≤ (Tst.system.HP - Tst.system.t) / 2 - h)
    {B' : ClassBounds} {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (F : Cut.GeometricCutFamily Tst.system B B' r bstar floorPower C' Q E Kenergy H)
    {q : ℕ} (hq : 0 < q)
    (prep : ∀ j : Cut.GeometricIndex Tst.system r bstar, Fin (F.localSystem j).n → Fin q)
    (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep)
    (cand : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
      Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
        Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
      (cand J (Cut.geometricSite Tst.system r bstar J.1 (x.site ω))).Nonempty)
    (hpop : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
      Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (data : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
      PacketSystem.LineTransportData (winningSystem (F.localSystem J.1) (prep J.1) J.2)
        (Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (ov ox : Cut.GeometricIndex Tst.system r bstar × Fin q → ℤ → E2)
    (hcode : ∀ J, 0 < fiberMass (sigmaLaw W cand) Sigma.fst J →
      (data J).NativeCoding (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
        (sigmaAtom hpop J) ((Tst.system.HP - Tst.system.t) / 2 - h - bstar) (ov J) (ox J))
    {θ Rv K : ℝ} (hθ0 : 0 ≤ θ) (hRv0 : 0 ≤ Rv) (hK : 0 ≤ K) (hs0 : 0 ≤ s)
    (hprox :
      ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        ∀ i ∈ cand J (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)),
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).co i ≠ 0 ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V i -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).W
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω))‖ ≤
            Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar + h) ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)) -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).X i -
            ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)) - (1 / 2 : ℝ)) •
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).V i‖ ≤
            K * Tst.system.ε ^ (-θ) *
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar +
                (Tst.system.t - r)) / 2))
    {τ κ ν : ℝ} (hNt : (Ntag : ℝ) ≤ Tst.system.ε ^ (-τ)) (hqε : (q : ℝ) ≤ Tst.system.ε ^ (-κ))
    (hconst : incomingConst Cs K Rv ≤ ν * Real.log (1 / Tst.system.ε)) :
    (kin - ηin - s - 2 * τ - κ - 12 * θ - ν) * Real.log (1 / Tst.system.ε) ≤
      information (tableMeasure (sigmaLaw W cand))
        (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
          winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
        (sigmaOld R) (Cut.partitionCell data Sigma.fst) := by
  classical
  have hnear : ∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V (sigmaAtom hpop J z) -
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).W
          (Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))‖ ≤
        Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar + h) := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨-, -, hJ, hlaw, hmem⟩ := sigmaLaw_support W cand hne z hz
    rw [sigmaAtom_self]
    exact (hprox z.1 hJ z.2.1 hlaw z.2.2 hmem).2.1
  have hmove : ∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y
          (Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1)) -
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).X (sigmaAtom hpop J z) -
        ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c
          (Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1)) - (1 / 2 : ℝ)) •
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).V (sigmaAtom hpop J z)‖ ≤
        K * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ε ^ (-θ) *
          ((winningSystem (F.localSystem J.1) (prep J.1) J.2).ε ^
            ((Tst.system.HP - Tst.system.t) / 2 - h - bstar +
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).t) / 2) := by
    intro J z hz hzJ
    subst hzJ
    obtain ⟨-, -, hJ, hlaw, hmem⟩ := sigmaLaw_support W cand hne z hz
    rw [sigmaAtom_self]
    exact (hprox z.1 hJ z.2.1 hlaw z.2.2 hmem).2.2
  have hcode' : ∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q)
      (z : Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n),
      0 < sigmaLaw W cand z → z.1 = J →
      (data J).NativeCoding (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
        (sigmaAtom hpop J) ((Tst.system.HP - Tst.system.t) / 2 - h - bstar) (ov J) (ox J) := by
    intro J z hz hzJ
    have hpos : 0 < fiberMass (sigmaLaw W cand) Sigma.fst J := by
      unfold fiberMass
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun v _ => ?_) (Finset.mem_univ z))
      · rw [if_pos hzJ]
        exact hz
      · split_ifs
        · exact sigmaLaw_nonneg W cand v
        · exact le_rfl
    exact hcode J hpos
  have htagged : ∀ z : Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
      Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n,
      0 < sigmaLaw W cand z → z.1.1 = Cut.geometricTag Tst.system r bstar (x.site z.2.1) := by
    intro z hz
    obtain ⟨-, hjt, -⟩ := sigmaLaw_support W cand hne z hz
    exact (congrArg Prod.fst hjt).symm
  exact incoming_information_geometric_parent hT x j₀ key keyGeo frame hCs hNtag
    hframe hgeo hangle htag hpoint hdepth hr hrt hb hh hbu F hq prep (sigmaLaw W cand)
    (sigmaLaw_nonneg W cand) (fun z => z.2.1) (sigmaLaw_marginal W cand hne) Sigma.fst htagged
    (sigmaAtom hpop) data (fun _ => (Tst.system.HP - Tst.system.t) / 2 - h - bstar)
    (fun _ => θ) ov ox hcode' (fun _ _ _ _ => rfl) hRv0 hK hθ0 hs0 (fun _ _ _ _ => le_rfl)
    hnear hmove hNt hqε hconst (sigmaOld R) Prod.fst (fun z _ => R.parent z.1.1 z.2.1)

/-- **The global Σ-candidate before-credit factory.**  After one precision choice `ε₀` (that of
`exists_partition_line_repayment_data` for the local class `B'`), on every current law `x` of a
chain state with a geometric cut of duration `t - r ≤ 2h`, current winners `W` and literal
candidate sets `cand` (nonempty on the current rows, nonzero coefficients, sharp velocity
`Rv ε^(a+h)` and line displacement `K ε^-θ ε^(a+t-r)/2`, `a = (HP-t)/2 - h - b*`), the
Σ-candidate law `sigmaLaw W cand` carries the parent's literal line transport data with
(1) the before-credit bound of `exists_partition_line_repayment_data` and
(2) the incoming lower bound of `incoming_information_geometric_parent`
on the SAME information `I(partitionAtom; sigmaOld | partitionCell)`. -/
theorem exists_sigma_before_credit
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η Cv K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Tst : ScoreTest} {B : ClassBounds} (hT : Tst.Valid B γ),
      Tst.system.ε < min ε₀ 1 →
    ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (x : ExtendedLaw Tst.system Tst.aperture Ω) (j₀ : Fin 16) {Key : Type} [DecidableEq Key]
      (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {kin ηin h Cs s : ℝ}
      {Ntag : ℕ},
      1 ≤ Cs → 0 < Ntag → (∀ κ, ‖frame κ‖ = 1) →
      (∀ ω, 0 < x.probability ω →
        keyGeo (key ω) = PacketSystem.bufferedKey Tst.system Cs Tst.system.t
          ((Tst.system.HP - Tst.system.t) / 2 - h) j₀ (Tst.system.c (x.site ω))
          (Tst.system.W (x.site ω)) (Tst.system.Y (x.site ω))) →
      (∀ ω, 0 < x.probability ω →
        |(apertureFrame (Tst.aperture (x.label ω)) / frame (key ω)).im| ≤
          Cs * Tst.system.ε ^ h) →
      (∀ ω₀, ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
        keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ Ntag) →
      (∀ ω, 0 < x.probability ω →
        fiberMass x.probability
            (fun v => (normalBin (frame (key v))
                (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
                (Tst.system.W (x.site v)), key v))
            (normalBin (frame (key ω))
                (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
                (Tst.system.W (x.site ω)), key ω) ≤
          Tst.system.ε ^ (kin - ηin) * fiberMass x.probability key (key ω)) →
      (∀ ω, 0 < x.probability ω →
        (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a) →
    ∀ {r bstar : ℝ}, 0 ≤ r → r ≤ Tst.system.t → 0 ≤ bstar → 0 ≤ h →
      bstar ≤ (Tst.system.HP - Tst.system.t) / 2 - h → Tst.system.t - r ≤ 2 * h →
      0 ≤ s → s ≤ h →
    ∀ {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
      (F : Cut.GeometricCutFamily Tst.system B B' r bstar floorPower C' Q E Kenergy H)
      {q : ℕ}, 0 < q →
    ∀ (prep : ∀ j : Cut.GeometricIndex Tst.system r bstar, Fin (F.localSystem j).n → Fin q)
      (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep)
      (cand : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m →
          Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (hne : ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        (cand J (Cut.geometricSite Tst.system r bstar J.1 (x.site ω))).Nonempty)
      (hpop : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (g : Cut.GeometricIndex Tst.system r bstar × Fin q → ℝ),
      (∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q) (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
        (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ (winningSystem (F.localSystem J.1) (prep J.1) J.2).HP / 2 →
        ((PacketSystem.activeRootCap (winningSystem (F.localSystem J.1) (prep J.1) J.2) U z w b₀ a₀).card :
            ℝ) ≤
          (1 / (winningSystem (F.localSystem J.1) (prep J.1) J.2).ε) ^
            (g J - apWeight γ b₀ a₀)) →
    ∀ {θ Rv : ℝ}, 0 ≤ θ → θ ≤ η / 8 → 0 ≤ Rv → Rv ≤ Cv →
      (∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
        ∀ i ∈ cand J (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)),
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).co i ≠ 0 ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V i -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).W
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω))‖ ≤
            Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar + h) ∧
          ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)) -
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).X i -
            ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c
              (Cut.geometricSite Tst.system r bstar J.1 (x.site ω)) - (1 / 2 : ℝ)) •
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).V i‖ ≤
            K * Tst.system.ε ^ (-θ) *
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h - bstar +
                (Tst.system.t - r)) / 2)) →
    ∀ (ov ox : Cut.GeometricIndex Tst.system r bstar × Fin q → ℤ → E2) {τ κ ν : ℝ},
      (Ntag : ℝ) ≤ Tst.system.ε ^ (-τ) → (q : ℝ) ≤ Tst.system.ε ^ (-κ) →
      incomingConst Cs K Rv ≤ ν * Real.log (1 / Tst.system.ε) →
    ∃ (qlaw : Cut.GeometricIndex Tst.system r bstar × Fin q →
        (Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) → ℝ)
      (data : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        PacketSystem.LineTransportData (winningSystem (F.localSystem J.1) (prep J.1) J.2)
          (Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
            Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)),
      (∀ J z, 0 ≤ qlaw J z) ∧ (∀ J, ∑ z, qlaw J z = 1) ∧
      (∀ (z : Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)
          (J : Cut.GeometricIndex Tst.system r bstar × Fin q),
        (if z.1 = J then sigmaLaw W cand z else 0) =
        fiberMass (sigmaLaw W cand) Sigma.fst J * qlaw J z) ∧
      (∀ J, 0 < fiberMass (sigmaLaw W cand) Sigma.fst J →
        (data J).NativeCoding (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) ((Tst.system.HP - Tst.system.t) / 2 - h - bstar) (ov J) (ox J) ∧
        conditional (tableMeasure (qlaw J)) (data J).coarse (sigmaOld R) ≤
          η * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ℓ ∧
        (data J).FaithfulGeometry (qlaw J)
          (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) 0 ((Tst.system.HP - Tst.system.t) / 2 - h - bstar)) ∧
      (∑ z, sigmaLaw W cand z *
          apWeight γ 0 ((Tst.system.HP - Tst.system.t) / 2 - h - bstar)) +
        (conditional (tableMeasure (sigmaLaw W cand))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (fun z => (z.1, sigmaOld R z)) +
          2 * conditional (tableMeasure (sigmaLaw W cand)) (Cut.partitionClock data Sigma.fst)
            (fun z => (z.1, Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop) z)) +
          information (tableMeasure (sigmaLaw W cand))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (sigmaOld R) (Cut.partitionCell data Sigma.fst)) / Real.log (1 / Tst.system.ε) ≤
        (∑ z, sigmaLaw W cand z * g z.1) + γ * (Tst.system.t - r) + 2 * η ∧
      (kin - ηin - s - 2 * τ - κ - 12 * θ - ν) * Real.log (1 / Tst.system.ε) ≤
        information (tableMeasure (sigmaLaw W cand))
          (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
            winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
          (sigmaOld R) (Cut.partitionCell data Sigma.fst) := by
  obtain ⟨ε₀, hε₀, hA⟩ := exists_sigma_before_credit_data htransport B' hB' hγ hγ1 hη hCv hK
  refine ⟨ε₀, hε₀, ?_⟩
  intro Tst B hT hsmall Ω _ _ _ _ x j₀ Key _ key keyGeo frame kin ηin h Cs s Ntag hCs hNtag hframe
    hgeo hangle htag hpoint hdepth r bstar hr hrt hb hh hbu hdur hs0 hsh floorPower C' Q E Kenergy
    H F q hq prep R W cand hne hpop g hcounts θ Rv hθ0 hθη hRv0 hRvCv hprox ov ox τ κ ν hNt hqε
    hconst
  obtain ⟨qlaw, data, hq0, hqsum, hqjoint, hdata, hbound⟩ := hA hT hsmall x hdepth hh hbu hdur hsh
    F prep R W cand hne hpop g hcounts hθ0 hθη hRvCv hprox ov ox
  exact ⟨qlaw, data, hq0, hqsum, hqjoint, hdata, hbound,
    sigma_incoming_lower hT x j₀ key keyGeo frame hCs hNtag hframe hgeo hangle htag hpoint hdepth
      hr hrt hb hh hbu F hq prep R W cand hne hpop data ov ox (fun J hJ => (hdata J hJ).1) hθ0
      hRv0 hK hs0 hprox hNt hqε hconst⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
