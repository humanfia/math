import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.SigmaRepayment
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentSourceBounds
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentCandidateTruncation
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateNonempty

/-!
# The Σ-candidate before-credit data at the native candidates

`nativeCand` is the literal local strip candidate set of a local site: the retained class
`W.retained J`, coarse width `64 (2R'+1) ρt`, truncation radius `(ε^-θ + 2R' + 1) ρ0`, the site's
own query.  From the actual candidate domination (factor 4, the conclusion of
`CurrentWinnerData.candidate_mass_bound`) the candidates are nonempty on the current rows; the
retained sources have nonzero coefficients (`retained_source_ne_zero`); `candidate_native_proximity`
gives the sharp velocity `256 (2R'+1) ρt` and the displacement `256 (2R'+1) ε^-θ ρ0`; the counts
are `localTest_activeRootCap_le`.  Hence `exists_sigma_before_credit_data` and
`sigma_incoming_lower` with `Cv = Rv = 256 (2R'+1)`, `K = 512 (2R'+1)`, `g J = b_J ξ + 2ξ`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

section Native

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

/-- The literal native candidates of a local site. -/
noncomputable def nativeCand (R' θ : ℝ) (shift : Cut.GeometricIndex S r bstar → Fin 16)
    (off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ) (J : Cut.GeometricIndex S r bstar × Fin q)
    (O : Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m) :
    Finset (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n) :=
  LocalStrip.candidates (winningSystem (F.localSystem J.1) (prep J.1) J.2)
    (64 * ((2 * R' + 1) * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρt))
    (shift J.1) (off J.1)
    ((S.ε ^ (-θ) + 2 * R' + 1) * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρ0)
    (W.retained J)
    (LocalStrip.query (winningSystem (F.localSystem J.1) (prep J.1) J.2)
      (64 * ((2 * R' + 1) * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρt))
      (shift J.1) (off J.1) O)

theorem nativeCand_subset {R' θ : ℝ} (shift : Cut.GeometricIndex S r bstar → Fin 16)
    (off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ) (J : Cut.GeometricIndex S r bstar × Fin q)
    (O : Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m) :
    nativeCand W R' θ shift off J O ⊆ W.retained J := by
  unfold nativeCand LocalStrip.candidates
  exact Finset.filter_subset _ _

/-- The native candidates are nonempty on the current rows (actual factor-4 domination). -/
theorem nativeCand_nonempty {R' θ : ℝ} (shift : Cut.GeometricIndex S r bstar → Fin 16)
    (off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ)
    (hdom : ∀ (J : Cut.GeometricIndex S r bstar × Fin q) (hJ : 0 < W.currentProb J) (ω : Ω),
      0 < (W.localLaw J hJ).probability ω →
      (winningSystem (F.localSystem J.1) (prep J.1) J.2).mass ((W.localLaw J hJ).site ω) ≤
        4 * ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).pairing
          ((W.localLaw J hJ).site ω)
          ((winningSystem (F.localSystem J.1) (prep J.1) J.2).superpos
            (nativeCand W R' θ shift off J ((W.localLaw J hJ).site ω))
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).co)‖ ^ 2) :
    ∀ J, 0 < W.currentProb J → ∀ ω, 0 < W.laws J ω →
      (nativeCand W R' θ shift off J (Cut.geometricSite S r bstar J.1 (x.site ω))).Nonempty := by
  intro J hJ ω hω
  have h := ExtendedLaw.candidates_nonempty_of_mass_bound (W.localLaw J hJ)
    (fun ω => (W.localLaw J hJ).site ω) (nativeCand W R' θ shift off J) (hdom J hJ) ω
    (by rw [W.localLaw_probability]; exact hω)
  rwa [W.localLaw_site] at h

/-- The native candidates are close to the observed line: sharp velocity `256 (2R'+1) ρt` and
displacement `512 (2R'+1) ε^-θ (ε^(a + t - r)/2)`, `a = (HP - t)/2 - h - b*`, when `t - r ≤ 2h`. -/
theorem nativeCand_prox (hS : S.InClass B) {R' θ h : ℝ} (hR' : 0 ≤ R') (hθ : 0 ≤ θ)
    (hdur : S.t - r ≤ 2 * h) (ht : 0 ≤ S.t - r)
    (shift : Cut.GeometricIndex S r bstar → Fin 16)
    (off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ) (J : Cut.GeometricIndex S r bstar × Fin q)
    (O : Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).m)
    (i : Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)
    (hi : i ∈ nativeCand W R' θ shift off J O) :
    ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).V i -
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).W O‖ ≤
      256 * (2 * R' + 1) * S.ε ^ ((S.HP - S.t) / 2 - h - bstar + h) ∧
    ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).Y O -
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).X i -
        ((winningSystem (F.localSystem J.1) (prep J.1) J.2).c O - (1 / 2 : ℝ)) •
          (winningSystem (F.localSystem J.1) (prep J.1) J.2).V i‖ ≤
      512 * (2 * R' + 1) * S.ε ^ (-θ) *
        (S.ε ^ ((S.HP - S.t) / 2 - h - bstar + (S.t - r)) / 2) := by
  have hε : 0 < S.ε := hS.1
  have hε1 : S.ε < 1 := hS.2.1
  have hSJ : (winningSystem (F.localSystem J.1) (prep J.1) J.2).InClass B' :=
    winningSystem_inClass (F.valid J.1) (prep J.1) J.2
  have hρ : (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρ0 ≤
      (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρt :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hSJ ht
  have hT : 1 ≤ S.ε ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hw : 64 * ((2 * R' + 1) * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρt) =
      64 * (2 * R' + 1) * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρt := by ring
  unfold nativeCand at hi
  rw [hw] at hi
  obtain ⟨hv, hx⟩ := LocalStrip.candidate_native_proximity hSJ hR' hT hρ (shift J.1) (off J.1) hi
  have hHP : (winningSystem (F.localSystem J.1) (prep J.1) J.2).HP = S.HP - r - 2 * bstar :=
    F.localSystem_HP hS J.1
  have hρt : (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρt =
      S.ε ^ ((S.HP - S.t) / 2 - h - bstar + h) := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow hSJ]
    change S.ε ^ (((winningSystem (F.localSystem J.1) (prep J.1) J.2).HP - (S.t - r)) / 2) = _
    rw [hHP]
    congr 1
    ring
  have hρ0 : (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρ0 ≤
      S.ε ^ ((S.HP - S.t) / 2 - h - bstar + (S.t - r)) := by
    rw [PacketSystem.rho0_eq_eps_rpow hSJ]
    change S.ε ^ ((winningSystem (F.localSystem J.1) (prep J.1) J.2).HP / 2) ≤ _
    rw [hHP]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [← hρt]
    exact hv
  · refine hx.trans ?_
    have hc : 0 ≤ 256 * (2 * R' + 1) * S.ε ^ (-θ) := by positivity
    calc 256 * (2 * R' + 1) * S.ε ^ (-θ) * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ρ0
        ≤ 256 * (2 * R' + 1) * S.ε ^ (-θ) *
          S.ε ^ ((S.HP - S.t) / 2 - h - bstar + (S.t - r)) :=
          mul_le_mul_of_nonneg_left hρ0 hc
      _ = _ := by ring

end Native

/-! ## The native before-credit data and the native incoming information -/

open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
open scoped Submission.Lib.BR3SigmaCandidates

/-- **The native before-credit data on the Σ-candidate law** (any system `S`, apertures `D`) at
the literal native candidates
`nativeCand W R' θ shift off`, numerical tag bound `g J = b_J ξ + 2ξ`.  The only physical support
input is the actual candidate domination `hdom` (the conclusion of `candidate_mass_bound`). -/
theorem exists_native_sigma_before_credit_data_sys
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η R' : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hR' : 0 ≤ R') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B),
      S.ε < min ε₀ 1 →
    ∀ {k : ℕ} {D : Fin k → Aperture}
      {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (x : ExtendedLaw S D Ω) {h s : ℝ},
      (∀ ω, 0 < x.probability ω →
        (S.HP - S.t) / 2 - s ≤ (D (x.label ω)).a) →
    ∀ {r bstar : ℝ}, 0 ≤ h → bstar ≤ (S.HP - S.t) / 2 - h →
      S.t - r ≤ 2 * h → 0 ≤ S.t - r → s ≤ h →
    ∀ {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
      (F : Cut.GeometricCutFamily S B B' r bstar floorPower C' Q E Kenergy H)
      {q : ℕ}
      (prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q)
      (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep) {ξ : ℝ} {nm ng : ℕ},
      0 < ξ →
    ∀ (M : ∀ j : Cut.GeometricIndex S r bstar,
        FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
          (F.localSystem j).co Finset.univ S.ε S.ℓ γ
          ((F.localSystem j).HP / 2) ξ nm ng)
      (tag : (Cut.GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng),
      (∀ j, W.retained j ⊆ (M j.1).whole (tag j)) →
    ∀ (shift : Cut.GeometricIndex S r bstar → Fin 16)
      (off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ) {θ : ℝ}, 0 ≤ θ → θ ≤ η / 8 →
      (∀ (J : Cut.GeometricIndex S r bstar × Fin q) (hJ : 0 < W.currentProb J) (ω : Ω),
        0 < (W.localLaw J hJ).probability ω →
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).mass ((W.localLaw J hJ).site ω) ≤
          4 * ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).pairing
            ((W.localLaw J hJ).site ω)
            ((winningSystem (F.localSystem J.1) (prep J.1) J.2).superpos
              (nativeCand W R' θ shift off J ((W.localLaw J hJ).site ω))
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).co)‖ ^ 2) →
    ∀ (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
        Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (ov ox : Cut.GeometricIndex S r bstar × Fin q → ℤ → E2),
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
        (if z.1 = J then sigmaLaw W (nativeCand W R' θ shift off) z else 0) =
        fiberMass (sigmaLaw W (nativeCand W R' θ shift off)) Sigma.fst J * qlaw J z) ∧
      (∀ J, 0 < fiberMass (sigmaLaw W (nativeCand W R' θ shift off)) Sigma.fst J →
        (data J).NativeCoding (fun z => Cut.geometricSite S r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) ((S.HP - S.t) / 2 - h - bstar) (ov J) (ox J) ∧
        conditional (tableMeasure (qlaw J)) (data J).coarse (sigmaOld R) ≤
          η * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ℓ ∧
        (data J).FaithfulGeometry (qlaw J)
          (fun z => Cut.geometricSite S r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) 0 ((S.HP - S.t) / 2 - h - bstar)) ∧
      (∑ z, sigmaLaw W (nativeCand W R' θ shift off) z *
          apWeight γ 0 ((S.HP - S.t) / 2 - h - bstar)) +
        (conditional (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex S r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (fun z => (z.1, sigmaOld R z)) +
          2 * conditional (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
            (Cut.partitionClock data Sigma.fst)
            (fun z => (z.1, Cut.partitionAtom (fun J : Cut.GeometricIndex S r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop) z)) +
          information (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex S r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (sigmaOld R) (Cut.partitionCell data Sigma.fst)) / Real.log (1 / S.ε) ≤
        (∑ z, sigmaLaw W (nativeCand W R' θ shift off) z * (((tag z.1).2.val : ℝ) * ξ + 2 * ξ)) +
          γ * (S.t - r) + 2 * η := by
  obtain ⟨ε₀, hε₀, hA⟩ := exists_sigma_before_credit_data_sys htransport B' hB' hγ hγ1 hη
    (Cv := 256 * (2 * R' + 1)) (K := 512 * (2 * R' + 1)) (by positivity) (by positivity)
  refine ⟨ε₀, hε₀, ?_⟩
  intro S B hS hsmall k D Ω _ _ _ _ x h s hdepth r bstar hh hbu hdur ht hsh floorPower C' Q E
    Kenergy H F q prep R W ξ nm ng hξ M tag hsub shift off θ hθ0 hθη hdom hpop ov ox
  exact hA hS hsmall x hdepth hh hbu hdur hsh F prep R W (nativeCand W R' θ shift off)
    (nativeCand_nonempty W shift off hdom) hpop (fun J => ((tag J).2.val : ℝ) * ξ + 2 * ξ)
    (fun J U z w b₀ a₀ hb hba ha =>
      W.localTest_activeRootCap_le hS hγ.le hγ1.le hξ M tag hsub J b₀ a₀ hb hba ha U z w)
    hθ0 hθη le_rfl
    (fun J _ ω _ i hi =>
      ⟨W.retained_source_ne_zero M tag hsub J i (nativeCand_subset W shift off J _ hi),
        nativeCand_prox W hS hR' hθ0 hdur ht shift off J _ i hi⟩)
    ov ox

/-- **The native before-credit data on the Σ-candidate law** at the literal native candidates
`nativeCand W R' θ shift off`, numerical tag bound `g J = b_J ξ + 2ξ`.  The only physical support
input is the actual candidate domination `hdom` (the conclusion of `candidate_mass_bound`). -/
theorem exists_native_sigma_before_credit_data
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η R' : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hR' : 0 ≤ R') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {Tst : ScoreTest} {B : ClassBounds} (hT : Tst.Valid B γ),
      Tst.system.ε < min ε₀ 1 →
    ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (x : ExtendedLaw Tst.system Tst.aperture Ω) {h s : ℝ},
      (∀ ω, 0 < x.probability ω →
        (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a) →
    ∀ {r bstar : ℝ}, 0 ≤ h → bstar ≤ (Tst.system.HP - Tst.system.t) / 2 - h →
      Tst.system.t - r ≤ 2 * h → 0 ≤ Tst.system.t - r → s ≤ h →
    ∀ {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
      (F : Cut.GeometricCutFamily Tst.system B B' r bstar floorPower C' Q E Kenergy H)
      {q : ℕ}
      (prep : ∀ j : Cut.GeometricIndex Tst.system r bstar, Fin (F.localSystem j).n → Fin q)
      (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep) {ξ : ℝ} {nm ng : ℕ},
      0 < ξ →
    ∀ (M : ∀ j : Cut.GeometricIndex Tst.system r bstar,
        FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
          (F.localSystem j).co Finset.univ Tst.system.ε Tst.system.ℓ γ
          ((F.localSystem j).HP / 2) ξ nm ng)
      (tag : (Cut.GeometricIndex Tst.system r bstar × Fin q) → Fin nm × Fin ng),
      (∀ j, W.retained j ⊆ (M j.1).whole (tag j)) →
    ∀ (shift : Cut.GeometricIndex Tst.system r bstar → Fin 16)
      (off : Cut.GeometricIndex Tst.system r bstar → Fin 4 → ℝ) {θ : ℝ}, 0 ≤ θ → θ ≤ η / 8 →
      (∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q) (hJ : 0 < W.currentProb J) (ω : Ω),
        0 < (W.localLaw J hJ).probability ω →
        (winningSystem (F.localSystem J.1) (prep J.1) J.2).mass ((W.localLaw J hJ).site ω) ≤
          4 * ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).pairing
            ((W.localLaw J hJ).site ω)
            ((winningSystem (F.localSystem J.1) (prep J.1) J.2).superpos
              (nativeCand W R' θ shift off J ((W.localLaw J hJ).site ω))
              (winningSystem (F.localSystem J.1) (prep J.1) J.2).co)‖ ^ 2) →
    ∀ (hpop : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
        Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
      (ov ox : Cut.GeometricIndex Tst.system r bstar × Fin q → ℤ → E2),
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
        (if z.1 = J then sigmaLaw W (nativeCand W R' θ shift off) z else 0) =
        fiberMass (sigmaLaw W (nativeCand W R' θ shift off)) Sigma.fst J * qlaw J z) ∧
      (∀ J, 0 < fiberMass (sigmaLaw W (nativeCand W R' θ shift off)) Sigma.fst J →
        (data J).NativeCoding (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) ((Tst.system.HP - Tst.system.t) / 2 - h - bstar) (ov J) (ox J) ∧
        conditional (tableMeasure (qlaw J)) (data J).coarse (sigmaOld R) ≤
          η * (winningSystem (F.localSystem J.1) (prep J.1) J.2).ℓ ∧
        (data J).FaithfulGeometry (qlaw J)
          (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
          (sigmaAtom hpop J) 0 ((Tst.system.HP - Tst.system.t) / 2 - h - bstar)) ∧
      (∑ z, sigmaLaw W (nativeCand W R' θ shift off) z *
          apWeight γ 0 ((Tst.system.HP - Tst.system.t) / 2 - h - bstar)) +
        (conditional (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (fun z => (z.1, sigmaOld R z)) +
          2 * conditional (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
            (Cut.partitionClock data Sigma.fst)
            (fun z => (z.1, Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop) z)) +
          information (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
            (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
              winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
            (sigmaOld R) (Cut.partitionCell data Sigma.fst)) / Real.log (1 / Tst.system.ε) ≤
        (∑ z, sigmaLaw W (nativeCand W R' θ shift off) z * (((tag z.1).2.val : ℝ) * ξ + 2 * ξ)) +
          γ * (Tst.system.t - r) + 2 * η := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_native_sigma_before_credit_data_sys htransport B' hB' hγ hγ1 hη hR'
  exact ⟨ε₀, hε₀, fun hT hsmall => H hT.1 hsmall⟩

/-- The precision of the native before-credit data (chosen once, before every system). -/
noncomputable def nativeSigmaPrecision
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η R' : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hR' : 0 ≤ R') : ℝ :=
  Classical.choose (exists_native_sigma_before_credit_data_sys htransport B' hB' hγ hγ1 hη hR')

theorem nativeSigmaPrecision_pos
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η R' : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hR' : 0 ≤ R') :
    0 < nativeSigmaPrecision htransport B' hB' hγ hγ1 hη hR' :=
  (Classical.choose_spec
    (exists_native_sigma_before_credit_data_sys htransport B' hB' hγ hγ1 hη hR')).1

/-- **The native incoming information on the Σ-candidate law**: `sigma_incoming_lower` at the
literal native candidates, `Rv = 256 (2R'+1)`, `K = 512 (2R'+1)`, for any data with the native
coding (e.g. that of `exists_native_sigma_before_credit_data`). -/
theorem native_sigma_incoming_lower {Tst : ScoreTest} {B : ClassBounds} {γ : ℝ}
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
    (hbu : bstar ≤ (Tst.system.HP - Tst.system.t) / 2 - h) (hdur : Tst.system.t - r ≤ 2 * h)
    {B' : ClassBounds} {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (F : Cut.GeometricCutFamily Tst.system B B' r bstar floorPower C' Q E Kenergy H)
    {q : ℕ} (hq : 0 < q)
    (prep : ∀ j : Cut.GeometricIndex Tst.system r bstar, Fin (F.localSystem j).n → Fin q)
    (R : F.CurrentRefinement x) (W : F.CurrentWinnerData x R prep) {ξ : ℝ} {nm ng : ℕ}
    (M : ∀ j : Cut.GeometricIndex Tst.system r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ Tst.system.ε Tst.system.ℓ γ
        ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (Cut.GeometricIndex Tst.system r bstar × Fin q) → Fin nm × Fin ng)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    {R' θ : ℝ} (hR' : 0 ≤ R') (hθ0 : 0 ≤ θ)
    (shift : Cut.GeometricIndex Tst.system r bstar → Fin 16)
    (off : Cut.GeometricIndex Tst.system r bstar → Fin 4 → ℝ)
    (hdom : ∀ (J : Cut.GeometricIndex Tst.system r bstar × Fin q) (hJ : 0 < W.currentProb J)
      (ω : Ω), 0 < (W.localLaw J hJ).probability ω →
      (winningSystem (F.localSystem J.1) (prep J.1) J.2).mass ((W.localLaw J hJ).site ω) ≤
        4 * ‖(winningSystem (F.localSystem J.1) (prep J.1) J.2).pairing
          ((W.localLaw J hJ).site ω)
          ((winningSystem (F.localSystem J.1) (prep J.1) J.2).superpos
            (nativeCand W R' θ shift off J ((W.localLaw J hJ).site ω))
            (winningSystem (F.localSystem J.1) (prep J.1) J.2).co)‖ ^ 2)
    (hpop : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
      Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (data : ∀ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
      PacketSystem.LineTransportData (winningSystem (F.localSystem J.1) (prep J.1) J.2)
        (Σ J : Cut.GeometricIndex Tst.system r bstar × Fin q,
          Ω × Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n))
    (ov ox : Cut.GeometricIndex Tst.system r bstar × Fin q → ℤ → E2)
    (hcode : ∀ J, 0 < fiberMass (sigmaLaw W (nativeCand W R' θ shift off)) Sigma.fst J →
      (data J).NativeCoding (fun z => Cut.geometricSite Tst.system r bstar J.1 (x.site z.2.1))
        (sigmaAtom hpop J) ((Tst.system.HP - Tst.system.t) / 2 - h - bstar) (ov J) (ox J))
    (hs0 : 0 ≤ s)
    {τ κ ν : ℝ} (hNt : (Ntag : ℝ) ≤ Tst.system.ε ^ (-τ)) (hqε : (q : ℝ) ≤ Tst.system.ε ^ (-κ))
    (hconst : incomingConst Cs (512 * (2 * R' + 1)) (256 * (2 * R' + 1)) ≤
      ν * Real.log (1 / Tst.system.ε)) :
    (kin - ηin - s - 2 * τ - κ - 12 * θ - ν) * Real.log (1 / Tst.system.ε) ≤
      information (tableMeasure (sigmaLaw W (nativeCand W R' θ shift off)))
        (Cut.partitionAtom (fun J : Cut.GeometricIndex Tst.system r bstar × Fin q =>
          winningSystem (F.localSystem J.1) (prep J.1) J.2) Sigma.fst (sigmaAtom hpop))
        (sigmaOld R) (Cut.partitionCell data Sigma.fst) := by
  have hS := hT.1
  have ht : 0 ≤ Tst.system.t - r := by linarith
  exact sigma_incoming_lower hT x j₀ key keyGeo frame hCs hNtag hframe hgeo hangle htag hpoint
    hdepth hr hrt hb hh hbu F hq prep R W (nativeCand W R' θ shift off)
    (nativeCand_nonempty W shift off hdom) hpop data ov ox hcode hθ0 (by positivity)
    (by positivity) hs0
    (fun J _ ω _ i hi =>
      ⟨W.retained_source_ne_zero M tag hsub J i (nativeCand_subset W shift off J _ hi),
        nativeCand_prox W hS hR' hθ0 hdur ht shift off J _ i hi⟩)
    hNt hqε hconst

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
