import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.CurrentBridge
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.NaturalRadii
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalScores
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.WinnerList

/-!
# The isotropic repayment on the actual current winner data

`current_iso_repayment` instantiates `iso_cut_repayment` on the geometric cut family of an
isotropic cut (`b_* = 0`) with its literal current refinement `R`, current winner data `W`
and greedy classes `M`: the local systems are `F.localSystem`, the local sites are the
geometric sites of the original sites, the local apertures are the refined ones, the
retained classes are `W.retained`, the incoming labels are those of an isotropic
geometric credit state (constant `C_in`) on the same sample, and the saturation input is
derived from `W.score_bound`, the source deficit and the benchmark bound.

All list radii are chosen by `natural_radii` with `T₀ = ε^(-θ)`; the conclusion is

  `k_f + (4β - 2γ) h - 2Δ - (8θ + 2δ + κ + α + (3 log 4 + log L_J + C_nat)/ℓ) ≤ b log 2/ℓ`

with `δ = log 2/ℓ`, `Δ = dfc + err_B + ξ + scoreCost q / ℓ` and the explicit winner-list
count `L_J`.
-/

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem
open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.GeometricCutFamily

/-- The winner-list radii for an incoming constant `C_in`. -/
noncomputable def winnerKt (Cin : ℝ) : ℕ := ⌈2 * Cin + 2⌉₊
noncomputable def winnerNv (Cin : ℝ) : ℕ := ⌈Cin + 1⌉₊
noncomputable def winnerNx (Cin : ℝ) : ℕ := ⌈Cin + (1 / 2 + Cin) * Cin + 1⌉₊

/-- The winner-list count. -/
noncomputable def winnerCount (Cin : ℝ) (q : ℕ) : ℕ :=
  (2 * winnerKt Cin + 1) * ((2 * winnerNv Cin + 1) ^ 2 * (2 * winnerNx Cin + 1) ^ 2) * q

set_option maxHeartbeats 4000000 in
/-- **Isotropic repayment on the actual current winner data.** -/
theorem current_iso_repayment (hH : MovingCoherence)
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B B' : ClassBounds) (hB' : B'.Valid) (R' : ℝ) (hR' : B'.R ≤ R') (hR'0 : 0 ≤ R')
    (ktail : ℕ) (γ κ Khor τ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hκ : 0 < κ) (hτ : 0 < τ)
    (hτK : τ ≤ Khor) :
    ∃ Cco Htail e0 : ℝ, 1 ≤ Cco ∧ 0 ≤ Htail ∧ 0 < e0 ∧
    ∀ (S : PacketSystem) {k : ℕ} (D : Fin k → Aperture) (Ω : Type) [Fintype Ω]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (x : ExtendedLaw S D Ω) (r h : ℝ)
      {floorPower C Q E Kenergy : ℝ} {Hf : ℕ → ℝ}
      (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy Hf)
      (R : F.CurrentRefinement x) {q : ℕ}
      (prep : ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin q)
      (W : F.CurrentWinnerData x R prep) {ξ : ℝ} {nm ng : ℕ}
      (M : ∀ j : GeometricIndex S r 0,
        FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
          (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
      (tag : (GeometricIndex S r 0 × Fin q) → Fin nm × Fin ng)
      (P Wt : Type) [Fintype P] [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P]
      [Fintype Wt] [DecidableEq Wt] [MeasurableSpace Wt] [MeasurableSingletonClass Wt]
      (coarse : Ω → P) (fine : Ω → Wt) (index : Wt → Fin 2 → ℤ) (anchor : P → ℝ)
      (vc xc : P → E2)
      (U : GeometricIndex S r 0 → E2 →ₗᵢ[ℝ] E2) (jj : GeometricIndex S r 0 → Fin 16)
      (off : GeometricIndex S r 0 → Fin 4 → ℝ) (offv : GeometricIndex S r 0 → Fin 2 → ℝ)
      (lev : GeometricIndex S r 0 × Fin q → ℕ) (b : ℕ) (θ Cin kf α K β dfc errB : ℝ),
      -- the cut
      S.InClass B → 0 ≤ r → S.t = r + 2 * h → 0 < h → 0 < q → 0 < ξ →
      (∀ g, 2 ≤ (F.localSystem g).lam) →
      (∀ g i v, (F.localSystem g).η i v ≠ 0 → ‖v‖ ≤ 4) →
      S.ε < min e0 1 → τ ≤ 2 * h + Real.log 2 / S.ℓ →
      (S.HP - S.t) / 2 + h + Real.log 2 / S.ℓ ≤ Khor → h ≤ (S.HP - S.t) / 2 →
      0 < θ → θ ≤ h → 2 ≤ S.ε ^ (-θ) → 0 ≤ Cin →
      -- the sample: exact isotropic endpoint, buffered sites, retained classes, floor
      (∀ ω, 0 < x.probability ω → (D (x.label ω)).b = (S.HP - S.t) / 2 ∧
        (D (x.label ω)).a = (S.HP - S.t) / 2) →
      (∀ ω, 0 < x.probability ω →
        Buffered (F.localSystem (geometricTag S r 0 (x.site ω)))
          (cutWidth R' (F.localSystem (geometricTag S r 0 (x.site ω))))
          (jj (geometricTag S r 0 (x.site ω))) (off (geometricTag S r 0 (x.site ω)))
          (geometricSite S r 0 (geometricTag S r 0 (x.site ω)) (x.site ω))) →
      (∀ j, 0 < W.currentProb j → W.retained j =
        cutClass R' (F.localSystem j.1) (U j.1) (jj j.1) (off j.1) (offv j.1)
          ((M j.1).whole (tag j)) (lev j) b) →
      (∀ ω, 0 < x.probability ω → 2 * (Htail * (S.ε ^ (-θ)) ^ (-((ktail : ℝ) + 1)) *
          Real.sqrt (∑ i, ‖(F.localSystem (F.jointWinnerTag x W.win ω).1).co i‖ ^ 2)) ≤
        ‖(F.localSystem (F.jointWinnerTag x W.win ω).1).pairing
          (geometricSite S r 0 (F.jointWinnerTag x W.win ω).1 (x.site ω))
          ((F.localSystem (F.jointWinnerTag x W.win ω).1).superpos
            (W.retained (F.jointWinnerTag x W.win ω))
            (F.localSystem (F.jointWinnerTag x W.win ω).1).co)‖) →
      -- incoming isotropic geometric credit
      Function.Injective index →
      (∀ ω, 0 < x.probability ω → ∀ j, index (fine ω) j =
        ⌊S.W (x.site ω) j / S.ε ^ ((S.HP - S.t) / 2)⌋) →
      (∀ ω, 0 < x.probability ω →
        |anchor (coarse ω) - S.c (x.site ω)| ≤ Cin * S.ε ^ S.t ∧
        ‖S.W (x.site ω) - vc (coarse ω)‖ ≤ Cin * S.ε ^ ((S.HP - S.t) / 2 - h) ∧
        ‖S.Y (x.site ω) + (anchor (coarse ω) - S.c (x.site ω)) • S.W (x.site ω) -
          xc (coarse ω)‖ ≤ Cin * S.ε ^ ((S.HP - S.t) / 2 + S.t - h)) →
      (∀ ω, 0 < x.probability ω →
        Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability
            (fun v => (fine v, coarse v)) (fine ω, coarse ω) ≤
          S.ε ^ (kf - α) *
            Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability coarse
              (coarse ω)) →
      -- the saturation input
      (K + β * S.t - dfc) * S.ℓ ≤ x.score γ →
      entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ +
        (∑ j, W.currentProb j * (Real.log (W.retained j).card +
          (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1))) / S.ℓ +
        (1 / 2 : ℝ) * ∑ j, W.currentProb j * (((tag j).2 : ℝ) * ξ) ≤ K + β * r + errB →
      kf + (4 * β - 2 * γ) * h - 2 * (dfc + errB + ξ + CurrentWinnerData.scoreCost q / S.ℓ) -
          (8 * θ + 2 * (Real.log 2 / S.ℓ) + κ + α +
            (3 * Real.log (4 * 1) + Real.log (winnerCount Cin q : ℝ) +
              natConst R' Cin B'.J Cco γ) / S.ℓ) ≤
        (b : ℝ) * Real.log 2 / S.ℓ := by
  classical
  obtain ⟨Cco, Htail, e0, hCco, hHtail, he0, hrep⟩ :=
    iso_cut_repayment hH htransport B' hB' R' hR' hR'0 ktail γ κ Khor τ hγ hγ1 hκ hτ hτK
  refine ⟨Cco, Htail, e0, hCco, hHtail, he0, ?_⟩
  intro S k D Ω _ _ _ x r h floorPower C Q E Kenergy Hf F R q prep W ξ nm ng M tag P Wt
    _ _ _ _ _ _ _ _ coarse fine index anchor vc xc U jj off offv lev b θ Cin kf α K β dfc errB
    hS hr hth hh hq hξ hlam h4 hεsmall hτ' hK' hu hθ hθh hT₀ hCin hisoD hbuf hret hfloor
    hinj hbin hgeom hcredit hsatS hbench
  -- scales
  have hε0 : 0 < S.ε := hS.1
  have hε1 : S.ε < 1 := hS.2.1
  have hℓ : 0 < S.ℓ := by
    show 0 < Real.log (1 / S.ε)
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
  set u := (S.HP - S.t) / 2 with hudef
  have hlocS : ∀ g, (F.localSystem g).InClass B' := F.valid
  have hendg : ∀ g, endDepth (F.localSystem g) = u := fun g => localSystem_endDepth F hS g
  have htg : ∀ g, (F.localSystem g).t = 2 * h := fun g => by
    rw [localSystem_t]; linarith
  have hHPg : ∀ g g', (F.localSystem g).HP = (F.localSystem g').HP := fun g g' => by
    rw [F.localSystem_HP hS, F.localSystem_HP hS]
  have hℓg : ∀ g, (F.localSystem g).ℓ = S.ℓ := fun g => rfl
  have hptg : ∀ g, ptDuration (F.localSystem g) = 2 * h + Real.log 2 / S.ℓ := fun g => by
    unfold ptDuration; rw [htg, hℓg]
  -- natural radii
  obtain ⟨Nq, Kb, Nv, Nx, Nv', Nx', NX, hNq, hKb, hNv, hNx, hNv', hNx', hNX,
      bq, bx, bx', bkb, bv, bv', bX⟩ :=
    natural_radii B' F.localSystem hlocS (ε := S.ε) (h := h) (u := u) (s := S.ε ^ r)
      (R' := R') (Cin := Cin) (θ := θ) (fun g => rfl) htg hendg
      (Real.rpow_pos_of_pos hε0 r) hR'0 hCin hθ.le hh.le hε0 hε1
  -- the sample's labels
  set J := F.jointWinnerTag x W.win with hJdef
  have hJpos : ∀ ω, 0 < x.probability ω → 0 < W.currentProb (J ω) := fun ω hω =>
    fiber_mass_pos x.probability x.nonneg J ω hω
  have hrt : r ≤ S.t := by linarith
  -- exact isotropic local apertures
  have hcompat : ∀ ω, 0 < x.probability ω →
      (F.localSystem (J ω).1).Compat (geometricSite S r 0 (J ω).1 (x.site ω))
        (R.aperture (J ω).1 (R.label (J ω).1 ω)) ∧
      (R.aperture (J ω).1 (R.label (J ω).1 ω)).b = endDepth (F.localSystem (J ω).1) ∧
      (R.aperture (J ω).1 (R.label (J ω).1 ω)).a = endDepth (F.localSystem (J ω).1) := by
    intro ω hω
    obtain ⟨-, hcomp, -⟩ := R.support ω hω
    have hsh := R.shape (J ω).1 (R.label (J ω).1 ω)
    have hpar := R.parent (J ω).1 ω
    rw [hpar] at hsh
    obtain ⟨hb, ha⟩ := hisoD ω hω
    refine ⟨hcomp, ?_, ?_⟩
    · rw [hsh.1, hb, hendg]; ring
    · rw [hsh.2.1, ha, hendg]; ring
  -- local sites
  set ls : ∀ ω, Fin (F.localSystem (J ω).1).m := fun ω =>
    geometricSite S r 0 (J ω).1 (x.site ω) with hlsdef
  -- masses of the selected systems
  set massE : (GeometricIndex S r 0 × Fin q) × Fin S.m → ℝ := fun z =>
    if hz : (z.2 : ℕ) < (F.localSystem z.1.1).m then
      (winningSystem (F.localSystem z.1.1) (prep z.1.1) z.1.2).mass ⟨z.2, hz⟩ else 1
    with hmassE
  have hmassEnc : ∀ (j : GeometricIndex S r 0 × Fin q) (O : Fin (F.localSystem j.1).m),
      massE (j, Fin.castLE (localSystem_m_le F j.1) O) =
        (winningSystem (F.localSystem j.1) (prep j.1) j.2).mass O := by
    intro j O
    simp only [hmassE, Fin.coe_castLE, O.isLt, dif_pos]
  have hmass : ∀ ω, 0 < x.probability ω →
      0 < massE (J ω, Fin.castLE (localSystem_m_le F _) (ls ω)) ∧
      massE (J ω, Fin.castLE (localSystem_m_le F _) (ls ω)) ≤
        1 * ‖(F.localSystem (J ω).1).pairing (ls ω)
          ((F.localSystem (J ω).1).superpos
            (cutClass R' (F.localSystem (J ω).1) (U (J ω).1) (jj (J ω).1) (off (J ω).1)
              (offv (J ω).1) ((M (J ω).1).whole (tag (J ω))) (lev (J ω)) b)
            (F.localSystem (J ω).1).co)‖ ^ 2 := by
    intro ω hω
    rw [hmassEnc]
    have hwin := W.mass ω hω
    have hpos := (x.support ω hω).2.2
    have hq2 : (0 : ℝ) < 16 * (q : ℝ) ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · by_contra hneg
      push Not at hneg
      have : 16 * (q : ℝ) ^ 2 *
          (winningSystem (F.localSystem (J ω).1) (prep (J ω).1) (J ω).2).mass (ls ω) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq2.le hneg
      have hwin' : S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 *
          (winningSystem (F.localSystem (J ω).1) (prep (J ω).1) (J ω).2).mass (ls ω) := hwin
      linarith
    · rw [winningSystem_mass, one_mul]
      have hr := hret (J ω) (hJpos ω hω)
      rw [show (Finset.univ.filter (fun i => prep (J ω).1 i = (J ω).2)) = W.retained (J ω) from rfl,
        hr]
  -- frames
  have hframe : ∀ ω, 0 < x.probability ω →
      (F.localSystem (J ω).1).c (ls ω) =
          frameTime (S.ε ^ r) (geometricAnchor S r 0 (J ω).1) (S.c (x.site ω)) ∧
        (F.localSystem (J ω).1).W (ls ω) = S.W (x.site ω) - geometricVelocity S r 0 (J ω).1 ∧
        (F.localSystem (J ω).1).Y (ls ω) =
          (S.ε ^ r)⁻¹ • (S.Y (x.site ω) - geometricPosition S r 0 (J ω).1 -
            (S.c (x.site ω) - geometricAnchor S r 0 (J ω).1) • geometricVelocity S r 0 (J ω).1) :=
    fun ω _ => localSystem_frame F (J ω).1 (x.site ω) rfl
  -- incoming geometry in the localizer frame
  have hgeom' : ∀ ω, 0 < x.probability ω →
      |anchor (coarse ω) - S.c (x.site ω)| ≤
          2 * Cin * S.ε ^ r / 2 ^ (F.localSystem (J ω).1).nt ∧
        ‖S.W (x.site ω) - vc (coarse ω)‖ ≤ Cin * S.ε ^ (u - h) ∧
        ‖S.Y (x.site ω) + (anchor (coarse ω) - S.c (x.site ω)) • S.W (x.site ω) -
          xc (coarse ω)‖ ≤ Cin * S.ε ^ r * S.ε ^ (u + h) := by
    intro ω hω
    obtain ⟨ga, gv, gx⟩ := hgeom ω hω
    refine ⟨?_, gv, ?_⟩
    · have hloc : S.ε ^ (2 * h) ≤ 2 / 2 ^ (F.localSystem (J ω).1).nt := by
        have := rpow_t_le_two_div_pow_nt (F.localSystem (J ω).1) hε0 hε1
          (by rw [htg]; linarith)
        rw [htg] at this
        exact this
      have e : S.ε ^ S.t = S.ε ^ r * S.ε ^ (2 * h) := by rw [← Real.rpow_add hε0, hth]
      calc |anchor (coarse ω) - S.c (x.site ω)| ≤ Cin * S.ε ^ S.t := ga
        _ = Cin * S.ε ^ r * S.ε ^ (2 * h) := by rw [e]; ring
        _ ≤ Cin * S.ε ^ r * (2 / 2 ^ (F.localSystem (J ω).1).nt) :=
          mul_le_mul_of_nonneg_left hloc (by have := Real.rpow_pos_of_pos hε0 r; positivity)
        _ = 2 * Cin * S.ε ^ r / 2 ^ (F.localSystem (J ω).1).nt := by ring
    · have e : S.ε ^ (u + S.t - h) = S.ε ^ r * S.ε ^ (u + h) := by
        rw [← Real.rpow_add hε0]; congr 1; rw [hudef, hth]; ring
      calc _ ≤ Cin * S.ε ^ (u + S.t - h) := gx
        _ = Cin * S.ε ^ r * S.ε ^ (u + h) := by rw [e]; ring
  have hbin' : ∀ ω, 0 < x.probability ω → ∀ q', index (fine ω) q' =
      ⌊S.W (x.site ω) q' / S.ε ^ endDepth (F.localSystem (J ω).1)⌋ := fun ω hω q' => by
    rw [hendg]; exact hbin ω hω q'
  have hcredit' : ∀ ω, 0 < x.probability ω →
      Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability
          (fun v => (fine v, coarse v)) (fine ω, coarse ω) ≤
        Real.exp (-((kf - α) * Real.log (1 / S.ε))) *
          Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability coarse (coarse ω) := by
    intro ω hω
    have e : S.ε ^ (kf - α) = Real.exp (-((kf - α) * Real.log (1 / S.ε))) := by
      rw [Real.rpow_def_of_pos hε0, one_div, Real.log_inv]; ring_nf
    rw [← e]; exact hcredit ω hω
  -- the winner list
  have hpow : ∀ y : ℝ, 0 < S.ε ^ y := fun y => Real.rpow_pos_of_pos hε0 y
  have hεle : ∀ y : ℝ, 0 ≤ y → S.ε ^ y ≤ 1 := fun y hy => Real.rpow_le_one hε0.le hε1.le hy
  have hJlist : ∀ ω, 0 < x.probability ω → J ω ∈ winnerList S r q (anchor (coarse ω))
      (vc (coarse ω)) (xc (coarse ω)) (winnerKt Cin) (winnerNv Cin) (winnerNx Cin) := by
    intro ω hω
    obtain ⟨ga, gv, gx⟩ := hgeom ω hω
    have hJe : J ω = (geometricTag S r 0 (x.site ω), (J ω).2) := rfl
    rw [hJe]
    have hbox := Submission.Lib.BR3PacketAssembly.TimeBoxes.box_count_bound hε0 hε1.le hr
    have et : S.ε ^ S.t * S.ε ^ (-r) = S.ε ^ (2 * h) := by
      rw [← Real.rpow_add hε0]; congr 1; rw [hth]; ring
    have e2h := hεle (2 * h) (by linarith)
    have euh := hεle (u - h) (by linarith)
    have euh' := hεle (u + h) (by linarith)
    apply winner_mem_winnerList S hS hr (x.site ω) (J ω).2 _ _ _ ga gv gx
    · -- time radius
      have h1 : Cin * S.ε ^ S.t * 2 ^ TimeBoxes.exponent S.ε r ≤ 2 * Cin := by
        calc Cin * S.ε ^ S.t * 2 ^ TimeBoxes.exponent S.ε r
            ≤ Cin * S.ε ^ S.t * (2 * S.ε ^ (-r)) :=
              mul_le_mul_of_nonneg_left hbox (by have := hpow S.t; positivity)
          _ = 2 * Cin * (S.ε ^ S.t * S.ε ^ (-r)) := by ring
          _ = 2 * Cin * S.ε ^ (2 * h) := by rw [et]
          _ ≤ 2 * Cin * 1 := mul_le_mul_of_nonneg_left e2h (by linarith)
          _ = 2 * Cin := by ring
      have h2 : 2 * Cin + 2 ≤ (winnerKt Cin : ℝ) := Nat.le_ceil _
      linarith
    · -- velocity radius
      have h2 : Cin + 1 ≤ (winnerNv Cin : ℝ) := Nat.le_ceil _
      have : Cin * S.ε ^ ((S.HP - S.t) / 2 - h) ≤ Cin := by
        calc Cin * S.ε ^ ((S.HP - S.t) / 2 - h) ≤ Cin * 1 :=
              mul_le_mul_of_nonneg_left euh hCin
          _ = Cin := by ring
      rw [div_one]
      linarith
    · -- position radius
      have h2 : Cin + (1 / 2 + Cin) * Cin + 1 ≤ (winnerNx Cin : ℝ) := Nat.le_ceil _
      have hr0 : 0 < S.ε ^ r := hpow r
      have e1 : S.ε ^ ((S.HP - S.t) / 2 + S.t - h) = S.ε ^ r * S.ε ^ (u + h) := by
        rw [← Real.rpow_add hε0]; congr 1; rw [hudef, hth]; ring
      have e3 : S.ε ^ S.t = S.ε ^ r * S.ε ^ (2 * h) := by rw [← Real.rpow_add hε0, hth]
      rw [mul_one, e1, e3]
      have key : (Cin * (S.ε ^ r * S.ε ^ (u + h)) +
          (S.ε ^ r / 2 + Cin * (S.ε ^ r * S.ε ^ (2 * h))) *
            (Cin * S.ε ^ ((S.HP - S.t) / 2 - h))) / S.ε ^ r =
          Cin * S.ε ^ (u + h) + (1 / 2 + Cin * S.ε ^ (2 * h)) *
            (Cin * S.ε ^ ((S.HP - S.t) / 2 - h)) := by
        rw [div_eq_iff (ne_of_gt hr0)]
        ring
      rw [key]
      have b1 : Cin * S.ε ^ (u + h) ≤ Cin := by nlinarith
      have b2 : Cin * S.ε ^ ((S.HP - S.t) / 2 - h) ≤ Cin := by nlinarith
      have b3 : 1 / 2 + Cin * S.ε ^ (2 * h) ≤ 1 / 2 + Cin := by nlinarith
      have b4 : 0 ≤ Cin * S.ε ^ ((S.HP - S.t) / 2 - h) := by
        have := hpow ((S.HP - S.t) / 2 - h); positivity
      have b5 : 0 ≤ 1 / 2 + Cin * S.ε ^ (2 * h) := by have := hpow (2 * h); positivity
      have b6 : (1 / 2 + Cin * S.ε ^ (2 * h)) * (Cin * S.ε ^ ((S.HP - S.t) / 2 - h)) ≤
          (1 / 2 + Cin) * Cin := mul_le_mul b3 b2 b4 (by linarith)
      linarith
  have hLJ : ∀ P' : P, ((winnerList S r q (anchor P') (vc P') (xc P') (winnerKt Cin)
      (winnerNv Cin) (winnerNx Cin)).card : ℝ) ≤ (winnerCount Cin q : ℝ) := by
    intro P'
    exact_mod_cast card_winnerList_le S r q (anchor P') (vc P') (xc P') (winnerKt Cin)
      (winnerNv Cin) (winnerNx Cin)
  -- the classes
  have hco : ∀ (j : GeometricIndex S r 0 × Fin q), ∀ i ∈ (M j.1).whole (tag j),
      ‖(F.localSystem j.1).co i‖ ^ 2 ≤ (M j.1).mass (tag j).1 := by
    intro j i hi
    have hb := ((M j.1).mass_bounds i (Finset.mem_univ i)).2
    have hsrc := (Finset.mem_filter.mp hi).1
    have htagi : (M j.1).massTag i = (tag j).1 := (Finset.mem_filter.mp hsrc).2
    rw [htagi] at hb
    exact hb
  have hHPloc : ∀ g, (F.localSystem g).HP / 2 = (S.HP - r) / 2 := fun g => by
    rw [F.localSystem_HP hS]; ring
  have hcap : ∀ (j : GeometricIndex S r 0 × Fin q) (U' : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b' a' : ℝ),
      0 ≤ b' → b' ≤ a' → a' ≤ (S.HP - r) / 2 →
      ((FiniteCut.capAtoms (F.localSystem j.1).V (F.localSystem j.1).X ((M j.1).whole (tag j)) U' z w
        (S.ε ^ b') (S.ε ^ a')).card : ℝ) ≤
        Real.exp ((((tag j).2 : ℝ) * ξ + 2 * ξ -
          Submission.Obl.br3_packet_preliminary_rate.apWeight γ b' a') * Real.log (1 / S.ε)) := by
    intro j U' z w b' a' hb' ha' hH'
    have := (M j.1).cap_count hε0 hε1 hξ hγ.le hγ1.le hℓ (tag j) U' z w hb' ha'
      (by rw [hHPloc]; exact hH')
    exact this
  -- the floor and buffer at the local site
  have hfloor' : ∀ ω, 0 < x.probability ω → 2 * (Htail * (S.ε ^ (-θ)) ^ (-((ktail : ℝ) + 1)) *
      Real.sqrt (∑ i, ‖(F.localSystem (J ω).1).co i‖ ^ 2)) ≤
      ‖(F.localSystem (J ω).1).pairing (ls ω) ((F.localSystem (J ω).1).superpos
        (cutClass R' (F.localSystem (J ω).1) (U (J ω).1) (jj (J ω).1) (off (J ω).1)
          (offv (J ω).1) ((M (J ω).1).whole (tag (J ω))) (lev (J ω)) b)
        (F.localSystem (J ω).1).co)‖ := by
    intro ω hω
    rw [← hret (J ω) (hJpos ω hω)]
    exact hfloor ω hω
  -- scales of the local systems
  have hT₀ρ : ∀ g, S.ε ^ (-θ) * (F.localSystem g).ρ0 ≤ (F.localSystem g).ρt := by
    intro g
    obtain ⟨hρt, hρ0, -, -, -⟩ := natural_scales (hlocS g) (htg g)
    rw [hρt, hρ0, hendg]
    change S.ε ^ (-θ) * S.ε ^ (u + h) ≤ S.ε ^ u
    rw [← Real.rpow_add hε0]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)
  have hhor : ∀ g, endDepth (F.localSystem g) - h + ptDuration (F.localSystem g) ≤
      (S.HP - r) / 2 + Real.log 2 / S.ℓ := by
    intro g
    rw [hendg, hptg, hudef, hth]
    linarith
  have hML : ∀ g, R.labels g ≤ k * 16 := by
    intro g
    have := Fintype.card_congr (R.equivalence g)
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
    omega
  -- the saturation input in the local joint form
  have hjointEq := local_scoreNat_eq_joint x.probability x.nonneg x.total J W.laws W.nonneg
    W.total W.joint (fun j => winningSystem (F.localSystem j.1) (prep j.1) j.2)
    (L := fun j => R.labels j.1) (fun j ω => geometricSite S r 0 j.1 (x.site ω))
    (fun j => R.label j.1) (fun j => R.aperture j.1) γ S.ℓ (fun j => rfl)
    (fun j => localSystem_m_le F j.1) (fun j => hML j.1) massE hmassEnc
  have hscore := W.score_bound hS hr hrt hq (fun ω hω => by
    rw [(hisoD ω hω).1]; linarith) γ
  have hprob1 : ∑ j, W.currentProb j = 1 := by
    have := fiber_sum_mul x.probability J (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, x.total]
  have hsum1 : ∑ ω, x.probability ω * Real.log ((cutClass R' (F.localSystem (J ω).1) (U (J ω).1)
      (jj (J ω).1) (off (J ω).1) (offv (J ω).1) ((M (J ω).1).whole (tag (J ω))) (lev (J ω))
        b).card : ℝ) = ∑ j, W.currentProb j * Real.log ((W.retained j).card : ℝ) := by
    calc _ = ∑ ω, x.probability ω * Real.log ((W.retained (J ω)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro ω _
          rcases (x.nonneg ω).eq_or_lt with h0 | hω
          · rw [← h0, zero_mul, zero_mul]
          · rw [hret (J ω) (hJpos ω hω)]
      _ = _ := (fiber_sum_mul x.probability J (fun j => Real.log ((W.retained j).card : ℝ))).symm
  have hsum2 : ∑ ω, x.probability ω * Real.log ((M (J ω).1).mass (tag (J ω)).1) =
      ∑ j, W.currentProb j * Real.log ((M j.1).mass (tag j).1) :=
    (fiber_sum_mul x.probability J (fun j => Real.log ((M j.1).mass (tag j).1))).symm
  have hsum3 : ∑ ω, x.probability ω * (((tag (J ω)).2 : ℝ) * ξ + 2 * ξ) =
      ∑ j, W.currentProb j * (((tag j).2 : ℝ) * ξ) + 2 * ξ := by
    calc _ = ∑ j, W.currentProb j * (((tag j).2 : ℝ) * ξ + 2 * ξ) :=
          (fiber_sum_mul x.probability J (fun j => ((tag j).2 : ℝ) * ξ + 2 * ξ)).symm
      _ = ∑ j, W.currentProb j * (((tag j).2 : ℝ) * ξ) + (∑ j, W.currentProb j) * (2 * ξ) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = _ := by rw [hprob1, one_mul]
  have hsat : ((entropy (tableMeasure x.probability) J +
        ∑ ω, x.probability ω * Real.log ((cutClass R' (F.localSystem (J ω).1) (U (J ω).1)
          (jj (J ω).1) (off (J ω).1) (offv (J ω).1) ((M (J ω).1).whole (tag (J ω))) (lev (J ω))
            b).card : ℝ) +
        (3 / 2 : ℝ) * ∑ ω, x.probability ω * Real.log ((M (J ω).1).mass (tag (J ω)).1)) /
          Real.log (1 / S.ε) +
      (1 / 2 : ℝ) * ∑ ω, x.probability ω * (((tag (J ω)).2 : ℝ) * ξ + 2 * ξ) + 2 * β * h -
        (dfc + errB + ξ + CurrentWinnerData.scoreCost q / S.ℓ)) * Real.log (1 / S.ε) ≤
      entropy (tableMeasure x.probability)
          (fun ω => (J ω, Fin.castLE (localSystem_m_le F (J ω).1)
            (geometricSite S r 0 (J ω).1 (x.site ω)))) +
        (1 / 2 : ℝ) * conditional (tableMeasure x.probability)
          (fun ω => (J ω, Fin.castLE (localSystem_m_le F (J ω).1)
            (geometricSite S r 0 (J ω).1 (x.site ω))))
          (fun ω => (J ω, Fin.castLE (hML (J ω).1) (R.label (J ω).1 ω))) +
        (3 / 2 : ℝ) * ∑ ω, x.probability ω *
          Real.log (massE (J ω, Fin.castLE (localSystem_m_le F (J ω).1)
            (geometricSite S r 0 (J ω).1 (x.site ω)))) +
        (Real.log (1 / S.ε) / 2) * ∑ ω, x.probability ω *
          Submission.Obl.br3_packet_preliminary_rate.apWeight γ
            (R.aperture (J ω).1 (R.label (J ω).1 ω)).b
            (R.aperture (J ω).1 (R.label (J ω).1 ω)).a := by
    have hj := hjointEq
    simp only at hj
    refine le_trans ?_ (le_of_eq hj)
    have hℓ' : Real.log (1 / S.ε) = S.ℓ := rfl
    rw [hℓ', hsum1, hsum2, hsum3]
    have hsc : x.score γ ≤ entropy (tableMeasure x.probability) J +
        (∑ j, Submission.Lib.BR3PacketFinite.Information.fiberMass x.probability J j *
          (winningSystem (F.localSystem j.1) (prep j.1) j.2).scoreNat γ
            (Submission.Lib.BR3Homogenization.FiniteObservations.table (W.laws j)
              (fun ω => geometricSite S r 0 j.1 (x.site ω)) (R.label j.1))
            (R.aperture j.1)) + CurrentWinnerData.scoreCost q := by
      have := hscore
      unfold CurrentWinnerData.scoreCost
      simp only [zero_mul, add_zero] at this
      linarith
    have hb2 := hbench
    have key : (entropy (tableMeasure x.probability) J +
          ∑ j, W.currentProb j * Real.log ((W.retained j).card : ℝ) +
          (3 / 2 : ℝ) * ∑ j, W.currentProb j * Real.log ((M j.1).mass (tag j).1)) / S.ℓ +
        (1 / 2 : ℝ) * (∑ j, W.currentProb j * (((tag j).2 : ℝ) * ξ) + 2 * ξ) + 2 * β * h -
          (dfc + errB + ξ + CurrentWinnerData.scoreCost q / S.ℓ) ≤
        K + β * S.t - dfc - CurrentWinnerData.scoreCost q / S.ℓ := by
      have e : (entropy (tableMeasure x.probability) J +
            ∑ j, W.currentProb j * Real.log ((W.retained j).card : ℝ) +
            (3 / 2 : ℝ) * ∑ j, W.currentProb j * Real.log ((M j.1).mass (tag j).1)) / S.ℓ =
          entropy (tableMeasure x.probability) J / S.ℓ +
            (∑ j, W.currentProb j * (Real.log (W.retained j).card +
              (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1))) / S.ℓ := by
        rw [← add_div]
        congr 1
        rw [add_assoc]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [e, hth]
      linarith
    have key' := mul_le_mul_of_nonneg_right key hℓ.le
    have e2 : (K + β * S.t - dfc - CurrentWinnerData.scoreCost q / S.ℓ) * S.ℓ =
        (K + β * S.t - dfc) * S.ℓ - CurrentWinnerData.scoreCost q := by
      field_simp
    rw [e2] at key'
    linarith
  -- apply the isotropic repayment
  have hHc : 0 ≤ (S.HP - r) / 2 := by
    have := hS.2.2.2.2.2.2.1
    linarith
  have hres := hrep (GeometricIndex S r 0) (GeometricIndex S r 0 × Fin q) Ω P Wt F.localSystem
    S.ε h hlocS hlam h4 (fun g => rfl) htg hHPg hεsmall
    (fun g => by rw [hptg]; exact hτ')
    (fun g => by rw [hendg, hptg]; linarith)
    (fun g => by rw [hendg]; linarith)
    U jj off offv (S.ε ^ (-θ)) hT₀ hT₀ρ (S.ε ^ r) (hpow r) (geometricAnchor S r 0)
    (geometricVelocity S r 0) (geometricPosition S r 0)
    Prod.fst (fun j => (M j.1).whole (tag j)) lev b (fun j => (M j.1).mass (tag j).1)
    (fun j => ((tag j).2 : ℝ) * ξ + 2 * ξ) ((S.HP - r) / 2) (Real.log 2 / S.ℓ)
    (fun j => (M j.1).mass_pos _) hco hHc (div_nonneg (Real.log_nonneg (by norm_num)) hℓ.le)
    hhor hcap
    x.probability x.nonneg x.total J ls R.labels R.aperture (fun ω => R.label (J ω).1 ω)
    S.m (k * 16) (localSystem_m_le F) hML hcompat hbuf massE 1 one_pos hmass hfloor'
    coarse fine index hinj anchor vc xc (fun ω => S.c (x.site ω)) (fun ω => S.W (x.site ω))
    (fun ω => S.Y (x.site ω)) hframe (2 * Cin) (Cin * S.ε ^ (u - h))
    (Cin * S.ε ^ r * S.ε ^ (u + h)) (by linarith) (by have := hpow (u - h); positivity)
    hgeom' hbin' kf α hcredit'
    (fun P' => winnerList S r q (anchor P') (vc P') (xc P') (winnerKt Cin) (winnerNv Cin)
      (winnerNx Cin)) (winnerCount Cin q) hJlist hLJ
    Nq Kb Nv Nx Nv' Nx' NX hNq hKb hNv hNx hNv' hNx' hNX β
    (dfc + errB + ξ + CurrentWinnerData.scoreCost q / S.ℓ) hsat
  have hLJpos : (0 : ℝ) < (winnerCount Cin q : ℝ) := by
    unfold winnerCount
    have : 0 < (2 * winnerKt Cin + 1) * ((2 * winnerNv Cin + 1) ^ 2 * (2 * winnerNx Cin + 1) ^ 2) * q :=
      Nat.mul_pos (by positivity) hq
    exact_mod_cast this
  have herr := natural_error_le (ε := S.ε) (θ := θ) (R' := R') (Cin := Cin) (Cw := 1)
    (LJ := (winnerCount Cin q : ℝ)) (Cco := Cco) (γ := γ) (δ := Real.log 2 / S.ℓ) (κ := κ)
    (α := α) B'.J hε0 hε1 hR'0 hCin one_pos hLJpos bq bx bx' bkb bv bv' bX
  have hℓ' : Real.log (1 / S.ε) = S.ℓ := rfl
  rw [hℓ'] at hres herr
  linarith

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
