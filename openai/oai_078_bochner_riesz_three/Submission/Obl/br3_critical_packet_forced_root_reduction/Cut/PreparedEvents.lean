import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedPartition
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.RetainedEvents
import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleTagRetention
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CapEvents

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

/-- Restrict to good current cap bins, select one common numerical
count level, and retain incoming credit at both events. All physical
winners stay fixed, and the final law still uses the original sites and
apertures. The incoming error grows by at most four small allowances. -/
theorem uniform_prepared_events {γ β δ ν : ℝ}
    (hG : PacketGrowth γ β) {B : ClassBounds} (hB : B.Valid)
    (hδ : 0 < δ) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem) (hS : S.InClass B), S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (B' : ClassBounds) (r floorPower Ccut Q E Kenergy : ℝ) (H : ℕ → ℝ)
        (F : GeometricCutFamily S B B' r 0 floorPower Ccut Q E Kenergy H)
        (hCcut : 0 < Ccut) (hQ : 0 ≤ Q) (ξ : ℝ) (nm ng : ℕ)
        (M : ∀ j : GeometricIndex S r 0,
          FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
            (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
        (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
        (off : GeometricIndex S r 0 → Fin 4 → ℝ)
        (n : ℕ) (D : Fin n → Aperture) (Ω P W : Type)
        [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [Fintype P] [Fintype W]
        (k α h C θ ζ : ℝ) (s : IsotropicSample S D Ω P W k α h C)
        (R : F.CurrentRefinement s.x)
        (w : F.CurrentWinnerData s.x R (F.preparedPartition M hS hCcut hQ R' shift off)),
      (s.x.toTest K).deficit γ β ≤ δ → 0 < θ → S.ε ^ θ ≤ 1 / 2 →
      (3 / 2 : ℝ) * Real.log 2 / S.ℓ ≤ δ → ν * S.t ≤ δ →
      Real.log 2 / S.ℓ ≤ θ →
      Real.log (2 * ((Nat.log 2 F.preparedPopulationBound + 1 : ℕ) : ℝ)) / S.ℓ ≤ θ →
      (3 / 2 : ℝ) * Real.log (Nat.log 2 F.preparedPopulationBound + 1) ≤
        (16 * δ) * S.ℓ →
      (1 / 2 : ℝ) ≤ s.x.eventMass (fun ω =>
        (((F.preparedMassCap (F.jointWinnerTag s.x w.win ω)).2.val : ℝ) * ξ) ≤ S.HP - r + ζ) →
      ∃ (b : Fin (Nat.log 2 F.preparedPopulationBound + 1))
        (s' : IsotropicSample S D Ω P W k (α + 4 * θ) h C)
        (R₁ : F.CurrentRefinement s'.x)
        (w₁ : F.CurrentWinnerData s'.x R₁ (F.preparedPartition M hS hCcut hQ R' shift off)),
        w₁.win = w.win ∧ s'.x.site = s.x.site ∧ s'.x.label = s.x.label ∧
        (∀ ω, 0 < s'.x.probability ω → 0 < s.x.probability ω) ∧
        (s'.x.toTest K).deficit γ β ≤ 512 * δ ∧
        (∀ ω, 0 < s'.x.probability ω →
          (((F.preparedMassCap (F.jointWinnerTag s'.x w₁.win ω)).2.val : ℝ) * ξ) ≤ S.HP - r + ζ) ∧
        (∀ ω, 0 < s'.x.probability ω →
          F.preparedCountLevel (nm := nm) (ng := ng) (F.jointWinnerTag s'.x w₁.win ω) = b) := by
  classical
  obtain ⟨εC, hεC, hcapretain⟩ := IsotropicSample.uniform_retained_winners_event hG hB hν
  obtain ⟨εT, hεT, htagretain⟩ := IsotropicSample.uniform_retained_saturated_tag hG hB
    (show 0 < 16 * δ by positivity) hν
  refine ⟨min εC εT, lt_min hεC hεT, ?_⟩
  intro S hS hε K hK B' r floorPower Ccut Q E Kenergy H F hCcut hQ ξ nm ng M
    R' shift off n D Ω P W _ _ _ _ _ k α h C θ ζ s R w hsat hθ hhalf
    hbinary hνt hlog2 hlogL hcost hcapmass
  let prep := F.preparedPartition M hS hCcut hQ R' shift off
  let A : Ω → Prop := fun ω =>
    (((F.preparedMassCap (F.jointWinnerTag s.x w.win ω)).2.val : ℝ) * ξ) ≤ S.HP - r + ζ
  obtain ⟨sC, RC, wC, hwinC, hsiteC, hlabelC, hsuppC, hdefC⟩ :=
    hcapretain S hS (hε.trans_le (min_le_left _ _)) K hK B' r 0 floorPower Ccut Q E Kenergy H
      F n D Ω P W k α h C δ θ (1 / 2) s R _ prep w
      hδ.le hsat hθ hhalf (by norm_num) A hcapmass
  have hdefC' : (sC.x.toTest K).deficit γ β ≤ 16 * δ := by
    have hh : 2 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / (1 / 2) =
        4 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) := by ring
    rw [hh] at hdefC
    linarith only [hdefC, hbinary, hνt, hδ.le]
  let tag : Ω → Fin (Nat.log 2 F.preparedPopulationBound + 1) := fun ω =>
    F.preparedCountLevel (nm := nm) (ng := ng) (F.jointWinnerTag sC.x wC.win ω)
  obtain ⟨b, good, _, hE, sT, hxT, hdefT⟩ :=
    htagretain S hS (hε.trans_le (min_le_right _ _)) K hK n D Ω P W _
      k _ h C θ sC tag hdefC' (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hcost) hθ hhalf
  obtain ⟨wc, hwc⟩ := wC.exists_condition_on_event
    (fun ω => tag ω = b ∧ good (sC.coarse ω)) hE
  obtain ⟨RT, wT, hwinT⟩ := wc.exists_of_equal_law hxT
  have hlogE : Real.log (1 / (1 / 2 : ℝ)) / S.ℓ = Real.log 2 / S.ℓ := by norm_num
  have hexp : k - (α + 4 * θ) ≤ k -
      ((α + θ + Real.log (1 / (1 / 2 : ℝ)) / S.ℓ) + θ +
        Real.log (2 * (Fintype.card (Fin (Nat.log 2 F.preparedPopulationBound + 1)) : ℝ)) / S.ℓ) := by
    simp only [Fintype.card_fin, hlogE]
    linarith only [hlog2, hlogL]
  let s' := sT.weaken hS.1 hS.2.1.le hexp
  have hxx : s'.x = sT.x := rfl
  obtain ⟨R₁, w₁, hwin₁⟩ := wT.exists_of_equal_law hxx
  have hwinTC : w₁.win = wC.win := (hwin₁.trans hwinT).trans hwc
  have hsiteTC : s'.x.site = sC.x.site := by rw [hxx, hxT]; rfl
  have hlabelTC : s'.x.label = sC.x.label := by rw [hxx, hxT]; rfl
  have hJTC := w₁.jointTag_eq wC hsiteTC hwinTC
  have hJC := wC.jointTag_eq w hsiteC hwinC
  have hsuppTC (ω) (hω : 0 < s'.x.probability ω) :
      tag ω = b ∧ 0 < sC.x.probability ω := by
    rw [hxx, hxT] at hω
    have hh := sC.x.condition_support _ hE hω
    exact ⟨hh.1.1, hh.2⟩
  refine ⟨b, s', R₁, w₁, hwinTC.trans hwinC, hsiteTC.trans hsiteC,
    hlabelTC.trans hlabelC, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    exact (hsuppC ω (hsuppTC ω hω).2).2
  · rw [hxx]
    have hh := hdefT
    linarith only [hh, hbinary, hνt, hδ.le]
  · intro ω hω
    have hh := (hsuppC ω (hsuppTC ω hω).2).1
    change (((F.preparedMassCap (F.jointWinnerTag s.x w.win ω)).2.val : ℝ) * ξ) ≤ _ at hh
    rw [hJTC, hJC]
    exact hh
  · intro ω hω
    have hh := (hsuppTC ω hω).1
    rw [hJTC]
    exact hh

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
