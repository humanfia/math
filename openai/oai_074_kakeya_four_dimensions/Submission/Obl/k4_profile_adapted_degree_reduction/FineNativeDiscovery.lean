import Submission.Obl.k4_profile_adapted_degree_reduction.NativeDiscoveryTransfer
import Submission.Obl.k4_profile_adapted_degree_reduction.FineVolumeCarrier
import Submission.Obl.k4_profile_adapted_degree_reduction.FineOriginalPiece
import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryVolumePowers
import Submission.Obl.k4_finite_positive_mixed_cover_realization.TimeNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open ConicEngine

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e g : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1200000 in
/-- Actual fine components give a genuine finite-volume analytic
source with all discovery tests. One common mesh ceiling is chosen
BEFORE the chart, source, fine center or witness directions. -/
theorem AtlasData.Valid.exists_fine_native_discovery_mesh_with_direction_property
    [∀ w, IsFiniteMeasure (ν w)] [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (Cmk : ℝ) (hCmk : 0 < Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (hθ : 2*ENNReal.ofReal (Nk^(-20*α)) ≤ 1/1000) {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ meshMax ≤ 1/4 ∧
      ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (a : Fin d.C₂) (aL : ℝ) (Source : Set Ev),
        d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL mesh a Source →
        ∀ (DirGood : P3 → Prop),
          (∀ p ∈ d.F₂ a, DirGood (d.nativeDirection T j a p)) →
        let Fr := d.frameOf T j a
        let delta := δ Nk (r d.i)
        let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
        let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
        let gn := HiddenNative.quadC Qn-Pn
        ∃ fineCenter : ℝ, ∃ Carrier : Set (Fin 3 → ℝ),
          MeasurableSet Carrier ∧
          Carrier ⊆ Icc (fun _ => (1:ℝ)/4) (fun _ => (3:ℝ)/4) ∧
          ENNReal.ofReal (discoveryVolumeFloor Nk α g Cmk q) ≤ volume Carrier ∧
          volume Carrier ≠ 0 ∧ volume Carrier ≠ ⊤ ∧
          IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) ∧
          (∀ E, MeasurableSet E →
            ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) (Carrier ∩ E) ≤
              ENNReal.ofReal ((discoveryVolumeFloor Nk α g Cmk q)⁻¹)*
                ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) Carrier*volume E) ∧
          |HiddenNative.quadA Qn| ≤ Nk^α ∧
          (∃ p ∈ Source, p ∈ d.F₂ a ∧
            |eval (graphPoint p.1 p.2) (R (d.Χ a))-
              eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-fineCenter| ≤
                5*d.originalFitError Nk r T α e) ∧
          ∀ z ∈ Carrier,
            NativeDiscoveryPointWith (2*q+1) (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
              (fineCenter/delta) (Nk^α) (Nk^(-(narrowPowerCost q : ℝ)*g))
              (rowBound (HiddenNative.rowCm q) (Nk^α) (Nk^α)
                ((5*d.originalFitError Nk r T α e)/delta) 0+ε)
              (pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta+ε)
              ((5*d.originalFitError Nk r T α e)/delta+ε) (Nk^α+ε)
              (DiscoveryCells.unbox (4*Nk^α) z) DirGood
              (fun xi => |xi| ≤ (B (γ (d.Χ a))/delta)*(2*Nk^Mf)) := by
  have hdata (a : Fin d.C₂) := hd.exists_native_discovery_transfer_mesh_with_direction_property hq hN hB hα hj a hε
  choose meshA hmA hmA4 hTransfer using hdata
  obtain ⟨meshMax,hmMax,_,hmin⟩ :=
    Submission.Obl.k4_finite_positive_mixed_cover_realization.finite_pos_lower meshA hmA
  refine ⟨min meshMax (1/4),lt_min hmMax (by norm_num),min_le_right _ _,?_⟩
  intro mesh hm hsmall a aL Source hFine DirGood hDirGood
  dsimp only
  obtain ⟨cf,Sf,Uf,Λf,hSf,hUf,hΛf,hSfS,hUfF,hSfUf,hΛfA,hSfL,hPos,hPrior,hFit,hCaps,hq',hJets⟩ := hFine
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hm4 : mesh ≤ 1/4 := hsmall.trans (min_le_right _ _)
  have hSfF : Sf ⊆ d.F₂ a := hSfUf.trans (hUfF.trans inter_subset_left)
  obtain ⟨cells,representative,hcells,hRep,hCarrier,hInner,hVol,hLower,hV0,hVt,hFinite,hRepresentative,hCap⟩ :=
    hd.discovery_carrier_of_actual_fine_source hN (fun w => (hB w).le) hα hj a
      Λf hΛf hΛfA Sf hSf hSfF hSfL hm hm4 (by positivity) (by positivity) hCmk.le hMK aL hθ hCaps hPos hPrior
  let Carrier := DiscoveryCells.carrier (4*Nk^α) mesh cells
  have hLower' : ENNReal.ofReal (discoveryVolumeFloor Nk α g Cmk q) ≤ volume Carrier := by
    convert hLower using 1
    congr 1
    dsimp [discoveryVolumeFloor,nativeGroupFilling]
    ring
  have hFloor : 0 < discoveryVolumeFloor Nk α g Cmk q := by
    unfold discoveryVolumeFloor nativeGroupFilling
    positivity
  have hV : 0 < (cells.card : ℝ)*(mesh/(6*(4*Nk^α)))^3 := by
    have h0 := ENNReal.ofReal_pos.mp (by rw [← hVol]; exact pos_iff_ne_zero.mpr hV0)
    exact h0
  have hFloorV : discoveryVolumeFloor Nk α g Cmk q ≤ (cells.card : ℝ)*(mesh/(6*(4*Nk^α)))^3 := by
    have hh := hLower'
    rw [hVol] at hh
    have ht := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr hh
    simpa only [ENNReal.toReal_ofReal hFloor.le,ENNReal.toReal_ofReal hV.le] using ht
  have hInv : ((cells.card : ℝ)*(mesh/(6*(4*Nk^α)))^3)⁻¹ ≤
      (discoveryVolumeFloor Nk α g Cmk q)⁻¹ := (inv_le_inv₀ hV hFloor).mpr hFloorV
  have hCap' E (hE : MeasurableSet E) :
      ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) (Carrier ∩ E) ≤
        ENNReal.ofReal ((discoveryVolumeFloor Nk α g Cmk q)⁻¹)*
          ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) Carrier*volume E :=
    (hCap E hE).trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hInv) le_rfl) le_rfl)
  have hTransferred := hTransfer a mesh hm (hsmall.trans ((min_le_left _ _).trans (hmin a)))
    (2*q+1) Sf Uf cf aL (Nk^(-(narrowPowerCost q : ℝ)*g))
    (hUfF.trans inter_subset_left) hSfUf hFit hJets DirGood
      (fun p hp => hDirGood p (hUfF hp).1) cells representative hRep
  obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero hPos
  have hinc := (hd.2.2.2.2.2.2.2.2.1 a).2.1.2.2.2.2.2.2.2.2.2.2.1 p (hSfF hp)
  have hActual := hd.native_discovery_event_tests hN hB hj a p (hSfF hp) cf
    (5*d.originalFitError Nk r T α e) (hFit p (hSfUf hp) p.2 hinc.2.2.1)
  exact ⟨cf,Carrier,hCarrier,hInner,hLower',hV0,hVt,hFinite,hCap',hActual.1,
    ⟨p,hSfS hp,hSfF hp,hFit p (hSfUf hp) p.2 hinc.2.2.1⟩,hTransferred⟩

/-- Compatibility interface for discovery without an extra direction constraint. -/
theorem AtlasData.Valid.exists_fine_native_discovery_mesh
    [∀ w, IsFiniteMeasure (ν w)] [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (Cmk : ℝ) (hCmk : 0 < Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (hθ : 2*ENNReal.ofReal (Nk^(-20*α)) ≤ 1/1000) {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ meshMax ≤ 1/4 ∧
      ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (a : Fin d.C₂) (aL : ℝ) (Source : Set Ev),
        d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL mesh a Source →
        let Fr := d.frameOf T j a
        let delta := δ Nk (r d.i)
        let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
        let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
        let gn := HiddenNative.quadC Qn-Pn
        ∃ fineCenter : ℝ, ∃ Carrier : Set (Fin 3 → ℝ),
          MeasurableSet Carrier ∧
          Carrier ⊆ Icc (fun _ => (1:ℝ)/4) (fun _ => (3:ℝ)/4) ∧
          ENNReal.ofReal (discoveryVolumeFloor Nk α g Cmk q) ≤ volume Carrier ∧
          volume Carrier ≠ 0 ∧ volume Carrier ≠ ⊤ ∧
          IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) ∧
          (∀ E, MeasurableSet E →
            ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) (Carrier ∩ E) ≤
              ENNReal.ofReal ((discoveryVolumeFloor Nk α g Cmk q)⁻¹)*
                ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) Carrier*volume E) ∧
          |HiddenNative.quadA Qn| ≤ Nk^α ∧
          ∀ z ∈ Carrier,
            NativeDiscoveryPoint (2*q+1) (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
              (fineCenter/delta) (Nk^α) (Nk^(-(narrowPowerCost q : ℝ)*g))
              (rowBound (HiddenNative.rowCm q) (Nk^α) (Nk^α)
                ((5*d.originalFitError Nk r T α e)/delta) 0+ε)
              (pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta+ε)
              ((5*d.originalFitError Nk r T α e)/delta+ε) (Nk^α+ε)
              (DiscoveryCells.unbox (4*Nk^α) z) := by
  obtain ⟨meshMax,hmMax,hm4,hTransfer⟩ :=
    hd.exists_fine_native_discovery_mesh_with_direction_property hq hN hB hα hj
      Cmk hCmk hMK hθ hε
  refine ⟨meshMax,hmMax,hm4,?_⟩
  intro mesh hm hsmall a aL Source hFine
  obtain ⟨cf,Carrier,hCm,hCi,hVol,hV0,hVt,hFinite,hCap,ha,hContact,hTests⟩ :=
    hTransfer mesh hm hsmall a aL Source hFine (fun _ => True) (fun _ _ => trivial)
  refine ⟨cf,Carrier,hCm,hCi,hVol,hV0,hVt,hFinite,hCap,ha,?_⟩
  intro z hz
  obtain ⟨xi,hxi,witness,hgood,hdir,hdet,hrow,hcubic,hfit,hfloor,hslope,hpot⟩ := hTests z hz
  exact ⟨xi,trivial,witness,hgood,hdir,hdet,hrow,hcubic,hfit,hfloor,hslope,hpot⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
