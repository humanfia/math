import Submission.Obl.k4_profile_adapted_degree_reduction.EngineInput
import Submission.Obl.k4_profile_adapted_degree_reduction.FineNativeDiscovery
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeVelocityPolynomial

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

set_option maxHeartbeats 1600000 in
/-- Construct ALL engine discovery data from an actual fine component.
The only remaining hypotheses after the source is selected are displayed
scalar inequalities; there is no row, jet, norming or source-cap oracle. -/
theorem AtlasData.Valid.exists_actual_discovery_input_mesh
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
        0 < d.higherMass T j a → ∀ gapScale : ℝ, 1 ≤ gapScale →
        ∀ Aeng ηeng : ℝ, 4 ≤ Aeng → 0 < ηeng →
        let kap := Nk^α
        let delta := δ Nk (r d.i)
        let Kbox := 4*kap
        let v := discoveryVolumeFloor Nk α g Cmk q
        let fitError := 5*d.originalFitError Nk r T α e/delta+ε
        let rowError := rowBound (HiddenNative.rowCm q) kap kap
          (5*d.originalFitError Nk r T α e/delta) 0+ε
        let cubicError := pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta+ε
        let remez := (32*((q : ℝ)+1)/v)^(3*q)
        2*(1+4*kap) ≤ Aeng →
        Aeng⁻¹ ≤ (kap⁻¹/2) →
        Aeng⁻¹ ≤ (Nk^(-(narrowPowerCost q : ℝ)*g))^2/(4*Kbox^2) →
        v⁻¹ ≤ Aeng →
        ((q : ℝ)+1)^3*velocityNormConstant q*(2*Kbox)^q ≤ Aeng →
        remez*(kap+fitError) ≤ Aeng →
        remez*((kap+ε)^2+4*kap*fitError) ≤ Aeng →
        9*rowError ≤ ηeng → 27*cubicError ≤ ηeng → fitError ≤ ηeng →
        (∀ k : ℕ, 3 ≤ k → k ≤ q →
          velocityNormConstant q*((q : ℝ)+1)^3*
            (gapScale^q*(pureJetConstant q hq k*d.originalFitError Nk r T α e)/d.higherMass T j a+
              (1+2*kap)^q*(1+4*kap)^q/gapScale) ≤ ηeng) →
        let Fr := d.frameOf T j a
        let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
        let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
        ∃ fineCenter : ℝ,
          (∃ p ∈ Source, p ∈ d.F₂ a ∧
            |eval (graphPoint p.1 p.2) (R (d.Χ a))-
              eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-fineCenter| ≤
                5*d.originalFitError Nk r T α e) ∧
          ∃ input : BoxEngineInput q (HiddenNative.quadA Qn)
            (toBox Kbox (HiddenNative.quadB Qn)) (toBox Kbox (HiddenNative.quadC Qn))
            (toBox Kbox Pn+MvPolynomial.C (fineCenter/delta)) Aeng ηeng,
            input.heightCap ≤ (B (γ (d.Χ a))/delta)*(2*Nk^Mf) := by
  classical
  obtain ⟨meshMax,hmMax,hm4,hFine⟩ :=
    hd.exists_fine_native_discovery_mesh_with_direction_property hq hN hB hα hj
      Cmk hCmk hMK hθ hε
  refine ⟨meshMax,hmMax,hm4,?_⟩
  intro mesh hm hsmall a aL Source hSource hMass gapScale hgapScale Aeng ηeng hA4 hη
  dsimp only
  intro hAnorm hAfloor hAdet hAcap hAcoeff hApotential hAdisc hrow hcubic hfit hvelocity
  let kap := Nk^α
  let delta := δ Nk (r d.i)
  let Kbox := 4*kap
  let v := discoveryVolumeFloor Nk α g Cmk q
  let Fr := d.frameOf T j a
  let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
  let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  let fitError := 5*d.originalFitError Nk r T α e/delta+ε
  let rowError := rowBound (HiddenNative.rowCm q) kap kap
    (5*d.originalFitError Nk r T α e/delta) 0+ε
  let cubicError := pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta+ε
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hkap : 1 ≤ kap := Real.one_le_rpow hN hα
  have hkap0 : 0 < kap := zero_lt_one.trans_le hkap
  have hK : 1 ≤ Kbox := by dsimp [Kbox]; linarith
  have hd0 : 0 < delta := by dsimp [delta,δ]; positivity
  have hFitPos : 0 < fitError := by
    dsimp [fitError,AtlasData.originalFitError,δ,delta]
    positivity
  have hv : 0 < v := by dsimp [v,discoveryVolumeFloor,nativeGroupFilling]; positivity
  have hA0 : 0 < Aeng := by linarith
  have hAk : kap ≤ Aeng := by linarith
  have hAmargin : Aeng⁻¹ ≤ 1/4 := by
    have hh := (inv_le_inv₀ hA0 (by norm_num : (0:ℝ) < 4)).mpr hA4
    norm_num at hh ⊢
    exact hh
  obtain ⟨k,hk3,hkq,Pk,hPk,hPkc,hPklarge,hPkdir⟩ :=
    hd.native_velocity_polynomial hq hN hB hα hj a gapScale hgapScale hMass
  have hDirGood p (hp : p ∈ d.F₂ a) :
      |eval (fun i => d.nativeDirection T j a p i) Pk| ≤ ηeng :=
    (hPkdir p hp).trans (hvelocity k hk3 hkq)
  obtain ⟨fineCenter,Carrier,hCm,hCi,hVolume,hV0,hVt,hFinite,hCap,ha,hContact,hNative⟩ :=
    hFine mesh hm hsmall a aL Source hSource
      (fun dir => |eval (fun i => dir i) Pk| ≤ ηeng) hDirGood
  let Pb := toBox Kbox Pn+MvPolynomial.C (fineCenter/delta)
  let bb := toBox Kbox (HiddenNative.quadB Qn)
  let Q₀ := toBox Kbox (HiddenNative.quadC Qn)
  have hQn : Qn.totalDegree ≤ 2 := (HiddenNative.test_degree Fr delta _ _).trans
    (hd.2.2.2.2.2.2.2.2.1 a).2.1.2.2.2.2.1
  have hb : (HiddenNative.quadB Qn).totalDegree ≤ 1 := HiddenNative.quadB_degree Qn hQn
  have hQ : (HiddenNative.quadC Qn).totalDegree ≤ 2 := HiddenNative.quadC_degree Qn hQn
  have hPn : Pn.totalDegree ≤ q := (totalDegree_smul_le _ _).trans
    ((NormalizedPotentialTests.normPotential_degree _ _).trans
      (hd.2.2.2.2.2.2.2.2.1 a).2.2.2.2.2.2.1)
  have hCarrier : Carrier ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
    intro z hz
    refine ⟨fun i => ?_,fun i => ?_⟩
    · have hh := (hCi hz).1 i
      change (0 : ℝ) ≤ z i
      linarith
    · have hh := (hCi hz).2 i
      change z i ≤ (1 : ℝ)
      linarith
  have hv1 : v ≤ 1 := by
    have hh : ENNReal.ofReal v ≤ 1 := hVolume.trans ((measure_mono hCarrier).trans_eq (by simp [Real.volume_Icc_pi]))
    have ht := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.one_ne_top).mpr hh
    simpa only [ENNReal.toReal_ofReal hv.le,ENNReal.toReal_one] using ht
  have hGlobal := discovery_box_global_bounds q hq (HiddenNative.quadA Qn)
    (HiddenNative.quadB Qn) (HiddenNative.quadC Qn) Pn hb hQ hPn
    (fineCenter/delta) kap fitError (kap+ε) Kbox v hK hkap0.le hFitPos.le
    (by positivity) hv hv1 Carrier hCarrier hVolume (by
      intro z hz
      obtain ⟨xi,hxi,wit,hGood,hDir,hDet,hRow,hCubic,hFit,hFloor,hSlope,hPot⟩ := hNative z hz
      exact ⟨xi,hFit,hSlope,hPot⟩)
  have hPb : Pb.totalDegree ≤ q := (totalDegree_add _ _).trans
    (max_le ((totalDegree_toBox _ _).trans hPn) (by rw [totalDegree_C]; exact Nat.zero_le _))
  have hPkBox := velocityToBox_normalized q Kbox (velocityNormConstant q) hK Pk hPk hPkc hPklarge
  have hPack z (hz : z ∈ Carrier) := native_discovery_to_box (2*q+1)
    (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) (HiddenNative.quadC Qn) Pn Pk
    (fineCenter/delta) kap (Nk^(-(narrowPowerCost q : ℝ)*g)) rowError cubicError fitError ηeng
    (kap+ε) Kbox hK z
    (fun xi => |xi| ≤ (B (γ (d.Χ a))/delta)*(2*Nk^Mf)) (hNative z hz)
  let ξ z := if hz : z ∈ Carrier then (hPack z hz).choose else 0
  let wit z := if hz : z ∈ Carrier then (hPack z hz).choose_spec.2.choose else 0
  refine ⟨fineCenter,hContact,⟨{
    hb := (totalDegree_toBox _ _).trans hb
    hQ := (totalDegree_toBox _ _).trans hQ
    hP := hPb
    hA := by linarith
    ha := ha.trans hAk
    hη := hη
    Pk := velocityToBox Kbox Pk
    hPk := hPkBox.1
    hPkCoeff := fun m => (hPkBox.2.1 m).trans hAcoeff
    hPkLarge := hPkBox.2.2
    Carrier := Carrier
    measurable := hCm
    positive := hV0
    finite := hFinite
    ξ := ξ
    heightCap := (B (γ (d.Χ a))/delta)*(2*Nk^Mf)
    hheight := ?_
    wit := wit
    hPotential := fun z hz => (hGlobal z hz).1.trans hApotential
    hDisc := ?_
    hcap := ?_
    hmargin := ?_
    hpoints := ?_
  },le_rfl⟩⟩
  · intro z hz
    simp only [ξ,dif_pos hz]
    exact (hPack z hz).choose_spec.1
  · intro z hz
    apply (hGlobal z hz).2.trans
    apply le_trans _ hAdisc
    gcongr
  · intro S hS
    exact (hCap S hS).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hAcap) le_rfl) le_rfl)
  · intro z hz i
    have hlo := (hCi hz).1 i
    have hhi := (hCi hz).2 i
    exact ⟨hAmargin.trans hlo,by dsimp only at hhi; linarith⟩
  · intro z hz
    have hh := (hPack z hz).choose_spec.2.choose_spec
    change (∀ j, wit z j 0 = 1 ∧ ‖wit z j‖ ≤ Aeng) ∧ _
    simp only [ξ,wit,dif_pos hz]
    refine ⟨fun j => ⟨(hh.1 j).1,((hh.1 j).2).trans hAnorm⟩,?_,?_,?_,?_,?_,?_⟩
    · intro i j k hij hik hjk
      exact hAdet.trans (hh.2.1 i j k hij hik hjk)
    · exact fun j => (hh.2.2.1 j).trans hrow
    · exact fun j => (hh.2.2.2.1 j).trans hcubic
    · exact hh.2.2.2.2.1
    · exact hh.2.2.2.2.2.1.trans hfit
    · exact hAfloor.trans hh.2.2.2.2.2.2

end
end Submission.Obl.k4_profile_adapted_degree_reduction
