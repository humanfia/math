import Submission.Obl.br3_forced_root_gap_rate_improvement.CoherentSample
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.FiberBounds
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.EncodedCandidates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3PacketPreparation

set_option maxHeartbeats 600000

/-- The coherent score bound for the actual prepared strip. Moving
coherence supplies the WHOLE fine-strip mass gain, and the literal native
candidate and normal geometry supply both entropy costs. No entropy or
coherence-budget premise is assumed. All old sample coordinates survive. -/
theorem exists_coherent_strip_score_bound (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') :
    ∃ Ca : ℝ, 1 ≤ Ca ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (normals : (Fin 4 → ℤ) → ℂ) (hnormals : ∀ q, ‖normals q‖ = 1)
        (offset : (Fin 4 → ℤ) → ℝ) (posOrigin : Query → Fin 2 → ℝ)
        (j : Fin 16) (off : Fin 4 → ℝ) (F₀ : Finset (Fin S.n)) (a b : ℕ) (T₀ m : ℝ),
      0 < m → T₀ * S.ρ0 ≤ S.ρt → (∀ i ∈ F₀, ‖S.co i‖ ^ 2 ≤ m) →
      let width := 64 * ((2 * R' + 1) * S.ρt)
      let frames := fun q => complexRealFrame (normals q) (hnormals q)
      let fine := fineBin S (atomCell S width j off) frames offset
      let F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) fine a b
      let cand := candidates S width j off ((T₀ + 2 * R' + 1) * S.ρ0) F
      ∀ {k : ℕ} (D : Fin k → Aperture) {Ω : Type} [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
        (hne : ∀ ω, 0 < p.probability ω → (cand (query S width j off (p.site ω))).Nonempty)
        {Cm γ h η Cp : ℝ},
      0 < Cm → 0 ≤ h → 0 ≤ η → 0 ≤ Cp → S.t = 2 * h →
      (∀ ω, 0 < p.probability ω →
        S.mass (p.site ω) ≤ Cm * ‖S.pairing (p.site ω)
          (S.superpos (cand (query S width j off (p.site ω))) S.co)‖ ^ 2) →
      (∀ ω, 0 < p.probability ω → (S.HP - S.t) / 2 - η ≤ (D (p.label ω)).a) →
      (∀ ω, 0 < p.probability ω →
        |(apertureFrame (D (p.label ω)) / normals (query S width j off (p.site ω)).1).im| ≤
          Cp * S.ε ^ (4 * h)) →
      ∀ n : ℕ, (((T₀ + 2 * R' + 1) * S.ρ0 + S.ρ0) / S.ρ0 + 1) ≤ n →
      let Times := finiteMenu (fun O : Fin S.m => S.box (S.c O))
      let pc := p.candidateExtension (fun ω => query S width j off (p.site ω)) cand hne
      p.score γ ≤ entropy (tableMeasure pc.probability) Prod.snd + (3 / 2 : ℝ) * Real.log m +
        (1 / 2 : ℝ) *
          (S.ℓ * (∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a) +
            conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) +
            2 * conditional (tableMeasure pc.probability)
              (fun z => Times.index (p.site z.1)) Prod.snd +
            ((b : ℝ) + 1) * Real.log 2 - h * S.ℓ) +
        3 * Real.log (2 * n + 1 : ℕ) + η * S.ℓ + Real.log (9 + 4 * Cp) +
        (3 / 2 : ℝ) * (Real.log Cm + Real.log Ca) := by
  obtain ⟨Ca, hCa, Hmass⟩ := exists_local_strip_fiber_bounds hH B hB R' hR' hR'0
  refine ⟨Ca, hCa, ?_⟩
  intro S hS normals hnormals offset posOrigin j off F₀ a b T₀ m hm hT hco
  dsimp only
  intro k D Ω _ _ _ p hne Cm γ h η Cp hCm hh hη hCp htime hdom hshape halign n hn
  let width := 64 * ((2 * R' + 1) * S.ρt)
  let frames := fun q => complexRealFrame (normals q) (hnormals q)
  let fine := fineBin S (atomCell S width j off) frames offset
  let F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) fine a b
  let Rc := (T₀ + 2 * R' + 1) * S.ρ0
  let cand := candidates S width j off Rc F
  let mc := fun O => ‖S.pairing O (S.superpos (cand (query S width j off O)) S.co)‖ ^ 2
  let N := finiteMenu (query S width j off)
  let M := finiteMenu (fineStripKey S width j off frames posOrigin)
  let Times := finiteMenu (fun O : Fin S.m => S.box (S.c O))
  obtain ⟨ω₀, _, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => p.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, p.probability ω by rw [p.total]; norm_num)
  letI : Nonempty (Fin N.count) := ⟨N.index (p.site ω₀)⟩
  let recover : Fin M.count → Fin N.count := fun z => N.encode (M.decode z).1
  have hquery (O : Fin S.m) : N.index O = recover (M.index O) := by
    dsimp only [recover]
    rw [M.decode_index]
    exact (N.encode_key O).symm
  have hne' : ∀ ω, 0 < p.probability ω → (cand (N.decode (N.index (p.site ω)))).Nonempty := by
    intro ω hω
    rw [N.decode_index]
    exact hne ω hω
  let pc := p.candidateExtension (fun ω => query S width j off (p.site ω)) cand hne
  have hprob := p.candidateExtension_encode_probability N cand hne hne'
  have hQ := candidate_query_entropy
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS)
    width j off N p F Rc hne (fun ω => Times.index (p.site ω)) Times.decode
    (fun ω _ => Times.decode_index (p.site ω)) n hn
  have hZ := candidate_fine_strip_entropy hS hh hη hCp htime width j off normals hnormals
    posOrigin N M p F Rc hne hshape halign n hn
  have hmass := Hmass S hS frames offset posOrigin j off F₀ a b T₀ m hm.le hT hco
  dsimp only at hmass
  let Cpoint := Ca * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt)
  have hCa0 : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa
  have hρ₀ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hCpoint : 0 < Cpoint := by dsimp only [Cpoint]; positivity
  have hcost : Real.log Cpoint ≤ ((b : ℝ) + 1) * Real.log 2 - h * S.ℓ + Real.log Ca := by
    dsimp only [Cpoint]
    rw [Real.log_mul (mul_pos hCa0 (pow_pos (by norm_num : (0 : ℝ) < 2) _)).ne'
        (div_pos hρ₀ hρt).ne',
      Real.log_mul hCa0.ne' (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
    have hratio : Real.log (S.ρ0 / S.ρt) = -(S.t * S.ℓ / 2) := by
      simpa only [pow_one, Nat.cast_one, one_mul] using
        Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_div_rhot_pow hS 1
    rw [hratio, htime]
    push_cast
    linarith
  have hagg (q : Fin N.count) : coarsenMass N.index mc q ≤ Ca * ((cand (N.decode q)).card : ℝ) * m := by
    rw [coarsenMass_finiteMenu_decode]
    exact hmass.1 (N.decode q)
  have hpoint (ω : Ω) (hω : 0 < p.probability ω) :
      coarsenMass M.index mc (M.index (p.site ω)) ≤
        Cpoint * ((cand (N.decode (N.index (p.site ω)))).card : ℝ) * m := by
    rw [coarsenMass_finiteMenu, N.decode_index]
    exact hmass.2.1 (fineStripKey S width j off frames posOrigin (p.site ω))
  have hc := p.coherent_upper_of_fiber_mass N.index M.index recover hquery
    (fun q => cand (N.decode q)) hne' (fun ω => Times.index (p.site ω)) mc
    (γ := γ) (eQ := 2 * Real.log (2 * n + 1 : ℕ))
    (eZ := 2 * Real.log (2 * n + 1 : ℕ) + 2 * (η * S.ℓ + Real.log (9 + 4 * Cp)))
    (fun O => sq_nonneg _) hCm hCa0 hCpoint hm (PacketSystem.logPrecision_pos hS).le
    hdom hagg hpoint hcost
  dsimp only at hc
  rw [hprob] at hc
  dsimp only at hQ hZ
  have hh' := hc hQ hZ
  linarith only [hh']

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
