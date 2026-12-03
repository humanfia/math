-- Adapted from this LOT tree, obligation o139, session x0595, commit 80f43d279b65212ec0426bee00268e9c54e404ad
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineTransportData.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.CoarseningClassical

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- The actual finite alphabets and maps of the faithful line extension. -/
structure LineTransportData (S : PacketSystem) (Ω : Type) where
  nCell : ℕ
  nAperture : ℕ
  cellDecode : Fin nCell → ℤ × ((ℤ × ℤ) × (ℤ × ℤ))
  cell : Ω → Fin nCell
  decode : Fin nAperture → ℤ × Cut.RootNormalLabel
  coarse : Ω → Fin nAperture
  clock : Fin nAperture → Fin (2 ^ S.nt)

namespace LineTransportData

noncomputable def law {S : PacketSystem} {Ω : Type} [Fintype Ω]
    (D : LineTransportData S Ω) (p : Ω → ℝ) : Ω × Fin D.nAperture → ℝ :=
  Submission.Lib.BR3PacketAssembly.resampledTable p D.cell D.coarse

/-- Literal faithful support of the actual resampling law. -/
def FaithfulGeometry {S : PacketSystem} {Ω : Type} [Fintype Ω]
    (D : LineTransportData S Ω) (p : Ω → ℝ) (site : Ω → Fin S.m) (atom : Ω → Fin S.n)
    (b a : ℝ) : Prop :=
  ∀ z : Ω × Fin D.nAperture, 0 < D.law p z →
    (D.decode z.2).1 = S.box (S.c (site z.1)) ∧
    InRect (D.decode z.2).2.1
      (Cut.lineNormalVelocity (S.ε ^ b) (S.ε ^ a) (D.decode z.2).2)
      (2 * S.ε ^ b) (2 * S.ε ^ a) (S.V (atom z.1)) ∧
    InRect (D.decode z.2).2.1
      (Cut.lineNormalPosition (S.ε ^ (b + S.t) / 2) (S.ε ^ (a + S.t) / 2) (D.decode z.2).2)
      (2 * (S.ε ^ (b + S.t) / 2)) (2 * (S.ε ^ (a + S.t) / 2))
      (S.X (atom z.1) + (S.boxCenter (D.decode z.2).1 - (1 / 2 : ℝ)) • S.V (atom z.1))

end LineTransportData

/-- Complete uniform physical construction of the faithful line law
and its classical bound. The only array-dependent hypotheses are the
literal original source cap counts, native aperture compatibility and
candidate velocity/transport filters. Every coarsening, finite encoding,
conditional list, faithful support, actual clock and classical estimate
is constructed or derived after the single precision choice. -/
theorem exists_line_transport_data
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η Cv K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      ∀ b a g θ : ℝ, 0 ≤ b → b ≤ a → a + S.t ≤ S.HP / 2 → 0 ≤ θ → θ ≤ η / 8 →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ S.HP / 2 →
        ((activeRootCap S U z w b₀ a₀).card : ℝ) ≤ (1 / S.ε) ^ (g - apWeight γ b₀ a₀)) →
      ∀ {Ω D : Type} [Fintype Ω] [Fintype D]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace D] [MeasurableSingletonClass D]
        (p : Ω → ℝ) (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (oldD : Ω → D)
        (aperture : D → Aperture) (ov ox : ℤ → E2),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) →
        (∀ ω, 0 < p ω → S.Compat (site ω) (aperture (oldD ω))) →
        (∀ ω, 0 < p ω → b ≤ (aperture (oldD ω)).b ∧ a ≤ (aperture (oldD ω)).a) →
        (∀ ω, 0 < p ω → ‖S.V (atom ω) - S.W (site ω)‖ ≤ Cv * S.ε ^ a) →
        (∀ ω, 0 < p ω →
          ‖S.Y (site ω) - S.X (atom ω) - (S.c (site ω) - (1 / 2 : ℝ)) • S.V (atom ω)‖ ≤
            K * S.ε ^ (-θ) * (S.ε ^ (a + S.t) / 2)) →
        let clock := fun ω => S.box (S.c (site ω))
        let position := fun ω => S.X (atom ω) +
          (S.boxCenter (clock ω) - (1 / 2 : ℝ)) • S.V (atom ω)
        let key := fun ω => Cut.lineGridKey (S.ε ^ a) (S.ε ^ (a + S.t) / 2)
          (ov (clock ω)) (ox (clock ω)) (S.V (atom ω)) (position ω)
        ∃ data : LineTransportData S Ω,
          Function.Injective data.cellDecode ∧
          (∀ ω, data.cellDecode (data.cell ω) = (clock ω, key ω)) ∧
          Function.Injective data.decode ∧ Function.Surjective data.coarse ∧
          (∀ ω, (data.decode (data.coarse ω)).1 = clock ω) ∧
          (∀ j, ((data.clock j).val : ℤ) = (data.decode j).1) ∧
          conditional (tableMeasure p) data.coarse oldD ≤ η * S.ℓ ∧
          data.FaithfulGeometry p site atom b a ∧
          apWeight γ b a +
            (conditional (tableMeasure (data.law p)) (fun z => atom z.1) Prod.snd +
              2 * conditional (tableMeasure (data.law p)) (fun z => data.clock z.2) (fun z => atom z.1)) / S.ℓ ≤
            g + γ * S.t + η := by
  obtain ⟨εG, hεG, hgeometry⟩ := exists_uniform_line_coarsening hCv hK hη
  obtain ⟨εT, hεT, hclassical⟩ := exists_coarsening_classical_precision htransport B hB hγ hγ1 hη
  refine ⟨min εG εT, lt_min hεG hεT, ?_⟩
  intro S hS hsmall b a g θ hb hba hL hθ hθη hcounts Ω D _ _ _ _ _ _
    p site atom oldD aperture ov ox hp hsum hsource hcomp hdepth hnear htransport
  dsimp only
  have hsmallG : S.ε < min εG 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) hS.2.1
  have hsmallT : S.ε < min εT 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)) hS.2.1
  obtain ⟨NF, NG, cellDecode, F, decode, Y, hFinj, hF, hinj, hsurj, hY, hent, hfaith⟩ :=
    hgeometry S B hS hsmallG b a θ hba hθ hθη
      p site atom oldD aperture ov ox hp hsum hcomp hdepth hnear htransport
  have hYtime (ω : Ω) : (decode (Y ω)).1 = S.box (S.c (site ω)) := congrArg Prod.fst (hY ω)
  obtain ⟨clockG, hclock, hclass⟩ := hclassical S hS hsmallT b a g hb hba hL hcounts
    NF NG p site atom F Y decode hp hsum hsource hsurj hYtime hfaith
  let data : LineTransportData S Ω := ⟨NF, NG, cellDecode, F, decode, Y, clockG⟩
  exact ⟨data, hFinj, hF, hinj, hsurj, hYtime, hclock, hent, hfaith, hclass⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
