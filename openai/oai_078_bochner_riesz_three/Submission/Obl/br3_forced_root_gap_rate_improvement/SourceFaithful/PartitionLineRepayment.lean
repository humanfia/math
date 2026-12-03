-- Adapted from this LOT tree, obligation o139, session x0595, commit eaa76ba6eb0877a1a45319832621619f301a7200
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PartitionLineRepayment.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.DependentRepayment

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

open scoped Classical

namespace LineTransportData

/-- The literal decoded source-line cells and aperture clocks. -/
def NativeCoding {S : PacketSystem} {Ω : Type} (data : LineTransportData S Ω)
    (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (a : ℝ) (ov ox : ℤ → E2) : Prop :=
  Function.Injective data.cellDecode ∧
    (∀ ω, data.cellDecode (data.cell ω) =
      (S.box (S.c (site ω)), sourceKey S a ov ox (atom ω) (S.box (S.c (site ω))))) ∧
    Function.Injective data.decode ∧ Function.Surjective data.coarse ∧
    (∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω))) ∧
    (∀ j, ((data.clock j).val : ℤ) = (data.decode j).1)

private noncomputable def unused (S : PacketSystem) (Ω : Type) : LineTransportData S Ω where
  nCell := 1
  nAperture := 1
  cellDecode := fun _ => (0, (0, 0), (0, 0))
  cell := fun _ => 0
  decode := fun _ => (0, LinearIsometry.id, (0, 0), (0, 0))
  coarse := fun _ => 0
  clock := fun _ => ⟨0, by positivity⟩

end LineTransportData

/-- Uniform physical before-credit repayment on the assembled current
localizer law. The conditional laws and all local faithful data are
constructed after one precision choice. Zero-mass localizers cost nothing;
the finite source, clock and cell alphabets may vary with the localizer. -/
theorem exists_partition_line_repayment_data
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η Cv K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {J Ω D : Type} [Fintype J] [Fintype Ω] [Fintype D]
      [MeasurableSpace J] [MeasurableSingletonClass J]
      [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      [MeasurableSpace D] [MeasurableSingletonClass D]
      (S : J → PacketSystem) (ε d : ℝ),
      (∀ j, (S j).InClass B) → (∀ j, (S j).ε = ε) → (∀ j, (S j).t = d) →
      ε < min ε₀ 1 → ∀ b a g θ : J → ℝ,
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + (S j).t ≤ (S j).HP / 2 ∧
        0 ≤ θ j ∧ θ j ≤ η / 8) →
      (∀ j (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ (S j).HP / 2 →
        ((activeRootCap (S j) U z w b₀ a₀).card : ℝ) ≤
          (1 / (S j).ε) ^ (g j - apWeight γ b₀ a₀)) →
      ∀ (p : Ω → ℝ) (tag : Ω → J) (site : ∀ j, Ω → Fin (S j).m)
        (atom : ∀ j, Ω → Fin (S j).n) (oldD : Ω → D)
        (aperture : J → D → Aperture) (ov ox : J → ℤ → E2),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
      (∀ j ω, 0 < p ω → tag ω = j → (S j).co (atom j ω) ≠ 0) →
      (∀ j ω, 0 < p ω → tag ω = j →
        (S j).Compat (site j ω) (aperture j (oldD ω))) →
      (∀ j ω, 0 < p ω → tag ω = j →
        b j ≤ (aperture j (oldD ω)).b ∧ a j ≤ (aperture j (oldD ω)).a) →
      (∀ j ω, 0 < p ω → tag ω = j →
        ‖(S j).V (atom j ω) - (S j).W (site j ω)‖ ≤ Cv * (S j).ε ^ a j) →
      (∀ j ω, 0 < p ω → tag ω = j →
        ‖(S j).Y (site j ω) - (S j).X (atom j ω) -
          ((S j).c (site j ω) - (1 / 2 : ℝ)) • (S j).V (atom j ω)‖ ≤
            K * (S j).ε ^ (-θ j) * ((S j).ε ^ (a j + (S j).t) / 2)) →
      ∃ q : J → Ω → ℝ,
        (∀ j ω, 0 ≤ q j ω) ∧ (∀ j, ∑ ω, q j ω = 1) ∧
        (∀ ω j, (if tag ω = j then p ω else 0) =
          fiberMass p tag j * q j ω) ∧
        ∃ data : ∀ j, LineTransportData (S j) Ω,
          (∀ j, 0 < fiberMass p tag j →
            (data j).NativeCoding (site j) (atom j) (a j) (ov j) (ox j) ∧
            conditional (tableMeasure (q j)) (data j).coarse oldD ≤ η * (S j).ℓ ∧
            (data j).FaithfulGeometry (q j) (site j) (atom j) (b j) (a j)) ∧
          (∑ ω, p ω * apWeight γ (b (tag ω)) (a (tag ω))) +
            (conditional (tableMeasure p) (Cut.partitionAtom S tag atom)
                (fun ω => (tag ω, oldD ω)) +
              2 * conditional (tableMeasure p) (Cut.partitionClock data tag)
                (fun ω => (tag ω, Cut.partitionAtom S tag atom ω)) +
              information (tableMeasure p) (Cut.partitionAtom S tag atom) oldD
                (Cut.partitionCell data tag)) / Real.log (1 / ε) ≤
            (∑ ω, p ω * g (tag ω)) + γ * d + 2 * η := by
  classical
  obtain ⟨ε₀, hε₀, hfactory⟩ := exists_line_repayment_data htransport B hB hγ hγ1 hη hCv hK
  refine ⟨ε₀, hε₀, ?_⟩
  intro J Ω D _ _ _ _ _ _ _ _ _ S ε d hS heps htime hsmall b a g θ hdepth hcounts
    p tag site atom oldD aperture ov ox hp hsum hsource hcomp hap hnear hmove
  obtain ⟨q, hq, hqsum, hjoint⟩ :=
    Submission.Lib.BR3ApertureCoherence.exists_normalized_partition_laws p tag hp hsum
  have hsupport (j : J) (hj : 0 < fiberMass p tag j) (ω : Ω) (hω : 0 < q j ω) :
      0 < p ω ∧ tag ω = j := by
    have hh := hjoint ω j
    have hpos := mul_pos hj hω
    by_cases htag : tag ω = j
    · rw [if_pos htag] at hh
      exact ⟨hh ▸ hpos, htag⟩
    · rw [if_neg htag] at hh
      exact False.elim (hpos.ne' hh.symm)
  have hex (j : J) : ∃ data : LineTransportData (S j) Ω,
      0 < fiberMass p tag j →
        data.NativeCoding (site j) (atom j) (a j) (ov j) (ox j) ∧
        conditional (tableMeasure (q j)) data.coarse oldD ≤ η * (S j).ℓ ∧
        data.FaithfulGeometry (q j) (site j) (atom j) (b j) (a j) ∧
        apWeight γ (b j) (a j) +
          (conditional (tableMeasure (q j)) (atom j) oldD +
            2 * conditional (tableMeasure (q j)) data.oldClock (atom j) +
            information (tableMeasure (q j)) (atom j) oldD data.cell) / (S j).ℓ ≤
          g j + γ * d + 2 * η := by
    by_cases hj : 0 < fiberMass p tag j
    · obtain ⟨data, hFinj, hF, hinj, hsurj, hYtime, hclock, hcost, hfaith, hrepay⟩ :=
        hfactory (S j) (hS j) (by simpa only [heps j] using hsmall)
          (b j) (a j) (g j) (θ j) (hdepth j).1 (hdepth j).2.1
          (hdepth j).2.2.1 (hdepth j).2.2.2.1 (hdepth j).2.2.2.2 (hcounts j)
          (q j) (site j) (atom j) oldD (aperture j) (ov j) (ox j) (hq j) (hqsum j)
          (fun ω hω => hsource j ω (hsupport j hj ω hω).1 (hsupport j hj ω hω).2)
          (fun ω hω => hcomp j ω (hsupport j hj ω hω).1 (hsupport j hj ω hω).2)
          (fun ω hω => hap j ω (hsupport j hj ω hω).1 (hsupport j hj ω hω).2)
          (fun ω hω => hnear j ω (hsupport j hj ω hω).1 (hsupport j hj ω hω).2)
          (fun ω hω => hmove j ω (hsupport j hj ω hω).1 (hsupport j hj ω hω).2)
      refine ⟨data, fun _ => ⟨?_, hcost, hfaith, ?_⟩⟩
      · exact ⟨hFinj, hF, hinj, hsurj, hYtime, hclock⟩
      · simpa only [htime j] using hrepay
    · exact ⟨LineTransportData.unused (S j) Ω, fun h => False.elim (hj h)⟩
  choose data hdata using hex
  refine ⟨q, hq, hqsum, hjoint, data, ?_, ?_⟩
  · intro j hj
    exact ⟨(hdata j hj).1, (hdata j hj).2.1, (hdata j hj).2.2.1⟩
  · have hπ (j : J) : 0 ≤ fiberMass p tag j := by
      exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]
    have hper (j : J) (hj : 0 < fiberMass p tag j) := (hdata j hj).2.2.2
    have hell (j : J) : (S j).ℓ = Real.log (1 / ε) := by
      unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ
      rw [heps j]
    have hmean := Cut.dependent_line_repayment_of_partition S data p tag (fiberMass p tag) q
      hp hsum hπ hq hqsum hjoint atom oldD (fun j => apWeight γ (b j) (a j)) g
      (Real.log (1 / ε)) (γ * d + 2 * η) (fun j hj => by
        simpa only [hell j, add_assoc] using hper j hj)
    simpa only [add_assoc] using hmean

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
