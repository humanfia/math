-- Adapted from this LOT tree, obligation o139, session x0595, commit 202bae3c56812acc4e3661f1de6ebd09fd2907b4
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineTransportInformation.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineTransportData
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.SourceClockInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem.LineTransportData

def oldClock {S : PacketSystem} {Ω : Type} (data : LineTransportData S Ω)
    (ω : Ω) : Fin (2 ^ S.nt) := data.clock (data.coarse ω)

noncomputable def sourceKey (S : PacketSystem) (a : ℝ) (ov ox : ℤ → E2)
    (i : Fin S.n) (k : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  Cut.lineGridKey (S.ε ^ a) (S.ε ^ (a + S.t) / 2) (ov k) (ox k) (S.V i)
    (S.X i + (S.boxCenter k - (1 / 2 : ℝ)) • S.V i)

/-- The actual faithful extension retains the exact finite old clock. -/
theorem clock_eq_on_faithful {S : PacketSystem} {Ω : Type} [Fintype Ω]
    (data : LineTransportData S Ω) (p : Ω → ℝ) (site : Ω → Fin S.m)
    (hYtime : ∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω)))
    (hclock : ∀ j, ((data.clock j).val : ℤ) = (data.decode j).1)
    (hfaithClock : ∀ z, 0 < data.law p z → (data.decode z.2).1 = S.box (S.c (site z.1)))
    (z : Ω × Fin data.nAperture) (hz : 0 < data.law p z) :
    data.oldClock z.1 = data.clock z.2 := by
  apply Fin.ext
  have hleft : ((data.oldClock z.1).val : ℤ) = S.box (S.c (site z.1)) :=
    (hclock (data.coarse z.1)).trans (hYtime z.1)
  have hh := hleft.trans ((hfaithClock z hz).symm.trans (hclock z.2).symm)
  exact_mod_cast hh

/-- The native source-line grid depends on the source and its actual
time. Its injective decoder constructs that factorization, so the full
faithful resampling supplies the exact before-credit comparison without
a supplied information or conditional-entropy hypothesis. -/
theorem source_information_comparison
    {S : PacketSystem} {Ω D : Type} [Fintype Ω] [Fintype D]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (data : LineTransportData S Ω) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (oldD : Ω → D) (a : ℝ) (ov ox : ℤ → E2)
    (hFinj : Function.Injective data.cellDecode)
    (hF : ∀ ω, data.cellDecode (data.cell ω) = (S.box (S.c (site ω)),
      sourceKey S a ov ox (atom ω) (S.box (S.c (site ω)))))
    (hYtime : ∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω)))
    (hclock : ∀ j, ((data.clock j).val : ℤ) = (data.decode j).1)
    (hfaithClock : ∀ z, 0 < data.law p z → (data.decode z.2).1 = S.box (S.c (site z.1))) :
    conditional (tableMeasure p) atom oldD ≤
      conditional (tableMeasure (data.law p)) (fun z => atom z.1) Prod.snd +
        conditional (tableMeasure p) data.coarse oldD - information (tableMeasure p) atom oldD data.cell := by
  classical
  have hpPositive : 0 < ∑ ω, p ω := by rw [hsum]; norm_num
  obtain ⟨ω₀, -, -⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hpPositive
  haveI : Nonempty (Fin data.nCell) := ⟨data.cell ω₀⟩
  have hCval (ω : Ω) : ((data.oldClock ω).val : ℤ) = S.box (S.c (site ω)) :=
    (hclock (data.coarse ω)).trans (hYtime ω)
  have hfibre : data.cell.FactorsThrough (fun ω => (atom ω, data.oldClock ω)) := by
    intro ω ω' hh
    obtain ⟨hT, hC⟩ := Prod.mk.inj hh
    have htime : S.box (S.c (site ω)) = S.box (S.c (site ω')) :=
      (hCval ω).symm.trans ((congrArg (fun c : Fin (2 ^ S.nt) => (c.val : ℤ)) hC).trans (hCval ω'))
    apply hFinj
    rw [hF, hF]
    simp only [hT, htime]
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff
    (f := fun ω => (atom ω, data.oldClock ω)) data.cell).mp hfibre
  exact Cut.source_clock_information_comparison p hp hsum atom oldD data.oldClock data.cell data.coarse
    f (fun ω => congrFun hf ω) data.clock (data.clock_eq_on_faithful p site hYtime hclock hfaithClock)

/-- Its conditional time entropy is the actual old conditional time
entropy. This uses the pointwise clock identity and preservation of the
entire old sample, including every stochastic incoming label. -/
theorem clock_conditional_preserved
    {S : PacketSystem} {Ω : Type} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (data : LineTransportData S Ω) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (site : Ω → Fin S.m) (atom : Ω → Fin S.n)
    (hYtime : ∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω)))
    (hclock : ∀ j, ((data.clock j).val : ℤ) = (data.decode j).1)
    (hfaithClock : ∀ z, 0 < data.law p z → (data.decode z.2).1 = S.box (S.c (site z.1))) :
    conditional (tableMeasure (data.law p)) (fun z => data.clock z.2) (fun z => atom z.1) =
      conditional (tableMeasure p) data.oldClock atom := by
  have hq : ∀ z, 0 ≤ data.law p z :=
    Submission.Lib.BR3PacketAssembly.resampledTable_nonneg p hp data.cell data.coarse
  have hAE : (fun z => data.clock z.2) =ᵐ[tableMeasure (data.law p)]
      (fun z => data.oldClock z.1) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive (data.law p) hq] with z hz
    exact (data.clock_eq_on_faithful p site hYtime hclock hfaithClock z hz).symm
  calc
    _ = conditional (tableMeasure (data.law p)) (fun z => data.oldClock z.1) (fun z => atom z.1) :=
      conditional_congr_ae _ hAE Filter.EventuallyEq.rfl
    _ = _ := Submission.Lib.BR3PacketAssembly.conditional_resampling_old p hp data.cell data.coarse data.oldClock atom

/-- The actual classical faithful bound repays the source information
of the current aperture beyond the line cell. Every entropy on the left
is measured under the original full sample law. -/
theorem repayment_bound
    {S : PacketSystem} {Ω D : Type} [Fintype Ω] [Fintype D]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (data : LineTransportData S Ω) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (oldD : Ω → D)
    (b a γ g η : ℝ) (ov ox : ℤ → E2) (hell : 0 < S.ℓ)
    (hFinj : Function.Injective data.cellDecode)
    (hF : ∀ ω, data.cellDecode (data.cell ω) = (S.box (S.c (site ω)),
      sourceKey S a ov ox (atom ω) (S.box (S.c (site ω)))))
    (hYtime : ∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω)))
    (hclock : ∀ j, ((data.clock j).val : ℤ) = (data.decode j).1)
    (hfaithClock : ∀ z, 0 < data.law p z → (data.decode z.2).1 = S.box (S.c (site z.1)))
    (hcost : conditional (tableMeasure p) data.coarse oldD ≤ η * S.ℓ)
    (hclassical : apWeight γ b a +
      (conditional (tableMeasure (data.law p)) (fun z => atom z.1) Prod.snd +
        2 * conditional (tableMeasure (data.law p)) (fun z => data.clock z.2) (fun z => atom z.1)) / S.ℓ ≤
      g + γ * S.t + η) :
    apWeight γ b a + (conditional (tableMeasure p) atom oldD +
      2 * conditional (tableMeasure p) data.oldClock atom +
      information (tableMeasure p) atom oldD data.cell) / S.ℓ ≤ g + γ * S.t + 2 * η := by
  have hinfo := data.source_information_comparison p hp hsum site atom oldD a ov ox
    hFinj hF hYtime hclock hfaithClock
  have htime := data.clock_conditional_preserved p hp site atom hYtime hclock hfaithClock
  rw [htime] at hclassical
  have hclassNat := mul_le_mul_of_nonneg_right hclassical hell.le
  simp only [add_mul, div_mul_cancel₀ _ hell.ne'] at hclassNat
  apply le_of_mul_le_mul_right _ hell
  simp only [add_mul, div_mul_cancel₀ _ hell.ne']
  nlinarith

end PacketSystem.LineTransportData

end Submission.Obl.br3_forced_root_gap_rate_improvement
