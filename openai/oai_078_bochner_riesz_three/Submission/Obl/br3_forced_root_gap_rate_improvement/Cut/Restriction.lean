-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/Restriction.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Systems
import Submission.Obl.br3_packet_preliminary_rate.TableBridge

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

theorem sum_comp_of_supported_injection {I O : Type*} [Fintype I] [Fintype O]
    (ι : I → O) (hι : Function.Injective ι) (f : O → ℝ)
    (hf : ∀ o, o ∉ Set.range ι → f o = 0) :
    (∑ i, f (ι i)) = ∑ o, f o := by
  classical
  calc
    _ = ∑ o ∈ Finset.univ.image ι, f o :=
      (Finset.sum_image (fun i _ j _ hij => hι hij)).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun o _ ho => hf o (by
      rintro ⟨i, rfl⟩
      exact ho (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))

/-- Removing rows that carry no probability preserves every part of the
physical score, including its conditional entropy. -/
theorem frozenScore_restrict_rows {I O D : Type*} [Fintype I] [Fintype O] [Fintype D]
    (ι : I → O) (hι : Function.Injective ι) (p : O → D → ℝ)
    (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ)
    (hsupp : ∀ o, o ∉ Set.range ι → ∀ d, p o d = 0) :
    Submission.Obl.br3_packet_preliminary_rate.frozenScore
      (fun i d => p (ι i) d) (fun i => m (ι i)) w ℓ =
      Submission.Obl.br3_packet_preliminary_rate.frozenScore p m w ℓ := by
  have hcol (d : D) : (∑ i, p (ι i) d) = ∑ o, p o d :=
    sum_comp_of_supported_injection ι hι (fun o => p o d) (fun o ho => hsupp o ho d)
  unfold Submission.Obl.br3_packet_preliminary_rate.frozenScore
  simp_rw [hcol]
  have he : (∑ i, Real.negMulLog (∑ d, p (ι i) d)) =
      ∑ o, Real.negMulLog (∑ d, p o d) := by
    apply sum_comp_of_supported_injection ι hι (fun o => Real.negMulLog (∑ d, p o d))
    intro o ho
    simp [hsupp o ho]
  have hc : (∑ i, ∑ d, p (ι i) d * Real.log ((∑ o, p o d) / p (ι i) d)) =
      ∑ o, ∑ d, p o d * Real.log ((∑ l, p l d) / p o d) := by
    apply sum_comp_of_supported_injection ι hι
      (fun o => ∑ d, p o d * Real.log ((∑ l, p l d) / p o d))
    intro o ho
    simp [hsupp o ho]
  have hm : (∑ i, ∑ d, p (ι i) d * Real.log (m (ι i))) =
      ∑ o, ∑ d, p o d * Real.log (m o) := by
    apply sum_comp_of_supported_injection ι hι (fun o => ∑ d, p o d * Real.log (m o))
    intro o ho
    simp [hsupp o ho]
  have hw : (∑ i, ∑ d, p (ι i) d * w d) = ∑ o, ∑ d, p o d * w d := by
    apply sum_comp_of_supported_injection ι hι (fun o => ∑ d, p o d * w d)
    intro o ho
    simp [hsupp o ho]
  rw [he, hc, hm, hw]

namespace PacketSystem

def restrictObservations (S : PacketSystem) {m : ℕ} (ι : Fin m → Fin S.m) : PacketSystem :=
  { S with m := m, c := fun i => S.c (ι i), W := fun i => S.W (ι i), Y := fun i => S.Y (ι i), ψ := fun i => S.ψ (ι i), scol := fun i => S.scol (ι i) }

theorem restrictObservations_inClass {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {m : ℕ} (ι : Fin m → Fin S.m) (hι : Function.Injective ι) :
    (restrictObservations S ι).InClass B := by
  obtain ⟨he, he1, hΛ, hHlo, hHhi, htlo, htH, hphase, hcol, hrootsep, hroot,
    hscol, hsep, hsite⟩ := hS
  refine ⟨he, he1, hΛ, hHlo, hHhi, htlo, htH, hphase, hcol, hrootsep, hroot,
    fun i => hscol (ι i), ?_, fun i => hsite (ι i)⟩
  intro i j hij hcolor hbox
  exact hsep (ι i) (ι j) (fun h => hij (hι h)) hcolor hbox

theorem restrictObservations_endpointLaw {S : PacketSystem} {m k : ℕ}
    (ι : Fin m → Fin S.m) (hι : Function.Injective ι)
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (hp : S.EndpointLaw p D)
    (hsupp : ∀ o, o ∉ Set.range ι → ∀ j, p o j = 0) :
    (restrictObservations S ι).EndpointLaw (fun i j => p (ι i) j) D := by
  refine ⟨fun i j => hp.1 (ι i) j, ?_, fun i j hij => hp.2.2 (ι i) j hij⟩
  have hsum := sum_comp_of_supported_injection ι hι (fun o => ∑ j, p o j)
    (fun o ho => by simp [hsupp o ho])
  exact hsum.trans hp.2.1

theorem restrictObservations_score (S : PacketSystem) {m k : ℕ}
    (ι : Fin m → Fin S.m) (hι : Function.Injective ι)
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (γ : ℝ)
    (hsupp : ∀ o, o ∉ Set.range ι → ∀ j, p o j = 0) :
    (restrictObservations S ι).scoreNat γ (fun i j => p (ι i) j) D = S.scoreNat γ p D := by
  exact frozenScore_restrict_rows ι hι p S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ hsupp

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
