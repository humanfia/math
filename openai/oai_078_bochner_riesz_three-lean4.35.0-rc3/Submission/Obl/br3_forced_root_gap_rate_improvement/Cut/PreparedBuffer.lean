-- Adapted from this LOT tree, obligation o150, session x0544, commit 43511db72865da7b7219e15c7661ebfd7c7abfcf
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/PreparedBuffer.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentWinners
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Geometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Choose a buffered shift in every geometric fiber, retaining at
least three quarters of the CURRENT full sample law. The shifts precede
every coefficient-subclass winner and buffer all four coordinates. -/
theorem exists_current_buffered_event
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    (x : ExtendedLaw S D Ω) (width : GeometricIndex S r bstar → ℝ)
    (hwidth : ∀ j, 0 < width j) (off : GeometricIndex S r bstar → Fin 4 → ℝ) :
    ∃ (shift : GeometricIndex S r bstar → Fin 16) (event : Ω → Prop)
      (_ : DecidablePred event), (3 / 4 : ℝ) ≤ x.eventMass event ∧
      ∀ ω, event ω →
        let j := geometricTag S r bstar (x.site ω)
        let O := geometricSite S r bstar j (x.site ω)
        ∀ y : Fin 4 → ℝ,
          (∀ i, |y i - (LocalStrip.coords4 ((F.localSystem j).W O)
            (LocalStrip.rootRef (F.localSystem j) O) i + off j i)| ≤ width j / 64) →
          ∀ i, ⌊(LocalStrip.coords4 ((F.localSystem j).W O)
              (LocalStrip.rootRef (F.localSystem j) O) i + off j i) / width j -
                ((shift j : Fin 16) : ℕ) / (16 : ℝ)⌋ =
            ⌊y i / width j - ((shift j : Fin 16) : ℕ) / (16 : ℝ)⌋ := by
  classical
  let geo := fun ω => geometricTag S r bstar (x.site ω)
  let p := fun j ω => if geo ω = j then x.probability ω else 0
  have hp (j : GeometricIndex S r bstar) (ω : Ω) : 0 ≤ p j ω := by
    dsimp [p]
    split_ifs
    · exact x.nonneg ω
    · exact le_rfl
  let coords := fun j ω i => LocalStrip.coords4
    ((F.localSystem j).W (geometricSite S r bstar j (x.site ω)))
    (LocalStrip.rootRef (F.localSystem j) (geometricSite S r bstar j (x.site ω))) i + off j i
  have hex (j : GeometricIndex S r bstar) :=
    Submission.Lib.BR3PacketPreparation.exists_buffered_grid (p j) (hp j)
      (fun _ => width j) (fun _ => hwidth j) (coords j)
  choose shift kept hmass hgrid using hex
  let event := fun ω => ω ∈ kept (geo ω)
  have hsplit : x.eventMass event = ∑ j, ∑ ω ∈ kept j, p j ω := by
    have hkept (j) : (∑ ω ∈ kept j, p j ω) =
        ∑ ω, if ω ∈ kept j then p j ω else 0 := by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hkept]
    unfold ExtendedLaw.eventMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_eq_single (geo ω)]
    · dsimp [p, event]
      rw [if_pos rfl]
    · intro j _ hj
      simp only [p, if_neg (Ne.symm hj), ite_self]
    · simp
  have hprob : (∑ j, ∑ ω, p j ω) = 1 := by
    rw [Finset.sum_comm]
    simp only [p, Finset.sum_ite_eq, Finset.mem_univ, ite_true, x.total]
  refine ⟨shift, event, inferInstance, ?_, ?_⟩
  · rw [hsplit]
    calc
      (3 / 4 : ℝ) = ∑ j, (3 / 4 : ℝ) * ∑ ω, p j ω := by
        rw [← Finset.mul_sum, hprob, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hmass j)
  · intro ω hω
    exact hgrid (geo ω) ω hω

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
