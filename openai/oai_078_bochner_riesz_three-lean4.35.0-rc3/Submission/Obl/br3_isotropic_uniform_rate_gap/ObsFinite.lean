import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport
open scoped Classical

/-- Expectations are invariant under pushforward to a finite alphabet. -/
theorem push_sum_mul {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (P : Ω → ℝ) (X : Ω → A) (F : A → ℝ) :
    (∑ a, push P X a * F a) = ∑ ω, P ω * F (X ω) := by
  simp only [push, fiberMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω hω
  simp [ite_mul]

/-- Restricting an observation to its finite range does not change its fibers. -/
def rangeObservation {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (X : Ω → A) (ω : Ω) : ↥(univ.image X) :=
  ⟨X ω, mem_image_of_mem X (mem_univ ω)⟩

theorem rangeObservation_eq_iff {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (X : Ω → A) (ω ω' : Ω) : rangeObservation X ω = rangeObservation X ω' ↔ X ω = X ω' :=
  Subtype.ext_iff

/-- Total expectation for the actual conditional laws, including zero fibers. -/
theorem total_expectation_condLaw {Ω B : Type*} [Fintype Ω] [DecidableEq B]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (base : Ω → B) (F : Ω → ℝ) :
    (∑ b ∈ univ.image base, fiberMass P base b *
      (∑ ω, condLaw P base b ω * F ω)) = ∑ ω, P ω * F ω := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω hω
  rw [sum_eq_single (base ω)]
  · by_cases hb : fiberMass P base (base ω) = 0
    · have hp0 : P ω = 0 := le_antisymm
        (by simpa [hb] using le_fiberMass P base hP ω) (hP ω)
      simp [hb, hp0]
    · simp only [condLaw, ite_true]
      field_simp
  · intro b hb hne
    have hne' : base ω ≠ b := Ne.symm hne
    simp [condLaw, hne']
  · exact fun h => False.elim (h (mem_image_of_mem base (mem_univ ω)))

/-- A projection formed from the point and a coarsening of the particle has
entropy at most point information plus its residual particle ambiguity. -/
theorem projection_entropy_upper {Ω I J T A : Type*} [Fintype Ω]
    [DecidableEq I] [DecidableEq J] [DecidableEq T] [DecidableEq A]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (point : Ω → I) (slope : Ω → J) (particle : Ω → T) (proj : Ω → A)
    (hslope : ∀ ω ω', particle ω' = particle ω → slope ω' = slope ω)
    (hproj : ∀ ω ω', (point ω', slope ω') = (point ω, slope ω) → proj ω' = proj ω) :
    condEnt P proj slope ≤ ent P point - condEnt P point particle +
      condEnt P proj particle := by
  have hi := mutInf_le_of_factor hP hP1 particle
    (fun ω => (point ω, slope ω)) (fun ω => (proj ω, slope ω))
    (fun ω ω' h => Prod.ext (hproj ω ω' h) (congrArg (fun x : I × J => x.2) h))
  have he (X : Ω → I) :
      ent P (fun ω => (particle ω, (X ω, slope ω))) =
        ent P (fun ω => (X ω, particle ω)) := by
    apply ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2.1, h.1⟩,
      fun h => ⟨h.2, h.1, hslope ω ω' h.2⟩⟩
  have he' : ent P (fun ω => (particle ω, (proj ω, slope ω))) =
      ent P (fun ω => (proj ω, particle ω)) := by
    apply ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2.1, h.1⟩,
      fun h => ⟨h.2, h.1, hslope ω ω' h.2⟩⟩
  have hc := condEnt_le_ent hP hP1 point slope
  unfold mutInf at hi
  rw [he point, he'] at hi
  unfold condEnt at hc ⊢
  linarith only [hi, hc]

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
