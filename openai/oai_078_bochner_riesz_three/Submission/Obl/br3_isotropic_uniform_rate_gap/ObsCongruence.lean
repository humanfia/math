import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsFinite

namespace Submission.Obl.br3_isotropic_uniform_rate_gap.Obs

variable {Ω : Type*} [Fintype Ω]

/-- Conditional entropy depends only on the two observation partitions. -/
theorem condEnt_congr {A A' B B' : Type*}
    [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B']
    (P : Ω → ℝ) (X : Ω → A) (X' : Ω → A') (Y : Ω → B) (Y' : Ω → B')
    (hX : ∀ ω ω', X ω' = X ω ↔ X' ω' = X' ω)
    (hY : ∀ ω ω', Y ω' = Y ω ↔ Y' ω' = Y' ω) :
    condEnt P X Y = condEnt P X' Y' := by
  have hpair : ent P (fun ω => (X ω, Y ω)) = ent P (fun ω => (X' ω, Y' ω)) := by
    apply ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact and_congr (hX ω ω') (hY ω ω')
  unfold condEnt
  rw [hpair, ent_congr P Y Y' hY]

/-- Conditional information is invariant under arbitrary finite relabeling of
all three observation partitions. -/
theorem condMutInf_congr {A A' B B' C C' : Type*}
    [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B']
    [DecidableEq C] [DecidableEq C']
    (P : Ω → ℝ) (X : Ω → A) (X' : Ω → A') (Y : Ω → B) (Y' : Ω → B')
    (Z : Ω → C) (Z' : Ω → C')
    (hX : ∀ ω ω', X ω' = X ω ↔ X' ω' = X' ω)
    (hY : ∀ ω ω', Y ω' = Y ω ↔ Y' ω' = Y' ω)
    (hZ : ∀ ω ω', Z ω' = Z ω ↔ Z' ω' = Z' ω) :
    condMutInf P X Y Z = condMutInf P X' Y' Z' := by
  have hXZ : ent P (fun ω => (X ω, Z ω)) = ent P (fun ω => (X' ω, Z' ω)) := by
    apply ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact and_congr (hX ω ω') (hZ ω ω')
  have hYZ : ent P (fun ω => (Y ω, Z ω)) = ent P (fun ω => (Y' ω, Z' ω)) := by
    apply ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact and_congr (hY ω ω') (hZ ω ω')
  have hXYZ : ent P (fun ω => (X ω, Y ω, Z ω)) = ent P (fun ω => (X' ω, Y' ω, Z' ω)) := by
    apply ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact and_congr (hX ω ω') (and_congr (hY ω ω') (hZ ω ω'))
  unfold condMutInf
  rw [hXZ, hYZ, hXYZ, ent_congr P Z Z' hZ]

end Submission.Obl.br3_isotropic_uniform_rate_gap.Obs
