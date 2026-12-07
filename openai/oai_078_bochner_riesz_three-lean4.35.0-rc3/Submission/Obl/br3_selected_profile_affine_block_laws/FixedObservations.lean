/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FixedObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationExtension
import Submission.Obl.br3_selected_profile_affine_block_laws.ShapeRetention
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteLocalization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A retained observation with one common shape, on the entire current law. -/
structure FixedApertureObservation {Ω : Type*} [Fintype Ω] {n : ℕ}
    (ρ t L : ℝ) (p : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) where
  b : ℝ
  a : ℝ
  obs : ApertureObservation ρ t L p particle V A
  b_eq : ∀ j, obs.b j = b
  a_eq : ∀ j, obs.a j = a
  bounds : 0 ≤ b ∧ b ≤ a ∧ a + t ≤ L

theorem fixedApertureData_score {ρ t L : ℝ} (F : ApertureData ρ t L)
    (γ b a : ℝ) (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a) :
    F.score γ = apertureWeight γ b a -
      logTransport F.p F.μ F.ν F.c / Real.log (1 / ρ) := by
  have hν : ∑ j, F.ν j = 1 := by
    simp_rw [F.col]
    rw [sum_comm]
    exact F.prob
  unfold ApertureData.score apertureTableScore
  simp_rw [hb, ha, ← F.row, ← F.col]
  rw [← sum_mul, hν, one_mul]

namespace FixedApertureObservation

variable {Ω Ψ Q : Type*} [Fintype Ω] [Fintype Ψ] {n : ℕ}
  {ρ t L : ℝ} {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

noncomputable def score (F : FixedApertureObservation ρ t L p particle V A) (γ : ℝ) : ℝ :=
  F.obs.score γ

noncomputable def condition [DecidableEq Q]
    (F : FixedApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (tag : Ω → Q) (q : Q) :
    FixedApertureObservation ρ t L (Obs.condLaw p tag q) particle V A where
  b := F.b
  a := F.a
  obs := F.obs.condition hp tag q
  b_eq := F.b_eq
  a_eq := F.a_eq
  bounds := F.bounds

def pullback (F : FixedApertureObservation ρ t L p particle V A)
    (q : Ψ → ℝ) (f : Ψ → Ω) (hsupport : ∀ ω, 0 < q ω → 0 < p (f ω)) :
    FixedApertureObservation ρ t L q (fun ω => particle (f ω)) V A where
  b := F.b
  a := F.a
  obs := F.obs.pullback q f hsupport
  b_eq := F.b_eq
  a_eq := F.a_eq
  bounds := F.bounds

theorem pullback_score [DecidableEq Ω] (F : FixedApertureObservation ρ t L p particle V A)
    (q : Ψ → ℝ) (f : Ψ → Ω) (hsupport : ∀ ω, 0 < q ω → 0 < p (f ω))
    (hpush : Obs.push q f = p) (γ : ℝ) :
    (F.pullback q f hsupport).score γ = F.score γ :=
  F.obs.pullback_score q f hsupport hpush γ

/-- Recover the exact fixed-shape table required by the finite backward
constructor, with its current conditional cap bound. -/
noncomputable def table (F : FixedApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (γ h : ℝ)
    (Hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    ApertureTable γ ρ t L F.b F.a where
  n := n
  m := F.obs.k
  p := (F.obs.toAperture hp hp1).p
  μ := (F.obs.toAperture hp hp1).μ
  ν := (F.obs.toAperture hp hp1).ν
  V := V
  A₀ := A
  c := F.obs.c
  r := F.obs.r
  z := F.obs.z
  w := F.obs.w
  level := h
  nonneg := (F.obs.toAperture hp hp1).nonneg
  prob := (F.obs.toAperture hp hp1).prob
  row := (F.obs.toAperture hp hp1).row
  col := (F.obs.toAperture hp hp1).col
  time := fun j => (F.obs.shape j).2.2.2
  sep := F.obs.sep
  width := by
    intro i j hij
    have hh := (F.obs.toAperture hp hp1).compat i j hij
    change InRectangle (V i) (F.obs.z j) (F.obs.r j) (ρ ^ F.obs.b j) (ρ ^ F.obs.a j) ∧
      InRectangle (A i + F.obs.c j • V i) (F.obs.w j) (F.obs.r j)
        (ρ ^ (F.obs.b j + t)) (ρ ^ (F.obs.a j + t)) at hh
    simpa only [F.b_eq, F.a_eq] using hh
  cap := Hcap

theorem table_push (F : FixedApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (γ h : ℝ)
    (Hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    Obs.push p (fun ω => (particle ω, F.obs.label ω)) =
      Function.uncurry (F.table hp hp1 γ h Hcap).p := rfl

theorem table_score (F : FixedApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (γ h : ℝ)
    (Hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    (F.table hp hp1 γ h Hcap).score = F.score γ := by
  have hh := fixedApertureData_score (F.obs.toAperture hp hp1) γ F.b F.a F.b_eq F.a_eq
  rw [ApertureObservation.toAperture_score] at hh
  exact hh.symm

end FixedApertureObservation
end Submission.Obl.br3_selected_profile_affine_block_laws

/- Adapted from this LOT tree, o080, x0559, commit2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0,
FixedObservations.lean. The preceding constant-shape structure originated here
at o134/x0483 770caf0, as recorded in that file. -/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Regard a fixed finite aperture table as an observation of its actual
particle/label sample. -/
def fixedObservationOfTable {γ ρ t L b a : ℝ} (F : ApertureTable γ ρ t L b a)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (hb : 0 ≤ b) (hba : b ≤ a) (hL : a + t ≤ L) :
    FixedApertureObservation ρ t L (Function.uncurry F.p) Prod.fst F.V F.A₀ where
  b := b
  a := a
  obs := {
    k := F.m
    label := Prod.snd
    b := fun _ => b
    a := fun _ => a
    c := F.c
    r := F.r
    z := F.z
    w := F.w
    norm := hnorm
    shape := fun j => ⟨hb, hba, hL, (F.time j).1, (F.time j).2⟩
    sep := F.sep
    compat := fun ω hω => F.width ω.1 ω.2 hω }
  b_eq := fun _ => rfl
  a_eq := fun _ => rfl
  bounds := ⟨hb, hba, hL⟩

theorem fixedObservationOfTable_score {γ ρ t L b a : ℝ} (F : ApertureTable γ ρ t L b a)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (hb : 0 ≤ b) (hba : b ≤ a) (hL : a + t ≤ L) :
    (fixedObservationOfTable F hnorm hb hba hL).score γ = F.score := by
  rw [F.score_eq_obs]
  change (∑ ω : Fin F.n × Fin F.m, F.p ω.1 ω.2 * apertureWeight γ b a) + _ = _
  rw [← sum_mul, Fintype.sum_prod_type, F.prob, one_mul]
  rfl


end Submission.Obl.br3_selected_profile_affine_block_laws
