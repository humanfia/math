/-
Adapted from: here:o063
Finite root composition on the original particle law, written in this workspace.
-/

import Submission.Lib.BR3RootSupremum.ApertureData
import Submission.Lib.BR3RootSupremum.RootScoreJoin
import Submission.Lib.BR3RootSupremum.Supremum

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport

/-- The elementary scalar-rectangle pullback interface. Clients may pass
an adapter to the accepted o056 rescaling lemmas. -/
def ScalarRectanglePullback : Prop :=
  ∀ {s B A : ℝ} {v o z R : ℂ}, 0 < s →
    InRectangle (s⁻¹ • (v - o)) z R B A →
      InRectangle v (o + s • z) R (s * B) (s * A)

/-- A root test on the earlier local coordinates gives a global aperture at
that same earlier time, with exact scalar depth shifts in both columns. -/
theorem local_root_to_aperture (Hscale : ScalarRectanglePullback) {ρ b r B A c : ℝ} {V A₀ v₀ x₀ z w R : ℂ}
    (hρ : 0 < ρ)
    (hV : InRectangle ((ρ ^ b)⁻¹ • (V - v₀)) z R (ρ ^ B) (ρ ^ A))
    (hA : InRectangle ((ρ ^ (b + r))⁻¹ • (A₀ + c • V - x₀)) w R (ρ ^ B) (ρ ^ A)) :
    InRectangle V (v₀ + (ρ ^ b) • z) R (ρ ^ (b + B)) (ρ ^ (b + A)) ∧
    InRectangle (A₀ + c • V) (x₀ + (ρ ^ (b + r)) • w) R
      (ρ ^ (b + B + r)) (ρ ^ (b + A + r)) := by
  have hV' := Hscale (Real.rpow_pos_of_pos hρ b) hV
  have hA' := Hscale (Real.rpow_pos_of_pos hρ (b + r)) hA
  rw [← Real.rpow_add hρ, ← Real.rpow_add hρ] at hV' hA'
  refine ⟨hV', ?_⟩
  convert hA' using 1 <;> congr 1 <;> ring

/-- Compose conditional finite root observations into an actual earlier-time
aperture on the original particle law. The local alphabets may differ, the
original particle coordinates are kept, and all shape bounds are retained. -/
noncomputable def compose_root_observations (Hscale : ScalarRectanglePullback) {n : ℕ} {J : Type*} [Fintype J]
    {ρ γ b r L : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (μ : Fin n → ℝ) (μ' : J → Fin n → ℝ) (π : J → ℝ)
    (V A₀ : Fin n → ℂ) (v₀ x₀ : J → ℂ) (c : J → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hμ'sum : ∀ j, ∑ i, μ' j i = 1) (hmix : ∀ i, ∑ j, π j * μ' j i = μ i)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ r ≤ |c j - c k|)
    (O : ∀ j, RootObservation ρ γ (L - b - r) (μ' j)
      (fun i => (ρ ^ b)⁻¹ • (V i - v₀ j))
      (fun i => (ρ ^ (b + r))⁻¹ • (A₀ i + c j • V i - x₀ j))) :
    ApertureData ρ r L := by
  classical
  let K := Sigma (fun j => Fin (O j).k)
  let E := (Fintype.equivFin K).symm
  have hrows (i : Fin n) : (∑ l, π (E l).1 * (O (E l).1).q i (E l).2) = μ i := by
    calc
      _ = ∑ jk : K, π jk.1 * (O jk.1).q i jk.2 :=
        E.sum_comp (fun jk : K => π jk.1 * (O jk.1).q i jk.2)
      _ = ∑ j, π j * μ' j i := by
        simp only [K, Fintype.sum_sigma, ← mul_sum, (O _).row]
      _ = μ i := hmix i
  have hμsum : (∑ i, μ i) = 1 := by
    simp_rw [← hmix]
    rw [sum_comm]
    simp_rw [← mul_sum, hμ'sum, mul_one]
    exact hπsum
  refine {
    n := n
    m := Fintype.card K
    p := fun i l => π (E l).1 * (O (E l).1).q i (E l).2
    μ := μ
    ν := fun l => ∑ i, π (E l).1 * (O (E l).1).q i (E l).2
    V := V
    A₀ := A₀
    b := fun l => b + (O (E l).1).b (E l).2
    a := fun l => b + (O (E l).1).a (E l).2
    c := fun l => c (E l).1
    r := fun l => (O (E l).1).r (E l).2
    z := fun l => v₀ (E l).1 + (ρ ^ b) • (O (E l).1).z (E l).2
    w := fun l => x₀ (E l).1 + (ρ ^ (b + r)) • (O (E l).1).w (E l).2
    nonneg := fun i l => mul_nonneg (hπ _) ((O _).nonneg i _)
    prob := by simp_rw [hrows]; exact hμsum
    row := fun i => (hrows i).symm
    col := fun _ => rfl
    norm := hnorm
    shape := ?_
    sep := fun l l' => hsep (E l).1 (E l').1
    compat := ?_
  }
  · intro l
    have hshape := (O (E l).1).shape (E l).2
    exact ⟨by linarith [hshape.1], by linarith [hshape.2.1],
      by linarith [hshape.2.2.1], hc (E l).1, hshape.2.2.2⟩
  · intro i l hil
    have hpos : 0 < (O (E l).1).q i (E l).2 := pos_of_mul_pos_right hil (hπ _)
    have hlocal := (O (E l).1).compat i (E l).2 hpos
    exact local_root_to_aperture Hscale hρ hlocal.1 hlocal.2

/-- Exact score of the composed earlier-time aperture, retaining the original
particle law and the coarse actual-time entropy. -/
theorem compose_root_observations_score (Hscale : ScalarRectanglePullback) {n : ℕ} {J : Type*} [Fintype J]
    {ρ γ b r L : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (μ : Fin n → ℝ) (μ' : J → Fin n → ℝ) (π : J → ℝ)
    (V A₀ : Fin n → ℂ) (v₀ x₀ : J → ℂ) (c : J → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hμ'sum : ∀ j, ∑ i, μ' j i = 1) (hmix : ∀ i, ∑ j, π j * μ' j i = μ i)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ r ≤ |c j - c k|)
    (O : ∀ j, RootObservation ρ γ (L - b - r) (μ' j)
      (fun i => (ρ ^ b)⁻¹ • (V i - v₀ j))
      (fun i => (ρ ^ (b + r))⁻¹ • (A₀ i + c j • V i - x₀ j))) :
    let F := compose_root_observations Hscale hρ hb μ μ' π V A₀ v₀ x₀ c hπ hπsum hμ'sum hmix hnorm hc hsep O
    F.score γ = 2 * b - tableInformation (fun i j => π j * μ' j i) / Real.log (1 / ρ) +
      (∑ j, π j * (O j).score) -
      2 * (∑ i, ∑ j, (π j * μ' j i) *
        Real.log (fiberMass (fun j => π j * μ' j i) c (c j) / μ i)) / Real.log (1 / ρ) := by
  dsimp only
  rw [ApertureData.score_eq_transportScore]
  let K := Sigma (fun j => Fin (O j).k)
  let E := (Fintype.equivFin K).symm
  change transportScore ρ
    (fun l => apertureWeight γ (b + (O (E l).1).b (E l).2) (b + (O (E l).1).a (E l).2))
    (fun i l => π (E l).1 * (O (E l).1).q i (E l).2) μ (fun l => c (E l).1) = _
  have hweight (j : J) (k : Fin (O j).k) :
      apertureWeight γ (b + (O j).b k) (b + (O j).a k) =
        2 * b + apertureWeight γ ((O j).b k) ((O j).a k) := by
    unfold apertureWeight
    ring
  simp_rw [hweight]
  have hcode := transportScore_comp_equiv E ρ
    (fun jk : K => 2 * b + apertureWeight γ ((O jk.1).b jk.2) ((O jk.1).a jk.2))
    (fun i (jk : K) => π jk.1 * (O jk.1).q i jk.2) μ (fun jk => c jk.1)
  rw [hcode]
  have hprob (j : J) : (∑ i, ∑ k, (O j).q i k) = 1 := by
    simp_rw [(O j).row]
    exact hμ'sum j
  rw [root_mixture_transportScore ρ (2 * b) π (fun j => (O j).q)
    (fun j k => apertureWeight γ ((O j).b k) ((O j).a k)) μ c hπsum hprob]
  simp_rw [← RootObservation.score_eq, (O _).row]
  ring

end Submission.Lib.BR3RootSupremum
