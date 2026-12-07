import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelLinear
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetEnergy

/-! Fixing the derivative indices in an iterated tensor and bounding its components. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {ι κ μ : Type u}

def jetIndexAt : {k : ℕ} → (Fin k → ι) → κ → JetIndex ι κ k
  | 0, _, a => a
  | k+1, v, a => (v 0, jetIndexAt (fun i => v i.succ) a)

theorem jetIndexAt_surjective : ∀ k (p : JetIndex ι κ k), ∃ v a, jetIndexAt v a = p := by
  intro k
  induction k with
  | zero => intro p; exact ⟨Fin.elim0,p,rfl⟩
  | succ k ih =>
    intro ⟨i,p⟩
    obtain ⟨v,a,ha⟩ := ih p
    refine ⟨Fin.cons i v,a,?_⟩
    simpa only [jetIndexAt, Fin.cons_zero, Fin.cons_succ] using congrArg (Prod.mk i) ha

variable {R : Type*} [CommRing R] [Algebra ℝ R] [Fintype ι] [Fintype κ] [Fintype μ]

theorem linearJetCoeff_slice_apply (L : μ → κ → R) :
    ∀ k (H : JetIndex ι κ k → R) (v : Fin k → ι) b,
      arrayLinear (linearJetCoeff L k) H (jetIndexAt v b) =
        arrayLinear L (fun a => H (jetIndexAt v a)) b := by
  intro k
  induction k with
  | zero => intro H v b; rfl
  | succ k ih =>
    intro H v b
    change arrayLinear (linearLift (linearJetCoeff L k)) H
      (v 0,jetIndexAt (fun i => v i.succ) b) = _
    rw [linearLift_apply]
    exact ih _ _ b

theorem abs_parallelLinear_jet_le
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R} {B : ι → μ → μ → R}
    {L : μ → κ → R} (hL : IsParallelLinear d A B L)
    (Γ : ι → ι → ι → R) (u : κ → R) (φ : R →ₐ[ℝ] ℝ)
    {C U : ℝ} (hC : 0 ≤ C) (hcoeff : ∀ b a, |φ (L b a)| ≤ C)
    (k : ℕ) (hu : ∀ p, |φ (jetSection d A Γ u k p)| ≤ U) (p : JetIndex ι μ k) :
    |φ (jetSection d B Γ (arrayLinear L u) k p)| ≤ Fintype.card κ * (C*U) := by
  rw [parallelLinear_jetSection hL Γ u]
  obtain ⟨v,b,rfl⟩ := jetIndexAt_surjective k p
  rw [linearJetCoeff_slice_apply]
  exact abs_arrayLinear_le L _ φ hC hcoeff (fun a => hu (jetIndexAt v a)) b

theorem abs_jetSection_component_le_sqrt [DecidableEq ι] [DecidableEq κ]
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R) (G : κ → κ → R) (u : κ → R) (φ : R →ₐ[ℝ] ℝ)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) (k : ℕ) (p : JetIndex ι κ k) :
    |φ (jetSection d A Γ u k p)| ≤ Real.sqrt (φ (jetSquare d A Γ P G u k)) := by
  rw [jetSquare_eval d A Γ P G u φ hP hG]
  exact abs_array_component_le_sqrt (fun q => φ (jetSection d A Γ u k q)) p

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
