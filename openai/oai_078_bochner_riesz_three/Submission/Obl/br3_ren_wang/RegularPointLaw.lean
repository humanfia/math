import Submission.Obl.br3_ren_wang.WeightedPointRegularization
import Submission.Obl.br3_ren_wang.PointReweighting

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedTreeSelection

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped Classical

noncomputable local instance pointLawDecidableEq : DecidableEq Plane := Classical.decEq _

/-- An actual dominated law on the original finite atom space whose
point marginal is uniform and exactly regular. The conditional law on
each retained point fiber is the original one, by `conditional_fiber_lift`.
All choices of block length and cutoff precede the atom space and law. -/
theorem exists_regular_point_law {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∃ n : ℕ,
        1 / (2 : ℝ) ^ (J * n) ≤ δ / 4 ∧
        δ / 4 < 1 / (2 : ℝ) ^ (J * (n - 1)) ∧
        ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ),
          (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
          ∀ (P : Finset Plane) (point : Ω → Plane), P.Nonempty →
            (∀ ω, point ω ∈ P) →
            (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
            (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) →
            ∃ (Q : Finset Plane) (q : Ω → ℝ), Q ⊆ P ∧ Q.Nonempty ∧
              q = PointReweighting.lift p point Q ∧
              (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω) = 1 ∧
              (∀ ω, q ω ≤ δ ^ (-ε) * p ω) ∧
              (∀ x : Plane, fiberMass q point x = if x ∈ Q then 1 / (Q.card : ℝ) else 0) ∧
              (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
                (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
                  (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) := by
  obtain ⟨J, hJ, D, hD, hreg⟩ := exists_weighted_point_regularization hε
  refine ⟨J, hJ, D, hD, ?_⟩
  intro δ hδ hδD
  obtain ⟨n, hlo, hhi, hregn⟩ := hreg δ hδ hδD
  refine ⟨n, hlo, hhi, ?_⟩
  intro Ω _ p hp hp1 P point hP hpoint hbox hsep
  have hmass : ∑ x ∈ P, fiberMass p point x = 1 := by
    have hh := sum_fiberwise_of_maps_to (s := (univ : Finset Ω)) (t := P)
      (g := point) (fun ω _ => hpoint ω) p
    simpa only [fiberMass, sum_filter, hp1] using hh
  obtain ⟨Q, hQP, hQ, hQreg, hdom⟩ := hregn P (fiberMass p point) hP hbox hsep
    (fun _ _ => fiberMass_nonneg p hp point _) hmass
  have hK : 0 < δ ^ (-ε) := Real.rpow_pos_of_pos hδ _
  have hpos : ∀ x ∈ Q, 0 < fiberMass p point x := by
    intro x hx
    have hh := hdom x hx
    have hleft : 0 < 1 / (Q.card : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hQ.card_pos)
    nlinarith only [hh, hleft, hK]
  have himage : Q ⊆ univ.image point := by
    intro x hx
    by_contra hn
    have hz : fiberMass p point x = 0 := by
      unfold fiberMass
      apply sum_eq_zero
      intro ω _
      rw [if_neg]
      intro hω
      exact hn (mem_image.mpr ⟨ω, mem_univ _, hω⟩)
    exact (hpos x hx).ne' hz
  refine ⟨Q, PointReweighting.lift p point Q, hQP, hQ, rfl,
    PointReweighting.lift_nonneg p hp point Q,
    PointReweighting.sum_lift p point Q hQ hpos himage,
    PointReweighting.lift_le p hp point Q hQ hK hdom,
    PointReweighting.fiberMass_lift_point p point Q hQ hpos, hQreg⟩

end Submission.Obl.br3_ren_wang.WeightedTreeSelection
