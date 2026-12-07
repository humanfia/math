import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Parameters
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.ManyScales
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Numerics
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Dyadic
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.SourceCounts
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.GlobalSource
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse.Mass
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.CoarsePruning
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.UniformPruning
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Assembly
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.CollisionBudgets
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.RetainedSizes
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.UniformGain
set_option linter.unusedVariables false

open Submission.Obl.br3_rw_interior_pruned_spatial_collision

/-!
# `Submission.br3_rw_interior_pruned_spatial_collision`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_interior_pruned_spatial_collision/`
belong to this obligation.
-/

theorem Submission.br3_rw_interior_pruned_spatial_collision : (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun q : ℝ → E → Fin 2 → ℤ => (fun p : ℝ → E → ℤ => (fun U : ℝ → ℝ → ℝ → Finset E → Prop => (fun L : ℝ → ℝ → ℝ → Finset E → Prop => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun R : ℝ → ℝ → ℝ → Prop => (fun G : ℝ → ℝ → ℝ → Prop => (fun V : ℝ → Finset E → ℕ → (E → Finset E) → ℝ => (fun W : ℝ → ℝ → Finset E → ℕ → (E → Finset E) → ℝ => (fun A : ℝ → ℝ → ℝ → Prop => (∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ, k ≤ s → s ≤ 1-k → s+k ≤ d → d ≤ 2-s → R s d (s+e)) → (∀ s : ℝ, 0 < s → s < 1 → R s (2-s) 1) → ∀ κ γ : ℝ, 0 < κ → 0 < γ → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d ≤ 2-s → R s d ((d+s)/2-γ)) → ∀ s d : ℝ, κ ≤ s → s < 1-κ → s+κ < d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → ¬ G s d ((d+s)/2-γ) → A s d ((d+s)/2-γ)) (fun s d t => ∀ ζ : ℝ, 0 < ζ → ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D → ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T, C ρ η s d P m T ∧ L ρ η d P ∧ (∀ x ∈ P, L ρ η s (T x)) ∧ ((P.biUnion T).card : ℝ) < ρ^(-(t+e))*m ∧ ∃ b : ℝ, β ≤ b ∧ b ≤ 1/2 ∧ ρ^(b*(s+ζ)) ≤ W (ρ^b) (ρ^(1-b)) P m T ∧ ∀ j : Fin 2 → ℤ, (((P.filter (fun x => ∃ l ∈ T x, q (ρ^(1-b)) l=j)).image (q (ρ^(1-b)))).card : ℝ) ≤ ρ^(-e)*(ρ^(1-b))^(t-d))) (fun h a P m T => ∑ i ∈ P.image (q a), (((P.filter (fun x => q a x=i)).card : ℝ)/P.card)*V h (P.filter (fun x => q a x=i)) m T)) (fun h P m T => ∑ k ∈ (P.biUnion T).image (p h), ((∑ x ∈ P, (((T x).filter (fun l => p h l=k)).card : ℝ))/((P.card : ℝ)*m))^2)) (fun s d t => ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ P m T, C ρ η s d P m T → L ρ η d P → (∀ x ∈ P, L ρ η s (T x)) → ρ^(-(t+e))*m ≤ ((P.biUnion T).card : ℝ))) (fun s d t => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ P m T, C ρ η s d P m T → c*ρ^(-t+α)*m ≤ ((P.biUnion T).card : ℝ))) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ U ρ η d P ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ U ρ η s (T x) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (fun ρ η a S => ∀ x ∈ S, ∀ r, ρ ≤ r → r ≤ 1 → ρ^η*r^a*S.card ≤ ((S.filter (fun y => dist y x ≤ r)).card : ℝ))) (fun ρ η a S => ∀ z r, ρ ≤ r → r ≤ 1 → ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^a*S.card)) (fun r l => ⌊u l 0/r⌋)) (fun r x j => ⌊u x j/r⌋)) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i) := by
  change EpsilonFamily → EndpointFamily → ∀ κ γ : ℝ, 0 < κ → 0 < γ →
    WindowRate κ γ → ∀ s d : ℝ, κ ≤ s → s < 1 - κ → s + κ < d →
      d < 2 - s → γ < (d - s) / 2 → γ ≤ s / 2 →
      ¬ Submission.Lib.BR3TwoSided.FixedGain s d ((d + s) / 2 - γ) →
      PrunedCollisionFamily s d ((d + s) / 2 - γ)
  intro hE hEnd κ γ hκ hγ hR s d hsκ hs hd hds hγgap hγs hG ζ hζ
  have hs0 : 0 < s := hκ.trans_le hsκ
  have hd0 : 0 < d := by linarith
  have hs2 : s ≤ 2 := by linarith
  have hd2 : d ≤ 2 := by linarith
  have hRate := hR s d hsκ hs.le hd.le hds.le
  apply prunedCollisionAt_of_dyadic_gain
  · intro eCap heCap
    exact Rate.pruned_source_family hs0.le hs2 hd0.le hd2 hRate hG heCap
  · obtain ⟨σ, hσ, hσζ, _, hsσ1, hRaised⟩ :=
      hR.shift_s hκ hsκ hs hd hds hζ
    exact Rate.dyadicCollisionGain_of_raised hs0 (by linarith) (by linarith) hsσ1.le
      hd0.le hd2 (by linarith) (by linarith) hRate hRaised
