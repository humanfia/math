/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/ModelBridge.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.FrozenR
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ProfileWindow

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile cell)
open scoped Classical

theorem cfg_of_cfrozen {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : CFrozen ρ η s d P m T) : Cfg ρ η s d P m T := by
  obtain ⟨hne, hbox, hsep, hnc, hm, hT⟩ := h
  refine ⟨hne, hbox, hsep, (nonconcentrated_iff _ _ _ _).mpr hnc, hm, ?_⟩
  intro x hx
  obtain ⟨hc, hb, hs, hn, hi⟩ := hT x hx
  exact ⟨hc, hb, hs, (nonconcentrated_iff _ _ _ _).mpr hn, hi⟩

theorem cfrozen_of_cfg {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Cfg ρ η s d P m T) : CFrozen ρ η s d P m T := by
  obtain ⟨hne, hbox, hsep, hnc, hm, hT⟩ := h
  refine ⟨hne, hbox, hsep, (nonconcentrated_iff _ _ _ _).mp hnc, hm, ?_⟩
  intro x hx
  obtain ⟨hc, hb, hs, hn, hi⟩ := hT x hx
  exact ⟨hc, hb, hs, (nonconcentrated_iff _ _ _ _).mp hn, hi⟩

/-- The frozen B predicate, with its successive configuration and profile
premises displayed rather than bundled into `ProfileInput`. -/
def BFrozen (s d b : ℝ) : Prop :=
  ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        CFrozen ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
        (m : ℝ) ≤ ρ ^ (-s - η) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => q k z = q k x)).card = (P.filter (fun z => q k z = q k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => q k z = q k l)).card =
            ((T y).filter (fun z => q k z = q k l')).card) →
        (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d) →
        c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

theorem b_of_bfrozen {s d b : ℝ} (h : BFrozen s d b) : B s d b := by
  obtain ⟨ψ, η, hψ, hη, hbound⟩ := h
  refine ⟨ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨D, c, hD, hc, hB⟩ := hbound N hN
  refine ⟨D, c, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hprofile
  obtain ⟨hcfg, hPsize, hmsize, hpointreg, hlinereg, hprefix⟩ := hprofile
  exact hB ρ hρ hρD hρ1 n hscale hprev q hq P m T (cfrozen_of_cfg hcfg)
    hPsize hmsize hpointreg hlinereg hprefix

theorem blockGrid_eq_of_frozen_formula (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) : q = blockGrid N := by
  funext k x i
  exact hq k x i

theorem regAt_of_frozen_regularity {N n : ℕ} {P : Finset Plane}
    (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋)
    (hreg : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q k z = q k x)).card = (P.filter (fun z => q k z = q k y)).card)
    {k : ℕ} (hk : k ≤ n) : RegAt N k P := by
  have hqe := blockGrid_eq_of_frozen_formula N q hq
  subst q
  exact hreg k hk

/-- The exact original point profile is extracted once, using the frozen
regularity and fine-scale separation. Pencil regularity is not needed. -/
theorem exact_profile_of_frozen_regularity {N n : ℕ} {ρ η s d : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hρ : 0 < ρ) (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hcfg : CFrozen ρ η s d P m T) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋)
    (hreg : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q k z = q k x)).card = (P.filter (fun z => q k z = q k y)).card) :
    Nonempty (ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N)) := by
  exact Submission.Obl.br3_rw_multiscale_of_expansion.exists_grid_exactProfile
    N n hρ hscale P hcfg.1 hcfg.2.1 hcfg.2.2.1
    (fun k hk => regAt_of_frozen_regularity q hq hreg hk)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
