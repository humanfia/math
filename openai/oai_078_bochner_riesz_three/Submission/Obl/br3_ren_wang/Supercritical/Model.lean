-- Adapted from this LOT tree, o209/x0826, commit 74a56657b5b1306f291befe5ae606dfb3b5df86c.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Model.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Supercritical.RateEnvelope
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MainInterface

/-!
Named interfaces for the original sparse, exactly regular source. All grids
are the canonical `blockGrid N`; the literal quantified grid is restored in
`FrozenReduction`. The gain and input tolerance remain before `N`.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Supercritical

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The precise homogeneous estimate of the frozen statement. In the
pencil lower law the population is the original common integer `m`. -/
def AhlforsEstimate (s d b : ℝ) : Prop :=
  ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      MI.CFrozen ρ η s d P m T →
      (∀ x ∈ P, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
        ρ ^ η * r ^ d * P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ)) →
      (∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
        ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ)) →
      c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

/-- A genuine exactly regular source, with no sparse cardinality caps.
Ordinary windows need only these geometric and population fields. -/
structure RegularSource (ρ η s d : ℝ) (N n : ℕ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop where
  cfg : MI.CFrozen ρ η s d P m T
  point_regular : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
    (P.filter (fun z => blockGrid N k z = blockGrid N k x)).card =
      (P.filter (fun z => blockGrid N k z = blockGrid N k y)).card
  pencil_regular : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
    ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
        ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card

/-- The exact geometric, cardinality and regularity assumptions, shared
by the point excess and the supercritical witness. -/
structure Source (ρ η s d : ℝ) (N n : ℕ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop where
  cfg : MI.CFrozen ρ η s d P m T
  point_cap : (P.card : ℝ) ≤ ρ ^ (-d - η)
  pencil_cap : (m : ℝ) ≤ ρ ^ (-s - η)
  point_regular : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
    (P.filter (fun z => blockGrid N k z = blockGrid N k x)).card =
      (P.filter (fun z => blockGrid N k z = blockGrid N k y)).card
  pencil_regular : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
    ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
        ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card

/-- Forget only the sparse caps; the actual geometry and all exact
point and pencil populations are retained. -/
theorem Source.regular {ρ η s d : ℝ} {N n : ℕ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Source ρ η s d N n P m T) :
    RegularSource ρ η s d N n P m T :=
  ⟨h.cfg, h.point_regular, h.pencil_regular⟩

def PointExcess (ρ θ d : ℝ) (N n : ℕ) (P : Finset Plane) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d <
    ((P.image (blockGrid N k)).card : ℝ)

/-- Failure of the upper planar paired cap, with its actual pencil roots. -/
def Supercritical (ρ τ : ℝ) (N n : ℕ) (P : Finset Plane)
    (T : Plane → Finset Plane) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ x ∈ P,
    ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
        ((P.image (blockGrid N a)).card : ℝ) *
        (((T x).image (blockGrid N 0)).card : ℝ) <
      ((P.image (blockGrid N b)).card : ℝ) *
        (((T x).image (blockGrid N (b - a))).card : ℝ)

/-- The bound at fixed constants; the precision and source come last. -/
def TransferAt (s d θ τ γ e η : ℝ) (N : ℕ) (D c : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
  ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
    ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
  ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
    Source ρ η s d N n P m T → PointExcess ρ θ d N n P →
    Supercritical ρ τ N n P T →
    c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ)

/-- Exactly the gain, tolerance and block-length order of o209. -/
def SupercriticalTransfer (s d θ τ γ : ℝ) : Prop :=
  ∃ e η : ℝ, 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ TransferAt s d θ τ γ e η N D c

def AhlforsGainWindow (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ AhlforsEstimate s d ((d + s) / 2 - γ + e)

def NamedStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
  ∀ κ γ : ℝ, 0 < κ → 0 < γ → 2 * κ < γ →
    RateWindow κ γ → AhlforsGainWindow κ γ →
  ∀ s d θ τ : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → 0 < τ →
    τ ≤ min θ γ / 100 → SupercriticalTransfer s d θ τ γ

/-- Middle baseline on every positive strict pair; no artificial window. -/
def GlobalRate (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
    MI.RFrozen s d ((d + s) / 2 - γ)

def GlobalAhlforsGain (γ : ℝ) : Prop :=
  ∀ s d : ℝ, d < 2 - s → γ < (d - s) / 2 → γ ≤ s / 2 →
    ∃ e : ℝ, 0 < e ∧ AhlforsEstimate s d ((d + s) / 2 - γ + e)

/-- A geometric assembly target free of the artificial window boundaries.
Pencils and both excess witnesses are unchanged. -/
def GlobalStatement : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
  ∀ γ : ℝ, 0 < γ → GlobalRate γ → GlobalAhlforsGain γ →
  ∀ s d θ τ : ℝ, 0 < s → s < 1 → s < d → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → 0 < τ →
    τ ≤ min θ γ / 100 → SupercriticalTransfer s d θ τ γ

/-- The global target supplies precisely the original narrow-window input. -/
theorem named_of_global (h : GlobalStatement) : NamedStatement := by
  intro hε hend hHL κ γ hκ hγ hκγ hR hA s d θ τ hs hs1 hsd hd hgap hγs hθ hτ hτsmall
  have hκγ' : κ ≤ γ := by linarith
  apply h hε hend hHL γ hγ
    (fun _ _ hs' hs1' hsd' hd' =>
      global_frozen_middle_bound_of_window hκ hκγ' hR hs' hs1' hsd' hd')
    (fun s' d' hd' hgap' hγs' => ?_)
    s d θ τ (hκ.trans_le hs) (by linarith) (by linarith)
    hd hgap hγs hθ hτ hτsmall
  obtain ⟨hs', hs1', hsd'⟩ := strict_core_mem_window hκ hκγ' hd' hgap' hγs'
  exact hA s' d' hs' hs1'.le hsd'.le hd' hgap' hγs'

end Submission.Obl.br3_ren_wang.Supercritical
