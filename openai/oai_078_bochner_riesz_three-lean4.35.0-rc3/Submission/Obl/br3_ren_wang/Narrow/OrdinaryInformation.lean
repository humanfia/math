-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/OrdinaryInformation.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/OrdinaryInformation.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.PrefixWindows
import Submission.Obl.br3_ren_wang.Narrow.EntropyRestriction

/-!
Ordinary window information on the original and retained laws. The
configuration bound may be any supplied R or classical estimate, and the
pencil dimension may come from the original prefix-count certificate.
The robust weighted bound and its finite good-set interpretation are
both imported from accepted o207.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)

/-- A hereditary extra point condition, such as binary prefix control,
may be kept through the actual weighted-window pruning argument. -/
theorem regular_window_information_of_extra_bound {ρ η s d A σ v η' X θ δ : ℝ}
    {N n a b J : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (hcfg : CFrozen ρ η s d P m T)
    (hreg : ∀ k : ℕ, k ≤ n → RegAt N k P)
    (hab : a ≤ b) (hb : b ≤ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ)
    (Extra : Finset Plane → Prop) (hmono : ∀ Q Q', Q ⊆ Q' → Extra Q' → Extra Q)
    (hbound : ∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
      Adm (wmesh N a b) η' 8 σ v Q m' V → Extra Q → X * m' ≤ ((Q.biUnion V).card : ℝ))
    (hW : ∀ x₀ ∈ P, WCfg (wmesh N a b) A 8 σ v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀))
    (hExtra : ∀ x₀ ∈ P, Extra (wY N a b P x₀))
    (hδη : 4 / δ * A ≤ (wmesh N a b) ^ (-η')) (hδX : 4 < δ * X * θ) :
    Real.log (1 / θ) *
        (1 - (J * δ + 36 / (wmesh N a b) ^ 2 * (1 / 2 : ℝ) ^ J)) - 1 ≤
      information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  have hm := hcfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (hcfg.2.2.2.2.2 x hx).1
  have hmesh : wmesh N a b ≤ 1 := by
    have hh := mesh_mono N (Nat.zero_le (b - a))
    simp only [mesh, Nat.mul_zero, pow_zero, div_one] at hh
    dsimp only [wmesh, mesh]
    linarith
  apply window_information_ge hab hcfg.1 hm hcard (hreg b hb)
    (Real.log_nonneg (by rwa [one_div, one_le_inv₀ hθ]))
  intro x₀ hx₀
  have he : Real.exp (-Real.log (1 / θ)) = θ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hθ]
  rw [he]
  exact bad_mass_le (wmesh_pos N a b) hmesh hθ hδ Extra hmono
    hbound (hW x₀ hx₀) (hExtra x₀ hx₀) hδη hδX J

/-- A hereditary extra point condition, such as binary prefix control,
may be kept through the actual weighted-window pruning argument. -/
theorem Source.window_information_of_extra_bound {ρ η s d A σ v η' X θ δ : ℝ}
    {N n a b J : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hab : a ≤ b) (hb : b ≤ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ)
    (Extra : Finset Plane → Prop) (hmono : ∀ Q Q', Q ⊆ Q' → Extra Q' → Extra Q)
    (hbound : ∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
      Adm (wmesh N a b) η' 8 σ v Q m' V → Extra Q → X * m' ≤ ((Q.biUnion V).card : ℝ))
    (hW : ∀ x₀ ∈ P, WCfg (wmesh N a b) A 8 σ v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀))
    (hExtra : ∀ x₀ ∈ P, Extra (wY N a b P x₀))
    (hδη : 4 / δ * A ≤ (wmesh N a b) ^ (-η')) (hδX : 4 < δ * X * θ) :
    Real.log (1 / θ) *
        (1 - (J * δ + 36 / (wmesh N a b) ^ 2 * (1 / 2 : ℝ) ^ J)) - 1 ≤
      information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  exact regular_window_information_of_extra_bound h.cfg h.point_regular hab hb
    hθ hθ1 hδ Extra hmono hbound hW hExtra hδη hδX

/-- One concrete weighted window and one admissible configuration bound
give its conditional information lower bound. -/
theorem Source.window_information_of_bound {ρ η s d A σ v η' X θ δ : ℝ}
    {N n a b J : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hab : a ≤ b) (hb : b ≤ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ)
    (hbound : ∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
      Adm (wmesh N a b) η' 8 σ v Q m' V → X * m' ≤ ((Q.biUnion V).card : ℝ))
    (hW : ∀ x₀ ∈ P, WCfg (wmesh N a b) A 8 σ v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀))
    (hδη : 4 / δ * A ≤ (wmesh N a b) ^ (-η')) (hδX : 4 < δ * X * θ) :
    Real.log (1 / θ) *
        (1 - (J * δ + 36 / (wmesh N a b) ^ 2 * (1 / 2 : ℝ) ^ J)) - 1 ≤
      information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  have hm := h.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (h.cfg.2.2.2.2.2 x hx).1
  have hmesh : wmesh N a b ≤ 1 := by
    have hh := mesh_mono N (Nat.zero_le (b - a))
    simp only [mesh, Nat.mul_zero, pow_zero, div_one] at hh
    dsimp only [wmesh, mesh]
    linarith
  apply window_information_ge hab h.cfg.1 hm hcard (h.point_regular b hb)
    (Real.log_nonneg (by rwa [one_div, one_le_inv₀ hθ]))
  intro x₀ hx₀
  have he : Real.exp (-Real.log (1 / θ)) = θ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hθ]
  rw [he]
  exact bad_mass_le (wmesh_pos N a b) hmesh hθ hδ
    (fun _ => True) (fun _ _ _ _ => trivial)
    (fun Q m' V hV _ => hbound Q m' V hV) (hW x₀ hx₀) trivial hδη hδX J

/-- The same concrete window estimate after a small original incidence
mass loss, without any regularity assumption on the retained rows. -/
theorem Source.retained_window_information_of_bound
    {ρ η s d A σ v η' X θ δ ε : ℝ}
    {N n a b J : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (h : Source ρ η s d N n P m T)
    (hρ : 0 < ρ) (hab : a ≤ b) (hb : b ≤ n)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ)
    (hbound : ∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
      Adm (wmesh N a b) η' 8 σ v Q m' V → X * m' ≤ ((Q.biUnion V).card : ℝ))
    (hW : ∀ x₀ ∈ P, WCfg (wmesh N a b) A 8 σ v (wY N a b P x₀)
      (wSp N a b P T x₀) (wν N a b P T m x₀))
    (hδη : 4 / δ * A ≤ (wmesh N a b) ^ (-η')) (hδX : 4 < δ * X * θ)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hdom : ∀ ω, (1 - ε) * q ω ≤ unif P m) :
    Real.log (1 / θ) *
        (1 - (J * δ + 36 / (wmesh N a b) ^ 2 * (1 / 2 : ℝ) ^ J)) - 1 -
        4 * ε * (d + s + 2 * η) * Real.log (1 / ρ) - 2 * Real.log 2 ≤
      information (tableMeasure q) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
  exact h.retained_information_ge hρ q hq hq1 hε hε1 hdom _ _ _
    (h.window_information_of_bound hab hb hθ hθ1 hδ hbound hW hδη hδX)

end Submission.Obl.br3_ren_wang.Narrow
