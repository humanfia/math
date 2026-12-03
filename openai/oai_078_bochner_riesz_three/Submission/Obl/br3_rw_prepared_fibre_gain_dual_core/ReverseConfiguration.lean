/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ReverseConfiguration.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Lib.BR3PreparedDualGain

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Lib.BR3PreparedDualGain

/-- Concrete balanced reverse rows form a normalized genuine dual
configuration. Separation is required only on used original points;
all population constants and retained mass costs stay explicit. -/
theorem configuration_of_balanced_reverse {δ η σ Δ M I L C D K R : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (P W : Finset Plane) (F : Plane → Finset Plane) (hW : W.Nonempty)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPs : ∀ x ∈ P, ∀ y ∈ P, (F x).Nonempty → (F y).Nonempty →
      x ≠ y → δ ≤ dist x y)
    (hWb : ∀ l ∈ W, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hWs : ∀ l ∈ W, ∀ l' ∈ W, l ≠ l' → δ ≤ dist l l')
    (hinc : ∀ x ∈ P, ∀ l ∈ F x,
      |Submission.Lib.BR3Incidence.residual x l| ≤ δ)
    (hdeg : ∀ l ∈ W, M ≤ ((reverseFibre P F l).card : ℝ) ∧
      ((reverseFibre P F l).card : ℝ) ≤ 2 * M)
    (hmass : I ≤ L * M * W.card)
    (hforward : ∀ z r, δ ≤ r → r ≤ 1 →
      (∑ x ∈ P, (((F x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ C * r ^ Δ * I)
    (hreverse : ∀ l ∈ W, ∀ z r, δ ≤ r → r ≤ 1 →
      (((reverseFibre P F l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ D * r ^ σ * R)
    (hratio : R ≤ K * M)
    (hpoint : C * L ≤ δ ^ (-η)) (hline : D * K ≤ δ ^ (-η)) :
    Submission.Lib.BR3Incidence.Configuration δ η σ Δ M
      (W.image dual) (Submission.Lib.BR3PreparedDualGain.dualFamily P F) := by
  classical
  let Q := P.filter (fun x => (F x).Nonempty)
  have hQP : Q ⊆ P := filter_subset _ _
  have hreverseEq (l : Plane) : reverseFibre Q F l = reverseFibre P F l := by
    ext x
    simp only [reverseFibre, Q, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, ⟨l, h.2⟩⟩, h.2⟩
  have hWnc : Nonconcentrated δ Δ (δ ^ (-η)) W :=
    (reverse_layer_nonconcentrated hδ hM hC P W F
      (fun l hl => (hdeg l hl).1) hmass hforward).mono_constant hδ hpoint
  have hRnc (l : Plane) (hl : l ∈ W) : Nonconcentrated δ σ (δ ^ (-η)) (reverseFibre Q F l) := by
    rw [hreverseEq]
    exact (reverse_fibre_nonconcentrated hδ hD P F l (hdeg l hl).1 hratio
      (hreverse l hl) hK).mono_constant hδ hline
  have hcfg := reverse_configuration Q W F hW
    (fun x hx => hPb x (hQP hx))
    (fun x hx y hy hne => hPs x (hQP hx) y (hQP hy)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne)
    hWb hWs hWnc (by simpa only [hreverseEq] using hdeg) hRnc
    (fun x hx => hinc x (hQP hx))
  have hfamily : Submission.Lib.BR3PreparedDualGain.dualFamily Q F =
      Submission.Lib.BR3PreparedDualGain.dualFamily P F := by
    funext l
    unfold Submission.Lib.BR3PreparedDualGain.dualFamily
    rw [hreverseEq]
  rw [hfamily] at hcfg
  exact hcfg

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
