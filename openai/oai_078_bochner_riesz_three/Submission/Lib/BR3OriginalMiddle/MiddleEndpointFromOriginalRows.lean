/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/MiddleEndpointFromOriginalRows.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.MiddleEndpointSource
import Submission.Lib.BR3OriginalMiddle.OriginalPairRowLift
import Submission.Lib.BR3OriginalMiddle.ColumnGroupProducts

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore Submission.Lib.BR3PacketCut
open scoped Classical

/-- Construct the middle/Z source from ACTUAL original finite columns
and an ACTUAL dominated pair direction law. Every product and cap is
on the original column before either row selection or point slicing.
The geometric coordinates may use either common middle-plane chart. -/
theorem middle_endpoint_source_of_original_rows {N M : ℕ} {ρ κ q s z : ℝ}
    (hρ : 0 < ρ) (π : Fin N → Fin M → ℝ) (hp : ∀ x θ, 0 ≤ π x θ)
    (ν : Fin M → ℝ) (hν : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (hcol : ∀ θ, ∑ x, π x θ = ν θ)
    (hpair : ∀ x θ, π x θ ≤ ρ ^ (-κ) * (∑ θ', π x θ') * ν θ)
    (X : Fin N → ℝ) (Y W Z : Fin N → Fin M → ℝ)
    (dc dr slope : Fin M → Fin M → ℝ)
    (hmiddle : ∀ x k, |Y x k| ≤ 1 / 2 ∧ |W x k| ≤ 1 / 2)
    (hcoeff : ∀ k θ, |dc k θ| ≤ 1 / 2 ∧ |dr k θ| ≤ 1 / 2)
    (hslope : ∀ k θ, |slope k θ| ≤ 1)
    (hshear : ∀ x k θ, Z x θ = Z x k + dc k θ * W x k + dr k θ * Y x k + dc k θ * dr k θ * X x)
    (hproduct : ∀ k, 0 < ν k → ∀ a,
      fiberIn (fun x => π x k) univ
          (fun x => fun g => frameGroupCode ρ X (fun x => Y x k) (fun x => W x k) (fun x => Z x k) g x) a * ν k ^ 2 ≤
        ρ ^ (-κ) * ∏ g, fiberIn (fun x => π x k) univ
          (frameGroupCode ρ X (fun x => Y x k) (fun x => W x k) (fun x => Z x k) g) (a g))
    (hcap : ∀ k, 0 < ν k → ∀ tY tW R, ρ ≤ R →
      (∑ x ∈ univ.filter (fun x => |Y x k - tY| ≤ R ∧ |W x k - tW| ≤ R), π x k) ≤
        ρ ^ (-κ) * R ^ q * ν k)
    (hcount : ∀ θ, (((univ.filter (fun x => 0 < π x θ)).image
      (fun x => FiniteBlocks.bin ρ (Z x θ))).card : ℝ) ≤ ρ ^ (-z) * ρ ^ (-κ))
    (pair : Fin M → Fin M → ℝ) (hdir : ∀ k θ, 0 ≤ pair k θ)
    (hdir1 : ∑ k, ∑ θ, pair k θ = 1)
    (hdirdom : ∀ k θ, pair k θ ≤ ρ ^ (-κ) * originalLabelPair π k θ)
    (hsep : ∀ k θ, 0 < pair k θ → (ρ ^ (-κ))⁻¹ ≤ |dc k θ|)
    (hslopeeq : ∀ k θ, 0 < pair k θ → slope k θ = -dr k θ / dc k θ)
    (hdircap : ∀ k t R, ρ ≤ R → R ≤ 1 →
      (∑ θ ∈ univ.filter (fun θ => |slope k θ - t| ≤ R), pair k θ) ≤ ρ ^ (-κ) * R ^ s * ν k) :
    Nonempty (MiddleEndpointSource ρ κ q s z) := by
  have hB : 0 < ρ ^ (-κ) := Real.rpow_pos_of_pos hρ _
  obtain ⟨T⟩ := exists_original_pair_row π hp ν hν hν1 hcol pair hdir hdir1 hB.le hdirdom
  obtain ⟨hμ, hμ1, hjoint, hjoint1, hcomp, hsource⟩ :=
    original_pair_row_lift_spec π hp ν hν hcol hB.le hB.le hpair pair hdirdom T
  let μ := fun x => π x T.pin / ν T.pin
  let joint := fun x θ => T.law θ * conditionalCopyLaw π ((x, T.pin), θ) / originalLabelPair π T.pin θ
  refine ⟨{
    N := N, M := M, p := μ, lam := T.law, joint := joint
    p_nonneg := hμ, p_total := hμ1
    lam_nonneg := T.nonneg, lam_total := T.total
    joint_nonneg := hjoint, joint_total := hjoint1
    comparison := ?_
    X := X, Y := fun x => Y x T.pin, W := fun x => W x T.pin, Z := fun x => Z x T.pin
    target := Z, dc := dc T.pin, dr := dr T.pin, slope := slope T.pin
    middle_bound := fun x => hmiddle x T.pin
    coefficient_bound := hcoeff T.pin
    slope_bound := hslope T.pin
    separated := fun θ hθ => hsep T.pin θ (T.source θ hθ)
    slope_eq := fun θ hθ => hslopeeq T.pin θ (T.source θ hθ)
    product := ?_, middle_cap := ?_, label_cap := ?_
    original := fun θ => univ.filter (fun x => 0 < π x θ)
    original_source := ?_, shear := fun x θ _ => hshear x T.pin θ
    target_card := hcount }⟩
  · intro x θ
    convert hcomp x θ using 1 <;> ring
  · intro a
    have hM : setMass (fun x => π x T.pin) univ = ν T.pin := hcol T.pin
    have hMpos : 0 < setMass (fun x => π x T.pin) univ := hM.symm ▸ T.pin_pos
    have hraw : ∀ a,
        fiberIn (fun x => π x T.pin) univ
            (fun x => fun g => frameGroupCode ρ X (fun x => Y x T.pin) (fun x => W x T.pin) (fun x => Z x T.pin) g x) a *
          setMass (fun x => π x T.pin) univ ^ (3 - 1) ≤
            ρ ^ (-κ) * ∏ g, fiberIn (fun x => π x T.pin) univ
              (frameGroupCode ρ X (fun x => Y x T.pin) (fun x => W x T.pin) (fun x => Z x T.pin) g) (a g) := by
      simpa only [hM, show (3 : ℕ) - 1 = 2 from rfl] using hproduct T.pin T.pin_pos
    have h := normalized_original_column_tuple_product (by omega : 0 < 3)
      (fun x => π x T.pin) hMpos
      (frameGroupCode ρ X (fun x => Y x T.pin) (fun x => W x T.pin) (fun x => Z x T.pin)) hraw a
    simpa only [hM] using h
  · intro tY tW R hR
    change (∑ x ∈ univ.filter (fun x => |Y x T.pin - tY| ≤ R ∧ |W x T.pin - tW| ≤ R), π x T.pin / ν T.pin) ≤ _
    rw [← sum_div]
    exact (div_le_iff₀ T.pin_pos).mpr (hcap T.pin T.pin_pos tY tW R hR)
  · intro t R hR hR1
    have h := T.sum_le (univ.filter (fun θ => |slope T.pin θ - t| ≤ R)) (hdircap T.pin t R hR hR1)
    simpa only [mul_assoc] using h
  · intro x θ hpos
    exact mem_filter.mpr ⟨mem_univ _, (hsource x θ hpos).2.1⟩

end Submission.Lib.BR3OriginalMiddle
