/- Adapted from: here:o088
Whole-fiber conditional counting and nonconcentration, by x0331. -/
import Submission.Lib.BR3Incidence

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Whole fibers supported in individual cells pass a local counting bound to
their union, with exactly the original fiber multiplicity as loss. -/
theorem cell_supported_union_bound {I X B : Type*}
    [DecidableEq I] [DecidableEq X] [DecidableEq B]
    (J : Finset I) (V : I → Finset X) (c : X → B) (tag : I → B) (p : X → Prop)
    [DecidablePred p]
    {C K : ℝ} (hC : 0 ≤ C)
    (hsupport : ∀ j ∈ J, ∀ x ∈ V j, c x = tag j)
    (hmult : ∀ x ∈ J.biUnion V, ((J.filter (fun j => x ∈ V j)).card : ℝ) ≤ K)
    (hlocal : ∀ j ∈ J, (((V j).filter p).card : ℝ) ≤ C * (V j).card)
    (i : B) :
    (((J.biUnion V).filter (fun x => c x = i ∧ p x)).card : ℝ) ≤
      C * K * ((J.biUnion V).filter (fun x => c x = i)).card := by
  classical
  let F := J.biUnion V
  let Ji := J.filter (fun j => tag j = i)
  let W := F.filter (fun x => c x = i)
  have hJV (j : I) (hj : j ∈ Ji) : V j ⊆ W := by
    intro x hx
    obtain ⟨hjJ, htag⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjJ, hx⟩,
      (hsupport j hjJ x hx).trans htag⟩
  have hcover : F.filter (fun x => c x = i ∧ p x) =
      Ji.biUnion (fun j => (V j).filter p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxF, hci, hpx⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hjJ, hxV⟩ := Finset.mem_biUnion.mp hxF
      have htag : tag j = i := (hsupport j hjJ x hxV).symm.trans hci
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjJ, htag⟩,
        Finset.mem_filter.mpr ⟨hxV, hpx⟩⟩
    · intro hx
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxV, hpx⟩ := Finset.mem_filter.mp hx
      have hxW := hJV j hj hxV
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxW).1,
        (Finset.mem_filter.mp hxW).2, hpx⟩
  have hsum : (∑ j ∈ Ji, ((V j).card : ℝ)) ≤ K * W.card := by
    have heq : (∑ j ∈ Ji, ((V j).card : ℝ)) =
        ∑ x ∈ W, ((Ji.filter (fun j => x ∈ V j)).card : ℝ) := by
      calc
        _ = ∑ j ∈ Ji, ∑ x ∈ W, if x ∈ V j then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          exact (Submission.Lib.BR3Incidence.sum_member_card (hJV j hj)).symm
        _ = ∑ x ∈ W, ∑ j ∈ Ji, if x ∈ V j then (1 : ℝ) else 0 := Finset.sum_comm
        _ = _ := by simp only [Finset.sum_boole]
    rw [heq]
    calc
      _ ≤ ∑ _x ∈ W, K := Finset.sum_le_sum (fun x hx =>
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.filter_subset _ _)))).trans
            (hmult x (Finset.mem_filter.mp hx).1))
      _ = K * W.card := by simp [mul_comm]
  calc
    _ = ((Ji.biUnion (fun j => (V j).filter p)).card : ℝ) := by rw [hcover]
    _ ≤ ∑ j ∈ Ji, (((V j).filter p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Ji, C * (V j).card := Finset.sum_le_sum
      (fun j hj => hlocal j (Finset.mem_filter.mp hj).1)
    _ = C * (∑ j ∈ Ji, ((V j).card : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (K * W.card) := mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by ring

/-- Conditional longitudinal nonconcentration of an actual fiber union follows
from whole-fiber support in strips and bounded multiplicity. -/
theorem cell_supported_union_interval_nc {I X B : Type*}
    [DecidableEq I] [DecidableEq X] [DecidableEq B]
    (J : Finset I) (V : I → Finset X) (c : X → B) (tag : I → B) (v : X → ℝ)
    {δ L b K : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hsupport : ∀ j ∈ J, ∀ x ∈ V j, c x = tag j)
    (hmult : ∀ x ∈ J.biUnion V, ((J.filter (fun j => x ∈ V j)).card : ℝ) ≤ K)
    (hNC : ∀ j ∈ J, ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      (((V j).filter (fun x => |v x - z| ≤ R)).card : ℝ) ≤ L * R ^ b * (V j).card)
    (i : B) {z R : ℝ} (hδR : δ ≤ R) (hR1 : R ≤ 1) :
    (((J.biUnion V).filter (fun x => c x = i ∧ |v x - z| ≤ R)).card : ℝ) ≤
      (K * L) * R ^ b * ((J.biUnion V).filter (fun x => c x = i)).card := by
  have hh := cell_supported_union_bound J V c tag (fun x => |v x - z| ≤ R)
    (mul_nonneg hL (Real.rpow_nonneg (hδ.trans_le hδR).le b)) hsupport hmult
    (fun j hj => hNC j hj z R hδR hR1) i
  nlinarith only [hh]

end Submission.Lib.BR3ABCTools
