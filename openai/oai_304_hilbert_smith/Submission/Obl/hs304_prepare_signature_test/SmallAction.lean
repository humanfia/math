import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces

namespace Submission.Obl.hs304_prepare_signature_test

open Filter Topology

noncomputable section

/-- A continuous map on a compact p-adic space moves uniformly little under
one sufficiently small principal subgroup. -/
theorem exists_small_padic_scale (p : ℕ) [Fact p.Prime]
    (X E : Type) [TopologicalSpace X] [CompactSpace X] [PseudoMetricSpace E]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (f : C(X, E)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, ∀ (b : PadicInt p) (x : X),
      dist (f (((p : PadicInt p) ^ r * b) +ᵥ x)) (f x) < ε := by
  have hc : Continuous (fun q : PadicInt p × X =>
      dist (f (q.1 +ᵥ q.2)) (f q.2)) := by fun_prop
  have hev : ∀ᶠ a : PadicInt p in 𝓝 0,
      ∀ x : X, dist (f (a +ᵥ x)) (f x) < ε := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : PadicInt p))
      (P := fun a (x : X) => dist (f (a +ᵥ x)) (f x) < ε)
      (fun (x : X) (_ : x ∈ (Set.univ : Set X)) =>
        (hc.continuousAt (x := (0, x))).eventually
          (gt_mem_nhds (by simpa using hε)))
    simpa using h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨r, fun b x => hball ?_ x⟩
  change dist ((p : PadicInt p) ^ r * b) 0 < δ
  rw [dist_zero_right, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one b)).trans_lt
    (by simpa only [PadicInt.norm_p_pow] using hr)

/-- Restrict a p-adic action along multiplication by a fixed scalar. -/
def scaledAction {p : ℕ} [Fact p.Prime] {X : Type} [AddAction (PadicInt p) X]
    (c : PadicInt p) : AddAction (PadicInt p) X where
  vadd b x := (c * b) +ᵥ x
  zero_vadd x := by
    change (c * 0) +ᵥ x = x
    simp
  add_vadd a b x := by
    change (c * (a + b)) +ᵥ x = (c * a) +ᵥ ((c * b) +ᵥ x)
    rw [mul_add, add_vadd]

theorem continuousVAdd_scaledAction {p : ℕ} [Fact p.Prime]
    {X : Type} [TopologicalSpace X] [AddAction (PadicInt p) X]
    [ContinuousVAdd (PadicInt p) X] (c : PadicInt p) :
    @ContinuousVAdd (PadicInt p) X (scaledAction c).toVAdd
      inferInstance inferInstance := by
  have hc : Continuous (fun q : PadicInt p × X => (c * q.1) +ᵥ q.2) := by fun_prop
  letI : AddAction (PadicInt p) X := scaledAction c
  exact ⟨hc⟩

end

end Submission.Obl.hs304_prepare_signature_test
