import Submission.Obl.br3_restricted_root_packet_bounds.Cap
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

open Finset
open br3_restricted_root_packet_bounds (Plane capSet)

/-- The four centers in an oriented rectangle cover. -/
noncomputable def capShift (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane)
    (α β : ℝ) (tag : Bool × Bool) : Plane :=
  z + (U.toLinearIsometryEquiv rfl).symm
    (WithLp.toLp 2 ![if tag.1 then α else -α, if tag.2 then β else -β])

/-- The doubled cap is covered by four translates of the original cap. -/
theorem mem_capSet_double {U : Plane →ₗᵢ[ℝ] Plane} {z v : Plane} {α β : ℝ}
    (hv : v ∈ capSet U z (2 * α) (2 * β)) :
    ∃ tag : Bool × Bool, v ∈ capSet U (capShift U z α β tag) α β := by
  obtain ⟨s, hs⟩ := Submission.Lib.BR3Transport.interval_two_cover hv.1
  obtain ⟨t, ht⟩ := Submission.Lib.BR3Transport.interval_two_cover hv.2
  refine ⟨(s, t), ?_⟩
  have hvec : U (v - capShift U z α β (s, t)) =
      U (v - z) - WithLp.toLp 2 ![if s then α else -α, if t then β else -β] := by
    let e := U.toLinearIsometryEquiv rfl
    change e (v - (z + e.symm _)) = e (v - z) - _
    rw [sub_add_eq_sub_sub, map_sub, e.apply_symm_apply]
  change |(U (v - capShift U z α β (s, t))) 0| ≤ α ∧
    |(U (v - capShift U z α β (s, t))) 1| ≤ β
  rw [hvec]
  exact ⟨hs, ht⟩

/-- Any bound on the mass of every exact cap gives a fourfold bound on a
doubled cap, for every finite subset. -/
theorem cap_mass_double {ι : Type*} (V : ι → Plane) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (U : Plane →ₗᵢ[ℝ] Plane) (α β E : ℝ)
    (hcap : ∀ (s : Finset ι) (z : Plane),
      (∀ i ∈ s, V i ∈ capSet U z α β) → ∑ i ∈ s, μ i ≤ E)
    (s : Finset ι) (z : Plane)
    (hs : ∀ i ∈ s, V i ∈ capSet U z (2 * α) (2 * β)) :
    ∑ i ∈ s, μ i ≤ 4 * E := by
  classical
  have hp (i : ι) (hi : i ∈ s) :
      μ i ≤ ∑ tag : Bool × Bool,
        if V i ∈ capSet U (capShift U z α β tag) α β then μ i else 0 := by
    obtain ⟨tag, htag⟩ := mem_capSet_double (hs i hi)
    have h := single_le_sum (f := fun tag : Bool × Bool =>
      if V i ∈ capSet U (capShift U z α β tag) α β then μ i else 0)
      (fun tag _ => by
        split_ifs
        · exact hμ i
        · exact le_rfl) (mem_univ tag)
    simpa only [ite_eq_left htag] using h
  calc
    _ ≤ ∑ i ∈ s, ∑ tag : Bool × Bool,
        if V i ∈ capSet U (capShift U z α β tag) α β then μ i else 0 :=
      sum_le_sum hp
    _ = ∑ tag : Bool × Bool,
        ∑ i ∈ s.filter (fun i => V i ∈ capSet U (capShift U z α β tag) α β), μ i := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _tag : Bool × Bool, E := by
      apply sum_le_sum
      intro tag _
      apply hcap
      intro i hi
      exact (mem_filter.mp hi).2
    _ = _ := by simp

/-- Repeated four-cap covering handles any fixed dyadic enlargement. -/
theorem cap_mass_pow_two {ι : Type*} (V : ι → Plane) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (U : Plane →ₗᵢ[ℝ] Plane) (α β E : ℝ)
    (hcap : ∀ (s : Finset ι) (z : Plane),
      (∀ i ∈ s, V i ∈ capSet U z α β) → ∑ i ∈ s, μ i ≤ E)
    (k : ℕ) (s : Finset ι) (z : Plane)
    (hs : ∀ i ∈ s, V i ∈ capSet U z (2 ^ k * α) (2 ^ k * β)) :
    ∑ i ∈ s, μ i ≤ 4 ^ k * E := by
  induction k generalizing s z with
  | zero => simpa using hcap s z (by simpa using hs)
  | succ k ih =>
    have h := cap_mass_double V μ hμ U (2 ^ k * α) (2 ^ k * β) (4 ^ k * E)
      (fun s z hs => ih s z hs) s z (by
        simpa only [pow_succ, mul_assoc, mul_comm (2 : ℝ), mul_left_comm (2 : ℝ)] using hs)
    simpa only [pow_succ, mul_assoc, mul_comm (4 : ℝ), mul_left_comm (4 : ℝ)] using h

/-- A fixed enlargement of every oriented cap costs only a fixed constant. -/
theorem exists_cap_enlargement_constant (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type*} (V : ι → Plane) (μ : ι → ℝ),
      (∀ i, 0 ≤ μ i) → ∀ (U : Plane →ₗᵢ[ℝ] Plane) (α β E : ℝ),
      0 ≤ α → 0 ≤ β →
      (∀ (s : Finset ι) (z : Plane),
        (∀ i ∈ s, V i ∈ capSet U z α β) → ∑ i ∈ s, μ i ≤ E) →
      ∀ (s : Finset ι) (z : Plane),
      (∀ i ∈ s, V i ∈ capSet U z (C * α) (C * β)) →
      ∑ i ∈ s, μ i ≤ K * E := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨4 ^ k, by positivity, ?_⟩
  intro ι V μ hμ U α β E hα hβ hcap s z hs
  apply cap_mass_pow_two V μ hμ U α β E hcap k s z
  intro i hi
  exact ⟨(hs i hi).1.trans (mul_le_mul_of_nonneg_right hk.le hα),
    (hs i hi).2.trans (mul_le_mul_of_nonneg_right hk.le hβ)⟩

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
