import Submission.Obl.RankLinearSegment.Defs

namespace Submission.Obl.RankLinearSegment

variable {n : ℕ} {G : Type*} [Group G]

lemma coeff_of_outside_eq_nil {A : Finset (Fin n)} {W : List (Fin n × Bool)}
    (h : outside A W = []) : Coeff A W := by
  intro d hd
  by_contra hmem
  have hm : d ∈ outside A W := List.mem_filter.mpr ⟨hd, by simp [hmem]⟩
  simpa [h] using hm

lemma middle_value {x : Fin n → G} {L M R : List (Fin n × Bool)}
    {u : Fin n} {b : Bool}
    (h : value x (L ++ [(u,!b)] ++ M ++ [(u,b)] ++ R) = 1)
    (hgap : value x (R ++ L) = 1) : value x M = 1 := by
  have hgap' : value x R * value x L = 1 := by
    simpa only [value_append] using hgap
  have hR : value x R = (value x L)⁻¹ := (mul_eq_one_iff_eq_inv).mp hgap'
  have hinv : value x [(u,!b)] = (value x [(u,b)])⁻¹ := by
    cases b <;> simp [value]
  have he : value x L * (value x [(u,b)])⁻¹ * value x M * value x [(u,b)] *
      (value x L)⁻¹ = 1 := by
    simpa only [value_append, hinv, hR] using h
  have hh := congrArg (fun g => value x [(u,b)] * (value x L)⁻¹ * g *
    value x L * (value x [(u,b)])⁻¹) he
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel] using hh

/-- A linearly reduced null word with exterior letters has a null infix,
    still with exterior letters, which is reduced at every cyclic cut. -/
lemma null_cyclic_core (x : Fin n → G) (A : Finset (Fin n))
    (W : List (Fin n × Bool)) (hr : Reduced x A W) (hw : value x W = 1)
    (hc : 0 < (outside A W).length) :
    ∃ C, C <:+: W ∧ value x C = 1 ∧ 0 < (outside A C).length ∧ Cyclic x A C := by
  classical
  have hmain : ∀ (k : ℕ) (W : List (Fin n × Bool)),
      Reduced x A W → value x W = 1 → 0 < (outside A W).length → W.length = k →
      ∃ C, C <:+: W ∧ value x C = 1 ∧ 0 < (outside A C).length ∧ Cyclic x A C := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro W hr hw hc hlen
      by_cases hcyc : Cyclic x A W
      · exact ⟨W, ⟨[], [], by simp⟩, hw, hc, hcyc⟩
      · simp only [Cyclic, Reduced, ne_eq] at hcyc
        push Not at hcyc
        obtain ⟨pre, post, hW, before, inside, after, u, b, he, hu, hi, hv⟩ := hcyc
        rcases pair_across_rotation he with ⟨L, R, hpair⟩ | ⟨L, M, R, hpair, hgap⟩
        · exact False.elim (hr L inside R u b (hW.trans hpair) hu hi hv)
        · have hpair' : W = L ++ [(u,!b)] ++ M ++ [(u,b)] ++ R := hW.trans hpair
          have hm : value x M = 1 := middle_value (by rw [← hpair']; exact hw)
            (by rw [← hgap]; exact hv)
          have hMW : M <:+: W := ⟨L ++ [(u,!b)], [(u,b)] ++ R, by
            simpa only [List.append_assoc] using hpair'.symm⟩
          have hrM := reduced_of_infix hMW hr
          have hcM : 0 < (outside A M).length := by
            by_contra hpos
            have hz : outside A M = [] := List.length_eq_zero_iff.mp (by omega)
            have hred := hr L M R u (!b) (by simpa using hpair') hu
              (coeff_of_outside_eq_nil hz)
            exact hred hm
          have hlt : M.length < k := by
            have hl := congrArg List.length hpair'
            simp only [List.length_append, List.length_singleton] at hl
            omega
          obtain ⟨C, hCM, hC, hcC, hcycC⟩ := ih M.length hlt M hrM hm hcM rfl
          exact ⟨C, hCM.trans hMW, hC, hcC, hcycC⟩
  exact hmain W.length W hr hw hc rfl

end Submission.Obl.RankLinearSegment
