import Mathlib

open Filter
open scoped Topology

namespace Submission.Obl.iharm_barycentric_subsolution

/-- A large nonnegative penalty localizes maximizers near a strict maximum on its zero set. -/
lemma compact_penalized_maximizers_subseq {X : Type*} [PseudoMetricSpace X]
    {K S : Set X} {x₀ : X} {F q : X → ℝ}
    (hK : IsCompact K) (hx₀ : x₀ ∈ K) (hS : S ∈ 𝓝 x₀)
    (hF : ContinuousOn F K) (hq : ContinuousOn q K)
    (hq_nonneg : ∀ x ∈ K, 0 ≤ q x) (hq₀ : q x₀ = 0)
    (hstrict : ∀ x ∈ K, q x = 0 → x ≠ x₀ → F x < F x₀) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ x : ℕ → X,
      (∀ k, x k ∈ K ∩ S) ∧
      (∀ k, IsMaxOn (fun y => F y - ((n k : ℝ) + 1) * q y) K (x k)) ∧
      Tendsto x atTop (𝓝 x₀) := by
  classical
  have hmax (k : ℕ) : ∃ x ∈ K, IsMaxOn (fun y => F y - ((k : ℝ) + 1) * q y) K x :=
    hK.exists_isMaxOn ⟨x₀, hx₀⟩ (hF.sub (continuousOn_const.mul hq))
  choose x hxK hxmax using hmax
  obtain ⟨xM, hxMK, hM⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hF
  have hcomp (k : ℕ) : F x₀ ≤ F (x k) - ((k : ℝ) + 1) * q (x k) := by
    have h : F x₀ - ((k : ℝ) + 1) * q x₀ ≤ F (x k) - ((k : ℝ) + 1) * q (x k) :=
      hxmax k hx₀
    simpa only [hq₀, mul_zero, sub_zero] using h
  have hbound (k : ℕ) : q (x k) ≤ (F xM - F x₀) / ((k : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    have hb : F (x k) ≤ F xM := hM (hxK k)
    have hc := hcomp k
    nlinarith
  have hlimbound : Tendsto (fun k : ℕ => (F xM - F x₀) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_const_nhds (x := F xM - F x₀)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hqlim : Tendsto (fun k => q (x k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => hq_nonneg _ (hxK k)) hbound hlimbound
  have hF_lower (k : ℕ) : F x₀ ≤ F (x k) :=
    (hcomp k).trans (sub_le_self _ (mul_nonneg (by positivity) (hq_nonneg _ (hxK k))))
  obtain ⟨w, hwK, n, hn, hxw⟩ := hK.tendsto_subseq hxK
  have hxwK : Tendsto (x ∘ n) atTop (𝓝[K] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxw, .of_forall fun k => hxK (n k)⟩
  have hqw : q w = 0 := tendsto_nhds_unique
    ((hq w hwK).tendsto.comp hxwK) (hqlim.comp hn.tendsto_atTop)
  have hFw : F x₀ ≤ F w := ge_of_tendsto
    ((hF w hwK).tendsto.comp hxwK) (.of_forall fun k => hF_lower (n k))
  have hw : w = x₀ := by
    by_contra hne
    exact (not_lt_of_ge hFw) (hstrict w hwK hqw hne)
  subst w
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hxw.eventually hS)
  have hshift : Tendsto (fun k : ℕ => k + m) atTop atTop := tendsto_add_atTop_nat m
  refine ⟨fun k => n (k + m), ?_, fun k => x (n (k + m)), ?_, ?_, ?_⟩
  · intro a b hab
    exact hn (Nat.add_lt_add_right hab m)
  · intro k
    exact ⟨hxK _, hm _ (Nat.le_add_left _ _)⟩
  · intro k
    exact hxmax _
  · exact hxw.comp hshift

end Submission.Obl.iharm_barycentric_subsolution
