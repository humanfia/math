import Mathlib

namespace Submission.Obl.iharm_sum_regularization

open Filter Topology Set

lemma sum_tendstoUniformlyOn {V : Type*} {N : ℕ}
    {F : ℕ → Fin N → V → ℝ} {g : Fin N → V → ℝ}
    {K : Set (Fin N → V)} {Kj : Fin N → Set V}
    (hK : ∀ y ∈ K, ∀ j, y j ∈ Kj j)
    (hlim : ∀ j, TendstoUniformlyOn (fun n => F n j) (g j) atTop (Kj j)) :
    TendstoUniformlyOn (fun n y => ∑ j, F n j (y j))
      (fun y => ∑ j, g j (y j)) atTop K := by
  classical
  have hj : ∀ j, TendstoUniformlyOn (fun n y => F n j (y j))
      (fun y => g j (y j)) atTop K := fun j =>
    ((hlim j).comp (fun y : Fin N → V => y j)).mono (fun y hy => hK y hy j)
  have hsum (s : Finset (Fin N)) :
      TendstoUniformlyOn (fun n y => ∑ j ∈ s, F n j (y j))
        (fun y => ∑ j ∈ s, g j (y j)) atTop K := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds).tendstoUniformlyOn_const K
    | @insert j s hjs ih =>
      convert (hj j).add ih using 1 <;> ext <;> simp [Finset.sum_insert hjs]
  simpa using hsum Finset.univ

/-- Uniform perturbations of a compact strict maximum have nearby maximizers. -/
lemma compact_maximizers_subseq {X : Type*} [PseudoMetricSpace X]
    {K S : Set X} {x₀ : X} {F : ℕ → X → ℝ} {f : X → ℝ}
    (hK : IsCompact K) (hx₀ : x₀ ∈ K) (hS : S ∈ 𝓝 x₀)
    (hF : ∀ n, ContinuousOn (F n) K) (hf : ContinuousOn f K)
    (hlim : TendstoUniformlyOn F f atTop K)
    (hstrict : ∀ y ∈ K, y ≠ x₀ → f y < f x₀) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ x : ℕ → X,
      (∀ k, x k ∈ K ∩ S) ∧ (∀ k, IsMaxOn (F (n k)) K (x k)) ∧
      Tendsto x atTop (𝓝 x₀) := by
  classical
  have hmax : ∀ n, ∃ x ∈ K, IsMaxOn (F n) K x :=
    fun n => hK.exists_isMaxOn ⟨x₀, hx₀⟩ (hF n)
  choose x hxK hxmax using hmax
  obtain ⟨w, hwK, n, hn, hxw⟩ := hK.tendsto_subseq hxK
  have hlimn : TendstoUniformlyOn (fun k => F (n k)) f atTop K :=
    fun u hu => hn.tendsto_atTop.eventually (hlim u hu)
  have hxwK : Tendsto (x ∘ n) atTop (𝓝[K] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxw, .of_forall fun k => hxK (n k)⟩
  have hlimx : Tendsto (fun k => F (n k) (x (n k))) atTop (𝓝 (f w)) :=
    hlimn.tendstoLocallyUniformlyOn.tendsto_comp (hf w hwK) hwK hxwK
  have hlim₀ : Tendsto (fun k => F (n k) x₀) atTop (𝓝 (f x₀)) :=
    (hlim.tendsto_at hx₀).comp hn.tendsto_atTop
  have hle : f x₀ ≤ f w := le_of_tendsto_of_tendsto hlim₀ hlimx
    (.of_forall fun k => hxmax (n k) hx₀)
  have hw : w = x₀ := by
    by_contra hne
    exact (not_lt_of_ge hle) (hstrict w hwK hne)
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

end Submission.Obl.iharm_sum_regularization
