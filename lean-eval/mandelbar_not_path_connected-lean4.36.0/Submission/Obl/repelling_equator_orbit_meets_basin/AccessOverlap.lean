import Submission.Port.RealIrreducible
import Mathlib

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- A compact connection away from the landing point turns the cut-point property
of a ray into intersections with any other access to that point. -/
lemma cutpoint_mem_access {K D : Set ℂ} {z : ℂ} {e : ℝ → ℂ} {B a b y : ℝ}
    {γ : ℝ → ℂ}
    (he : ContinuousOn e (Iio B)) (hei : InjOn e (Iio B))
    (heK : ∀ t < B, e t ∈ K)
    (hγ : ContinuousOn γ (uIcc a b)) (hγK : ∀ t ∈ uIcc a b, γ t ∈ K)
    (hγa : γ a = z)
    (hD : IsPreconnected D) (hDK : D ⊆ K) (hγb : γ b ∈ D)
    {d : ℝ} (hd : d < B) (hed : e d ∈ D) (hyd : y + 1 ≤ d)
    (hyD : e y ∉ D)
    (hcut : ∀ C : Set ℂ, C ⊆ K → IsPreconnected C → z ∈ C →
      e (y + 1) ∈ C → e y ∈ C) :
    ∃ t ∈ uIcc a b, γ t = e y := by
  let A := γ '' uIcc a b
  let L := e '' Icc (y + 1) d
  have hyB : y < B := by linarith
  have hLB : Icc (y + 1) d ⊆ Iio B := fun t ht => lt_of_le_of_lt ht.2 hd
  have hAc : IsPreconnected A := isPreconnected_uIcc.image γ hγ
  have hLc : IsPreconnected L := isPreconnected_Icc.image e (he.mono hLB)
  have hAb : γ b ∈ A := mem_image_of_mem γ (right_mem_uIcc)
  have hLd : e d ∈ L := mem_image_of_mem e (right_mem_Icc.mpr hyd)
  have hAD : IsPreconnected (A ∪ D) := hAc.union' ⟨γ b, hAb, hγb⟩ hD
  have hC : IsPreconnected (A ∪ D ∪ L) :=
    hAD.union' ⟨e d, Or.inr hed, hLd⟩ hLc
  have hCK : A ∪ D ∪ L ⊆ K := by
    rintro w ((hw | hw) | hw)
    · obtain ⟨t, ht, rfl⟩ := hw
      exact hγK t ht
    · exact hDK hw
    · obtain ⟨t, ht, rfl⟩ := hw
      exact heK t (hLB ht)
  have hzC : z ∈ A ∪ D ∪ L := by
    exact Or.inl (Or.inl (hγa ▸ mem_image_of_mem γ (left_mem_uIcc)))
  have hyC : e (y + 1) ∈ A ∪ D ∪ L :=
    Or.inr (mem_image_of_mem e (left_mem_Icc.mpr hyd))
  rcases hcut _ hCK hC hzC hyC with (hyA | hyD') | hyL
  · obtain ⟨t, ht, heq⟩ := hyA
    exact ⟨t, ht, heq⟩
  · exact (hyD hyD').elim
  · obtain ⟨t, ht, heq⟩ := hyL
    have hty : t = y := hei (hLB ht) hyB heq
    linarith [ht.1]

/-- Far enough along a ray landing at `z`, compact portions of an access that
avoid `z` cannot account for its cut points. -/
lemma cutpoint_mem_access_near {K D : Set ℂ} {z : ℂ} {e γ : ℝ → ℂ}
    {B a b d : ℝ} {P : ℝ → Prop}
    (he : ContinuousOn e (Iio B)) (hei : InjOn e (Iio B))
    (heK : ∀ t < B, e t ∈ K) (het : Tendsto e atBot (𝓝 z))
    (hγ : ContinuousOn γ (uIcc a b)) (hγK : ∀ t ∈ uIcc a b, γ t ∈ K)
    (hγa : γ a = z) (hγne : ∀ t ∈ uIcc a b, t ≠ a → γ t ≠ z)
    (hD : IsPreconnected D) (hDc : IsCompact D) (hDK : D ⊆ K)
    (hzD : z ∉ D) (hγb : γ b ∈ D) (hd : d < B) (hed : e d ∈ D)
    (hcut : ∀ y < B - 1, P y → ∀ C : Set ℂ, C ⊆ K → IsPreconnected C →
      z ∈ C → e (y + 1) ∈ C → e y ∈ C) :
    ∀ ε > 0, ∀ᶠ y in atBot, P y → ∃ t ∈ uIcc a b, |t - a| < ε ∧ γ t = e y := by
  intro ε hε
  let S := uIcc a b ∩ {t : ℝ | ε ≤ |t - a|}
  let A := γ '' S
  have hSc : IsCompact S := isCompact_uIcc.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have hAc : IsCompact A := hSc.image_of_continuousOn (hγ.mono inter_subset_left)
  have hzA : z ∉ A := by
    rintro ⟨t, ht, heq⟩
    have hta : t ≠ a := by
      intro hta
      have hdist : ε ≤ |t - a| := ht.2
      simp only [hta, sub_self, abs_zero] at hdist
      linarith
    exact hγne t ht.1 hta heq
  have havoid : ∀ᶠ y in atBot, e y ∉ D ∪ A :=
    het.eventually ((hDc.union hAc).isClosed.isOpen_compl.mem_nhds
      (show z ∉ D ∪ A from fun hz => hz.elim hzD hzA))
  filter_upwards [havoid, eventually_lt_atBot (B - 1), eventually_lt_atBot (d - 1)]
    with y hy hyB hyd hyP
  obtain ⟨t, ht, heq⟩ := cutpoint_mem_access he hei heK hγ hγK hγa hD hDK
    hγb hd hed (by linarith) (fun hm => hy (Or.inl hm)) (hcut y hyB hyP)
  refine ⟨t, ht, ?_, heq⟩
  by_contra hn
  exact hy (Or.inr ⟨t, ⟨ht, le_of_not_gt hn⟩, heq⟩)

/-- Accumulating cut points force accumulating overlap with an access connected
to the ray away from the landing point. -/
lemma access_overlap_of_bypass {K D : Set ℂ} {z : ℂ} {e γ : ℝ → ℂ}
    {B a b d : ℝ} {P : ℝ → Prop}
    (he : ContinuousOn e (Iio B)) (hei : InjOn e (Iio B))
    (heK : ∀ t < B, e t ∈ K) (het : Tendsto e atBot (𝓝 z))
    (hγ : ContinuousOn γ (uIcc a b)) (hγK : ∀ t ∈ uIcc a b, γ t ∈ K)
    (hγa : γ a = z) (hγne : ∀ t ∈ uIcc a b, t ≠ a → γ t ≠ z)
    (hD : IsPreconnected D) (hDc : IsCompact D) (hDK : D ⊆ K)
    (hzD : z ∉ D) (hγb : γ b ∈ D) (hd : d < B) (hed : e d ∈ D)
    (hcut : ∀ y < B - 1, P y → ∀ C : Set ℂ, C ⊆ K → IsPreconnected C →
      z ∈ C → e (y + 1) ∈ C → e y ∈ C)
    (hacc : ∀ X : ℝ, ∃ q < X, ∃ᶠ y : ℝ in 𝓝[≠] q, P y) :
    ∀ ε > 0, ∀ X : ℝ, ∃ q < X,
      ∃ᶠ y : ℝ in 𝓝[≠] q, ∃ t ∈ uIcc a b, |t - a| < ε ∧ γ t = e y := by
  intro ε hε X
  have hnear := cutpoint_mem_access_near he hei heK het hγ hγK hγa hγne hD hDc
    hDK hzD hγb hd hed hcut ε hε
  obtain ⟨Y, hY⟩ := eventually_atBot.mp hnear
  obtain ⟨q, hq, hfreq⟩ := hacc (min X Y)
  refine ⟨q, lt_of_lt_of_le hq (min_le_left _ _), ?_⟩
  have hqY : q < Y := lt_of_lt_of_le hq (min_le_right _ _)
  have hyY : ∀ᶠ y in 𝓝[≠] q, y < Y :=
    (eventually_lt_nhds hqY).filter_mono nhdsWithin_le_nhds
  exact (hfreq.and_eventually hyY).mono (fun y hy => hY y hy.2.le hy.1)

/-- The identity theorem promotes finite accumulating intersections to a whole
real tail in a regular analytic access. The return time of the access is irrelevant. -/
lemma analytic_access_contains_tail {Ψ E : ℂ → ℂ} {z : ℂ} {a B : ℝ}
    (hΨ : ∀ x : ℝ, x < B → AnalyticAt ℂ Ψ (x : ℂ))
    (ht : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z))
    (hE : AnalyticAt ℂ E (a : ℂ)) (hEa : E (a : ℂ) = z)
    (hd : deriv E (a : ℂ) ≠ 0)
    (hover : ∀ ε > 0, ∀ X : ℝ, ∃ q < X,
      ∃ᶠ y : ℝ in 𝓝[≠] q, ∃ t : ℝ, |t - a| < ε ∧ E (t : ℂ) = Ψ (y : ℂ)) :
    ∀ δ > 0, ∃ T : ℝ, ∀ y < T,
      ∃ t : ℝ, |t - a| < δ ∧ E (t : ℂ) = Ψ (y : ℂ) := by
  let σ := hE.hasStrictDerivAt.localInverse E (deriv E (a : ℂ)) (a : ℂ) hd
  have hσ : AnalyticAt ℂ σ z := by
    rw [← hEa]
    exact hE.analyticAt_localInverse hd
  have hleft : ∀ᶠ w in 𝓝 (a : ℂ), σ (E w) = w :=
    hE.hasStrictDerivAt.eventually_left_inverse hd
  have hright : ∀ᶠ w in 𝓝 z, E (σ w) = w := by
    rw [← hEa]
    exact hE.hasStrictDerivAt.eventually_right_inverse hd
  have hσz : σ z = (a : ℂ) := hEa ▸ hleft.self_of_nhds
  obtain ⟨ε, hε, hεleft⟩ := Metric.eventually_nhds_iff.mp hleft
  have hσnear : ∀ᶠ y : ℝ in atBot, AnalyticAt ℂ σ (Ψ (y : ℂ)) :=
    ht.eventually hσ.eventually_analyticAt
  obtain ⟨Y, hY⟩ := eventually_atBot.mp hσnear
  let X := min B Y
  let f : ℝ → ℝ := fun y => (σ (Ψ (y : ℂ))).im
  have hfa : AnalyticOnNhd ℝ f (Iio X) := by
    intro y hy
    have hcomp : AnalyticAt ℂ (fun w => σ (Ψ w)) (y : ℂ) :=
      (hY y (le_trans hy.le (min_le_right _ _))).comp
        (hΨ y (lt_of_lt_of_le hy (min_le_left _ _)))
    exact (Complex.imCLM.analyticAt _).comp
      (hcomp.restrictScalars.comp (Complex.ofRealCLM.analyticAt y))
  obtain ⟨q, hq, hqfreq⟩ := hover ε hε X
  have hfzero : ∃ᶠ y : ℝ in 𝓝[≠] q, f y = 0 := by
    apply hqfreq.mono
    rintro y ⟨t, htnear, heq⟩
    have hσEt : σ (E (t : ℂ)) = (t : ℂ) :=
      hεleft (by simpa only [dist_eq_norm, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] using htnear)
    dsimp [f]
    rw [← heq, hσEt, ofReal_im]
  have hfzeroAll : ∀ y < X, f y = 0 :=
    hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Iio hq hfzero
  have hσt : Tendsto (fun y : ℝ => σ (Ψ (y : ℂ))) atBot (𝓝 (a : ℂ)) := by
    simpa only [hσz, Function.comp_def] using hσ.continuousAt.tendsto.comp ht
  intro δ hδ
  have hnear : ∀ᶠ y : ℝ in atBot, dist (σ (Ψ (y : ℂ))) (a : ℂ) < δ :=
    hσt.eventually (Metric.ball_mem_nhds _ hδ)
  have hall : ∀ᶠ y : ℝ in atBot,
      ∃ t : ℝ, |t - a| < δ ∧ E (t : ℂ) = Ψ (y : ℂ) := by
    filter_upwards [hnear, ht.eventually hright, eventually_lt_atBot X] with y hy hrighty hyX
    have hre : ((σ (Ψ (y : ℂ))).re : ℂ) = σ (Ψ (y : ℂ)) := by
      exact Complex.ext (by simp) (by simpa only [ofReal_im] using (hfzeroAll y hyX).symm)
    refine ⟨(σ (Ψ (y : ℂ))).re, ?_, ?_⟩
    · have hnorm : dist (((σ (Ψ (y : ℂ))).re : ℂ)) (a : ℂ) < δ := by
        rwa [hre]
      simpa only [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hnorm
    · rw [hre]
      exact hrighty
  obtain ⟨T, hT⟩ := eventually_atBot.mp hall
  exact ⟨T, fun y hy => hT y hy.le⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
