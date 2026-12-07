import Submission.P2M.Context_b1f5cf8c4fe04e8d86303a714535eac8
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Linear
                                              
                                           
                                       

open Topology Filter Metric Set

private theorem map_complex_power_zero (n : ℕ) (hn : 0 < n) :
    Filter.map (fun z : ℂ => z ^ n) (𝓝 0) = 𝓝 0 := by
  letI : NeZero n := ⟨hn.ne'⟩
  simpa only [zero_pow hn.ne'] using (Complex.isOpenQuotientMap_pow n).map_nhds_eq (0 : ℂ)

theorem _root_.P2M_Sol_963b5632c8ae477cb26a2695a12ed6fd.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (L : E →L[ℂ] ℂ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hbase : f 0 = g 0)
    (hpf : ∀ᶠ z in 𝓝 (0 : ℂ), L (f z) = L (f 0) + z ^ m)
    (hpg : ∀ᶠ z in 𝓝 (0 : ℂ), L (g z) = L (g 0) + z ^ n) :
    Filter.map f (𝓝 0) = Filter.map g (𝓝 0) ∨
      ∃ U V : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
        ∀ s ∈ U, ∀ t ∈ V, (f s = g t ↔ s = 0 ∧ t = 0) := by
  classical
  by_cases hbranch : ∃ ζ : ℂ, ζ ^ m = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f (ζ * z ^ n) = g (z ^ m)
  · left
    obtain ⟨ζ, hζ, heq⟩ := hbranch
    have hζ0 : ζ ≠ 0 := by
      intro hz
      simpa only [hz, zero_pow hm.ne', zero_ne_one] using hζ
    have hmapζ : Filter.map (fun z : ℂ => ζ * z ^ n) (𝓝 0) = 𝓝 0 := by
      change Filter.map ((fun z : ℂ => ζ * z) ∘ (fun z : ℂ => z ^ n)) (𝓝 0) = _
      rw [← Filter.map_map, map_complex_power_zero n hn, map_mul_left_nhds₀ hζ0, mul_zero]
    calc
      Filter.map f (𝓝 0) = Filter.map (fun z : ℂ => f (ζ * z ^ n)) (𝓝 0) := by
        change Filter.map f (𝓝 0) = Filter.map (f ∘ (fun z : ℂ => ζ * z ^ n)) (𝓝 0)
        rw [← Filter.map_map, hmapζ]
      _ = Filter.map (fun z : ℂ => g (z ^ m)) (𝓝 0) := Filter.map_congr heq
      _ = Filter.map g (𝓝 0) := by
        change Filter.map (g ∘ (fun z : ℂ => z ^ m)) (𝓝 0) = Filter.map g (𝓝 0)
        rw [← Filter.map_map, map_complex_power_zero m hm]
  · right
    let S : Finset ℂ := (Polynomial.nthRoots m (1 : ℂ)).toFinset
    have hS (ζ : ℂ) : ζ ∈ S ↔ ζ ^ m = 1 := by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
    have hne : ∀ ζ ∈ S, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (ζ * z ^ n) ≠ g (z ^ m) := by
      intro ζ hζ
      have hfζ : AnalyticAt ℂ (fun z : ℂ => f (ζ * z ^ n)) 0 := by
        apply AnalyticAt.comp _ (analyticAt_const.mul (analyticAt_id.pow n))
        simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, zero_pow hn.ne', mul_zero] using hf
      have hgm : AnalyticAt ℂ (fun z : ℂ => g (z ^ m)) 0 := by
        apply AnalyticAt.comp _ (analyticAt_id.pow m)
        simpa only [Pi.pow_apply, id_eq, zero_pow hm.ne'] using hg
      exact (hfζ.eventually_eq_or_eventually_ne hgm).resolve_left
        (fun h => hbranch ⟨ζ, (hS ζ).mp hζ, h⟩)
    have hneall : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
        ∀ ζ ∈ S, f (ζ * z ^ n) ≠ g (z ^ m) := by
      simpa only [mem_compl_iff, mem_singleton_iff] using
        (eventually_nhdsWithin_iff.mp ((S.eventually_all).mpr hne))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hneall
    obtain ⟨d, hd, hdprops⟩ := Metric.mem_nhds_iff.mp (hpf.and hpg)
    refine ⟨ball 0 d, ball 0 (min d (r ^ m)), isOpen_ball, mem_ball_self hd,
      isOpen_ball, mem_ball_self (lt_min hd (pow_pos hr m)), ?_⟩
    intro s hs t ht
    constructor
    · intro hst
      have htd : t ∈ ball 0 d := (ball_subset_ball (min_le_left _ _)) ht
      have hstpow : s ^ m = t ^ n := by
        have h := congrArg L hst
        rw [(hdprops hs).1, (hdprops htd).2, hbase] at h
        exact add_left_cancel h
      by_cases ht0 : t = 0
      · refine ⟨?_, ht0⟩
        have hz : s ^ m = 0 := by simpa only [ht0, zero_pow hn.ne'] using hstpow
        by_contra hs0
        exact (pow_ne_zero m hs0) hz
      · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t hm
        have hu0 : u ≠ 0 := by
          intro hz
          apply ht0
          rw [← hu, hz, zero_pow hm.ne']
        have hum : ‖u‖ ^ m < r ^ m := by
          rw [← norm_pow, hu]
          exact (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
        have hur : u ∈ ball 0 r := by
          apply mem_ball_zero_iff.mpr
          exact lt_of_pow_lt_pow_left₀ m hr.le hum
        have hden : (u ^ n) ^ m = t ^ n := by
          rw [← hu, ← pow_mul, ← pow_mul, Nat.mul_comm n m]
        have hζpow : (s / u ^ n) ^ m = 1 := by
          rw [div_pow, hden, hstpow, div_self (pow_ne_zero n ht0)]
        exfalso
        apply hball hur hu0 (s / u ^ n) ((hS _).mpr hζpow)
        rw [div_mul_cancel₀ s (pow_ne_zero n hu0), hu]
        exact hst
    · rintro ⟨rfl, rfl⟩
      exact hbase

