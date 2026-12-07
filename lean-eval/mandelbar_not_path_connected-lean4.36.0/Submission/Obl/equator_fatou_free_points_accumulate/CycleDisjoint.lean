import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.ChainLemma
import Submission.Obl.equator_fatou_free_points_accumulate.CycleAssembly

/-!
# Disjoint closures of the cycle components, given no fixed point on `∂U₁`

The five cycle components `fcomp c (f^[k] c)`, `k < 5`, are pairwise distinct (their points
converge to the distinct cycle points `f^[k] z`). Two distinct components share at most one
frontier point (touching-chain lemma with two links). If two cycle components touch, the
`f`-cycle produces a cyclic chain of five touching cycle components; either its touching
points are distinct on each link (excluded by the chain lemma), or they all coincide, giving
a fixed point of `f` on the frontier of the characteristic component.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- A point fixed by `F^[d]` and by `F^[5]`, with `5 ∤ d`, is fixed by `F`. -/
private lemma cd_fixed_of_periodic {F : ℂ → ℂ} {q : ℂ} {d : ℕ} (hd : d % 5 ≠ 0)
    (h1 : F^[d] q = q) (h5 : F^[5] q = q) : F q = q := by
  have hg : IsPeriodicPt F (Nat.gcd d 5) q := IsPeriodicPt.gcd h1 h5
  have hcop : Nat.gcd d 5 = 1 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega))
  rw [hcop] at hg
  exact hg

/-- If `F^[d]` permutes cyclically the points `F^[k * d] q` (`k < 5`) and two consecutive ones
coincide, then `q` is fixed by `F^[d]`. -/
private lemma cd_iter_fix {F : ℂ → ℂ} {q : ℂ} {d a : ℕ} (h5 : F^[5 * d] q = q) (ha : a ≤ 5)
    (h : F^[a * d] q = F^[(a + 1) * d] q) : F^[d] q = q := by
  have hr : F^[d] (F^[a * d] q) = F^[a * d] q := by
    rw [← Function.iterate_add_apply, show d + a * d = (a + 1) * d by ring, ← h]
  have hrq : F^[a * d] q = q := by
    have h1 : F^[d * (5 - a)] (F^[a * d] q) = F^[a * d] q := by
      rw [Function.iterate_mul F d (5 - a)]
      exact Function.iterate_fixed hr _
    rw [← Function.iterate_add_apply,
      show d * (5 - a) + a * d = 5 * d by
        rw [mul_comm d (5 - a), ← Nat.add_mul, Nat.sub_add_cancel ha],
      h5] at h1
    exact h1.symm
  calc F^[d] q = F^[d] (F^[a * d] q) := by rw [hrq]
    _ = F^[a * d] q := hr
    _ = q := hrq

/-- Iterates map closures of cycle components to closures of cycle components. -/
private lemma cd_mapsTo_closure {c : ℂ} (hc : c ∈ interior (filledJulia c)) (a n : ℕ) :
    MapsTo ((Tantibar c)^[n]) (closure (fcomp c ((Tantibar c)^[a] c)))
      (closure (fcomp c ((Tantibar c)^[n + a] c))) := by
  have h := mapsTo_closure_fcomp c (iterate_mem_interior hc a) n
  rwa [← Function.iterate_add_apply] at h

/-- Equal cycle components stay equal along the orbit. -/
private lemma cd_shift {c : ℂ} (hc : c ∈ interior (filledJulia c)) {a b : ℕ}
    (h : fcomp c ((Tantibar c)^[a] c) = fcomp c ((Tantibar c)^[b] c)) (n : ℕ) :
    fcomp c ((Tantibar c)^[n + a] c) = fcomp c ((Tantibar c)^[n + b] c) := by
  have h1 : (Tantibar c)^[a] c ∈ fcomp c ((Tantibar c)^[b] c) := by
    rw [← h]
    exact mem_fcomp (iterate_mem_interior hc a)
  have h2 := mapsTo_fcomp c (iterate_mem_interior hc b) n h1
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h2
  exact fcomp_eq_of_mem h2

/-- Orbits in the characteristic component converge to `z` under `f^10`. -/
lemma cd_char_tendsto {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w : ℂ} (hw : w ∈ fcomp c c) :
    Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) := by
  rw [← basin_component_eq_fcomp hinj hfix hper hd hd2 ht] at hw
  exact interior_subset (connectedComponentIn_subset _ _ hw)

/-- Cycle components with indices distinct modulo 5 are distinct. -/
lemma cd_ne {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    (hc : c ∈ interior (filledJulia c)) {a b : ℕ} (hab : a % 5 ≠ b % 5) :
    fcomp c ((Tantibar c)^[a] c) ≠ fcomp c ((Tantibar c)^[b] c) := by
  intro h
  have h1 := cd_shift hc h (4 * b)
  have h2 : fcomp c ((Tantibar c)^[4 * b + b] c) = fcomp c c := by
    rw [fcomp_iterate_char_mod_five hg hc (4 * b + b), show (4 * b + b) % 5 = 0 by omega,
      Function.iterate_zero_apply]
  have hmem : (Tantibar c)^[4 * b + a] c ∈ fcomp c c := by
    rw [← h2, ← h1]
    exact mem_fcomp (iterate_mem_interior hc _)
  have he5 : (4 * b + a) % 5 ≠ 0 := by omega
  have hcont : Continuous ((Tantibar c)^[4 * b + a]) :=
    (Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar c).iterate _
  have t1 := cd_char_tendsto hinj hfix hper hd hd2 ht hmem
  have t2 := cd_char_tendsto hinj hfix hper hd hd2 ht (mem_fcomp hc)
  have t3 : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] ((Tantibar c)^[4 * b + a] c)) atTop
      (𝓝 ((Tantibar c)^[4 * b + a] z)) := by
    refine ((hcont.tendsto z).comp t2).congr fun n => ?_
    show (Tantibar c)^[4 * b + a] ((Tantibar c)^[10 * n] c) =
      (Tantibar c)^[10 * n] ((Tantibar c)^[4 * b + a] c)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.add_comm (4 * b + a) (10 * n)]
  have hez : (Tantibar c)^[4 * b + a] z = z := tendsto_nhds_unique t3 t1
  exact hper 1 one_pos (by norm_num) (cd_fixed_of_periodic he5 hez hfix)

/-- A common closure point of two distinct Fatou components lies on both frontiers. -/
lemma cd_frontier {c v w p : ℂ} (hne : fcomp c v ≠ fcomp c w)
    (h1 : p ∈ closure (fcomp c v)) (h2 : p ∈ closure (fcomp c w)) :
    p ∈ frontier (fcomp c v) ∧ p ∈ frontier (fcomp c w) := by
  have hpK : p ∉ interior (filledJulia c) := by
    intro hpi
    exact hne ((fcomp_eq_of_mem_closure hpi h1).symm.trans (fcomp_eq_of_mem_closure hpi h2))
  refine ⟨⟨h1, fun h => hpK ?_⟩, ⟨h2, fun h => hpK ?_⟩⟩
  · exact fcomp_subset_interior c v (interior_subset h)
  · exact fcomp_subset_interior c w (interior_subset h)

/-- The chain lemma for Fatou components. -/
private lemma cd_chain_false {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {m : ℕ} (hm : 2 ≤ m) (pt : ℕ → ℂ) (hpt : ∀ i, pt i ∈ interior (filledJulia c))
    (hne : ∀ i j, i < m → j < m → i ≠ j → fcomp c (pt i) ≠ fcomp c (pt j))
    (p : ℕ → ℂ)
    (hp : ∀ i, i < m → p i ∈ frontier (fcomp c (pt i)) ∧
      p i ∈ frontier (fcomp c (pt ((i + 1) % m))))
    (hdist : ∀ i, i < m → p ((i + m - 1) % m) ≠ p i) : False := by
  have hKcpt : IsCompact (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c
  have hAunb : ¬ Bornology.IsBounded (filledJulia c)ᶜ := by
    intro hb
    apply NormedSpace.unbounded_univ ℂ ℂ
    rw [← Set.union_compl_self (filledJulia c)]
    exact hKcpt.isBounded.union hb
  have hfrA : ∀ i, frontier (fcomp c (pt i)) ⊆ closure (filledJulia c)ᶜ := by
    intro i w hw
    have h1 := ((Submission.Obl.parabolic_basin_jordan_boundary.frontier_connectedComponentIn_subset_frontier
      isOpen_interior (pt i)).trans frontier_interior_subset) hw
    rw [frontier_eq_closure_inter_closure] at h1
    exact h1.2
  exact jordan_chain_false (K := filledJulia c)
    (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c)
    (Submission.Obl.parabolic_basin_jordan_boundary.isConnected_compl_filledJulia c).isPreconnected
    hAunb hm (fun i => fcomp c (pt i))
    (fun i => (fcomp_jordanModel hinj hfix hper hd hd2 ht (hpt i)).some)
    (fun i => closure_fcomp_subset c (pt i)) hfrA
    (fun i j hi hj hij => by
      by_contra h
      exact hne i j hi hj hij (fcomp_eq_of_not_disjoint h))
    p hp hdist

/-- Two distinct Fatou components have at most one common frontier point. -/
private lemma cd_touch_unique {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {v w : ℂ} (hv : v ∈ interior (filledJulia c)) (hw : w ∈ interior (filledJulia c))
    (hne : fcomp c v ≠ fcomp c w) {p p' : ℂ}
    (hp : p ∈ frontier (fcomp c v) ∧ p ∈ frontier (fcomp c w))
    (hp' : p' ∈ frontier (fcomp c v) ∧ p' ∈ frontier (fcomp c w)) : p = p' := by
  by_contra hpp
  refine cd_chain_false hinj hfix hper hd hd2 ht (m := 2) le_rfl
    (fun i => if i = 0 then v else w) (fun i => by split_ifs; exacts [hv, hw])
    ?_ (fun i => if i = 0 then p else p') ?_ ?_
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · simpa using hne
    · simpa using hne.symm
    · exact absurd rfl hij
  · intro i hi
    interval_cases i
    · simpa using hp
    · simpa using And.symm hp'
  · intro i hi
    interval_cases i
    · simpa using Ne.symm hpp
    · simpa using hpp

/-- Distinct cycle components have disjoint closures, provided no fixed point of `f` lies on the
frontier of the characteristic component. -/
theorem cycle_closures_disjoint_of_noFix {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    (hNoFix : ∀ q : ℂ, Tantibar c q = q → q ∉ frontier (fcomp c c)) :
    ∀ i j : ℕ, i < 5 → j < 5 →
      fcomp c ((Tantibar c)^[i] c) ≠ fcomp c ((Tantibar c)^[j] c) →
      Disjoint (closure (fcomp c ((Tantibar c)^[i] c))) (closure (fcomp c ((Tantibar c)^[j] c))) := by
  intro i j hi hj hij
  have hc : c ∈ interior (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.criticalTail_subset_interior_filledJulia
      hinj hfix hd hd2 ht ⟨0, rfl⟩
  have hpt : ∀ k : ℕ, (Tantibar c)^[k] c ∈ interior (filledJulia c) :=
    fun k => iterate_mem_interior hc k
  have hmodeq : ∀ a b : ℕ, a % 5 = b % 5 →
      fcomp c ((Tantibar c)^[a] c) = fcomp c ((Tantibar c)^[b] c) := by
    intro a b h
    rw [fcomp_iterate_char_mod_five hg hc a, fcomp_iterate_char_mod_five hg hc b, h]
  have hne : ∀ a b : ℕ, a % 5 ≠ b % 5 →
      fcomp c ((Tantibar c)^[a] c) ≠ fcomp c ((Tantibar c)^[b] c) :=
    fun a b h => cd_ne hinj hfix hper hd hd2 ht hg hc h
  rw [Set.disjoint_left]
  intro q₀ hq₀i hq₀j
  have hij' : i ≠ j := by
    rintro rfl
    exact hij rfl
  -- push the touching point to the characteristic component
  obtain ⟨d, hd5, q, hq0, hqd⟩ : ∃ d : ℕ, d % 5 ≠ 0 ∧ ∃ q : ℂ,
      q ∈ closure (fcomp c ((Tantibar c)^[0] c)) ∧
      q ∈ closure (fcomp c ((Tantibar c)^[d] c)) := by
    refine ⟨5 - i + j, by omega, (Tantibar c)^[5 - i] q₀, ?_, cd_mapsTo_closure hc j (5 - i) hq₀j⟩
    have h := cd_mapsTo_closure hc i (5 - i) hq₀i
    rwa [hmodeq (5 - i + i) 0 (by omega)] at h
  have hne0d : fcomp c ((Tantibar c)^[0] c) ≠ fcomp c ((Tantibar c)^[d] c) := hne 0 d (by omega)
  have hfrq := cd_frontier hne0d hq0 hqd
  -- `f^5` fixes the touching point
  have hgq : (Tantibar c)^[5] q = q := by
    have h1 := cd_mapsTo_closure hc 0 5 hq0
    have h2 := cd_mapsTo_closure hc d 5 hqd
    rw [hmodeq (5 + 0) 0 (by omega)] at h1
    rw [hmodeq (5 + d) d (by omega)] at h2
    exact cd_touch_unique hinj hfix hper hd hd2 ht (hpt 0) (hpt d) hne0d
      (cd_frontier hne0d h1 h2) hfrq
  have h5d : (Tantibar c)^[5 * d] q = q := by
    rw [Function.iterate_mul (Tantibar c) 5 d]
    exact Function.iterate_fixed hgq d
  -- the touching points along the cycle
  have hpk : ∀ k : ℕ, (Tantibar c)^[k * d] q ∈ frontier (fcomp c ((Tantibar c)^[k * d] c)) ∧
      (Tantibar c)^[k * d] q ∈ frontier (fcomp c ((Tantibar c)^[k * d + d] c)) := by
    intro k
    have h1 := cd_mapsTo_closure hc 0 (k * d) hq0
    have h2 := cd_mapsTo_closure hc d (k * d) hqd
    rw [Nat.add_zero] at h1
    exact cd_frontier (hne _ _ (by omega)) h1 h2
  by_cases hA : ∀ k, k < 5 → (Tantibar c)^[((k + 5 - 1) % 5) * d] q ≠ (Tantibar c)^[k * d] q
  · -- a cyclic chain of five touching components with distinct touching points
    refine cd_chain_false hinj hfix hper hd hd2 ht (m := 5) (by norm_num)
      (fun k => (Tantibar c)^[k * d] c) (fun k => hpt _) ?_ (fun k => (Tantibar c)^[k * d] q)
      ?_ hA
    · intro a b ha hb hab
      apply hne
      interval_cases a <;> interval_cases b <;> omega
    · intro k hk
      refine ⟨(hpk k).1, ?_⟩
      show (Tantibar c)^[k * d] q ∈ frontier (fcomp c ((Tantibar c)^[((k + 1) % 5) * d] c))
      rw [hmodeq (((k + 1) % 5) * d) (k * d + d)
        (by rw [Nat.mod_mul_mod, Nat.add_mul, Nat.one_mul])]
      exact (hpk k).2
  · -- two consecutive touching points coincide: a fixed point on the frontier of `U₁`
    obtain ⟨k, hk, hkeq⟩ : ∃ k, k < 5 ∧
        (Tantibar c)^[((k + 5 - 1) % 5) * d] q = (Tantibar c)^[k * d] q := by
      by_contra hcon
      exact hA fun k hk heq => hcon ⟨k, hk, heq⟩
    have hcons : (Tantibar c)^[((k + 5 - 1) % 5) * d] q =
        (Tantibar c)^[((k + 5 - 1) % 5 + 1) * d] q := by
      rw [hkeq]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [show (0 + 5 - 1) % 5 + 1 = 5 by norm_num, h5d, Nat.zero_mul,
          Function.iterate_zero_apply]
      · rw [show (k + 5 - 1) % 5 + 1 = k by omega]
    have hdq : (Tantibar c)^[d] q = q := cd_iter_fix h5d (by omega) hcons
    have hfq : Tantibar c q = q := cd_fixed_of_periodic hd5 hdq hgq
    exact hNoFix q hfq hfrq.1

/-- **o073 from the absence of fixed points on `∂U₁` and tail avoidance.** -/
theorem equator_accumulation_of_noFix_and_tail_avoid
    {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hΨlim : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hfilled : ∀ x : ℝ, x < -R → Ψ (x : ℂ) ∈ filledJulia c)
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    (hNoFix : ∀ q : ℂ, Tantibar c q = q → q ∉ frontier (fcomp c c))
    (hTail : ¬ ∃ B : ℝ, ∀ x : ℝ, x < B → Ψ (x : ℂ) ∈ closure (fcomp c c)) :
    ∀ X : ℝ, ∃ b : ℝ, b < X ∧ ∃ᶠ x in 𝓝[≠] b,
      x < -R - 1 ∧ ∀ v ∈ interior (filledSet c),
        Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filledSet c)) v) :=
  equator_accumulation_of_cycle_disjoint_and_tail_avoid hinj hfix hper hd hd2 ht hΨ hΨi hΨeq
    hΨlim hfilled hg
    (cycle_closures_disjoint_of_noFix hinj hfix hper hd hd2 ht hg hNoFix) hTail

end Submission.Obl.equator_fatou_free_points_accumulate
