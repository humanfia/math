import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.ClassifyPetal
import Submission.Obl.equator_fatou_free_points_accumulate.JordanComp
import Submission.Obl.equator_fatou_free_points_accumulate.NoMerge

/-!
# o073 from disjointness of the cycle closures and tail avoidance

All components of `interior K` are Jordan domains eventually mapped into the characteristic
component `fcomp c c`, and touching components never merge. Hence two distinct components with
a common closure point would, after enough iterates, give two distinct cycle components
`fcomp c (f^[i] c)`, `fcomp c (f^[j] c)` (i, j < 5) with a common closure point. So
disjointness of the five cycle closures gives disjointness of all component closures.

A component closure containing a whole far equator tail contains its limit `z`, which also
lies on the boundary of `fcomp c c`; by the disjointness of all component closures it is the
closure of `fcomp c c`, which is excluded by the tail-avoidance hypothesis. The Sierpinski
reduction of `Reduction.lean` then gives the accumulation of Fatou-free parameters.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- The critical value lies in `interior K`. -/
lemma ca_c_mem_interior {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    c ∈ interior (filledJulia c) :=
  Submission.Obl.parabolic_basin_jordan_boundary.criticalTail_subset_interior_filledJulia
    hinj hfix hd hd2 ht ⟨0, rfl⟩

/-- The critical point lies in `interior K`, since its image `c` does. -/
lemma ca_zero_mem_interior {c : ℂ} (hc : c ∈ interior (filledJulia c)) :
    (0 : ℂ) ∈ interior (filledJulia c) := by
  apply (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
    c 0 1).mp
  simpa [Tantibar] using hc

/-- The characteristic component is invariant under `f^5`, hence the cycle components are
indexed modulo 5. -/
theorem fcomp_iterate_char_mod_five {c : ℂ}
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    (hc : c ∈ interior (filledJulia c)) (n : ℕ) :
    fcomp c ((Tantibar c)^[n] c) = fcomp c ((Tantibar c)^[n % 5] c) := by
  have hk : (Tantibar c)^[5 * (n / 5)] c ∈ fcomp c c := by
    rw [Function.iterate_mul]
    exact (hg.iterate (n / 5)) (mem_fcomp hc)
  have h1 : (Tantibar c)^[n] c = (Tantibar c)^[n % 5] ((Tantibar c)^[5 * (n / 5)] c) := by
    rw [← Function.iterate_add_apply, Nat.mod_add_div]
  rw [h1]
  exact fcomp_eq_of_mem (mapsTo_fcomp c hc (n % 5) hk)

/-- Distinct Fatou components have disjoint closures, given that the cycle components do. -/
theorem fcomp_closures_disjoint {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    (hDC5 : ∀ i j : ℕ, i < 5 → j < 5 →
      fcomp c ((Tantibar c)^[i] c) ≠ fcomp c ((Tantibar c)^[j] c) →
      Disjoint (closure (fcomp c ((Tantibar c)^[i] c))) (closure (fcomp c ((Tantibar c)^[j] c))))
    {v w : ℂ} (hv : v ∈ interior (filledJulia c)) (hw : w ∈ interior (filledJulia c))
    (hne : fcomp c v ≠ fcomp c w) :
    Disjoint (closure (fcomp c v)) (closure (fcomp c w)) := by
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  have h0 : (0 : ℂ) ∈ interior (filledJulia c) := ca_zero_mem_interior hc
  have hclass : ∀ u ∈ interior (filledJulia c), ∃ m : ℕ, (Tantibar c)^[m] u ∈ fcomp c c :=
    fun u hu => interior_eventually_mem_char hinj hfix hper hd hd2 ht hu
  rw [Set.disjoint_left]
  intro p hpv hpw
  -- Touching components never merge along the orbit.
  have hstep : ∀ n : ℕ, fcomp c ((Tantibar c)^[n] v) ≠ fcomp c ((Tantibar c)^[n] w) := by
    intro n
    induction n with
    | zero => exact hne
    | succ n ih =>
      have hvn := iterate_mem_interior hv n
      have hwn := iterate_mem_interior hw n
      have hvn1 : Tantibar c ((Tantibar c)^[n] v) ∈ interior (filledJulia c) := by
        have h1 := iterate_mem_interior hv (n + 1)
        rwa [Function.iterate_succ_apply'] at h1
      have key := fcomp_no_merge h0 hvn hwn
        (fcomp_jordan hinj hfix hper hd hd2 ht hclass hvn1) ih
        ⟨_, mapsTo_closure_fcomp c hv n hpv, mapsTo_closure_fcomp c hw n hpw⟩
      rwa [Function.iterate_succ_apply', Function.iterate_succ_apply']
  -- After enough iterates both components are cycle components.
  obtain ⟨a, ha⟩ := hclass v hv
  obtain ⟨b, hb⟩ := hclass w hw
  have hva : fcomp c ((Tantibar c)^[a + b] v) = fcomp c ((Tantibar c)^[b % 5] c) := by
    have h1 : (Tantibar c)^[a + b] v = (Tantibar c)^[b] ((Tantibar c)^[a] v) := by
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [h1, fcomp_eq_of_mem (mapsTo_fcomp c hc b ha), fcomp_iterate_char_mod_five hg hc b]
  have hwb : fcomp c ((Tantibar c)^[a + b] w) = fcomp c ((Tantibar c)^[a % 5] c) := by
    rw [Function.iterate_add_apply, fcomp_eq_of_mem (mapsTo_fcomp c hc a hb),
      fcomp_iterate_char_mod_five hg hc a]
  have hneN := hstep (a + b)
  rw [hva, hwb] at hneN
  have hpv' := mapsTo_closure_fcomp c hv (a + b) hpv
  have hpw' := mapsTo_closure_fcomp c hw (a + b) hpw
  rw [hva] at hpv'
  rw [hwb] at hpw'
  exact Set.disjoint_left.mp (hDC5 (b % 5) (a % 5) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) hneN) hpv' hpw'

/-- **o073 from cycle disjointness and tail avoidance.** -/
theorem equator_accumulation_of_cycle_disjoint_and_tail_avoid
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
    (hDC5 : ∀ i j : ℕ, i < 5 → j < 5 →
      fcomp c ((Tantibar c)^[i] c) ≠ fcomp c ((Tantibar c)^[j] c) →
      Disjoint (closure (fcomp c ((Tantibar c)^[i] c))) (closure (fcomp c ((Tantibar c)^[j] c))))
    (hTail : ¬ ∃ B : ℝ, ∀ x : ℝ, x < B → Ψ (x : ℂ) ∈ closure (fcomp c c)) :
    ∀ X : ℝ, ∃ b : ℝ, b < X ∧ ∃ᶠ x in 𝓝[≠] b,
      x < -R - 1 ∧ ∀ v ∈ interior (filledSet c),
        Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filledSet c)) v) := by
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  have hdis : ∀ v ∈ interior (filledSet c), ∀ w ∈ interior (filledSet c),
      connectedComponentIn (interior (filledSet c)) v ≠
        connectedComponentIn (interior (filledSet c)) w →
      Disjoint (closure (connectedComponentIn (interior (filledSet c)) v))
        (closure (connectedComponentIn (interior (filledSet c)) w)) :=
    fun v hv w hw hne => fcomp_closures_disjoint hinj hfix hper hd hd2 ht hg hDC5 hv hw hne
  have hlim : Tendsto (fun x : ℝ => Ψ (x : ℂ)) atBot (𝓝 z) :=
    hΨlim.comp (Submission.Obl.continued_equator_contains_critical_tail.real_axis_atBot R)
  -- `z` lies on the boundary of the characteristic component.
  have hzc : z ∈ closure (fcomp c c) := by
    obtain ⟨U, hUeq, -, -, -, -, hzU, -⟩ :=
      Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
    have hU : U = fcomp c c := hUeq.trans (basin_component_eq_fcomp hinj hfix hper hd hd2 ht)
    rw [← hU]
    exact frontier_subset_closure hzU
  refine equator_accumulation_of_disjoint_closures_and_tail_exclusion hΨ hdis ?_
  -- A component closure containing a whole tail contains its limit `z`, so it is the closure
  -- of the characteristic component; this is excluded by `hTail`.
  intro v hv B _ htail
  have hv' : v ∈ interior (filledJulia c) := hv
  have htail' : ∀ x : ℝ, x < B → Ψ (x : ℂ) ∈ closure (fcomp c v) := fun x hx => htail hx
  have hzv : z ∈ closure (fcomp c v) :=
    isClosed_closure.mem_of_tendsto hlim ((eventually_lt_atBot B).mono fun x hx => htail' x hx)
  have heq : fcomp c v = fcomp c c := by
    by_contra hne
    exact Set.disjoint_left.mp
      (fcomp_closures_disjoint hinj hfix hper hd hd2 ht hg hDC5 hv' hc hne) hzv hzc
  apply hTail
  refine ⟨B, fun x hx => ?_⟩
  rw [← heq]
  exact htail' x hx

end Submission.Obl.equator_fatou_free_points_accumulate
