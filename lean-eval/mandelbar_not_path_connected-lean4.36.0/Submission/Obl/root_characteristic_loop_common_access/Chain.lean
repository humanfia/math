import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.BandNearZ

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open parabolic_basin_jordan_boundary

/-- The interior component through the `n`-th point of the critical orbit. -/
def basinComp (c : ℂ) (n : ℕ) : Set ℂ :=
  connectedComponentIn (interior (filledJulia c)) ((Tantibar c)^[n] c)

lemma image_component_subset {c w : ℂ} (hw : w ∈ interior (filledJulia c)) (m : ℕ) :
    (Tantibar c)^[m] '' connectedComponentIn (interior (filledJulia c)) w ⊆
      connectedComponentIn (interior (filledJulia c)) ((Tantibar c)^[m] w) := by
  apply (isPreconnected_connectedComponentIn.image _
    ((continuous_tantibar c).iterate m).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hw))
  rintro _ ⟨v, hv, rfl⟩
  exact mapsTo_interior_filledJulia c m (connectedComponentIn_subset _ _ hv)

section
variable {c z : ℂ}
  (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

lemma critical_orbit_mem_interior (n : ℕ) :
    (Tantibar c)^[n] c ∈ interior (filledJulia c) :=
  criticalTail_subset_interior_filledJulia hinj hfix hd hd2 ht ⟨n, rfl⟩

lemma basinComp_image (n m : ℕ) :
    (Tantibar c)^[m] '' basinComp c n ⊆ basinComp c (m + n) := by
  have := image_component_subset (critical_orbit_mem_interior hinj hfix hper hd hd2 ht n) m
  rwa [← Function.iterate_add_apply] at this

lemma z_mem_closure_basinComp_zero : z ∈ closure (basinComp c 0) := by
  obtain ⟨R₀, hR₀, hpet⟩ := petal_subset_characteristic hinj hfix hper hd hd2 ht
  have hq0 : deriv (deriv ((Tantibar c)^[10])) z / 2 ≠ 0 := by
    have := (cycle_petal hfix hd hd2 0).1
    simpa only [Function.iterate_zero, id_eq] using this
  exact closure_mono (hpet R₀ le_rfl) (mem_closure_petal hq0 hR₀)

lemma cycle_mem_closure_basinComp (k : ℕ) :
    (Tantibar c)^[k] z ∈ closure (basinComp c k) := by
  have h1 := image_closure_subset_closure_image ((continuous_tantibar c).iterate k)
    (s := basinComp c 0)
  have h2 := closure_mono (basinComp_image hinj hfix hper hd hd2 ht 0 k)
  simp only [add_zero] at h2
  exact h2 (h1 (mem_image_of_mem _ (z_mem_closure_basinComp_zero hinj hfix hper hd hd2 ht)))

lemma returnMap_mapsTo_basinComp_zero :
    MapsTo ((Tantibar c)^[10]) (basinComp c 0) (basinComp c 0) := by
  obtain ⟨U, hU, hprops⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  have hU' : U = connectedComponentIn (interior (parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z)) c := by
    rw [hU, parabolic_characteristic_component_properties.basin_returnMap]
  have hUK := basin_component_eq_filledJulia_component hU' hprops.1
  have hb : basinComp c 0 = U := hUK.symm
  rw [hb]
  exact hprops.2.2.2.2.2

lemma basinComp_five : basinComp c 5 = basinComp c 0 := by
  obtain ⟨R₀, hR₀, hpet⟩ := petal_subset_characteristic hinj hfix hper hd hd2 ht
  obtain ⟨-, R₁, hR₁, hpet1⟩ := cycle_petal hfix hd hd2 0
  simp only [Function.iterate_zero, id_eq] at hpet1
  obtain ⟨-, -, habs⟩ := hpet1 (max R₀ R₁) (le_max_right _ _)
  have hsub := hpet (max R₀ R₁) (le_max_left _ _)
  -- the orbit of `f^5 c` converges to `z`
  have hconv : Tendsto (fun n => (Tantibar c)^[10 * n] ((Tantibar c)^[5] c)) atTop (𝓝 z) := by
    have := ht.comp (tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2 * n + 1)
      tendsto_id)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, ← Function.iterate_add_apply]
    congr 1; ring
  have hzJ : z ∈ frontier (filledJulia c) := markedCycle_subset_frontier hfix hd hd2 ⟨0, rfl⟩
  have hint5 : ∀ n, (Tantibar c)^[10 * n] ((Tantibar c)^[5] c) ∈ interior (filledJulia c) := by
    intro n; rw [← Function.iterate_add_apply]
    exact critical_orbit_mem_interior hinj hfix hper hd hd2 ht _
  obtain ⟨N, hN⟩ := habs _ hconv (fun n h => hzJ.2 (h ▸ hint5 n))
  -- that point lies in both components
  have hU0 : (Tantibar c)^[10 * N] ((Tantibar c)^[5] c) ∈ basinComp c 0 := hsub hN
  have hU5 : (Tantibar c)^[10 * N] ((Tantibar c)^[5] c) ∈ basinComp c 5 := by
    have h1 : (Tantibar c)^[10 * N] ((Tantibar c)^[5] c) = (Tantibar c)^[5] ((Tantibar c)^[10 * N] c) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
    have h2 : (Tantibar c)^[10 * N] c ∈ basinComp c 0 := by
      rw [Function.iterate_mul]
      exact (returnMap_mapsTo_basinComp_zero hinj hfix hper hd hd2 ht).iterate N
        (mem_connectedComponentIn (critical_orbit_mem_interior hinj hfix hper hd hd2 ht 0))
    rw [h1]
    have := basinComp_image hinj hfix hper hd hd2 ht 0 5 (mem_image_of_mem _ h2)
    simpa using this
  unfold basinComp at hU0 hU5 ⊢
  rw [connectedComponentIn_eq hU5, ← connectedComponentIn_eq hU0]

lemma basinComp_add_five (n : ℕ) : basinComp c (n + 5) = basinComp c n := by
  have h5 : (Tantibar c)^[5] c ∈ basinComp c 0 := by
    rw [← basinComp_five hinj hfix hper hd hd2 ht]
    exact mem_connectedComponentIn (critical_orbit_mem_interior hinj hfix hper hd hd2 ht 5)
  have hmem : (Tantibar c)^[n + 5] c ∈ basinComp c n := by
    have := basinComp_image hinj hfix hper hd hd2 ht 0 n (mem_image_of_mem _ h5)
    rw [← Function.iterate_add_apply, add_zero] at this
    exact this
  unfold basinComp at hmem ⊢
  rw [connectedComponentIn_eq hmem]

lemma basinComp_mul_five (k : ℕ) : basinComp c (5 * k) = basinComp c 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 5 * (k + 1) = 5 * k + 5 by ring, basinComp_add_five hinj hfix hper hd hd2 ht, ih]

lemma chain_closure {j : ℕ} (hj : z ∈ closure (basinComp c j)) (m : ℕ) :
    (Tantibar c)^[m * j] z ∈ closure (basinComp c ((m + 1) * j)) := by
  have h1 := image_closure_subset_closure_image ((continuous_tantibar c).iterate (m * j))
    (s := basinComp c j)
  have h2 := closure_mono (basinComp_image hinj hfix hper hd hd2 ht j (m * j))
  rw [show m * j + j = (m + 1) * j by ring] at h2
  exact h2 (h1 (mem_image_of_mem _ hj))

lemma basinComp_subset_interior (n : ℕ) : basinComp c n ⊆ interior (filledJulia c) :=
  connectedComponentIn_subset _ _

end

/-- A preconnected subset of a set split by two relatively disjoint open sets lies in one. -/
lemma preconnected_subset_part {K u v S : Set ℂ} (huv : K ⊆ u ∪ v) (hdisj : K ∩ (u ∩ v) = ∅)
    (hS : IsPreconnected S) (hSK : S ⊆ K) (hu : IsOpen u) (hv : IsOpen v) :
    S ⊆ u ∨ S ⊆ v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hxS, hxu⟩, ⟨y, hyS, hyv⟩⟩ := And.intro (not_subset.mp hcon.1) (not_subset.mp hcon.2)
  have hxv : x ∈ v := (huv (hSK hxS)).resolve_left hxu
  have hyu : y ∈ u := (huv (hSK hyS)).resolve_right hyv
  obtain ⟨w, hwS, hwuv⟩ := hS u v hu hv (hSK.trans huv) ⟨y, hyS, hyu⟩ ⟨x, hxS, hxv⟩
  have : w ∈ K ∩ (u ∩ v) := ⟨hSK hwS, hwuv⟩
  rw [hdisj] at this
  exact this

/-- A closure point (inside `K`) of a subset of one part lies in that part. -/
lemma closure_mem_part {K u v U : Set ℂ} (huv : K ⊆ u ∪ v) (hdisj : K ∩ (u ∩ v) = ∅)
    (hv : IsOpen v) (hUu : U ⊆ u) (hUK : U ⊆ K) {p : ℂ} (hp : p ∈ closure U) (hpK : p ∈ K) :
    p ∈ u := by
  rcases huv hpK with h | h
  · exact h
  · obtain ⟨q, hqv, hqU⟩ := mem_closure_iff.mp hp v hv h
    have : q ∈ K ∩ (u ∩ v) := ⟨hUK hqU, hUu hqU, hqv⟩
    rw [hdisj] at this
    exact absurd this (Set.notMem_empty q)

lemma not_five_dvd_mul {m j : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    ¬ 5 ∣ m * j := by
  interval_cases m <;> interval_cases j <;> norm_num

section
variable {c z : ℂ}
  (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

lemma basinComp_subset_compl (n : ℕ) : basinComp c n ⊆ filledJulia c \ {z} := by
  intro w hw
  have hwi := basinComp_subset_interior hinj hfix hper hd hd2 ht n hw
  refine ⟨interior_subset hwi, fun hwz => ?_⟩
  have hzJ : z ∈ frontier (filledJulia c) := markedCycle_subset_frontier hfix hd hd2 ⟨0, rfl⟩
  rw [mem_singleton_iff] at hwz
  exact hzJ.2 (hwz ▸ hwi)

/-- **The chain of immediate basins.** If the basin component of index `j ∈ {1,…,4}` touches
`z`, it lies in the same part of `K \ {z}` as the characteristic component. -/
theorem chain_same_part {u v : Set ℂ} (hu : IsOpen u) (hv : IsOpen v)
    (huv : filledJulia c \ {z} ⊆ u ∪ v) (hdisj : (filledJulia c \ {z}) ∩ (u ∩ v) = ∅)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (hjz : z ∈ closure (basinComp c j))
    (hju : basinComp c j ⊆ u) : basinComp c 0 ⊆ u := by
  have hsub := basinComp_subset_compl hinj hfix hper hd hd2 ht
  have hpre : ∀ n, IsPreconnected (basinComp c n) := fun n => isPreconnected_connectedComponentIn
  have hdisj' : (filledJulia c \ {z}) ∩ (v ∩ u) = ∅ := by rw [inter_comm v u]; exact hdisj
  have huv' : filledJulia c \ {z} ⊆ v ∪ u := by rw [union_comm]; exact huv
  have key : ∀ m, m ≤ 4 → basinComp c ((m + 1) * j) ⊆ u := by
    intro m hm
    induction m with
    | zero => simpa using hju
    | succ m ih =>
      have hprev := ih (by omega)
      set p := (Tantibar c)^[(m + 1) * j] z
      have hp1 : p ∈ closure (basinComp c ((m + 1) * j)) :=
        cycle_mem_closure_basinComp hinj hfix hper hd hd2 ht _
      have hp2 : p ∈ closure (basinComp c ((m + 1 + 1) * j)) :=
        chain_closure hinj hfix hper hd hd2 ht hjz (m + 1)
      have hpK : p ∈ filledJulia c \ {z} := by
        refine ⟨?_, fun hpz => ?_⟩
        · have : p ∈ markedCycle c z := by
            have hmod := iterate_eq_self_iff_five_dvd hfix hper
            refine ⟨⟨((m + 1) * j) % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
            simp only [p]
            conv_rhs => rw [← Nat.mod_add_div ((m + 1) * j) 5, Function.iterate_add_apply,
              Function.iterate_mul, Function.IsFixedPt.iterate hfix]
          exact frontier_subset_closure (markedCycle_subset_frontier hfix hd hd2 this)
            |> (isClosed_filledJulia c).closure_subset
        · rw [mem_singleton_iff] at hpz
          exact not_five_dvd_mul (by omega) (by omega) hj1 hj4
            ((iterate_eq_self_iff_five_dvd hfix hper _).mp hpz)
      have hpu : p ∈ u := closure_mem_part huv hdisj hv hprev (hsub _) hp1 hpK
      rcases preconnected_subset_part huv hdisj (hpre _) (hsub _) hu hv with h | h
      · exact h
      · exfalso
        have hpv : p ∈ v := closure_mem_part huv' hdisj' hu h (hsub _) hp2 hpK
        have : p ∈ (filledJulia c \ {z}) ∩ (u ∩ v) := ⟨hpK, hpu, hpv⟩
        rw [hdisj] at this
        exact this
  have h5 := key 4 le_rfl
  rwa [show (4 + 1) * j = 5 * j by ring, basinComp_mul_five hinj hfix hper hd hd2 ht] at h5

end

end Submission.Obl.root_characteristic_loop_common_access
