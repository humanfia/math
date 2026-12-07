import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Glue
import Submission.Obl.parabolic_basin_jordan_boundary.ArgWinding
import Submission.Obl.parabolic_basin_jordan_boundary.Fullness

/-!
# A symmetric bounded Fatou component contains the critical point

`T̄_c(-w) = T̄_c(w)`, so the filled Julia set and its interior are symmetric under `w ↦ -w`, and
`w ↦ -w` permutes the components of the interior. A component `W` with `-W = W` contains `0`:
otherwise a path in `W` from `w₀` to `-w₀`, followed by its negative, is a closed path in `W`
winding a nonzero number of times around `0`; the component `W₀` of `0` lies in the region where
this winding number is nonzero, while the (connected, unbounded) complement of the filled Julia
set lies where it vanishes, and a boundary point of `W₀` is a limit of both.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia argChange IsLogOn)

lemma neg_mem_filledJulia_iff {c w : ℂ} : -w ∈ filledJulia c ↔ w ∈ filledJulia c := by
  rw [← Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia_iff c (-w) 1,
    ← Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia_iff c w 1]
  simp only [Function.iterate_one, tantibar_neg]

lemma neg_mem_interior_filledJulia_iff {c w : ℂ} :
    -w ∈ interior (filledJulia c) ↔ w ∈ interior (filledJulia c) := by
  rw [← Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c (-w) 1,
    ← Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff c w 1]
  simp only [Function.iterate_one, tantibar_neg]

/-- `w ↦ -w` maps the component of `w` into the component of `-w`. -/
lemma neg_mem_component {c w v : ℂ}
    (hv : v ∈ connectedComponentIn (interior (filledJulia c)) w) :
    -v ∈ connectedComponentIn (interior (filledJulia c)) (-w) := by
  have hw : w ∈ interior (filledJulia c) := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hv
    exact hv
  have hpre : IsPreconnected (Neg.neg '' connectedComponentIn (interior (filledJulia c)) w) :=
    (isPreconnected_connectedComponentIn).image _ continuous_neg.continuousOn
  have hsub : Neg.neg '' connectedComponentIn (interior (filledJulia c)) w ⊆
      interior (filledJulia c) := by
    rintro _ ⟨u, hu, rfl⟩
    exact neg_mem_interior_filledJulia_iff.mpr (connectedComponentIn_subset _ _ hu)
  have hmem : -w ∈ Neg.neg '' connectedComponentIn (interior (filledJulia c)) w :=
    ⟨w, mem_connectedComponentIn hw, rfl⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨v, hv, rfl⟩

/-- **A symmetric Fatou component contains `0`.** -/
theorem zero_mem_of_neg_mem_component {c w₀ : ℂ} (hc0 : (0 : ℂ) ∈ interior (filledJulia c))
    (hw₀ : w₀ ∈ interior (filledJulia c))
    (hneg : -w₀ ∈ connectedComponentIn (interior (filledJulia c)) w₀) :
    (0 : ℂ) ∈ connectedComponentIn (interior (filledJulia c)) w₀ := by
  classical
  set W := connectedComponentIn (interior (filledJulia c)) w₀ with hW
  by_contra h0
  have hWo : IsOpen W := isOpen_interior.connectedComponentIn
  have hWc : IsConnected W := isConnected_connectedComponentIn_iff.mpr hw₀
  have hWK : W ⊆ interior (filledJulia c) := connectedComponentIn_subset _ _
  -- `W` is symmetric
  have hcomp_eq : connectedComponentIn (interior (filledJulia c)) (-w₀) = W :=
    connectedComponentIn_eq hneg |>.symm
  have hWneg : ∀ v ∈ W, -v ∈ W := fun v hv => hcomp_eq ▸ neg_mem_component hv
  have hw₀0 : w₀ ≠ 0 := fun h => h0 (h ▸ mem_connectedComponentIn hw₀)
  -- a path in `W` from `w₀` to `-w₀`
  have hpath : JoinedIn W w₀ (-w₀) :=
    (hWo.isConnected_iff_isPathConnected.mp hWc).joinedIn w₀ (mem_connectedComponentIn hw₀) _ hneg
  set σ := hpath.somePath with hσ
  set s : ℝ → ℂ := (σ.extend : ℝ → ℂ) with hs
  have hscont : Continuous s := σ.extend.continuous
  have hsW : ∀ t, s t ∈ W := fun t => by
    obtain ⟨u, hu⟩ := Set.mem_range.mp (σ.extend_range ▸ mem_range_self (f := σ.extend) t)
    rw [hs, ← hu]
    exact hpath.somePath_mem u
  have hs0 : s 0 = w₀ := σ.extend_zero
  have hs1 : s 1 = -w₀ := σ.extend_one
  -- the closed path: `s` on `[0, 1]`, then `-s(· - 1)` on `[1, 2]`
  let γ : ℝ → ℂ := fun t => if t ≤ 1 then s t else -s (t - 1)
  have hγcont : Continuous γ := by
    refine Continuous.if_le hscont (hscont.comp (continuous_id.sub continuous_const)).neg
      continuous_id continuous_const (fun t ht => ?_)
    have ht' : t = 1 := ht
    rw [ht', sub_self, hs1, hs0]
  have hγW : ∀ t, γ t ∈ W := by
    intro t
    by_cases ht : t ≤ 1
    · simp only [γ, if_pos ht]; exact hsW t
    · simp only [γ, if_neg ht]; exact hWneg _ (hsW _)
  have hγ0 : γ 0 = w₀ := by simp [γ, hs0]
  have hγ2 : γ 2 = w₀ := by
    simp only [γ, show ¬ ((2 : ℝ) ≤ 1) by norm_num, if_false]
    norm_num [hs1]
  have hγne : ∀ t, γ t ≠ 0 := fun t h => h0 (h ▸ hγW t)
  -- a continuous logarithm and the winding number around `0`
  obtain ⟨L, hL⟩ := Submission.Obl.parabolic_basin_jordan_boundary.exists_isLogOn_Icc
    (zero_le_one : (0 : ℝ) ≤ 1) hscont.continuousOn (fun t _ => fun h => h0 (h ▸ hsW t))
  set Δ := L 1 - L 0 with hΔ
  have hexpΔ : Complex.exp Δ = -1 := by
    rw [hΔ, Complex.exp_sub, hL.2 1 ⟨zero_le_one, le_rfl⟩, hL.2 0 ⟨le_rfl, zero_le_one⟩, hs1, hs0,
      neg_div, div_self hw₀0]
  have hΔ0 : Δ ≠ 0 := by
    intro h
    rw [h, Complex.exp_zero] at hexpΔ
    norm_num at hexpΔ
  let Lγ : ℝ → ℂ := fun t => if t ≤ 1 then L t else L (t - 1) + Δ
  have hLγ : IsLogOn (fun t => γ t - 0) Lγ (Icc 0 2) := by
    have hLc : ContinuousOn L (Icc 0 1) := hL.1
    refine ⟨?_, fun t ht => ?_⟩
    · -- continuity of the glued logarithm
      have h1 : ContinuousOn Lγ (Icc 0 1) := hLc.congr (fun t ht => by simp [Lγ, ht.2])
      have h2 : ContinuousOn Lγ (Icc 1 2) := by
        have hm : MapsTo (fun t : ℝ => t - 1) (Icc 1 2) (Icc 0 1) :=
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hc : ContinuousOn (fun t : ℝ => L (t - 1) + Δ) (Icc 1 2) :=
          (ContinuousOn.comp (g := L) (f := fun t : ℝ => t - 1) hLc
            (continuousOn_id.sub continuousOn_const) hm).add continuousOn_const
        refine hc.congr (fun t ht => ?_)
        by_cases h : t ≤ 1
        · have ht1 : t = 1 := le_antisymm h ht.1
          subst ht1
          simp only [Lγ, le_refl, ite_true, sub_self, hΔ]
          ring
        · simp [Lγ, h]
      have := ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
      rwa [Icc_union_Icc_eq_Icc (zero_le_one) (by norm_num)] at this
    · by_cases h : t ≤ 1
      · simp only [Lγ, γ, if_pos h, sub_zero]
        exact hL.2 t ⟨ht.1, h⟩
      · simp only [Lγ, γ, if_neg h, sub_zero]
        rw [Complex.exp_add, hL.2 (t - 1) ⟨by linarith, by linarith [ht.2]⟩, hexpΔ]
        ring
  have hwind : argChange (fun t => γ t - 0) 0 2 ≠ 0 := by
    rw [Submission.Obl.parabolic_basin_jordan_boundary.argChange_eq (by norm_num) hLγ]
    simp only [Lγ, show ¬ ((2 : ℝ) ≤ 1) by norm_num, if_false, show ((0 : ℝ) ≤ 1) by norm_num,
      if_true]
    norm_num
    rw [hΔ]
    intro h
    apply hΔ0
    rw [hΔ]
    linear_combination h / 2
  -- the component of `0`
  set W₀ := connectedComponentIn (interior (filledJulia c)) (0 : ℂ) with hW₀
  have hW₀γ : ∀ y ∈ W₀, ∀ t ∈ Icc (0 : ℝ) 2, γ t ≠ y := by
    intro y hy t _ hty
    have h1 : y ∈ W := hty ▸ hγW t
    have h2 : connectedComponentIn (interior (filledJulia c)) y = W := (connectedComponentIn_eq h1).symm
    have h3 : connectedComponentIn (interior (filledJulia c)) y = W₀ := (connectedComponentIn_eq hy).symm
    exact h0 (h2 ▸ h3 ▸ mem_connectedComponentIn hc0)
  have hwindW₀ : ∀ y ∈ W₀, argChange (fun t => γ t - y) 0 2 ≠ 0 := by
    intro y hy
    rw [Submission.Obl.parabolic_basin_jordan_boundary.argChange_sub_eq_of_isPreconnected
      (by norm_num) hγcont.continuousOn (hγ0.trans hγ2.symm) isPreconnected_connectedComponentIn
      hW₀γ hy (mem_connectedComponentIn hc0)]
    exact hwind
  -- the winding number vanishes on the complement of the filled Julia set
  have hΩγ : ∀ y ∈ (filledJulia c)ᶜ, ∀ t ∈ Icc (0 : ℝ) 2, γ t ≠ y := by
    intro y hy t _ hty
    exact hy (interior_subset (hWK (hty ▸ hγW t)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hγcont.continuousOn
  set y₀ : ℂ := ((max M (‖c‖ + 2) + 1 : ℝ) : ℂ) with hy₀
  have hy₀n : ‖y₀‖ = max M (‖c‖ + 2) + 1 := by
    rw [hy₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      have := le_max_right M (‖c‖ + 2); have := norm_nonneg c; linarith)]
  have hy₀K : y₀ ∈ (filledJulia c)ᶜ := by
    intro hK
    have := Submission.Obl.parabolic_basin_jordan_boundary.norm_le_of_mem_filledJulia hK
    rw [hy₀n] at this
    linarith [le_max_right M (‖c‖ + 2)]
  have hwindΩ : ∀ y ∈ (filledJulia c)ᶜ, argChange (fun t => γ t - y) 0 2 = 0 := by
    intro y hy
    rw [Submission.Obl.parabolic_basin_jordan_boundary.argChange_sub_eq_of_isPreconnected
      (by norm_num) hγcont.continuousOn (hγ0.trans hγ2.symm)
      (Submission.Obl.parabolic_basin_jordan_boundary.isConnected_compl_filledJulia c).isPreconnected
      hΩγ hy hy₀K]
    apply Submission.Obl.parabolic_basin_jordan_boundary.argChange_sub_eq_zero_of_norm_lt
      (by norm_num) hγcont.continuousOn (hγ0.trans hγ2.symm)
    intro t ht
    rw [hy₀n]
    have h1 : ‖γ t‖ ≤ M := hM t ht
    linarith [le_max_left M (‖c‖ + 2)]
  -- a boundary point of `W₀`
  have hW₀o : IsOpen W₀ := isOpen_interior.connectedComponentIn
  have hW₀ne : W₀.Nonempty := ⟨0, mem_connectedComponentIn hc0⟩
  have hfr : (frontier W₀).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hclopen : IsClopen W₀ := by
      rw [← isClopen_iff_frontier_eq_empty] at hemp
      exact hemp
    rcases isClopen_iff.mp hclopen with h | h
    · rw [h] at hW₀ne; exact not_nonempty_empty hW₀ne
    · have : y₀ ∈ W₀ := h ▸ mem_univ y₀
      exact hy₀K (interior_subset (connectedComponentIn_subset _ _ this))
  obtain ⟨p, hp⟩ := hfr
  have hpJ : p ∈ frontier (filledJulia c) :=
    frontier_interior_subset
      (Submission.Obl.parabolic_basin_jordan_boundary.frontier_connectedComponentIn_subset_frontier
        isOpen_interior 0 hp)
  have hpγ : ∀ t ∈ Icc (0 : ℝ) 2, γ t ≠ p := by
    intro t _ hty
    exact hpJ.2 (hty ▸ hWK (hγW t))
  have hev := Submission.Obl.parabolic_basin_jordan_boundary.argChange_sub_eventually_eq
    (by norm_num : (0 : ℝ) ≤ 2) hγcont.continuousOn (hγ0.trans hγ2.symm) hpγ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  -- a point of `W₀` and a point of the complement near `p`
  obtain ⟨y₁, hy₁W, hy₁p⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hp) r hr
  obtain ⟨v, hvp, hvesc⟩ := exists_escapes_mem_ball hpJ hr
  have hvK : v ∈ (filledJulia c)ᶜ := fun h => (mem_filledJulia_iff.mp h) hvesc
  have h1 := hball y₁ (by rw [mem_ball, dist_comm]; exact hy₁p)
  have h2 := hball v hvp
  rw [hwindΩ v hvK] at h2
  exact hwindW₀ y₁ hy₁W (h1.trans h2.symm)

end Submission.Obl.basin_graph_saturation_local_equations
