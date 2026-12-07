import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.CycleDisjoint
import Submission.Obl.equator_fatou_free_points_accumulate.ClassifyPetal
import Submission.Obl.equator_fatou_free_points_accumulate.NoMerge
import Submission.Obl.equator_fatou_free_points_accumulate.GlideMeet
import Submission.Obl.equator_fatou_free_points_accumulate.KoenigsF
import Submission.Obl.equator_fatou_free_points_accumulate.JordanAccess

/-!
# No repelling fixed point of `f` on `∂U₁`

Let `q` be a fixed point of `f = Tantibar c` on `∂U₁` with `4‖q‖² > 1`. Write
`U k = fcomp c (f^[k] c)`; `q ∈ closure (U k)` for every `k` (forward invariance of closures) and
`q ∉ U k`; `U 0, U 1, U 2` are pairwise distinct (`cd_ne`), hence disjoint.

Koenigs coordinates (`tantibar_koenigs`): an open `N ∋ q`, an injective `φ` on `N` with `φ q = 0`,
an inverse branch `g` of `f` mapping `N` into `N` with `φ ∘ g = B * conj φ`, `0 < ‖B‖ < 1`.
1. (no merging) If `S ⊆ U (k+1) ∩ N'` is preconnected with `q ∈ closure S` (`N' ⊆ N` a small
   `g`-invariant neighbourhood), then `g '' S ⊆ U k`: `g '' S` is a preconnected subset of
   `interior K` (it is mapped by `f` onto `S`), so it lies in one Fatou component `V` with
   `q ∈ closure V` and `f '' V ⊆ U (k+1)`; if `V ≠ U k`, `fcomp_no_merge` (with the Jordan curve
   `fcomp_jordan` for `U (k+1)`) is contradicted. Iterating five times, `g^[5]` maps such sets in
   `U k` into `U k` (`fcomp_iterate_char_mod_five`).
2. For `k = 0, 1, 2` choose (with `jordanModel_access` and `jordanModel_local_path`) a point
   `a k ∈ U k` near `q` and a path `σ' k` in `U k ∩ N'` from `a k` to `g^[5] (a k)`; the union of
   the path and the access set is preconnected and accumulates at `q`, so all its `g^[5m]`-images
   stay in `U k ∩ N'`.
3. In the coordinate `ζ = φ w`, `g^[5]` is `ζ ↦ B₅ * conj ζ` with `B₅ = ‖B‖⁴ B`, and the paths
   `φ ∘ σ' k` avoid `0`. `glide_paths_meet` gives `k ≠ l` with
   `φ (g^[5m] (σ' k s)) = φ (g^[5n] (σ' l t))`; by injectivity of `φ` the point
   `g^[5m] (σ' k s) = g^[5n] (σ' l t)` lies in `U k ∩ U l`, contradicting disjointness.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- The no-merging step: a preconnected subset of `U (k+1) ∩ N` accumulating at `q` is pulled
back by the inverse branch `g` into `U k`. -/
private lemma nfr_key {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {q : ℂ} {N : Set ℂ} {g : ℂ → ℂ}
    (hqcl : ∀ k : ℕ, q ∈ closure (fcomp c ((Tantibar c)^[k] c)))
    (hqN : q ∈ N) (hgc : ContinuousOn g N) (hgq : g q = q)
    (hfg : ∀ w ∈ N, Tantibar c (g w) = w)
    (k : ℕ) {S : Set ℂ} (hSN : S ⊆ N) (hS : IsPreconnected S) (hqS : q ∈ closure S)
    (hSU : S ⊆ fcomp c ((Tantibar c)^[k + 1] c)) :
    g '' S ⊆ fcomp c ((Tantibar c)^[k] c) := by
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  have h0 : (0 : ℂ) ∈ interior (filledJulia c) := ca_zero_mem_interior hc
  obtain ⟨a, haS⟩ : S.Nonempty := closure_nonempty_iff.mp ⟨q, hqS⟩
  have hgK : g '' S ⊆ interior (filledJulia c) := by
    rintro _ ⟨w, hw, rfl⟩
    apply (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c (g w) 1).mp
    rw [Function.iterate_one, hfg w (hSN hw)]
    exact fcomp_subset_interior c _ (hSU hw)
  have hga : g a ∈ interior (filledJulia c) := hgK (mem_image_of_mem g haS)
  have hsub : g '' S ⊆ fcomp c (g a) :=
    (hS.image g (hgc.mono hSN)).subset_connectedComponentIn (mem_image_of_mem g haS) hgK
  have hqgS : q ∈ closure (g '' S) := by
    have := ((hgc q hqN).mono hSN).mem_closure_image hqS
    rwa [hgq] at this
  have hqV : q ∈ closure (fcomp c (g a)) := closure_mono hsub hqgS
  have hfa : fcomp c (Tantibar c (g a)) = fcomp c ((Tantibar c)^[k + 1] c) := by
    rw [hfg a (hSN haS)]
    exact fcomp_eq_of_mem (hSU haS)
  by_contra hne
  have hne' : fcomp c (g a) ≠ fcomp c ((Tantibar c)^[k] c) := fun h => hne (h ▸ hsub)
  have hclass : ∀ w ∈ interior (filledJulia c), ∃ m : ℕ, (Tantibar c)^[m] w ∈ fcomp c c :=
    fun w hw => interior_eventually_mem_char hinj hfix hper hd hd2 ht hw
  have hfga : Tantibar c (g a) ∈ interior (filledJulia c) := by
    simpa using iterate_mem_interior hga 1
  have hJ := fcomp_jordan hinj hfix hper hd hd2 ht hclass hfga
  apply fcomp_no_merge h0 hga (iterate_mem_interior hc k) hJ hne' ⟨q, hqV, hqcl k⟩
  rw [hfa, Function.iterate_succ_apply']

/-- Iterating the no-merging step. -/
private lemma nfr_iter {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {q : ℂ} {N : Set ℂ} {g : ℂ → ℂ}
    (hqcl : ∀ k : ℕ, q ∈ closure (fcomp c ((Tantibar c)^[k] c)))
    (hqN : q ∈ N) (hgc : ContinuousOn g N) (hgN : MapsTo g N N) (hgq : g q = q)
    (hfg : ∀ w ∈ N, Tantibar c (g w) = w) (j : ℕ) :
    ∀ (k : ℕ) (S : Set ℂ), S ⊆ N → IsPreconnected S → q ∈ closure S →
      S ⊆ fcomp c ((Tantibar c)^[j + k] c) → g^[j] '' S ⊆ fcomp c ((Tantibar c)^[k] c) := by
  induction j with
  | zero =>
    intro k S _ _ _ hSU
    simpa using hSU
  | succ j ih =>
    intro k S hSN hS hqS hSU
    have h1 : g '' S ⊆ fcomp c ((Tantibar c)^[j + k] c) :=
      nfr_key hinj hfix hper hd hd2 ht hqcl hqN hgc hgq hfg (j + k) hSN hS hqS
        (by rwa [show j + k + 1 = j + 1 + k by omega])
    have h2 : g '' S ⊆ N := by
      rintro _ ⟨w, hw, rfl⟩
      exact hgN (hSN hw)
    have h3 : IsPreconnected (g '' S) := hS.image g (hgc.mono hSN)
    have h4 : q ∈ closure (g '' S) := by
      have := ((hgc q hqN).mono hSN).mem_closure_image hqS
      rwa [hgq] at this
    rw [Function.iterate_succ, Set.image_comp]
    exact ih k (g '' S) h2 h3 h4 h1

/-- The fifth iterates of `g` keep such sets in the cycle component `U k`. -/
private lemma nfr_mod {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    {q : ℂ} {N : Set ℂ} {g : ℂ → ℂ}
    (hqcl : ∀ k : ℕ, q ∈ closure (fcomp c ((Tantibar c)^[k] c)))
    (hqN : q ∈ N) (hgc : ContinuousOn g N) (hgN : MapsTo g N N) (hgq : g q = q)
    (hfg : ∀ w ∈ N, Tantibar c (g w) = w)
    {k : ℕ} (hk : k < 5) {S : Set ℂ} (hSN : S ⊆ N) (hS : IsPreconnected S)
    (hqS : q ∈ closure S) (hSU : S ⊆ fcomp c ((Tantibar c)^[k] c)) (m : ℕ) :
    g^[5 * m] '' S ⊆ fcomp c ((Tantibar c)^[k] c) := by
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  apply nfr_iter hinj hfix hper hd hd2 ht hqcl hqN hgc hgN hgq hfg (5 * m) k S hSN hS hqS
  rw [fcomp_iterate_char_mod_five hg hc (5 * m + k), show (5 * m + k) % 5 = k by omega]
  exact hSU

/-- **No repelling fixed point of `f` on `∂U₁`.** -/
theorem repelling_fixed_not_frontier {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    {q : ℂ} (hq : Tantibar c q = q) (hqfr : q ∈ frontier (fcomp c c))
    (hμ : 1 < 4 * ‖q‖ ^ 2) : False := by
  have hc : c ∈ interior (filledJulia c) := ca_c_mem_interior hinj hfix hd hd2 ht
  -- Step 0: `q` lies on the frontier of every cycle component.
  have hqcl0 : q ∈ closure (fcomp c c) := frontier_subset_closure hqfr
  have hqnot0 : q ∉ fcomp c c := by
    have h := hqfr.2
    rwa [(isOpen_fcomp c c).interior_eq] at h
  have hqK : q ∉ interior (filledJulia c) :=
    not_mem_interior_of_mem_closure_fcomp hc hqcl0 hqnot0
  have hqcl : ∀ k : ℕ, q ∈ closure (fcomp c ((Tantibar c)^[k] c)) := by
    intro k
    have h := mapsTo_closure_fcomp c hc k hqcl0
    rwa [Function.iterate_fixed hq k] at h
  have hqnot : ∀ k : ℕ, q ∉ fcomp c ((Tantibar c)^[k] c) :=
    fun k h => hqK (fcomp_subset_interior c _ h)
  have hqfr' : ∀ k : ℕ, q ∈ frontier (fcomp c ((Tantibar c)^[k] c)) := by
    intro k
    refine ⟨hqcl k, ?_⟩
    rw [(isOpen_fcomp c _).interior_eq]
    exact hqnot k
  -- Step 1: Koenigs coordinates.
  obtain ⟨N, φ, g, B, hNo, hqN, hφc, hφi, hφq, hφbd, hgc, hgN, hgq, hfg, hφg, hB0, hB1⟩ :=
    tantibar_koenigs hq hμ
  -- Step 2: the paths.
  have hpath : ∀ k : Fin 3, ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 1 = g^[5] (γ 0) ∧
      ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ N ∧
        ∀ m : ℕ, g^[5 * m] (γ s) ∈ fcomp c ((Tantibar c)^[(k : ℕ)] c) := by
    intro k
    have hk5 : (k : ℕ) < 5 := by have := k.isLt; omega
    obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.mp hNo q hqN
    obtain ⟨M⟩ := fcomp_jordanModel hinj hfix hper hd hd2 ht (iterate_mem_interior hc (k : ℕ))
    obtain ⟨δ, hδ, hpδ⟩ := jordanModel_local_path M (hqfr' k) hε
    obtain ⟨S, hSsub, hSpre, hqS⟩ := jordanModel_access M (hqfr' k) hε
    have hSN : S ⊆ N := fun w hw => hεN (hSsub hw).2
    have hSU : S ⊆ fcomp c ((Tantibar c)^[(k : ℕ)] c) := fun w hw => (hSsub hw).1
    have hWnhds : N ∩ {w | ‖φ w‖ < δ / 2} ∈ 𝓝 q := by
      have hφcont : ContinuousAt φ q := hφc.continuousAt (hNo.mem_nhds hqN)
      have hlim : Tendsto (fun w => ‖φ w‖) (𝓝 q) (𝓝 ‖φ q‖) := hφcont.norm
      rw [hφq, norm_zero] at hlim
      exact inter_mem (hNo.mem_nhds hqN) (hlim.eventually (gt_mem_nhds (by linarith)))
    have hWinv : MapsTo g (N ∩ {w | ‖φ w‖ < δ / 2}) (N ∩ {w | ‖φ w‖ < δ / 2}) := by
      intro w hw
      refine ⟨hgN hw.1, ?_⟩
      show ‖φ (g w)‖ < δ / 2
      have h2 : ‖φ w‖ < δ / 2 := hw.2
      rw [hφg w hw.1, norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hB1.le).trans_lt h2
    have hWball : ∀ w ∈ N ∩ {w | ‖φ w‖ < δ / 2}, w ∈ ball q δ := by
      intro w hw
      rw [mem_ball, dist_eq_norm]
      have h1 := hφbd w hw.1
      have h2 : ‖φ w‖ < δ / 2 := hw.2
      linarith
    obtain ⟨a, haW, haS⟩ := mem_closure_iff_nhds.mp hqS _ hWnhds
    have h5a : g^[5] a ∈ fcomp c ((Tantibar c)^[(k : ℕ)] c) := by
      have h := nfr_mod hinj hfix hper hd hd2 ht hg hqcl hqN hgc hgN hgq hfg hk5 hSN hSpre hqS
        hSU 1
      rw [mul_one] at h
      exact h (mem_image_of_mem _ haS)
    have h5aW : g^[5] a ∈ N ∩ {w | ‖φ w‖ < δ / 2} := hWinv.iterate 5 haW
    obtain ⟨γ, hγc, hγ0, hγ1, hγs⟩ :=
      hpδ a ⟨hSU haS, hWball a haW⟩ (g^[5] a) ⟨h5a, hWball _ h5aW⟩
    refine ⟨γ, hγc, by rw [hγ1, hγ0], fun s hs => ⟨hεN (hγs s hs).2, fun m => ?_⟩⟩
    have h0mem : a ∈ γ '' Icc 0 1 := ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩
    have hS'pre : IsPreconnected (γ '' Icc 0 1 ∪ S) :=
      IsPreconnected.union a h0mem haS (isPreconnected_Icc.image γ hγc) hSpre
    have hS'N : γ '' Icc 0 1 ∪ S ⊆ N := by
      rintro w (⟨u, hu, rfl⟩ | hw)
      · exact hεN (hγs u hu).2
      · exact hSN hw
    have hS'U : γ '' Icc 0 1 ∪ S ⊆ fcomp c ((Tantibar c)^[(k : ℕ)] c) := by
      rintro w (⟨u, hu, rfl⟩ | hw)
      · exact (hγs u hu).1
      · exact hSU hw
    have hqS' : q ∈ closure (γ '' Icc 0 1 ∪ S) := closure_mono subset_union_right hqS
    exact nfr_mod hinj hfix hper hd hd2 ht hg hqcl hqN hgc hgN hgq hfg hk5 hS'N hS'pre hqS' hS'U m
      (mem_image_of_mem _ (Or.inl (mem_image_of_mem γ hs)))
  choose γ hγc hγ1 hγs using hpath
  -- Step 3: `g^[5]` in the Koenigs coordinate.
  obtain ⟨B₅, hB₅⟩ : ∃ B₅ : ℂ, B₅ = B * starRingEnd ℂ B * B * starRingEnd ℂ B * B := ⟨_, rfl⟩
  have hB₅0 : B₅ ≠ 0 := by
    have hB : B ≠ 0 := norm_pos_iff.mp hB0
    have hBc : starRingEnd ℂ B ≠ 0 := (map_ne_zero _).mpr hB
    rw [hB₅]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hB hBc) hB) hBc) hB
  have hB₅1 : ‖B₅‖ < 1 := by
    have h : ‖B₅‖ = ‖B‖ ^ 5 := by
      rw [hB₅]
      simp only [norm_mul, Complex.norm_conj]
      ring
    rw [h]
    exact pow_lt_one₀ (norm_nonneg _) hB1 (by norm_num)
  have h5 : ∀ w ∈ N, φ (g^[5] w) = B₅ * starRingEnd ℂ (φ w) := by
    intro w hw
    have hw1 := hgN hw
    have hw2 := hgN hw1
    have hw3 := hgN hw2
    have hw4 := hgN hw3
    show φ (g (g (g (g (g w))))) = _
    rw [hφg _ hw4, hφg _ hw3, hφg _ hw2, hφg _ hw1, hφg _ hw, hB₅]
    simp only [map_mul, Complex.conj_conj]
    ring
  have hiter : ∀ m : ℕ, ∀ w ∈ N,
      φ (g^[5 * m] w) = (fun ζ => B₅ * starRingEnd ℂ ζ)^[m] (φ w) := by
    intro m
    induction m with
    | zero => intro w _; simp
    | succ m ih =>
      intro w hw
      have e : g^[5 * (m + 1)] w = g^[5] (g^[5 * m] w) := by
        rw [show 5 * (m + 1) = 5 + 5 * m by ring, Function.iterate_add_apply]
      rw [e, h5 _ ((hgN.iterate _) hw), ih w hw, Function.iterate_succ_apply']
  -- Step 4: the glide-reflection orbits of the three paths meet.
  have hσc : ∀ k : Fin 3, ContinuousOn (fun s => φ (γ k s)) (Icc 0 1) := fun k =>
    hφc.comp (hγc k) (fun s hs => (hγs k s hs).1)
  have hσ0 : ∀ k : Fin 3, ∀ s ∈ Icc (0:ℝ) 1, φ (γ k s) ≠ 0 := by
    intro k s hs h
    have hU : γ k s ∈ fcomp c ((Tantibar c)^[(k : ℕ)] c) := by
      simpa using (hγs k s hs).2 0
    have hγq : γ k s = q := hφi (hγs k s hs).1 hqN (by rw [hφq]; exact h)
    exact hqnot k (hγq ▸ hU)
  have hσ1 : ∀ k : Fin 3, φ (γ k 1) = B₅ * starRingEnd ℂ (φ (γ k 0)) := by
    intro k
    rw [hγ1 k]
    exact h5 _ (hγs k 0 (left_mem_Icc.2 zero_le_one)).1
  obtain ⟨k, l, hkl, m, n, s, hs, t, ht', heq⟩ :=
    glide_paths_meet hB₅0 hB₅1 (fun k s => φ (γ k s)) hσc hσ0 hσ1
  have hN1 : g^[5 * m] (γ k s) ∈ N := (hgN.iterate _) (hγs k s hs).1
  have hN2 : g^[5 * n] (γ l t) ∈ N := (hgN.iterate _) (hγs l t ht').1
  have heq' : g^[5 * m] (γ k s) = g^[5 * n] (γ l t) := by
    apply hφi hN1 hN2
    rw [hiter m _ (hγs k s hs).1, hiter n _ (hγs l t ht').1]
    exact heq
  have hU1 := (hγs k s hs).2 m
  have hU2 := (hγs l t ht').2 n
  rw [← heq'] at hU2
  have hUeq := fcomp_eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨_, hU1, hU2⟩)
  have hkl' : (k : ℕ) % 5 ≠ (l : ℕ) % 5 := by
    have hk := k.isLt
    have hl := l.isLt
    have hne : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
    omega
  exact cd_ne hinj hfix hper hd hd2 ht hg hc hkl' hUeq

end Submission.Obl.equator_fatou_free_points_accumulate
