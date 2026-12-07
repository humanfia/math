import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Support

noncomputable section
open LeanEval.KnotTheory Set Metric Filter Function Topology

namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube

def Realized (j : R3 → R3) (C U : Set R3) :=
  ∃ (u : R3 ≃ₜ R3) (L : Set R3), IsCompact L ∧ L ⊆ U ∧ EqOn u id Lᶜ ∧ EqOn u j C

/-- A compact restriction of sufficiently small embeddings can be realized
with support in any prescribed open neighborhood of the moving set. -/
theorem small_embedding_extension {T C D U : Set R3} (hc : IsCompact C) (hct : C ⊆ interior T)
    (hD : IsCompact D) (hU : IsOpen U) (hdu : D ⊆ U) :
    ∃ δ > 0, ∀ j : R3 → R3, ContinuousOn j T → InjOn j T →
      (∀ x ∈ T, dist (j x) x < δ) → (∀ x ∈ T, j x ≠ x → x ∈ D ∧ j x ∈ D) → Realized j C U := by
  classical
  by_contra! h
  choose j jc ji jd jm jb using fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  let O := interior T ∪ Dᶜ
  let f (n : ℕ) := T.piecewise (j n) id
  have onT (n : ℕ) : EqOn (f n) (j n) T := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have fixed (n : ℕ) {x : R3} (hx : x ∉ D) : f n x = x := by
    by_cases ht : x ∈ T
    · rw [onT n ht]
      exact by_contra fun he => hx (jm n x ht he).1
    · exact piecewise_eq_of_notMem _ _ _ ht
  have ho : IsOpen O := isOpen_interior.union hD.isClosed.isOpen_compl
  have cont (n : ℕ) : ContinuousOn (f n) O :=
    (((jc n).mono interior_subset).congr ((onT n).mono interior_subset)).union_of_isOpen
      (continuousOn_id.congr fun _ hx => fixed n hx) isOpen_interior hD.isClosed.isOpen_compl
  have sep {x y : R3} (n : ℕ) (hx : x ∈ T) (hy : y ∈ O) (hyt : y ∉ T) (eq : f n x = f n y) :
      x = y := by
    have hyd : y ∉ D := hy.resolve_left (fun hh => hyt (interior_subset hh))
    rw [onT n hx,fixed n hyd] at eq
    by_contra hxy
    exact hyd (eq ▸ (jm n x hx (fun hh => hxy (hh.symm.trans eq))).2)
  have inj (n : ℕ) : InjOn (f n) O := by
    intro x hx y hy eq
    by_cases xt : x ∈ T
    · by_cases yt : y ∈ T
      · exact ji n xt yt (by simpa only [onT n xt,onT n yt] using eq)
      · exact sep n xt hy yt eq
    · by_cases yt : y ∈ T
      · exact (sep n yt hx xt eq.symm).symm
      · simpa [f,piecewise,xt,yt] using eq
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ y ∈ O, dist (f n y) y < ε := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt tendsto_const_nhds he] with n hn
    intro y hy
    by_cases yt : y ∈ T
    · rw [onT n yt]; exact (jd n y yt).trans hn
    · simpa [f,piecewise,yt] using he
  let a := fromEmbedding f O
  have hr (x) (hx : x ∈ O) : a.At x x := fromEmbedding_at ho cont inj small hx
  have outside (x : R3) (hx : x ∉ D) : a.Same Change.refl x := by
    apply Change.same_of_forward (hr x (Or.inr hx)) (Change.refl_at _)
    have he : ∀ᶠ p in near x, p.2 ∉ D := tendsto_snd.eventually (hD.isClosed.isOpen_compl.mem_nhds hx)
    exact he.mono fun p hp => fixed p.1 hp
  have realized := eventually_realized hc (supported_extension hc ho (hct.trans subset_union_left)
    hr hD hU hdu subset_union_right outside)
  obtain ⟨n,u,L,hL,hLU,hfix,agree⟩ := realized.exists
  exact jb n ⟨u,L,hL,hLU,hfix,fun x hx => (agree hx).trans (onT n (interior_subset (hct hx)))⟩

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube

theorem Submission.Piccirillo.extendSmallEmbeddingOnEdgeTube : ∀ (a b : LeanEval.KnotTheory.R3) (s : ℝ) (D U : Set LeanEval.KnotTheory.R3), 0 < s → IsCompact D → IsOpen U → D ⊆ U → ∃ δ : ℝ, 0 < δ ∧ ∀ j : LeanEval.KnotTheory.R3 → LeanEval.KnotTheory.R3, ContinuousOn j (Metric.cthickening s (segment ℝ a b)) → Set.InjOn j (Metric.cthickening s (segment ℝ a b)) → (∀ x ∈ (Metric.cthickening s (segment ℝ a b)), dist (j x) x < δ) → (∀ x ∈ (Metric.cthickening s (segment ℝ a b)), j x ≠ x → x ∈ D ∧ j x ∈ D) → ∃ (u : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3) (K : Set LeanEval.KnotTheory.R3), IsCompact K ∧ K ⊆ U ∧ Set.EqOn u id Kᶜ ∧ Set.EqOn u j (Metric.cthickening (s / 2) (segment ℝ a b)) := by
  intro a b s D U hs hD hU hdu
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  exact Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.small_embedding_extension hc.cthickening
    ((cthickening_subset_thickening' hs (half_lt_self hs) _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)) hD hU hdu
