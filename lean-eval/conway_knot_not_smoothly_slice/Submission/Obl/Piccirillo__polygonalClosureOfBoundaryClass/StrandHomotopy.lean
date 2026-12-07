-- Adapted from o004 x0003, 7507224.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PeriodicPages

open LeanEval.KnotTheory Filter Set Function Metric Complex
open scoped Topology unitInterval

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.PolygonRounding

private theorem from_one_period (Q : ℝ → Prop) (hp : ∀ x, Q (x+1) ↔ Q x)
    (hQ : ∀ x ∈ Icc (0:ℝ) 1, Q x) (t : ℝ) : Q t := by
  have h : Periodic Q 1 := fun x => propext (hp x)
  obtain ⟨x,hx,he⟩ := h.exists_mem_Ico₀ zero_lt_one t
  exact he ▸ hQ x (Ico_subset_Icc_self hx)

private theorem separated_strands {ι : Type*} [Finite ι] (a : ℝ → ι → ℂ)
    (ca : ∀ i, Continuous (fun t => a t i)) (e : Equiv.Perm ι)
    (hs : ∀ t i, a (t+1) i = a t (e i)) (hi : ∀ t, Injective (a t)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ t, Pairwise (fun i j => r ≤ dist (a t i) (a t j)) := by
  have pair (i j : ι) : ∀ᶠ r : ℝ in 𝓝 0, i ≠ j → ∀ t ∈ Icc (0:ℝ) 1, r ≤ dist (a t i) (a t j) := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hij => (hij he).elim
    · obtain ⟨s, _, hm⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) ((ca i).dist (ca j)).continuousOn
      have hp : 0 < dist (a s i) (a s j) := dist_pos.mpr ((hi s).ne he)
      filter_upwards [gt_mem_nhds hp] with r hr _ t ht
      exact hr.le.trans (hm ht)
  have pairs := eventually_all.mpr fun i => eventually_all.mpr (pair i)
  obtain ⟨r, ⟨p,half⟩,rp⟩ := (((pairs.and (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨r,rp,half.le,from_one_period (fun t => Pairwise (fun i j => r ≤ dist (a t i) (a t j))) ?_
    (fun t ht i j hij => p i j hij t ht)⟩
  intro t
  constructor
  · intro h i j hij
    have hh := h (show e.symm i ≠ e.symm j from e.symm.injective.ne hij)
    simpa only [hs,e.apply_symm_apply] using hh
  · intro h i j hij
    simpa only [hs] using h (e.injective.ne hij)

private theorem small_update {ι T : Type*} [Fintype ι] [TopologicalSpace T]
    (H : T → ℝ → ι → ℂ) (hc : ∀ i, Continuous (fun p : T × ℝ => H p.1 p.2 i))
    (e : Equiv.Perm ι) (hs : ∀ s t i, H s (t+1) i = H s t (e i))
    (s : T) (r : ℝ) :
    ∀ᶠ v in 𝓝 s, ∀ t, ∑ i, ‖r⁻¹ • (H v t i-H s t i)‖ ≤ 1/2 := by
  let W (v : T) (t : ℝ) := ∑ i, ‖r⁻¹ • (H v t i-H s t i)‖
  have ct : Continuous (fun p : T × ℝ => (s,p.2)) := continuous_const.prodMk continuous_snd
  have cW : Continuous (fun p : T × ℝ => W p.1 p.2) := continuous_finsetSum _ fun i _ =>
    (((hc i).sub ((hc i).comp ct)).const_smul r⁻¹).norm
  let U := {p : T × ℝ | W p.1 p.2 < 1/2}
  have ho : IsOpen U := isOpen_lt cW continuous_const
  have inc : ({s} : Set T) ×ˢ Icc (0:ℝ) 1 ⊆ U := by
    rintro ⟨v,t⟩ ⟨hv,_⟩
    obtain rfl : v = s := hv
    simp [U,W]
  obtain ⟨u,v,hu,_,hsu,hv,sub⟩ := generalized_tube_lemma (s := {s}) (t := Icc (0:ℝ) 1)
    isCompact_singleton isCompact_Icc ho inc
  filter_upwards [hu.mem_nhds (hsu (mem_singleton s))] with y hy
  have per (t : ℝ) : W y (t+1) = W y t := by
    simp only [W,hs]
    exact Equiv.sum_comp e (fun i => ‖r⁻¹ • (H y t i-H s t i)‖)
  exact from_one_period (fun t => W y t ≤ 1/2) (fun t => by rw [per])
    (fun t ht => (sub (a := (y,t)) ⟨hy,hv ht⟩).le)

/-- A continuous homotopy of distinct fiber points with a fixed permutation
at the angular seam gives an ambient endpoint on the closed solid-torus traces. -/
theorem ambient_of_closed_strand_homotopy {ι : Type*} [Fintype ι]
    (H : unitInterval → ℝ → ι → ℂ) (hc : ∀ i, Continuous (fun p : unitInterval × ℝ => H p.1 p.2 i))
    (e : Equiv.Perm ι) (hs : ∀ s t i, H s (t+1) i = H s t (e i))
    (hi : ∀ s t, Injective (H s t)) (hd : ∀ s t i, ‖H s t i‖ ≤ 1) :
    ∃ Φ : TopAmbientIsotopy, ∀ t i, Φ.H 1 (tubePoint (phase t) (H 0 t i)) =
      tubePoint (phase t) (H 1 t i) := by
  let P (s v : unitInterval) := ∃ Φ : TopAmbientIsotopy, ∀ t i,
    Φ.H 1 (tubePoint (phase t) (H s t i)) = tubePoint (phase t) (H v t i)
  have sections (s : unitInterval) (i : ι) : Continuous (fun t => H s t i) :=
    (hc i).comp (continuous_const.prodMk continuous_id)
  have loc (s : unitInterval) : ∀ᶠ v in 𝓝 s, P s v := by
    obtain ⟨r,rp,rb,sep⟩ := separated_strands (H s) (sections s) e (hs s) (hi s)
    filter_upwards [small_update H hc e hs s r] with v hv
    exact ambient_of_close_page_strands (H s) (H v) (sections s) (sections v) e (hs s) (hs v)
      (hd s) rp rb sep hv
  change P 0 1
  apply (isPreconnected_univ : IsPreconnected (univ : Set unitInterval)).induction₂ P
    _ _ _ (mem_univ 0) (mem_univ 1)
  · intro s _
    simpa using loc s
  · rintro s t w _ _ _ ⟨Φ,f⟩ ⟨Ψ,g⟩
    exact ⟨composeIsotopies Φ Ψ,fun a i => (congrArg (Ψ.H 1) (f a i)).trans (g a i)⟩
  · rintro s t _ _ ⟨Φ,f⟩
    exact ⟨inverseIsotopy Φ,fun a i => by
      change Φ.Hinv 1 (tubePoint (phase a) (H t a i)) = _
      rw [← f,Φ.inv_left]⟩

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
