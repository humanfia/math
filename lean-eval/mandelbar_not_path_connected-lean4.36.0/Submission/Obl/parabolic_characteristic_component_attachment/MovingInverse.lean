import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_attachment.InverseShrinking

/-!
# Shrinking branches with varying marked points

The marked point is allowed to move in a compact subset of the source, and
its inverse image need only lie in the closure of the basin. This makes the
shrinking estimate usable uniformly along compact portions of the boundary.
-/

open Set Filter Topology Metric

namespace Submission.Obl.parabolic_characteristic_component_attachment

open parabolic_characteristic_component_properties

/-- Equicontinuity permits replacing a converging marked point by its limit,
even when the function varies along the same filter. -/
theorem tendsto_fixed_mark_of_equicontinuous
    {ι X : Type*} [MetricSpace X] {l : Filter ι} {F : ι → X → ℂ}
    {a : X} {A : ι → X} {x : ℂ} (hF : EquicontinuousAt F a)
    (hA : Tendsto A l (𝓝 a))
    (ht : Tendsto (fun i => F i (A i)) l (𝓝 x)) :
    Tendsto (fun i => F i a) l (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.equicontinuousAt_iff.mp hF (ε / 2) (half_pos hε)
  filter_upwards [hA.eventually (ball_mem_nhds a hδ),
    ht.eventually (ball_mem_nhds x (half_pos hε))] with i hiA hit
  have hdist := hδF (A i) hiA i
  exact lt_of_le_of_lt (dist_triangle (F i a) (F i (A i)) x) (by linarith)

/-- A convergent sequence of increasingly deep preimages of a fixed point
different from the attracting limit cannot converge to an interior basin point. -/
theorem return_preimage_limit_mem_frontier (c z b : ℂ) {U : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    {ι : Type*} {l : Filter ι} [NeBot l] {k : ι → ℕ} {v : ι → ℂ} {a x : ℂ}
    (hk : Tendsto k l atTop) (hv : Tendsto v l (𝓝 x))
    (hx : x ∈ closure U) (haz : a ≠ z)
    (hinv : ∀ i, (returnMap c)^[k i] (v i) = a) : x ∈ frontier U := by
  have hUo : IsOpen U := hU ▸ isOpen_interior.connectedComponentIn
  refine ⟨hx, ?_⟩
  rw [hUo.interior_eq]
  intro hxU
  have hUA : U ⊆ interior (basin (returnMap c) z) := hU ▸ connectedComponentIn_subset _ _
  have hret : TendstoLocallyUniformlyOn (fun n : ℕ => (returnMap c)^[n])
      (fun _ => z) atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mpr
    intro K hKU hK
    exact return_iterates_uniformOn_compact c z hK (hKU.trans hUA)
  have hret' : TendstoLocallyUniformlyOn (fun i => (returnMap c)^[k i])
      (fun _ => z) l U := by
    intro E hE w hw
    obtain ⟨W, hW, hEW⟩ := hret E hE w hw
    exact ⟨W, hW, hk.eventually hEW⟩
  have hvU : Tendsto v l (𝓝[U] x) := by
    rwa [hUo.nhdsWithin_eq hxU]
  have hlim := hret'.tendsto_comp continuousWithinAt_const hxU hvU
  have hconst : Tendsto (fun _ : ι => a) l (𝓝 z) := hlim.congr hinv
  exact haz (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Uniform shrinking on a compact source set, allowing the marked point to
vary in another compact set separated from the attracting limit. -/
theorem return_inverse_diam_shrinking_moving_mark (c z b : ℂ) {U V K L : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) b)
    (hUb : Bornology.IsBounded U)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    (hK : IsCompact K) (hKV : K ⊆ V)
    (hL : IsCompact L) (hLV : L ⊆ V) (hzL : z ∉ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f V →
      (∀ w ∈ V, (returnMap c)^[n] (f w) = w) →
      (∃ a ∈ L, f a ∈ closure U) →
      ∀ v ∈ K, ∀ w ∈ K, dist (f v) (f w) < ε := by
  classical
  by_contra hneg
  push Not at hneg
  choose k hk F hFd hFi hmark v hv w hw hdist using hneg
  choose A hAL hAU using hmark
  have hkTop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨a, haL, s, hs, hAs⟩ := hL.tendsto_subseq hAL
  obtain ⟨x, hxcl, t, ht, hxt⟩ := hUb.isCompact_closure.tendsto_subseq
    (fun n => hAU (s n))
  let q : ℕ → ℕ := fun n => s (t n)
  have hq : Tendsto q atTop atTop := hs.tendsto_atTop.comp ht.tendsto_atTop
  have hAq : Tendsto (fun n => A (q n)) atTop (𝓝 a) := hAs.comp ht.tendsto_atTop
  have hFbound : UniformlyBoundedOn (fun n => F (q n)) V := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hVb
    intro M hM
    refine ⟨closedBall 0 (max (‖c‖ + 2) B), isCompact_closedBall _ _, ?_⟩
    intro n y hy
    rw [mem_closedBall_zero_iff]
    have hh := norm_iterate_le_of_later_le (c := c) (w := F (q n) y)
      (le_max_left (‖c‖ + 2) B) (Nat.zero_le (10 * k (q n)))
    simp only [Function.iterate_zero, id_eq] at hh
    apply hh
    rw [← returnMap_iterate, hFi (q n) y (hM.1 hy)]
    exact (hB y (hM.1 hy)).trans (le_max_right _ _)
  have hEqui : Equicontinuous (fun n (y : L) => F (q n) y) :=
    (equicontinuous_restrict_iff _).mpr
      (hFbound.equicontinuousOn hVo (fun n => hFd (q n)) ⟨hLV, hL⟩)
  have hAq' : Tendsto (fun n => (⟨A (q n), hAL (q n)⟩ : L)) atTop
      (𝓝 (⟨a, haL⟩ : L)) := tendsto_subtype_rng.mpr hAq
  have hfixed : Tendsto (fun n => F (q n) a) atTop (𝓝 x) :=
    tendsto_fixed_mark_of_equicontinuous (F := fun n (y : L) => F (q n) y)
      (hEqui ⟨a, haL⟩) hAq' hxt
  have hdepth := hkTop.comp hq
  have hx : x ∈ frontier U := return_preimage_limit_mem_frontier c z b hU
    hdepth hfixed hxcl (fun he => hzL (he ▸ haL))
    (fun n => hFi (q n) a (hLV haL))
  have hcollapse := return_inverse_branches_collapse c z b hU hVo hVc hVb (hLV haL) hx
    (fun n => hFd (q n)) (fun n => hFi (q n)) hdepth hfixed
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hcollapse.mono hKV)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)).exists
  have hvx := hn (v (q n)) (hv (q n))
  have hwx := hn (w (q n)) (hw (q n))
  have htri := dist_triangle (F (q n) (v (q n))) x (F (q n) (w (q n)))
  rw [dist_comm (F (q n) (v (q n))) x] at htri
  linarith [hdist (q n)]

end Submission.Obl.parabolic_characteristic_component_attachment
