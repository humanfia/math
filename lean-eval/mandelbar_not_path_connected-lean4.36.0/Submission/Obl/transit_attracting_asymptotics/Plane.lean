import Submission.Port.RealIrreducible
import Submission.Obl.transit_attracting_asymptotics.Model
import Submission.Obl.transit_attracting_asymptotics.Comparison

open Complex Filter Topology Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_attracting_asymptotics

open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection
open continued_equator_contains_critical_tail

/-- Transfer the canonical chart and compare it with the supplied attracting chart. -/
lemma model_comparison {c z q s e : ℂ} {R1 R K : ℝ} {Φ : ℂ → ℂ} {U : Set ℂ}
    (hq : q ≠ 0) (hz : (Tantibar c)^[5] z = z)
    (h : Good (fun u => coord q z s ((Tantibar c)^[5] (uncoord q z s u))) e R1 R K)
    (hp : ∀ u ∈ petal R, u + s ≠ 0)
    (hU : IsOpen U) (hmU : MapsTo ((Tantibar c)^[5]) U U)
    (htU : ∀ w ∈ U, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hΦ : DifferentiableOn ℂ Φ U) (hiΦ : InjOn Φ U)
    (heΦ : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2)
    (hcover : ∃ A : ℝ, ∀ ξ : ℂ, A < ξ.re → ∃ w ∈ U, Φ w = ξ) :
    ∃ b : ℂ, ∃ X : ℝ, ∀ w ∈ U, X ≤ (Φ w).re →
      coord q z s w ∈ petal R ∧
      phi (fun u => coord q z s ((Tantibar c)^[5] (uncoord q z s u))) e
        (coord q z s w) = Φ w + b := by
  let g := (Tantibar c)^[5]
  let G := fun u => coord q z s (g (uncoord q z s u))
  change Good G e R1 R K at h
  let P : Set ℂ := {w | w ≠ z ∧ coord q z s w ∈ petal R}
  let φ := fun w => phi G e (coord q z s w)
  have hcoord : ContinuousOn (coord q z s) {w | w ≠ z} := by
    exact (continuousOn_kap hq).sub continuousOn_const
  have hP : IsOpen P := hcoord.isOpen_inter_preimage isOpen_ne (isOpen_petal R)
  have hφ : DifferentiableOn ℂ φ P := by
    intro w hw
    exact ((h.differentiableOn_phi.differentiableAt ((isOpen_petal R).mem_nhds hw.2)).comp w
      (differentiableAt_coord hq hw.1)).differentiableWithinAt
  have hiP : InjOn φ P := by
    intro v hv w hw he
    have hec := h.phi_injOn hv.2 hw.2 he
    apply kap_injOn hq hv.1 hw.1
    exact sub_left_inj.mp hec
  have hconj : ∀ w, w ≠ z → G (coord q z s w) = coord q z s (g w) := by
    intro w hw
    simp only [G, uncoord_coord hq hw]
  have hmP : MapsTo g P P := by
    intro w hw
    have hg := h.mapsG hw.2
    rw [hconj w hw.1] at hg
    refine ⟨?_, hg⟩
    intro he
    have hn := hp _ hg
    simp only [he, coord, kap_self, zero_sub, neg_add_cancel] at hn
    exact hn rfl
  have heP : ∀ w ∈ P, φ (g w) = conj (φ w) + 1 / 2 := by
    intro w hw
    change phi G e (coord q z s (g w)) = conj (phi G e (coord q z s w)) + 1 / 2
    rw [← hconj w hw.1]
    exact h.phi_G hw.2
  obtain ⟨χ, A, hχ, _, _⟩ := h.exists_chi
  have hcoverP : ∃ A : ℝ, ∀ ξ : ℂ, A < ξ.re → ∃ w ∈ P, φ w = ξ := by
    refine ⟨A, fun ξ hξ => ?_⟩
    obtain ⟨hu, he⟩ := hχ ξ hξ
    refine ⟨uncoord q z s (χ ξ), ⟨uncoord_ne hq (hp _ hu), ?_⟩, ?_⟩
    · rw [coord_uncoord hq (hp _ hu)]
      exact hu
    · change phi G e (coord q z s (uncoord q z s (χ ξ))) = ξ
      rw [coord_uncoord hq (hp _ hu)]
      exact he
  have hzU : z ∉ U := by
    intro hzU
    have hr := congrArg Complex.re (heΦ z hzU)
    rw [hz] at hr
    simp only [add_re, conj_re, div_ofNat_re, one_re] at hr
    linarith
  have habs : ∀ w ∈ U, ∃ n : ℕ, (g^[2])^[n] w ∈ P := by
    intro w hw
    have hne (n : ℕ) : (Tantibar c)^[10 * n] w ≠ z := by
      intro he
      apply hzU
      have hmem := (hmU.iterate 2).iterate n hw
      rwa [return_iterate, he] at hmem
    obtain ⟨hesc, hseq⟩ := coordinate_even_sequence (s := s) hq hz
      (fun _ => rfl) (htU w hw) hne (even_step c w)
    have hab := eventually_mem_good_petal h (Eventually.of_forall hseq) hesc
    obtain ⟨n, hn⟩ := hab.exists
    exact ⟨n, by rw [return_iterate]; exact ⟨hne n, hn⟩⟩
  obtain ⟨b, X, hdeep⟩ := compare_deep (differentiable_return c) hU hΦ hiΦ hmU heΦ hcover
    hP hφ hiP hmP heP hcoverP habs
  exact ⟨b, X, fun w hw hX => ⟨(hdeep w hw hX).1.2, (hdeep w hw hX).2⟩⟩

end Submission.Obl.transit_attracting_asymptotics
