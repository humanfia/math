import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Fourth

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

theorem simplyConnected_target_of_chart (e : OpenPartialHomeomorph ℂ ℂ)
    (hs : IsSimplyConnected e.source) : IsSimplyConnected e.target := by
  let : SimplyConnectedSpace e.source := hs
  exact e.toHomeomorphSourceTarget.symm.toHomotopyEquiv.simplyConnectedSpace

theorem tantibar_surjective (c : ℂ) : Function.Surjective (Tantibar c) := by
  intro y
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y - c) (by norm_num : 0 < 2)
  exact ⟨conj r, by simp only [Tantibar, Complex.conj_conj, hr, sub_add_cancel]⟩

/-- An open quadratic preimage component of a simply connected domain is simply connected. -/
theorem simplyConnected_preimage_component {c x : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ)
    (hx : Tantibar c x ∈ U) :
    IsSimplyConnected (connectedComponentIn ((Tantibar c) ⁻¹' U) x) := by
  by_cases hc : c ∈ U
  · obtain ⟨a, b, has, hat, _⟩ := quadratic_preimage_chart hU hsc hne hc
    have hs : IsSimplyConnected ((Tantibar c) ⁻¹' U) := by
      rw [← has]
      exact simplyConnected_of_disc_chart a hat
    rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx]
    exact hs
  obtain ⟨g, hgd, hg⟩ := holomorphic_square_root hU hsc
    (differentiable_id.sub_const c).differentiableOn
    (fun w hw => sub_ne_zero.mpr fun h => hc (h ▸ hw))
  have hgi : InjOn g U := by
    intro w hw v hv he
    have hh := congrArg (fun t : ℂ => t ^ 2) he
    rw [hg, hg] at hh
    exact sub_left_inj.mp hh
  obtain ⟨a, has, hat, haeq, _, _⟩ := analytic_chart_of_injOn hU hgd hgi
  let L : ℂ → ℂ := fun w => conj (g w)
  let V : Set ℂ := L '' U
  have hVeq : V = (starRingEnd ℂ) '' a.target := by
    rw [hat, image_image]
  have hV : IsOpen V := hVeq ▸ Complex.conjCLE.toHomeomorph.isOpenMap _ a.open_target
  have hVsc : IsSimplyConnected V := by
    rw [hVeq]
    apply Complex.conjCLE.toHomeomorph.isSimplyConnected_image.mpr
    exact simplyConnected_target_of_chart a (has.symm ▸ hsc)
  let W : Set ℂ := (fun w : ℂ => -w) '' V
  have hW : IsOpen W := (Homeomorph.neg ℂ).isOpenMap _ hV
  have hWsc : IsSimplyConnected W := (Homeomorph.neg ℂ).isSimplyConnected_image.mpr hVsc
  have hFL : ∀ w : ℂ, Tantibar c (L w) = w := by
    intro w
    simp only [L, Tantibar, Complex.conj_conj, hg, sub_add_cancel, id_eq]
  have hneg : ∀ w : ℂ, Tantibar c (-w) = Tantibar c w := by intro w; simp [Tantibar]
  have hd : Disjoint V W := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
    have hvu : v = u := by
      have hh := congrArg (Tantibar c) he
      simpa only [hneg, hFL] using hh
    subst v
    have hL0 : L u = 0 := by linear_combination -he / 2
    have hgu : g u = 0 := by simpa only [L, map_eq_zero] using hL0
    have huc : u = c := by
      have hh := hg u
      rw [hgu, zero_pow (by norm_num : 2 ≠ 0)] at hh
      exact sub_eq_zero.mp hh.symm
    exact hc (huc ▸ hu)
  have hpre : (Tantibar c) ⁻¹' U = V ∪ W := by
    ext w
    constructor
    · intro hw
      have hsq : g (Tantibar c w) ^ 2 = (conj w) ^ 2 := by
        rw [hg]
        simp [Tantibar]
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with he | he
      · left
        exact ⟨Tantibar c w, hw, by simp only [L, he, Complex.conj_conj]⟩
      · right
        refine ⟨L (Tantibar c w), ⟨Tantibar c w, hw, rfl⟩, ?_⟩
        simp only [L, he, map_neg, Complex.conj_conj, neg_neg]
    · rintro (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
      · change Tantibar c (L v) ∈ U
        rwa [hFL]
      · change Tantibar c (-L v) ∈ U
        rwa [hneg, hFL]
  have hxpre : x ∈ (Tantibar c) ⁻¹' U := hx
  have hcc := isPreconnected_connectedComponentIn (F := (Tantibar c) ⁻¹' U) (x := x)
  have hccsub : connectedComponentIn ((Tantibar c) ⁻¹' U) x ⊆ V ∪ W := by
    rw [← hpre]
    exact connectedComponentIn_subset _ _
  rcases (show x ∈ V ∪ W from hpre ▸ hxpre) with hxV | hxW
  · have heq : connectedComponentIn ((Tantibar c) ⁻¹' U) x = V := by
      apply subset_antisymm
      · exact hcc.subset_left_of_subset_union hV hW hd hccsub
          ⟨x, mem_connectedComponentIn hxpre, hxV⟩
      · exact hVsc.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hxV
          (by rw [hpre]; exact subset_union_left)
    rwa [heq]
  · have heq : connectedComponentIn ((Tantibar c) ⁻¹' U) x = W := by
      apply subset_antisymm
      · exact hcc.subset_right_of_subset_union hV hW hd hccsub
          ⟨x, mem_connectedComponentIn hxpre, hxW⟩
      · exact hWsc.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hxW
          (by rw [hpre]; exact subset_union_right)
    rwa [heq]

end Submission.Obl.characteristic_basin_antiquadratic_cover
