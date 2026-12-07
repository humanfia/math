import Submission.Lib.AffineApproximation
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Geometry
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

namespace Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm

open Set Filter Function LeanEval.KnotTheory
open Submission.Lib.AffineApproximation Submission.Lib.CubicalNeighborhood
open Submission.Lib.PolyhedralPairs Submission.Lib.SmoothTetrahedra
open scoped ContDiff Topology NNReal

/-- Approximate the reference map by affine formulas and evaluate the smooth
displacement on their error. The resulting coordinate change is regular on
each closed tetrahedron and can be made uniformly close to the identity. -/
theorem coordinate_perturbation (b : AffineBasis (Fin 4) ℝ R3) {h : R3 → R3}
    (sh : ContDiff ℝ ∞ h) {Φ : R3 × R3 → R3} (sΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ x, Φ (x,0) = 0)
    (hsupp : ∀ x ∈ (interior (solid b))ᶜ, ∀ a, Φ (x,a) = 0)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ∃ (v : R3 ≃ₜ R3) (q : R3 → R3) (F : Finset Cut),
      EqOn v id (interior (solid b))ᶜ ∧ RegularCoverOn v (solid b) ∧
      (∀ x, v x = x + Φ (x, q x - h x)) ∧ (∀ x, dist (v x) x < r) ∧
      (∀ x ∈ solid b, dist (q x) (h x) < τ) ∧
      ∀ x, ∃ A : R3 →ᵃ[ℝ] R3, ∀ y, KeepsSigns F x y → q y = A y := by
  have hc : IsCompact (solid b) := (finite_range _).isCompact_convexHull ℝ
  obtain ⟨δ,hδ,htol⟩ := graph_tolerance Φ sΦ hzero hc hr
  have hne : (solid b).Nonempty := ⟨b 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
  obtain ⟨q,F,cq,hq⟩ := approximate_on_cells hc hne (convex_convexHull ℝ _) sh (lt_min hδ hτ)
  let d (x : R3) := Φ (x, q x - h x)
  have cd : Continuous d := sΦ.continuous.comp (continuous_id.prodMk (cq.sub sh.continuous))
  have val_close (x) (hx : x ∈ solid b) : dist (q x) (h x) < min δ τ := by
    obtain ⟨A,_,ha⟩ := hq x
    exact (ha x hx fun _ _ hi => hi).1
  have small (x) : ‖d x‖ < r := by
    by_cases hx : x ∈ solid b
    · exact (htol x hx (q x - h x) 0 (by simpa only [dist_eq_norm] using ((val_close x hx).trans_le (min_le_left ..)))
        (by simpa only [norm_zero] using hδ)).1
    · simpa [d,hsupp x (fun hin => hx (interior_subset hin))] using hr
  -- Both one-sided formulas have the estimate at a shared face.
  have cell (x : R3) : ∃ u : R3 → R3, ContDiff ℝ ∞ u ∧
      (∀ y, KeepsSigns F x y → d y = u y) ∧
      ∀ y, KeepsSigns F x y → ‖fderiv ℝ u y‖ < 1/2 := by
    obtain ⟨A,he,ha⟩ := hq x
    let u (y : R3) := Φ (y,A y - h y)
    let C : R3 →ᴬ[ℝ] R3 := ⟨A,A.continuous_of_finiteDimensional⟩
    have su : ContDiff ℝ ∞ u := sΦ.comp (contDiff_id.prodMk (C.contDiff.sub sh))
    refine ⟨u,su,fun y hy => by simp only [d,u,he y hy],?_⟩
    intro y hy
    by_cases hD : y ∈ solid b
    · obtain ⟨hv,hs⟩ := ha y hD hy
      rw [he y hy,dist_eq_norm] at hv
      rw [dist_eq_norm] at hs
      rw [show fderiv ℝ u y = _ from (affine_graph_deriv sΦ sh A y).fderiv]
      exact (htol y hD _ _ (hv.trans_le (min_le_left ..)) (hs.trans_le (min_le_left ..))).2
    · have hz : u =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hD] with z hz
        exact hsupp z (fun hin => hz (interior_subset hin)) _
      rw [hz.fderiv_eq]
      simp
  have lip : LipschitzWith (1/2 : ℝ≥0) d := by
    apply lipschitzOnWith_univ.mp
    apply lipschitzOn_of_cell_derivatives F convex_univ cd
    intro x _
    obtain ⟨u,su,he,hb⟩ := cell x
    refine ⟨u,fderiv ℝ u,fun y hy => he y hy.2,fun y hy =>
      ⟨(su.differentiable (by simp) y).hasFDerivAt,?_⟩⟩
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using (hb y hy.2).le
  obtain ⟨v,hv⟩ := homeomorph_of_displacement d lip
  refine ⟨v,q,F,fun x hx => by simp [hv,d,hsupp x hx],?_,hv,?_,
    fun x hx => (val_close x hx).trans_le (min_le_right ..),fun x => ?_⟩
  · obtain ⟨T,hT,hcells⟩ := tetrahedra_in_cells b F
    refine ⟨T,hT,fun t ht => ?_⟩
    obtain ⟨hi,x,_,hh⟩ := hcells t ht
    obtain ⟨u,su,he,hb⟩ := cell x
    let V := {y | ‖fderiv ℝ u y‖ < 1}
    have ho : IsOpen V := isOpen_lt (su.continuous_fderiv (by simp)).norm continuous_const
    refine ⟨hi,fun y => y + u y,V,ho,fun y hy => (hb y (hh y hy)).trans (by norm_num : (1/2 : ℝ) < 1),
      fun y hy => by rw [hv,he y (hh y hy)],(contDiff_id.add su).contDiffOn,?_⟩
    exact fun y hy => injective_of_small_deriv su hy
  · intro x
    simpa only [hv,dist_eq_norm,add_sub_cancel_left] using small x
  · obtain ⟨A,he,_⟩ := hq x
    exact ⟨A,he⟩

end Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm
