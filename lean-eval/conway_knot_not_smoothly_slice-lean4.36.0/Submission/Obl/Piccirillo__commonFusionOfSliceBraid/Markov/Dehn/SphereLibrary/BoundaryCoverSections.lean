-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections.lean.
-- Adapted from: here:o022
import Submission.Lib.LiftedPolyhedra
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalBoundary

/-! Splitting two-sheeted covers of a compact three-dimensional region and its boundary components. -/

open Set Function Topology LeanEval.KnotTheory

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections

/-- Center the normal coordinate of a plane and split off its two tangential coordinates. -/
theorem split_linear_height (L : R3 →L[ℝ] ℝ) (nz : L ≠ 0) (c : ℝ) :
    ∃ h : R3 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 2), ∀ x, (h x).1 = c - L x := by
  have nl : L.toLinearMap ≠ 0 := fun he => nz (ContinuousLinearMap.coe_injective he)
  obtain ⟨v,hv⟩ := LinearMap.surjective nl 1
  change L v = 1 at hv
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  have dr : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have dp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let k : L.ker ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by
    change Module.finrank ℝ L.toLinearMap.ker = _
    omega)
  let proj (x : R3) : L.ker := ⟨x - L x • v,by simp [LinearMap.mem_ker,hv]⟩
  have cp : Continuous proj := (continuous_id.sub (L.continuous.smul continuous_const)).subtype_mk _
  let back (u : ℝ × EuclideanSpace ℝ (Fin 2)) := (k.symm u.2).val + (c-u.1) • v
  have cb : Continuous back := (continuous_subtype_val.comp (k.symm.continuous.comp continuous_snd)).add
    ((continuous_const.sub continuous_fst).smul continuous_const)
  let h : R3 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 2) := {
    toFun := fun x => (c - L x,k (proj x))
    invFun := back
    left_inv := fun x => by simp [back,proj]
    right_inv := fun u => by
      have lz : L (k.symm u.2).val = 0 := (k.symm u.2).property
      have hback : L (back u) = c-u.1 := by simp [back,lz,hv]
      apply Prod.ext
      · simp [hback]
      · change k (proj (back u)) = u.2
        rw [show proj (back u) = k.symm u.2 from Subtype.ext (by simp [proj,hback,back])]
        exact k.apply_symm_apply _
    continuous_toFun := (continuous_const.sub L.continuous).prodMk (k.continuous.comp cp)
    continuous_invFun := cb }
  exact ⟨h,fun _ => rfl⟩

/-- Use an open ball inside each half-space chart to obtain a two-sided
parameterization of a full open cylinder centered at the given boundary point. -/
theorem side_charts_of_half_spaces {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V) : HasSideCharts V := by
  intro x
  obtain ⟨e,L,c,nz,hx,law⟩ := charts x.val x.property
  obtain ⟨a,ha⟩ := split_linear_height (-L) (neg_ne_zero.mpr nz) (-c)
  let E := EuclideanSpace ℝ (Fin 2)
  let swap := (Homeomorph.prodComm ℝ E).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ))
  let ch := e.transHomeomorph (a.trans swap)
  have height (z : Y) : (ch z).2 = L (e z) - c := by
    change (a (e z)).1 = _
    rw [ha]
    simp only [neg_apply]
    ring
  have center : (ch x.val).2 = 0 := by
    rw [height,(law _ hx).2.mp x.property,sub_self]
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp ch.open_target _ (ch.map_source hx)
  let b : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) := OpenPartialHomeomorph.univBall (ch x.val) r
  let d := b.trans ch.symm
  have universal : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have inTarget (q : ℂ × ℝ) : b q ∈ ch.target := by
    apply ball
    rw [← OpenPartialHomeomorph.univBall_target (ch x.val) hr]
    exact b.map_source (universal ▸ mem_univ q)
  have source : d.source = univ := by
    rw [show d.source = b.source ∩ b ⁻¹' ch.target from b.trans_source ch.symm]
    exact eq_univ_of_forall fun q => ⟨universal ▸ mem_univ q,inTarget q⟩
  have hd := d.isOpenEmbedding source
  have form (q : ℂ × ℝ) :
      (b q).2 = (r * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹) * q.2 := by
    dsimp only [b,OpenPartialHomeomorph.univBall]
    rw [dite_eq_left hr]
    change r * ((Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ * q.2) + (ch x.val).2 = _
    rw [center]
    ring
  have pos (q : ℂ × ℝ) : 0 < r * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ := by positivity
  have h (q : ℂ × ℝ) : L (e (d q)) - c = (r * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹) * q.2 := by
    rw [← height,show ch (d q) = b q from ch.right_inv (inTarget q),form]
  have inside (q : ℂ × ℝ) : d q ∈ e.source := ch.map_target (inTarget q)
  refine ⟨⟨d,hd.continuous⟩,hd,?_,?_,?_⟩
  · intro q
    change d q ∈ frontier V ↔ _
    rw [(law _ (inside q)).2,← sub_eq_zero,h,mul_eq_zero,or_iff_right (pos q).ne']
  · intro q
    change d q ∈ V ↔ _
    rw [(law _ (inside q)).1,← sub_nonneg,h,mul_nonneg_iff_of_pos_left (pos q)]
  · change ch.symm (b 0) = x.val
    rw [show b 0 = ch x.val from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact ch.left_inv hx

@[instance_reducible] private noncomputable def projectionChartedSpace {Y : Type*} [TopologicalSpace Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) : ChartedSpace R3 Y := by
  choose e src _ using hq
  exact ⟨range e,e,src,mem_range_self⟩

/-- A compact region with ambient half-space charts has a full open bicollar
in the covering ambient three-manifold. -/
theorem bicollar_of_half_spaces {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {V : Set Y} (compact : IsCompact V)
    (dom : EuclideanDomainPrinciple) (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V) :
    ∃ c : C(frontier V × ℝ, Y), IsOpenEmbedding c ∧ ∀ x : frontier V, c (x,0) = x.val := by
  let := projectionChartedSpace hq
  exact bicollar_of_side_charts compact (side_charts_of_half_spaces charts)
    dom

/-- At the top of a two-sheeted disk tower the compact region transfers
the section property to every connected component of its frontier. -/
theorem sections_of_half_space_boundary {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {V : Set Y} [PathConnectedSpace V]
    (compact : IsCompact V) (dom : EuclideanDomainPrinciple)
    (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V)
    (sections : Submission.Lib.LiftedPolyhedra.DoubleCoverSections V) (x : frontier V) :
    Submission.Lib.LiftedPolyhedra.DoubleCoverSections (connectedComponent x) := by
  let := projectionChartedSpace hq
  exact boundary_component_sections compact (side_charts_of_half_spaces charts)
    dom sections x

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections
