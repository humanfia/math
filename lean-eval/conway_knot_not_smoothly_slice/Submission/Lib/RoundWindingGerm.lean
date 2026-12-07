-- Adapted from: here:o068
import Submission.Lib.RoundTubeGeometry.Square
import Submission.Lib.RoundTorusWinding

/-! Smooth realizations of meridian-preserving winding matrices on a closed round solid torus. -/

namespace Submission.Lib.RoundWindingGerm

open LeanEval.KnotTheory Set Metric
open Submission.Lib.RoundTubeGeometry
open Submission.Lib.RoundTorusWinding (winding norm_winding signedCircle signedPlane winding_smooth winding_symm_smooth)
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Lib.SolidTorusSlopes (Angle Torus slope boundaryPoint)
open scoped ContDiff ComplexConjugate Topology

noncomputable section

private theorem norm_winding_symm (e d : ℤˣ) (k : ℤ) (p : Circle × ℂ) :
    ‖((winding e d k).symm p).2‖ = ‖p.2‖ := by
  have h := norm_winding e d k ((winding e d k).symm p)
  rwa [(winding e d k).apply_symm_apply,eq_comm] at h

private def inPolar (F : (Circle × ℂ) ≃ₜ (Circle × ℂ)) : OpenPartialHomeomorph R3 R3 :=
  (polarChart.symm.transHomeomorph F).trans polarChart

private theorem norm_positive {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) (hr : r < 1) : 0 < 1+z.re := by
  linarith [neg_abs_le z.re,Complex.abs_re_le_norm z]

private theorem norm_inPolar {F : (Circle × ℂ) ≃ₜ (Circle × ℂ)}
    (hF : ∀ p, ‖(F p).2‖ = ‖p.2‖) {x : R3} {r : ℝ} (hx : ‖normal x‖ ≤ r) (hr : r < 1) :
    x ∈ (inPolar F).source ∧ ‖normal (inPolar F x)‖ = ‖normal x‖ := by
  let p := F (polarChart.symm x)
  have hp : ‖p.2‖ = ‖normal x‖ := hF (polarChart.symm x)
  have hpos : 0 < 1 + p.2.re := norm_positive (hp.le.trans hx) hr
  exact ⟨⟨positive_base hx hr,hpos⟩,(congrArg norm (normal_place p.1 hpos.le)).trans hp⟩

private theorem polar_coordinates_smooth :
    ContDiffOn ℝ ∞ (fun x : R3 => (phase (base x) : ℂ)) {x | base x ≠ 0} ∧
    ContDiffOn ℝ ∞ normal {x | base x ≠ 0} :=
  ⟨fun x hx => ((phase_smooth hx).comp x base.contDiff.contDiffAt).contDiffWithinAt,
    fun _ hx => (normal_smooth hx).contDiffWithinAt⟩

private theorem winding_inPolar_smooth (e d : ℤˣ) (k : ℤ) {x : R3} (hx : base x ≠ 0) :
    ContDiffAt ℝ ∞ (inPolar (winding e d k)) x :=
  (place_smooth.comp_contDiffOn (winding_smooth e d k
    polar_coordinates_smooth.1 polar_coordinates_smooth.2)).contDiffAt
    ((isOpen_ne.preimage base.continuous).mem_nhds hx)

private theorem winding_inPolar_symm_smooth (e d : ℤˣ) (k : ℤ) {x : R3} (hx : base x ≠ 0) :
    ContDiffAt ℝ ∞ (inPolar (winding e d k)).symm x :=
  (place_smooth.comp_contDiffOn (winding_symm_smooth e d k
    polar_coordinates_smooth.1 polar_coordinates_smooth.2)).contDiffAt
    ((isOpen_ne.preimage base.continuous).mem_nhds hx)

/-- The boundary point with longitude and meridian given in turns. -/
def roundBoundary {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (z : Torus) : Tube r :=
  ⟨squareRound hr (boundaryPoint z).val,
    squareRound_image hr hr₁ ▸ mem_image_of_mem _ (boundaryPoint z).property⟩

private theorem apply_boundary {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (e d : ℤˣ) (k : ℤ) (z : Torus) :
    inPolar (winding e d k) (roundBoundary hr hr₁ z).val = (roundBoundary hr hr₁ (slope e d k z)).val := by
  let a := anglePoint z.1
  let b := anglePoint z.2
  have hn : ‖r • (b : ℂ)‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  have hp : (a, r • (b : ℂ)) ∈ polarChart.source := norm_positive hn.le hr₁
  change inPolar (winding e d k) (squareRound hr (boundaryPoint z).val) =
    squareRound hr (boundaryPoint _).val
  rw [squareRound_boundaryPoint, squareRound_boundaryPoint]
  change polarChart (winding e d k (polarChart.symm (polarChart (a,r • (b : ℂ))))) = _
  rw [polarChart.left_inv hp]
  change place (signedCircle e a) (((a^k : Circle) : ℂ) * signedPlane d (r • (b : ℂ))) =
    place (anglePoint (slope e d k z).1) (r • (anglePoint (slope e d k z).2 : ℂ))
  rw [map_smul, mul_smul_comm]
  have hp' := RoundTorusWinding.boundary_action e d k z
  change (signedCircle e z.1.toCircle,
    ((z.1.toCircle ^ k : Circle) : ℂ) * signedPlane d (z.2.toCircle : ℂ)) =
    ((slope e d k z).1.toCircle, ((slope e d k z).2.toCircle : ℂ)) at hp'
  have ha (t : Angle) : anglePoint t = t.toCircle := AddCircle.homeomorphCircle_apply _ t
  apply congrArg₂ place
  · exact congrArg (fun u : Circle => (u : ℂ)) (by simpa only [a,ha] using congrArg Prod.fst hp')
  · exact congrArg (fun w : ℂ => r • w) (by simpa only [a,b,ha] using congrArg Prod.snd hp')

/-- Every longitude-meridian winding matrix preserving the meridian is realized
on the closed round torus by a homeomorphism which agrees with an ambient
diffeomorphism throughout the open tube of half the radius. -/
theorem smooth_slope {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (e d : ℤˣ) (k : ℤ) :
    ∃ (v : Tube r ≃ₜ Tube r) (q : OpenPartialHomeomorph R3 R3),
      (∀ z : Torus, v (roundBoundary hr hr₁ z) = roundBoundary hr hr₁ (slope e d k z)) ∧
      q.source = {x | ‖normal x‖ < r/2} ∧ redCircle ⊆ q.source ∧ q.source ⊆ interior (Tube r) ∧
      q '' redCircle = redCircle ∧ ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target ∧
      ∀ x : Tube r, x.val ∈ q.source → (v x).val = q x.val := by
  let F := winding e d k
  let P := inPolar F
  have forward {x : R3} (hx : x ∈ Tube r) : x ∈ P.source ∧ ‖normal (P x)‖ = ‖normal x‖ :=
    norm_inPolar (norm_winding e d k) ((mem_tube hr.le).mp hx) hr₁
  have backward {y : R3} (hy : y ∈ Tube r) : y ∈ P.target ∧ ‖normal (P.symm y)‖ = ‖normal y‖ :=
    norm_inPolar (norm_winding_symm e d k) ((mem_tube hr.le).mp hy) hr₁
  have ht : P '' Tube r = Tube r := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (mem_tube hr.le).mpr ((forward hx).2.trans_le ((mem_tube hr.le).mp hx))
    · intro y hy
      exact ⟨P.symm y,(mem_tube hr.le).mpr ((backward hy).2.trans_le ((mem_tube hr.le).mp hy)),
        P.right_inv (backward hy).1⟩
  let v := P.homeomorphOfImageSubsetSource (fun x hx => (forward hx).1) ht
  let U := {x : R3 | ‖normal x‖ < r/2}
  have hU : IsOpen U := isOpen_lt normal_cont.norm continuous_const
  have uT : U ⊆ Tube r := fun x hx => (mem_tube hr.le).mpr (hx.le.trans (half_le_self hr.le))
  let q := P.restrOpen U hU
  have qs : q.source = U := inter_eq_right.mpr (fun x hx => (forward (uT hx)).1)
  have cU : redCircle ⊆ U := fun x hx => by
    change ‖normal x‖ < r/2
    rw [normal_zero.mpr hx,norm_zero]
    exact half_pos hr
  refine ⟨v, q, fun z => Subtype.ext (apply_boundary hr hr₁ e d k z), qs, qs.symm ▸ cU,
    qs.symm ▸ interior_maximal uT hU, ?_, ?_, ?_, fun _ _ => rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      apply normal_zero.mp (norm_eq_zero.mp ?_)
      exact (forward (uT (cU hx))).2.trans (by rw [normal_zero.mpr hx,norm_zero])
    · intro y hy
      have b := backward (uT (cU hy))
      refine ⟨P.symm y, normal_zero.mp (norm_eq_zero.mp (b.2.trans ?_)), P.right_inv b.1⟩
      rw [normal_zero.mpr hy,norm_zero]
  · intro x hx
    exact (winding_inPolar_smooth e d k hx.1.1).contDiffWithinAt
  · intro x hx
    exact (winding_inPolar_symm_smooth e d k hx.1.1).contDiffWithinAt

end
end Submission.Lib.RoundWindingGerm
