-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AxialCone.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.AxisGerms
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RayGerm

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

private theorem axial_transport :
    ∃ T : R3 ≃ₜ R3, SupportedIn T univ ∧ MapsTo T (range axialPoint) (range axialPoint) ∧
      T 0 = axialPoint 1 := by
  let φ (x : ℝ) := max x (min (3*x/2+1) (x/2+1))
  have cf : Continuous φ := by dsimp [φ]; fun_prop
  have inc : StrictMono φ := by
    intro x y h
    exact max_lt_max h (min_lt_min (by linarith : 3*x/2+1 < 3*y/2+1) (by linarith : x/2+1 < y/2+1))
  have off : EqOn φ id (Ioo (-2:ℝ) 2)ᶜ := by
    intro x hx
    change max x _ = x
    apply max_eq_left
    by_cases left : x ≤ -2
    · exact (min_le_left ..).trans (by linarith)
    · have right : 2 ≤ x := le_of_not_gt (fun hh => hx ⟨lt_of_not_ge left,hh⟩)
      exact (min_le_right ..).trans (by linarith)
  obtain ⟨T,sT,act⟩ := extend_axis_clock φ cf inc off isOpen_univ (subset_univ _)
  refine ⟨T,sT,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,(act t).symm⟩
  · have z : axialPoint 0 = 0 := by ext i; fin_cases i <;> rfl
    simpa only [z,show φ 0 = 1 by norm_num [φ]] using act 0

/-- Moving the identity germ to the origin by a compactly supported axial
motion realizes one germ of a line-fixing homeomorphism with compact support. -/
private theorem compact_axial_commutator (P : R3 ≃ₜ R3)
    (line : EqOn P id (range axialPoint)) (near : ⇑P =ᶠ[𝓝 (axialPoint 1)] id) :
    ∃ W : R3 ≃ₜ R3, SupportedIn W univ ∧ EqOn W id (range axialPoint) ∧ ⇑W =ᶠ[𝓝 0] P := by
  obtain ⟨T,⟨K,hK,_,off⟩,axis,zero⟩ := axial_transport
  let W := T.trans (P.symm.trans (T.symm.trans P))
  have pi {x : R3} (hx : x ∈ range axialPoint) : P.symm x = x := P.symm_apply_eq.mpr (line hx).symm
  have inv : ⇑P.symm =ᶠ[𝓝 (axialPoint 1)] id := near.mono fun x hx => P.symm_apply_eq.mpr hx.symm
  have ct : Tendsto T (𝓝 0) (𝓝 (axialPoint 1)) := by rw [←zero]; exact T.continuous.tendsto 0
  refine ⟨W,⟨K ∪ P '' K,hK.union (hK.image P.continuous),subset_univ _,?_⟩,?_,?_⟩
  · intro x hx
    have pk : P.symm x ∉ K := fun hk => hx (Or.inr ⟨_,hk,P.apply_symm_apply x⟩)
    have ti : T.symm (P.symm x) = P.symm x := T.symm_apply_eq.mpr (off pk).symm
    change P (T.symm (P.symm (T x))) = x
    rw [off (fun hk => hx (Or.inl hk)),id_eq,ti,P.apply_symm_apply]
  · intro x hx
    change P (T.symm (P.symm (T x))) = x
    rw [pi (axis hx),T.symm_apply_apply,line hx,id_eq]
  · filter_upwards [inv.comp_tendsto ct] with x hx
    change P (T.symm (P.symm (T x))) = P x
    rw [show P.symm (T x) = T x from hx,T.symm_apply_apply]

/-- A homogeneous PL homeomorphism fixing the axial line factors at the
origin into an axial linear isomorphism and a compactly supported germ that
fixes the entire line pointwise. -/
theorem reduce_axial_cone (M : R3 ≃ₜ R3) (cM : AffineCharts M)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, M (t • x) = t • M x) (axis : EqOn M id (range axialPoint)) :
    ∃ (B : R3 ≃ₗ[ℝ] R3) (W : R3 ≃ₜ R3), B (axialPoint 1) = axialPoint 1 ∧
      SupportedIn W univ ∧ EqOn W id (range axialPoint) ∧ ∀ᶠ x in 𝓝 (0:R3), M x = B (W x) := by
  let v := axialPoint 1
  have nv : v ≠ 0 := by intro e; have h := congrArg (fun x : R3 => x 1) e; norm_num [v,axialPoint] at h
  have sm (t : ℝ) : t • v = axialPoint t := (axial_smul t 1).trans (by rw [mul_one])
  obtain ⟨Q,B,_,bv,pos,root,tip,neg⟩ := flatten_on_ray_relative M cM hom v nv (axis (mem_range_self 1))
  have fixed (t : ℝ) : Q (t • v) = t • v :=
    (le_total 0 t).elim (pos t) (fun ht => neg t ht (axis (sm t ▸ mem_range_self t)))
  let b := B.toContinuousLinearEquiv.toHomeomorph
  let P := Q.trans b.symm
  have pline : EqOn P id (range axialPoint) := by
    rintro _ ⟨t,rfl⟩
    change b.symm (Q (axialPoint t)) = axialPoint t
    rw [←sm,fixed]
    apply b.symm_apply_eq.mpr
    change t • v = B (t • v)
    rw [map_smul,bv]
  have ptip : ⇑P =ᶠ[𝓝 v] id := tip.mono fun x hx => b.symm_apply_eq.mpr hx
  obtain ⟨W,sW,lW,near⟩ := compact_axial_commutator P pline ptip
  refine ⟨B,W,bv,sW,lW,?_⟩
  filter_upwards [near,root] with x hx hq
  change W x = b.symm (Q x) at hx
  rw [hx,←show ∀ y, b y = B y from fun _ => rfl,b.apply_symm_apply,hq]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
