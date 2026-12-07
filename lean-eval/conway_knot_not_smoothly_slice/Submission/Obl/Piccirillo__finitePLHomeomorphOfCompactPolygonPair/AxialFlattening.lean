import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialPush
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompactGermModel
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers

-- Adapted from same-tree o154/x0408, RayGerm.lean at 9a8298a.
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt affine_injective_of_interior)

/-- A closed full-dimensional convex piece through an arbitrary marked point
of a homogeneous finite-affine chart carries an invertible linear formula. -/
private theorem solid_linear_piece (M : R3 ≃ₜ R3) (cM : AffineCharts M)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, M (t • x) = t • M x) (v : R3) :
    ∃ (C : Set R3) (B : R3 ≃ₗ[ℝ] R3), Convex ℝ C ∧ v ∈ C ∧
      (interior C).Nonempty ∧ EqOn M B C := by
  obtain ⟨F,hF⟩ := cM.forward
  have hv : HasAffineFormulasAt M v := ⟨F,Eventually.of_forall hF⟩
  obtain ⟨V,_,hvV,T,cov,forms⟩ := hv.small_cover M.continuous isOpen_univ (mem_univ v)
  obtain ⟨i,hi,hvi⟩ := mem_iUnion₂.mp (cov.symm ▸ interior_subset hvV)
  obtain ⟨ai,A,eA⟩ := forms i hi
  have inC : (interior (solid i)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      (ai.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3]))
  have inj : Function.Injective A := affine_injective_of_interior A
    (fun x hx y hy e => M.injective ((eA hx).trans (e.trans (eA hy).symm))) inC
  have li := A.linear_injective_iff.mpr inj
  let B := LinearEquiv.ofBijective A.linear ⟨li,LinearMap.injective_iff_surjective.mp li⟩
  have val (x : R3) : A x = B x + A 0 := by
    change A x = A.linear x + A 0
    simpa only [vadd_eq_add,add_zero] using A.map_vadd (0:R3) x
  obtain ⟨z,hz⟩ := inC
  have cc : Continuous (fun t : ℝ => t • z) := by fun_prop
  have tc : Tendsto (fun t : ℝ => t • z) (𝓝 1) (𝓝 z) := by simpa only [one_smul] using cc.tendsto 1
  have near : ∀ᶠ t in 𝓝 (1:ℝ), t • z ∈ interior (solid i) := tc (isOpen_interior.mem_nhds hz)
  obtain ⟨t,gt,ht⟩ := near.exists_gt
  have rel : A (t • z) = t • A z := (eA (interior_subset ht)).symm.trans
    ((hom t (by linarith) z).trans (congrArg (t • ·) (eA (interior_subset hz))))
  rw [val (t • z),val z,map_smul,smul_add] at rel
  have ta : A 0 = t • A 0 := add_left_cancel rel
  have oz : (t-1) • A 0 = 0 := by rw [sub_smul,one_smul,← ta,sub_self]
  have az := (smul_eq_zero.mp oz).resolve_left (sub_ne_zero.mpr gt.ne')
  exact ⟨solid i,B,convex_convexHull ..,hvi,⟨z,hz⟩,fun x hx => (eA hx).trans (by rw [val,az,add_zero])⟩

/-- Flatten a cone chart at a ray point. The modification also leaves all
previously fixed points of the opposite ray fixed. -/
theorem flatten_on_ray_relative (M : R3 ≃ₜ R3) (cM : AffineCharts M)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, M (t • x) = t • M x)
    (v : R3) (nv : v ≠ 0) (mv : M v = v) :
    ∃ (Q : R3 ≃ₜ R3) (B : R3 ≃ₗ[ℝ] R3), AffineCharts Q ∧ B v = v ∧
      (∀ t : ℝ, 0 ≤ t → Q (t • v) = t • v) ∧
      ⇑Q =ᶠ[𝓝 0] M ∧ ⇑Q =ᶠ[𝓝 v] B ∧
      ∀ t : ℝ, t ≤ 0 → M (t • v) = t • v → Q (t • v) = t • v := by
  classical
  obtain ⟨C,B,conv,vC,⟨z,zC⟩,agree⟩ := solid_linear_piece M cM hom v
  have bv : B v = v := (agree vC).symm.trans mv
  have ray (t : ℝ) (ht : 0 ≤ t) : M (t • v) = t • v := (hom t ht v).trans (congrArg (t • ·) mv)
  by_cases zv : z = v
  · subst z
    exact ⟨M,B,cM,bv,ray,EventuallyEq.rfl,agree.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp zC),fun _ _ e => e⟩
  let d := z-v
  have nd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr zv)
  have vn : 0 < ‖v‖ := norm_pos_iff.mpr nv
  let U := ball v (‖v‖/2)
  obtain ⟨T,D,α,cT,compactD,Dsub,off,act,nonneg,pos,small⟩ :=
    small_normal_push d (isCompact_singleton (x := v)) isOpen_ball
      (singleton_subset_iff.mpr (mem_ball_self (half_pos vn))) (half_pos nd)
  have Dv (x) (hx : x ∈ D) : x ∈ U := Dsub hx
  have short (x : R3) : α x < 1/2 := by
    have e := small x
    rw [act,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (nonneg x)] at e
    nlinarith [show 0 < ‖d‖ from nd]
  have rayT (t : ℝ) (ht : 0 ≤ t) : M (T (t • v)) = B (T (t • v)) := by
    by_cases inside : t • v ∈ D
    · have distv := mem_ball.mp (Dv _ inside)
      rw [dist_eq_norm,show t • v - v = (t-1) • v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs] at distv
      have half : (1:ℝ)/2 < t := by
        by_contra! ht'
        rw [abs_of_nonpos (by linarith)] at distv
        nlinarith [mul_nonneg (sub_nonneg.mpr ht') vn.le]
      have ht' : 0 < t := by linarith
      let u := α (t • v)/t
      have hu : u ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (nonneg _) ht, (div_le_one ht').mpr ((short _).le.trans half.le)⟩
      let x := v+u • (z-v)
      have xc : x ∈ C := conv.add_smul_sub_mem vC (interior_subset zC) hu
      have eq : T (t • v) = t • x := by
        rw [act,smul_add,smul_smul,show t*u = α (t • v) by dsimp [u]; field_simp]
      rw [eq,hom _ ht,agree xc,map_smul]
    · rw [off inside,id_eq,ray t ht,map_smul,bv]
  have Tv : T v ∈ interior C := by
    apply conv.openSegment_self_interior_subset_interior vC zC
    rw [openSegment_eq_image']
    exact ⟨α v,⟨pos v (mem_singleton v),(short v).trans (by norm_num)⟩,(act v).symm⟩
  let b := B.toContinuousLinearEquiv.toHomeomorph
  have cb : AffineCharts b := ⟨Formulas.affine B.toLinearMap.toAffineMap,Formulas.affine B.symm.toLinearMap.toAffineMap⟩
  let Q := T.trans (M.trans (b.symm.trans (T.symm.trans b)))
  have reduce (x : R3) (e : M (T x) = B (T x)) : Q x = B x := by
    change b (T.symm (b.symm (M (T x)))) = _
    rw [e,show B (T x) = b (T x) from rfl,b.symm_apply_apply,T.symm_apply_apply]
    rfl
  have atv : ⇑Q =ᶠ[𝓝 v] ⇑B := by
    filter_upwards [(T.continuous.tendsto v).eventually (isOpen_interior.mem_nhds Tv)] with x hx
    exact reduce x (agree (interior_subset hx))
  have away : (0:R3) ∉ D := fun hz => by
    have h := mem_ball.mp (Dv 0 hz)
    rw [dist_zero_left] at h
    linarith
  have offT : ⇑T =ᶠ[𝓝 0] id := off.eventuallyEq_of_mem (compactD.isClosed.isOpen_compl.mem_nhds away)
  have offTi : ⇑T.symm =ᶠ[𝓝 0] id := offT.mono fun x hx => T.symm_apply_eq.mpr hx.symm
  have m0 : M 0 = 0 := by simpa only [zero_smul] using hom 0 le_rfl 0
  have bt : Tendsto (b.symm ∘ M) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,m0,show b.symm 0 = 0 from B.symm.map_zero] using (b.symm.continuous.comp M.continuous).tendsto 0
  have opposite (t : ℝ) (ht : t ≤ 0) (fx : M (t • v) = t • v) : Q (t • v) = t • v := by
    have outside : t • v ∉ D := by
      intro inside
      have h := mem_ball.mp (Dv _ inside)
      rw [dist_eq_norm,show t • v-v=(t-1) • v by rw [sub_smul,one_smul],
        norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith)] at h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ht vn.le]
    have e : T (t • v) = t • v := off outside
    apply (reduce _ (by rw [e,fx,map_smul,bv])).trans
    rw [map_smul,bv]
  refine ⟨Q,B,cT.trans (cM.trans (cb.symm.trans (cT.symm.trans cb))),bv,
    fun t ht => (reduce _ (rayT t ht)).trans (by rw [map_smul,bv]),?_,atv,opposite⟩
  filter_upwards [offT,offTi.comp_tendsto bt] with x e f
  change b (T.symm (b.symm (M (T x)))) = M x
  rw [show T x = x from e,show T.symm (b.symm (M x)) = b.symm (M x) from f,b.apply_symm_apply]

/-- A cone chart fixing a ray can keep its germ at the vertex and become
affine near any other point on that ray. The entire ray stays fixed. -/
theorem flatten_on_ray (M : R3 ≃ₜ R3) (cM : AffineCharts M)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, M (t • x) = t • M x)
    (v : R3) (nv : v ≠ 0) (mv : M v = v) :
    ∃ (Q : R3 ≃ₜ R3) (B : R3 ≃ₗ[ℝ] R3), AffineCharts Q ∧ B v = v ∧
      (∀ t : ℝ, 0 ≤ t → Q (t • v) = t • v) ∧
      ⇑Q =ᶠ[𝓝 0] M ∧ ⇑Q =ᶠ[𝓝 v] B := by
  obtain ⟨Q,B,cQ,bv,ray,zero,atv,_⟩ := flatten_on_ray_relative M cM hom v nv mv
  exact ⟨Q,B,cQ,bv,ray,zero,atv⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
