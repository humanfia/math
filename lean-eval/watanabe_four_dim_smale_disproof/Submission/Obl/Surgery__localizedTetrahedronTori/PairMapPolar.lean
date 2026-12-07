import Mathlib
import Submission.Lib.TetrahedronIntegral

/-! # Polar angular form of a surgery pair map

Adapted from: here:o020
The common-control collision computation was developed in x0101’s
ControlledPair and MovingPolar. The map here may also superpose several
page displacements as in x0153’s o050 PairSquare.

A smooth map of ordered pairs sends the diagonal to the diagonal and
preserves distinct pairs. The derivative of its output difference in the
second input point is its normal map. When this derivative is invertible,
the angular form of the actual output chord extends across every finite
collision. Time and both endpoints can enter both components of the map. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar

open Submission.Lib TetrahedronIntegral Set Function NormedSpace Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

def gap (H : PairChart → E × E) (z : PairChart) : E := (H z).2 - (H z).1

def axis : E →L[ℝ] PairChart := (0 : E →L[ℝ] Base).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))

theorem axis_apply (u : E) : axis u = (0,0,u) := rfl

def center (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1)

def down (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1 + z.2.2.1 • z.2.2.2)

def normal (H : PairChart → E × E) (z : Base × E) : E →L[ℝ] E :=
  (fderiv ℝ (gap H) (z.1,z.2,z.2)).comp axis

def differential (H : PairChart → E × E) (v : PolarChart × ℝ) : E :=
  fderiv ℝ (gap H) (center v.1 + (v.2*v.1.2.2.1) • axis v.1.2.2.2) (axis v.1.2.2.2)

def vector (H : PairChart → E × E) (z : PolarChart) : E := ∫ t in (0:ℝ)..1, differential H (z,t)

theorem smooth_gap {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (gap H) :=
  (contDiff_snd.comp hH).sub (contDiff_fst.comp hH)

theorem smooth_normal {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (normal H) :=
  (((smooth_gap hH).fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_snd))).clm_comp contDiff_const

theorem smooth_differential {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (differential H) := by
  have ca : ContDiff ℝ ∞ center := by unfold center; fun_prop
  have vu : ContDiff ℝ ∞ (fun v : PolarChart × ℝ ↦ axis v.1.2.2.2) := axis.contDiff.comp (by fun_prop)
  have rt : ContDiff ℝ ∞ (fun v : PolarChart × ℝ ↦ v.2*v.1.2.2.1) := by fun_prop
  have loc := (ca.comp (contDiff_fst (F := ℝ))).add (rt.smul vu)
  let df (v : PairChart × PairChart) := fderiv ℝ (gap H) v.1 v.2
  have hd : ContDiff ℝ ∞ df := (smooth_gap hH).contDiff_fderiv_apply (by simp)
  change ContDiff ℝ ∞ (df ∘ fun v : PolarChart × ℝ ↦ (center v.1 + (v.2*v.1.2.2.1) • axis v.1.2.2.2,axis v.1.2.2.2))
  exact hd.comp (loc.prodMk vu)

theorem smooth_vector {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (vector H) :=
  ContDiff.parametric_intervalIntegral (n := ⊤) (a := (0:ℝ)) (b := 1) (μ := volume) (smooth_differential hH)

theorem vector_zero (H : PairChart → E × E) (q : Base) (x u : E) :
    vector H (q,x,0,u) = normal H (q,x) u := by
  simp [vector,differential,normal,center]

theorem full_segment (z : PolarChart) : center z + z.2.2.1 • axis z.2.2.2 = down z := by
  rcases z with ⟨q,x,r,u⟩
  simp [center,axis_apply,down,Prod.smul_mk,Prod.mk_add_mk]

theorem scaled_vector {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H)
    (hdiag : ∀ q x, (H (q,x,x)).1 = (H (q,x,x)).2) (z : PolarChart) :
    z.2.2.1 • vector H z = gap H (down z) := by
  let r := z.2.2.1
  let u := axis z.2.2.2
  let c := center z
  have d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ c + (s*r) • u) (r • u) t := by
    simpa using (((hasDerivAt_id t).mul_const r).smul_const u).const_add c
  have h (t : ℝ) : HasDerivAt (fun s : ℝ ↦ gap H (c + (s*r) • u)) (r • differential H (z,t)) t := by
    simpa only [differential,r,u,c,Function.comp_def,ContinuousLinearMap.map_smul] using
      (((smooth_gap hH).differentiable (by simp) (c+(t*r) • u)).hasFDerivAt.comp_hasDerivAt t (d t))
  have hc : Continuous (fun s : ℝ ↦ r • differential H (z,s)) :=
    (continuous_const (y := r)).fun_smul ((smooth_differential hH).continuous.comp (continuous_const.prodMk continuous_id))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t) (hc.intervalIntegrable 0 1)
  have h0 : gap H (center z) = 0 := sub_eq_zero.mpr (hdiag z.1 z.2.1).symm
  simpa only [intervalIntegral.integral_smul,vector,r,u,c,one_mul,zero_mul,zero_smul,add_zero,full_segment,h0,sub_zero] using hi

theorem vector_nonzero {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H)
    (hdiag : ∀ q x, (H (q,x,x)).1 = (H (q,x,x)).2)
    (hd : ∀ z : PairChart, z.2.1 ≠ z.2.2 → (H z).1 ≠ (H z).2)
    {z : PolarChart} (hN : Injective (normal H (z.1,z.2.1))) (hu : z.2.2.2 ≠ 0) : vector H z ≠ 0 := by
  obtain ⟨q,x,r,u⟩ := z
  by_cases hr : r = 0
  · subst r
    rw [vector_zero]
    exact fun h ↦ hu (hN (h.trans (map_zero _).symm))
  · have hxy : (down (q,x,r,u)).2.1 ≠ (down (q,x,r,u)).2.2 := by
      change x ≠ x + r • u
      simpa using smul_ne_zero hr hu
    have hn : gap H (down (q,x,r,u)) ≠ 0 := sub_ne_zero.mpr (hd _ hxy).symm
    intro hz
    exact hn ((scaled_vector hH hdiag (q,x,r,u)).symm.trans (by rw [hz,smul_zero]))

/-- The normal map is the derivative in the second spatial input with the
first input and both clocks fixed. -/
theorem normal_slice {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) (q : Base) (x : E) :
    normal H (q,x) = fderiv ℝ (fun y ↦ gap H (q,x,y)) x := by
  have ds : HasFDerivAt (fun y : E ↦ (q,x,y)) axis x :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x))
  exact (((smooth_gap hH).differentiable (by simp) (q,x,x)).hasFDerivAt.comp x ds).fderiv.symm

/-- A common ambient diffeomorphism chosen from the pair has exactly the
spatial normal map of that diffeomorphism with its control held fixed.
The identity is local in the partner and allows nonlinear switched charts. -/
theorem normal_common {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) (q : Base) (x : E)
    {f : C × E → E} {c : E → C} (hf : DifferentiableAt ℝ f (c x,x)) (hc : DifferentiableAt ℝ c x)
    (he : ∀ᶠ y in 𝓝 x, H (q,x,y) = (f (c y,x),f (c y,y))) :
    normal H (q,x) = fderiv ℝ (fun y ↦ f (c x,y)) x := by
  let dc := fderiv ℝ c x
  let df := fderiv ℝ f (c x,x)
  let I := ContinuousLinearMap.id ℝ E
  have live : HasFDerivAt (fun y ↦ f (c y,y)) (df.comp (dc.prod I)) x :=
    hf.hasFDerivAt.comp (f := fun y ↦ (c y,y)) x (hc.hasFDerivAt.prodMk (hasFDerivAt_id x))
  have anchor : HasFDerivAt (fun y ↦ f (c y,x)) (df.comp (dc.prod 0)) x :=
    hf.hasFDerivAt.comp (f := fun y ↦ (c y,x)) x (hc.hasFDerivAt.prodMk (hasFDerivAt_const _ _))
  have fixed : HasFDerivAt (fun y ↦ f (c x,y)) (df.comp ((0 : E →L[ℝ] C).prod I)) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x))
  have eq : (fun y ↦ gap H (q,x,y)) =ᶠ[𝓝 x] fun y ↦ f (c y,y)-f (c y,x) := by
    filter_upwards [he] with y hy using congrArg (fun v : E × E ↦ v.2-v.1) hy
  rw [normal_slice hH q x,((live.fun_sub anchor).congr_of_eventuallyEq eq).fderiv,fixed.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change df (dc v,v) - df (dc v,0) = df (0,v)
  rw [← map_sub]
  simp

/-- An actual seam identity of the pair map gives the derivative seam law
for its collision frame, even when the ordinary chart change is only local. -/
theorem normal_seam {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H) (q₁ q₀ : Base) (x : E)
    {a : E → E} (ha : DifferentiableAt ℝ a x)
    (he : ∀ᶠ y in 𝓝 x, H (q₁,x,y) = H (q₀,a x,a y)) :
    normal H (q₁,x) = (normal H (q₀,a x)).comp (fderiv ℝ a x) := by
  let g (y : E) := gap H (q₀,a x,y)
  have hg : ContDiff ℝ ∞ g := (smooth_gap hH).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have eq : (fun y ↦ gap H (q₁,x,y)) =ᶠ[𝓝 x] g ∘ a := by
    filter_upwards [he] with y hy using congrArg (fun v : E × E ↦ v.2-v.1) hy
  rw [normal_slice hH q₁ x,eq.fderiv_eq,fderiv_comp x (hg.differentiable (by simp) _) ha,normal_slice hH q₀ (a x)]

section Angular

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem smooth_normDir {v : E} (hv : v ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem smooth_pullAt {d : X → Y} {η : ThreeForm Y} {x : X}
    (hd : ContDiffAt ℝ ∞ d x) (hη : ContDiffAt ℝ ∞ η (d x)) : ContDiffAt ℝ ∞ (pull d η) x := by
  let compose (L : X →L[ℝ] Y) : (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L
  have hc : ContDiff ℝ ∞ compose := contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hc.contDiffAt.comp x (hd.fderiv_right (by simp))).clm_apply (hη.comp x hd)

theorem chain {f : X → Y} {g : Y → Z} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (η : ThreeForm Z) : pull f (pull g η) x = pull (g ∘ f) η x := by
  change _ = (η (g (f x))).compContinuousLinearMap (fderiv ℝ (g ∘ f) x)
  rw [fderiv_comp x hg hf]
  rfl

theorem map_germ {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) (η : ThreeForm Y) :
    pull f η x = pull g η x := by
  delta pull
  rw [h.eq_of_nhds,h.fderiv_eq]

theorem angular_dir {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull (NormedSpace.normalize ∘ f) DiskGraphForms.directionVolume x = pull f DiskAngular.normalizedAngular x := by
  delta pull
  rw [fderiv_comp x ((smooth_normDir hn).differentiableAt (by simp)) hf]
  rfl

def coordinates (z : PairChart) : PolarChart := (z.1,z.2.1,‖z.2.2-z.2.1‖,NormedSpace.normalize (z.2.2-z.2.1))

theorem down_coordinates : down ∘ coordinates = id := by
  funext z
  simp [down,coordinates,norm_smul_normalize]

def boundary (w : PairChart) : PolarChart := (w.1,w.2.1,0,NormedSpace.normalize w.2.2)

def frameVector (H : PairChart → E × E) (w : PairChart) := normal H (w.1,w.2.1) w.2.2

def angular (H : PairChart → E × E) : ThreeForm PolarChart := pull (NormedSpace.normalize ∘ vector H) DiskGraphForms.directionVolume

theorem smooth_coordinates {z : PairChart} (hn : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ coordinates z := by
  let d (w : PairChart) := w.2.2-w.2.1
  have hd : ContDiff ℝ ∞ d := by dsimp [d]; fun_prop
  have hne : d z ≠ 0 := sub_ne_zero.mpr hn.symm
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk
    ((hd.contDiffAt.norm ℝ hne).prodMk ((smooth_normDir hne).comp (f := d) z hd.contDiffAt)))

theorem smooth_boundary {z : PairChart} (hu : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ boundary z :=
  contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk ((smooth_normDir hu).comp (f := fun w : PairChart ↦ w.2.2) z (contDiffAt_snd.comp z contDiffAt_snd))))

variable {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H)
  (hdiag : ∀ q x, (H (q,x,x)).1 = (H (q,x,x)).2)
  (hd : ∀ z : PairChart, z.2.1 ≠ z.2.2 → (H z).1 ≠ (H z).2)

include hH in
theorem smooth_angular {z : PolarChart} (hv : vector H z ≠ 0) : ContDiffAt ℝ ∞ (angular H) z := by
  have hdir := (smooth_normDir hv).comp (f := vector H) z (smooth_vector hH).contDiffAt
  apply smooth_pullAt hdir
  exact ((contDiff_const (c := (2 * Real.pi ^ 2)⁻¹)).smul DiskAngular.fourVolume.curryLeft.contDiff).contDiffAt

include hH hdiag in
theorem direction_coordinates {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    NormedSpace.normalize (vector H (coordinates z)) = NormedSpace.normalize (gap H z) := by
  have h := scaled_vector hH hdiag (coordinates z)
  change ‖z.2.2-z.2.1‖ • vector H (coordinates z) = gap H ((down ∘ coordinates) z) at h
  rw [down_coordinates,id_eq] at h
  rw [← h,normalize_smul_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))]

include hH hdiag hd in
theorem interior_angular {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    interior (angular H) z = pull (gap H) DiskAngular.normalizedAngular z := by
  have hne : gap H z ≠ 0 := sub_ne_zero.mpr (hd z hn).symm
  have hvec : vector H (coordinates z) ≠ 0 := by
    intro e
    have hc := direction_coordinates hH hdiag hn
    rw [e,NormedSpace.normalize_zero_eq_zero] at hc
    exact hne ((normalize_eq_zero_iff _).mp hc.symm)
  have hv := (smooth_normDir hvec).comp (f := vector H) _ (smooth_vector hH).contDiffAt
  change pull coordinates (pull (NormedSpace.normalize ∘ vector H) DiskGraphForms.directionVolume) z = _
  rw [chain ((smooth_coordinates hn).differentiableAt (by simp)) (hv.differentiableAt (by simp)),
    ← angular_dir ((smooth_gap hH).differentiable (by simp) z) hne]
  apply map_germ _ _
  filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mem_nhds hn]
    with w hw using direction_coordinates hH hdiag hw

theorem direction_boundary (H : PairChart → E × E) {z : PairChart} (hu : z.2.2 ≠ 0) :
    NormedSpace.normalize (vector H (boundary z)) = NormedSpace.normalize (frameVector H z) := by
  change NormedSpace.normalize (vector H (z.1,z.2.1,0,NormedSpace.normalize z.2.2)) = _
  rw [vector_zero]
  change NormedSpace.normalize (normal H (z.1,z.2.1) (‖z.2.2‖⁻¹ • z.2.2)) = _
  rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu))]
  rfl

include hH in
theorem collision {z : PairChart} (hu : z.2.2 ≠ 0) (hN : Injective (normal H (z.1,z.2.1))) :
    pull boundary (angular H) z = pull (frameVector H) DiskAngular.normalizedAngular z := by
  have hn : frameVector H z ≠ 0 := fun e ↦ hu (hN (e.trans (map_zero _).symm))
  have hvec : vector H (boundary z) ≠ 0 := by
    intro e
    have he := direction_boundary H hu
    rw [e,NormedSpace.normalize_zero_eq_zero] at he
    exact hn ((normalize_eq_zero_iff _).mp he.symm)
  have hv := (smooth_normDir hvec).comp (f := vector H) _ (smooth_vector hH).contDiffAt
  have hf : ContDiff ℝ ∞ (frameVector H) :=
    ((smooth_normal hH).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply (contDiff_snd.comp contDiff_snd)
  rw [angular,chain ((smooth_boundary hu).differentiableAt (by simp)) (hv.differentiableAt (by simp)),
    ← angular_dir (hf.differentiable (by simp) _) hn]
  apply map_germ _ _
  filter_upwards [(isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const).mem_nhds hu] with w hw using direction_boundary H hw

include hH hdiag hd in
theorem closed {z : PairChart} (hn : z.2.1 ≠ z.2.2) : extDeriv (interior (angular H)) z = 0 := by
  have eq : interior (angular H) =ᶠ[𝓝 z] pull (gap H) DiskAngular.normalizedAngular := by
    filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mem_nhds hn]
      with w hw using interior_angular hH hdiag hd hw
  have hv : gap H z ≠ 0 := sub_ne_zero.mpr (hd z hn).symm
  have hs : ContDiffAt ℝ ∞ DiskAngular.normalizedAngular (gap H z) :=
    (contDiffAt_const (c := (2*Real.pi^2)⁻¹)).smul (DiskAngular.smoothAt_angular hv)
  rw [eq.extDeriv_eq]
  exact (extDeriv_pullback (f := gap H) (x := z) (hs.differentiableAt (by simp)) (smooth_gap hH).contDiffAt
    (by simp)).trans (by rw [DiskAngular.extDeriv_normalizedAngular hv]; ext; rfl)

def swap (z : PairChart) : PairChart := (z.1,z.2.swap)

include hH hdiag hd in
theorem symmetric (he : ∀ z, H (swap z) = (H z).swap) {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    pull swap (interior (angular H)) z = interior (angular H) z := by
  have hs : ContDiff ℝ ∞ swap := by unfold swap; exact contDiff_fst.prodMk ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  have e : gap H ∘ swap = fun w ↦ -(gap H w) := by funext w; simp [gap,he,neg_sub]
  have hval := congrArg (fun v ↦ ContinuousAlternatingMap.compContinuousLinearMap v (fderiv ℝ swap z))
    (interior_angular hH hdiag hd (z := swap z) hn.symm)
  change pull swap (interior (angular H)) z = pull swap (pull (gap H) DiskAngular.normalizedAngular) z at hval
  rw [hval,chain (hs.differentiable (by simp) _) ((smooth_gap hH).differentiable (by simp) _),e,interior_angular hH hdiag hd hn]
  have negD : fderiv ℝ (fun w ↦ -(gap H w)) z = -fderiv ℝ (gap H) z :=
    (((smooth_gap hH).differentiable (by simp) z).hasFDerivAt.fun_neg).fderiv
  ext v
  change (2 * Real.pi ^ 2)⁻¹ • DiskAngular.angular (-(gap H z)) (fun i ↦ fderiv ℝ (fun w ↦ -(gap H w)) z (v i)) = _
  rw [negD]
  exact congrArg ((2 * Real.pi ^ 2)⁻¹ • ·) (DiskAngular.angular_antipodal (sub_ne_zero.mpr (hd z hn).symm) _)

/-- Include changes prescribed on the disjoint bare products. A correction
vanishing at the diagonal leaves the complete collision trace untouched. -/
def patched (H : PairChart → E × E) (D : ThreeForm PairChart) (z : PolarChart) := angular H z + pull down D z

theorem smooth_down : ContDiff ℝ ∞ down := by unfold down; fun_prop

include hH in
theorem smooth_patched (D : ThreeForm PairChart) {z : PolarChart} (hv : vector H z ≠ 0)
    (hs : ContDiffAt ℝ ∞ D (down z)) : ContDiffAt ℝ ∞ (patched H D) z :=
  (smooth_angular hH hv).add (smooth_pullAt smooth_down.contDiffAt hs)

include hH hdiag hd in
theorem interior_patched (D : ThreeForm PairChart) {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    interior (patched H D) z = pull (gap H) DiskAngular.normalizedAngular z + D z := by
  have hp : interior (patched H D) z = interior (angular H) z + pull coordinates (pull down D) z := by ext; rfl
  rw [hp,interior_angular hH hdiag hd hn,chain ((smooth_coordinates hn).differentiableAt (by simp))
    (smooth_down.differentiable (by simp) _),down_coordinates]
  congr 1
  delta pull
  rw [fderiv_id]
  rfl

include hH in
theorem collision_patched (D : ThreeForm PairChart) {z : PairChart} (hu : z.2.2 ≠ 0)
    (hN : Injective (normal H (z.1,z.2.1))) (hzero : D (z.1,z.2.1,z.2.1) = 0) :
    pull boundary (patched H D) z = pull (frameVector H) DiskAngular.normalizedAngular z := by
  have hv : patched H D (boundary z) = angular H (boundary z) := by
    change _ + (D (down (boundary z))).compContinuousLinearMap _ = _
    rw [show down (boundary z) = (z.1,z.2.1,z.2.1) by simp [down,boundary],hzero]
    ext; simp
  exact (congrArg (fun v ↦ ContinuousAlternatingMap.compContinuousLinearMap v (fderiv ℝ boundary z)) hv).trans (collision hH hu hN)

end Angular
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar
