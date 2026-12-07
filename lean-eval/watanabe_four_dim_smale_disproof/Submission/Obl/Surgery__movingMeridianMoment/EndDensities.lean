import Submission.Obl.Surgery__movingMeridianMoment.MeridianStokes

/-! Evaluation of the Stokes endpoints with the ordered basis and the angular
normalizations of the frozen moment. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.EndDensities

open Set Filter Topology MeasureTheory NormedSpace
open scoped ContDiff unitInterval
open PhysicalPage CoherentDeletions TypeIISurface MeridianData RelativePage MeridianComparison
open AngularForms Interpolant MeridianStokes TypeIIOrdinaryArea TypeIIFiveCoordinates
open TypeIIVolume TypeIICollar TypeIICompression TypeIIRadial
open Submission.Lib.CubicalGraphStokes (Coord coordinateFrame)
open Submission.Lib.SurgeryVertex (Plane Space Leaf circle sphere circleRow pullCircle pullSphere rowDet)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms (pull_value)

set_option maxRecDepth 3000
noncomputable section

variable {M : Motion} {F : M.Flags} (C : Cutoff M) {k : ℕ}

theorem frame_eq : @coordinateFrame 5 = ⇑(Pi.basisFun ℝ (Fin 5)) := by
  funext i
  exact (Pi.basisFun_apply ℝ (Fin 5) i).symm

def endLeg (L : Leg M F (k+1)) (B : Primitive (difference C L) (W M)ᶜ)
    (t : ℝ) : Form (Coord 5) (k+1) := pull read (trace t (field C L B))

theorem end_triple (t : ℝ) (x : Coord 5) : endValue (F := F) C t x =
    Triple.product (endLeg C (phaseLeg M F) (primitiveOne C _) t x)
      (endLeg C (pegLeg M F) (primitiveTwo C _) t x)
      (endLeg C (markLeg M F) (primitiveTwo C _) t x) (Pi.basisFun ℝ (Fin 5)) := by
  unfold endValue total trace
  rw [funext (pull_product (Prod.mk t) _ _ _),pull_product,frame_eq]
  rfl

private theorem surface_pull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → E (k+1)} {x : X} (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0)
    (he : unit k ∘ g =ᶠ[𝓝 x] g) : pull g (angular k) x = pull g (surfaceForm k) x := by
  rw [angular,pull_comp _ hg ((smooth_unit hn).differentiableAt (by simp))]
  unfold pull
  rw [he.self_of_nhds,he.fderiv_eq]

private theorem read_masked {g : D → E (k+1)} {x : Coord 5} (hx : x ∈ domain M)
    (hg : DifferentiableAt ℝ g (read x)) :
    pull read (masked C space g) x = pull (g ∘ read) (angular k) x := by
  rw [pull_masked C read.differentiableAt (fun _ ↦ hg)]
  change C.weight (space (read x)) • _ = _
  rw [(C.inside (space (read x)) hx.2.2).self_of_nhds,one_smul]

theorem bottom (L : Leg M F (k+1)) (B : Primitive (difference C L) (W M)ᶜ)
    {g : Coord 5 → E ((k+1)+1)} (hg : Hslice L 0 ∘ read = g)
    (hu : ∀ y, unit (k+1) (g y) = g y) {x : Coord 5} (hx : x ∈ domain M) :
    endLeg C L B 0 x = pull g (surfaceForm (k+1)) x := by
  have hs := smooth_Hslice L (t := 0) (z := read x) (by simp) ⟨hx.1,hx.2.1,region_good M hx.2.2⟩
  have hd := hs.1.differentiableAt (by simp)
  rw [endLeg,pull_value read (trace_field_zero C L B (x := read x) ⟨hx.1,hx.2.1,trivial⟩),
    slice,read_masked C hx hd,← hg]
  exact surface_pull (hd.comp x read.differentiableAt) hs.2 (Eventually.of_forall fun y ↦ hg ▸ hu y)

theorem top (L : Leg M F (k+1)) (B : Primitive (difference C L) (W M)ᶜ)
    {x : Coord 5} (hx : x ∈ domain M) :
    endLeg C L B 1 x = pull (L.cal ∘ read) (surfaceForm (k+1)) x := by
  have hgood : read x ∈ square good := ⟨hx.1,hx.2.1,region_good M hx.2.2⟩
  have hd := (L.cal_regular _ hgood).differentiableAt (by simp)
  rw [endLeg,pull_value read (trace_field_one C L B (x := read x) ⟨hx.1,hx.2.1,trivial⟩),
    finalForm,read_masked C hx hd]
  apply surface_pull (hd.comp x read.differentiableAt) (L.cal_ne hgood)
  filter_upwards [read.continuous.continuousAt.eventually (L.unit_germ (read x) hx)] with y hy
  exact normalize_eq_self_of_norm_eq_one hy

def rawCircle (M : Motion) (F : M.Flags) (x : Coord 5) : Plane :=
  circle (pos M F .tunnel (read x)).fst
def rawPeg (M : Motion) (F : M.Flags) (x : Coord 5) : E 3 := sphere (pos M F .peg (read x)-peg)
def rawMark (M : Motion) (F : M.Flags) (x : Coord 5) : E 3 := sphere (pos M F .mark (read x)-mark)

private theorem rows_circle (f : Coord 5 → Plane) (x : Coord 5) :
    (fun v ↦ pull f (surfaceForm 1) x ![v]) = ⇑(pullCircle f x) := by
  funext v
  exact circle_measure _ _

private theorem rows_sphere (f : Coord 5 → E 3) (x : Coord 5) :
    (fun v w ↦ pull f (surfaceForm 2) x ![v,w]) = minor (pullSphere f x 0) (pullSphere f x 1) := by
  funext v w
  rw [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,sphere_rows]
  change _ * _ - (pullSphere f x 1 v) * (pullSphere f x 0 w) = _
  rw [mul_comm (pullSphere f x 1 v)]
  rfl

private theorem rows_det (a b c d e : Coord 5 →L[ℝ] ℝ) :
    rowDet ![a,b,c,d,e] = fiveValue a (minor b c) (minor d e) (Pi.basisFun ℝ (Fin 5)) := by
  rw [← det_five,rowDet,← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> rfl

theorem bottom_density {x : Coord 5} (hx : x ∈ domain M) :
    endValue (F := F) C 0 x = 4 * M.density F x := by
  have ec : Hslice (phaseLeg M F) 0 ∘ read = rawCircle M F :=
    funext fun y ↦ StaticReadout.phase_zero _ _
  have ep : Hslice (pegLeg M F) 0 ∘ read = rawPeg M F :=
    funext fun y ↦ StaticReadout.peg_zero _ _
  have em : Hslice (markLeg M F) 0 ∘ read = rawMark M F :=
    funext fun y ↦ StaticReadout.mark_zero _
  rw [end_triple,bottom C _ _ ec (fun _ ↦ normalize_normalize _) hx,
    bottom C _ _ ep (fun _ ↦ normalize_normalize _) hx,bottom C _ _ em (fun _ ↦ normalize_normalize _) hx,
    Triple.value,rows_circle,rows_sphere,rows_sphere,← rows_det]
  rfl

private theorem phase_value {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → ℂ} {x : X} (ha : DifferentiableAt ℝ a x) (hn : ‖a x‖ = 1) :
    (fun v ↦ pull (circleVec ∘ a) (surfaceForm 1) x ![v]) = ⇑(phaseCovector a x) := by
  funext v
  rw [phase_of_unit _ hn,pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,circle_measure,
    fderiv_comp x circleVec.differentiableAt ha,circleVec.fderiv]
  change (2*Real.pi)⁻¹ * ((a x).re*(fderiv ℝ a x v).im - (a x).im*(fderiv ℝ a x v).re) = _
  simp only [cross,div_eq_mul_inv,mul_comm]

private theorem sphere_value {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → AngularForms.Z} {x : X} (hb : DifferentiableAt ℝ b x) :
    (fun v w ↦ pull (sphereVec ∘ b) (surfaceForm 2) x ![v,w]) = spherePull b x := by
  funext v w
  rw [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,sphere_measure,
    fderiv_comp x sphereVec.differentiableAt hb,sphereVec.fderiv]
  let p := b x
  let u := fderiv ℝ b x v
  let q := fderiv ℝ b x w
  change (4*Real.pi)⁻¹ * (p.1.re*(u.1.im*q.2-u.2*q.1.im) +
    p.1.im*(u.2*q.1.re-u.1.re*q.2) + p.2*(u.1.re*q.1.im-u.1.im*q.1.re)) = sphereArea p u q/(4*Real.pi)
  unfold sphereArea cross
  ring

theorem top_density {x : Coord 5} (hx : x ∈ domain M) :
    endValue (F := F) C 1 x = 4 * vertexDensity (filled M) (read.trans chart) x := by
  let K := filled M
  let e := read.trans chart
  have hq : e x ∈ TypeIIPageCoordinates.page K := ⟨⟨hx.2.1,hx.1⟩,hx.2.2⟩
  have hs := (smooth_moving K.vertex ⟨_,hq.1.1⟩ ⟨_,hq.1.2⟩ hq.2).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (movingPhase K) (e x) := hs.fst
  have hb : DifferentiableAt ℝ (movingPeg K) (e x) := hs.snd
  have hc : DifferentiableAt ℝ (movingMark K) (e x) :=
    (TypeIIThirdMeridian.smooth_direction K (e x) hq.2).differentiableAt (by simp)
  have hu := ((TypeIIOrdinaryArea.unit_germ K hq).self_of_nhds).1
  rw [end_triple,top C _ _ hx,top C _ _ hx,top C _ _ hx,Triple.value]
  change 4 * fiveValue (fun v ↦ pull (circleVec ∘ circleMap K e) (surfaceForm 1) x ![v])
    (fun v w ↦ pull (sphereVec ∘ firstSphere K e) (surfaceForm 2) x ![v,w])
    (fun v w ↦ pull (sphereVec ∘ secondSphere K e) (surfaceForm 2) x ![v,w]) _ = _
  rw [phase_value (ha.comp x e.differentiableAt) hu,
    sphere_value (((smooth_compress.differentiable (by simp) _).comp _ hb).comp x e.differentiableAt),
    sphere_value (((smooth_compress.differentiable (by simp) _).comp _ hc).comp x e.differentiableAt)]
  rfl

theorem moment_eq (M : Motion) (F : M.Flags) :
    M.moment F = ∫ x in domain M, vertexDensity (filled M) (read.trans chart) x := by
  obtain ⟨C⟩ := exists_cutoff M
  have he := equal_ends (F := F) C
  rw [setIntegral_congr_fun (measured_domain M) (fun _ hx ↦ top_density (F := F) C hx),
    setIntegral_congr_fun (measured_domain M) (fun _ hx ↦ bottom_density (F := F) C hx),
    integral_const_mul,integral_const_mul] at he
  have hdom : {y : Coord 5 | y 0 ∈ Icc 0 1 ∧ Submission.Lib.SurgeryVertex.pagePoint (Fin.tail y) ∈
      Submission.Lib.SurgeryVertex.body true M.r M.R} = domain M := by
    ext y
    exact and_congr_right fun _ ↦ mem_body M _
  unfold Submission.Lib.SurgeryVertex.Moving.moment
  rw [hdom]
  linarith

theorem abs_moment (M : Motion) (F : M.Flags) : |M.moment F| = 1 := by
  rw [moment_eq,domain_page]
  exact integral_vertexDensity _ _

end
end Submission.Obl.Surgery__movingMeridianMoment.EndDensities
