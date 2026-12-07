-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIFiveCoordinates.lean, in this LOT tree.
-- Adapted from o005/x0066, commit a2ca93d, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIFiveCoordinates.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIOrdinaryArea

/-! # The vertex period in the five numbered coordinates of the graph integral -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIFiveCoordinates

open Set Filter Topology MeasureTheory TypeIISurface TypeIIPush TypeIIMeridians TypeIICap
open TypeIIVertexChart TypeIIVolume TypeIIPageCoordinates TypeIIPageIntegral
open TypeIICompression TypeIIOrdinaryArea TypeIICollar TypeIIThirdMeridian
open scoped ContDiff unitInterval

noncomputable section

abbrev Local := Fin 5 → ℝ

def groupLinear : Local ≃ₗ[ℝ] Chart where
  toFun x := ((x 0,⟨x 1,x 2⟩),⟨x 3,x 4⟩)
  invFun p := ![p.1.1,p.1.2.re,p.1.2.im,p.2.re,p.2.im]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' a x := by ext <;> simp [Complex.ext_iff,Complex.mul_re,Complex.mul_im]

def groupCoordinates := groupLinear.toContinuousLinearEquiv

theorem group_apply (x : Local) : groupCoordinates x =
    ((x 0,(⟨x 1,x 2⟩ : ℂ)),(⟨x 3,x 4⟩ : ℂ)) := rfl

theorem group_frame (i : Slots) :
    groupCoordinates ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i)) = productFrame i := by
  rcases i with i | i <;> fin_cases i <;>
    norm_num [group_apply,productFrame,frame,Pi.basisFun_apply,Pi.single_apply,
      finSumFinEquiv,Prod.ext_iff,Complex.ext_iff]

theorem group_measure : MeasurePreserving groupCoordinates volume volume := by
  let order :=  (@finSumFinEquiv 3 2).symm
  have h₁ := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Slots ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Slots ↦ ℝ) order)
  have hc := MeasurePreserving.symm _ Complex.volume_preserving_equiv_pi
  have h₃ := ((MeasurePreserving.id (volume : Measure ℝ)).prod hc).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  have H := (h₃.prod hc).comp h₁
  apply H.congr groupCoordinates.continuous.measurable
  filter_upwards with x
  change ((x 0,(x 1 : ℂ)+(x 2 : ℂ)*Complex.I),(x 3 : ℂ)+(x 4 : ℂ)*Complex.I) =
    ((x 0,⟨x 1,x 2⟩),(⟨x 3,x 4⟩:ℂ))
  simp [Complex.ext_iff]

variable (K : FilledMotions) (e : Local ≃L[ℝ] PageChart)

/-- A unit period in ordinary Lebesgue measure and the standard ordered
coordinate frame of the five-dimensional labelled graph vertex. -/
theorem integral_numbered :
    |∫ p in e ⁻¹' page K, ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K)
      (e p) (fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i)))| = 1 := by
  let E := groupCoordinates.symm.trans e
  let h (z : Chart) := ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K)
    (E z) (fun i ↦ E (productFrame i))
  have hi : |∫ z in E ⁻¹' page K, h z| = 1 := ordinary_page_integral K E
  rw [← group_measure.setIntegral_preimage_emb groupCoordinates.toHomeomorph.measurableEmbedding
    h (E ⁻¹' page K)] at hi
  have he : ∀ x, E (groupCoordinates x) = e x := fun x ↦ by simp [E]
  have hD : groupCoordinates ⁻¹' (E ⁻¹' page K) = e ⁻¹' page K := by
    ext x
    simp [he]
  rw [hD] at hi
  have hF : (fun i ↦ E (productFrame i)) =
      (fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i))) := by
    funext i
    rw [← group_frame i, he]
  simpa only [h,he,hF] using hi

abbrev circleMap : Local → ℂ := movingPhase K ∘ e
abbrev firstSphere : Local → Z := (compress ∘ movingPeg K) ∘ e
abbrev secondSphere : Local → Z := (compress ∘ movingMark K) ∘ e

def vertexDensity (x : Local) := fiveValue (phaseCovector (circleMap K e) x)
  (spherePull (firstSphere K e) x) (spherePull (secondSphere K e) x) (Pi.basisFun ℝ (Fin 5))

private theorem pulled_area {f : PageChart → Z} {x : Local} (hf : DifferentiableAt ℝ f (e x)) :
    spherePull (f ∘ e) x = fun a b ↦ spherePull f (e x) (e a) (e b) := by
  funext a b
  simp [spherePull,fderiv_comp x hf e.differentiableAt,e.hasFDerivAt.fderiv]

theorem density_ordinary {x : Local} (hx : e x ∈ page K) : vertexDensity K e x =
    ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K)
      (e x) (fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) ((@finSumFinEquiv 3 2) i))) := by
  let q := e x
  let s : I := ⟨q.1.1,hx.1.1⟩
  let t : I := ⟨q.1.2,hx.1.2⟩
  have hm := (smooth_moving K.vertex s t hx.2).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (movingPhase K) q := hm.fst
  have hu : DifferentiableAt ℝ (movingPeg K) q := hm.snd
  have hv : DifferentiableAt ℝ (movingMark K) q := (smooth_direction K q hx.2).differentiableAt (by simp)
  have hp : ⇑(phaseCovector (circleMap K e) x) = ⇑(phaseCovector (movingPhase K) q) ∘ e := by
    funext z
    have hD : fderiv ℝ (circleMap K e) x = (fderiv ℝ (movingPhase K) q).comp (e : Local →L[ℝ] PageChart) :=
      (ha.hasFDerivAt.comp x e.hasFDerivAt).fderiv
    simp only [phaseCovector,hD]
    rfl
  have hu' := pulled_area e ((smooth_compress.differentiable (by simp) _).comp q hu)
  have hv' := pulled_area e ((smooth_compress.differentiable (by simp) _).comp q hv)
  change _ = ordinaryFive _ _ _ _ ((fun i ↦ e ((Pi.basisFun ℝ (Fin 5)) i)) ∘ (@finSumFinEquiv 3 2))
  rw [ordinaryFive_numbered,vertexDensity,hp,firstSphere,secondSphere,hu',hv']
  rfl

theorem integral_vertexDensity : |∫ x in e ⁻¹' page K, vertexDensity K e x| = 1 := by
  rw [setIntegral_congr_fun ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable)
    (fun x hx ↦ density_ordinary K e hx),integral_numbered]

/-- Any pointwise covector factors for the ordinary circle and sphere forms
give the same unit determinant integral in the coordinates of the graph. -/
theorem integral_rows (a b c d f : Local → Local → ℝ)
    (ha : ∀ x ∈ e ⁻¹' page K, a x = phaseCovector (circleMap K e) x)
    (hu : ∀ x ∈ e ⁻¹' page K, minor (b x) (c x) = spherePull (firstSphere K e) x)
    (hv : ∀ x ∈ e ⁻¹' page K, minor (d x) (f x) = spherePull (secondSphere K e) x) :
    |∫ x in e ⁻¹' page K, (Matrix.of (fun i j : Fin 5 ↦
      (![a x,b x,c x,d x,f x] i) ((Pi.basisFun ℝ (Fin 5)) j))).det| = 1 := by
  rw [setIntegral_congr_fun ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable)
    (g := vertexDensity K e) _ , integral_vertexDensity]
  intro x hx
  dsimp only
  rw [← Matrix.det_transpose]
  change (Matrix.of (fun i j : Fin 5 ↦ (![a x,b x,c x,d x,f x] j) ((Pi.basisFun ℝ (Fin 5)) i))).det = _
  rw [det_five,ha x hx,hu x hx,hv x hx]
  rfl

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIFiveCoordinates
