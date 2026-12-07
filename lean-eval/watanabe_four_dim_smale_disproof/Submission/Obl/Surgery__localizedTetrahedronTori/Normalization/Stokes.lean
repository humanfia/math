-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Stokes.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Faces
import Submission.Obl.Surgery__localizedTetrahedronTori.DensityTransport
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCancellation
import Submission.Obl.Surgery__cutTorusClutchingPeriod

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

open Submission.Lib TetrahedronIntegral ClutchingCylinder CubicalGraphStokes GraphCutoffFlux TetrahedronTorus
open Configuration__tetrahedronIntegralProduct.Sectors
open Surgery__cutTorusClutchingPeriod.Panels
open Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open MeasureTheory Set Function Filter Topology
open scoped ContDiff Manifold

noncomputable section

set_option maxRecDepth 6000

private theorem field_spatial_zero (G : OrderedGapStokes.Field) (m : ℕ) (j : Fin 19) (hj : 3 ≤ j.val)
    {b : ℝ} (hb : b = physicalUpper m j ∨ b = physicalLower m j) :
    faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) G) j b = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  let x := j.insertNth (α := fun _ : Fin 19 ↦ ℝ) b y
  have hw : physicalWeight m x = 0 := by
    by_contra hn
    have he := abs_lt.mp (weight_spatial_lt m hn j hj)
    have hx : x j = b := Fin.insertNth_apply_same (α := fun _ : Fin 19 ↦ ℝ) j b y
    rw [hx] at he
    rcases hb with h | h
    · exact he.2.ne (h.trans (ite_eq_right (not_lt.mpr hj)))
    · exact he.1.ne' (h.trans (ite_eq_right (not_lt.mpr hj)))
  exact mul_eq_zero_of_left hw _

private theorem spatial_zero (A : ThreeForm Polars) (m : ℕ) (j : Fin 19) (hj : 3 ≤ j.val)
    {b : ℝ} (hb : b = physicalUpper m j ∨ b = physicalLower m j) : Face.weighted A m j b = 0 :=
  field_spatial_zero (cylinderGraphForm A cylinderEdge) m j hj hb

private theorem weighted_box (G : OrderedGapStokes.Field) (m : ℕ)
    (hd : ∀ x ∈ Icc (physicalLower m) (physicalUpper m), DifferentiableAt ℝ
      (weightedField (n := 18) (physicalWeight m) G) x)
    (hI : IntegrableOn (cutoffErrorDensity (n := 18) G physicalWeight m) (openBox (physicalLower m) (physicalUpper m))) :
    ∑ j : Fin 19, (-1:ℝ)^j.val *
      (faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) G) j (physicalUpper m j) -
       faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) G) j (physicalLower m j)) =
      ∫ x in openBox (physicalLower m) (physicalUpper m), cutoffErrorDensity (n := 18) G physicalWeight m x :=
  box_stokes _ _ (physicalLower_le_upper m) _ (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x ⟨fun i ↦ (hx i trivial).1.le,fun i ↦ (hx i trivial).2.le⟩) hI

theorem Cylinder.boundary {A} (H : Cylinder A) (p : SmoothLoop) :
    (Face.integral A 0 1 - Face.integral A 0 0) -
    (Face.integral A 1 1 - Face.integral A 1 0) +
    (Face.integral A 2 1 - Face.integral A 2 0) = 0 := by
  let G := cylinderGraphForm A cylinderEdge
  let D (m : ℕ) := openBox (physicalLower m) (physicalUpper m)
  have hsub m : D m ≤ᵐ[volume] cylinderSlab := Eventually.of_forall (fun _ h ↦ physicalOpen_subset m h)
  have hbound := cutoff_error_on_subsets_of_limit H.smooth H.closed physicalWeight_spec (H.cutoff_limit p) D hsub
  have hlim : Tendsto (fun m ↦ ∫ x in D m, cutoffErrorDensity (n := 18) G physicalWeight m x) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hbound
    intro m
    rw [Real.norm_eq_abs,integralCutoffError_eq]
    exact abs_integral_le_integral_abs
  let delta (m : ℕ) (i : Fin 3) := Face.weighted A m (Face.index i) 1 - Face.weighted A m (Face.index i) 0
  have hst m : delta m 0 - delta m 1 + delta m 2 = ∫ x in D m, cutoffErrorDensity (n := 18) G physicalWeight m x := by
    let lo := physicalLower m
    let hi := physicalUpper m
    let W := weightedField (n := 18) (physicalWeight m) G
    have hd : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ W x := fun x hx ↦
      weightedGraph_differentiable H.smooth H.closed m (physicalBox_subset m hx)
    have h := weighted_box G m hd
      ((integrableOn_signedCutoffError_of_regular H.smooth H.closed physicalWeight_spec m).mono_set_ae
        ((hsub m).trans cylinderSlab_ae_openCylinder.subset))
    change ∑ j : Fin 19, (-1:ℝ)^j.val * (Face.weighted A m j (hi j) - Face.weighted A m j (lo j)) = _ at h
    rw [Fin.sum_univ_add (a := 3) (b := 16)] at h
    have hz (j : Fin 16) : Face.weighted A m (j.natAdd 3) (hi (j.natAdd 3)) - Face.weighted A m (j.natAdd 3) (lo (j.natAdd 3)) = 0 := by
      rw [spatial_zero A m (j.natAdd 3) (by change 3 ≤ 3+j.val; omega) (Or.inl rfl),spatial_zero A m (j.natAdd 3) (by change 3 ≤ 3+j.val; omega) (Or.inr rfl),sub_self]
    simp only [hz,mul_zero,Finset.sum_const_zero,add_zero] at h
    have hbase (i : Fin 3) : Face.weighted A m (i.castAdd 16) (hi (i.castAdd 16)) -
        Face.weighted A m (i.castAdd 16) (lo (i.castAdd 16)) = delta m i := by
      simp only [hi,lo,physicalUpper,physicalLower,Fin.val_castAdd,i.isLt,ite_true]
      rfl
    simp only [hbase,Fin.val_castAdd,Fin.sum_univ_three] at h
    norm_num only [Fin.val_zero,Fin.val_one,Fin.reduceFinMk,pow_zero,pow_one,one_mul,neg_one_mul,neg_one_sq] at h
    simpa [sub_eq_add_neg] using h
  have hd (i : Fin 3) : Tendsto (fun m ↦ delta m i) atTop (𝓝 (Face.integral A i 1 - Face.integral A i 0)) :=
    (Face.weighted_limit H i (by simp : (1:ℝ) ∈ Icc 0 1)).sub (Face.weighted_limit H i (by simp : (0:ℝ) ∈ Icc 0 1))
  exact tendsto_nhds_unique ((((hd 0).sub (hd 1)).add (hd 2)).congr hst) hlim

def pairMap (g : ℝ → E → E) (z : PairChart) : PairChart := (z.1,g z.1.2 z.2.1,g z.1.2 z.2.2)

def Trace (A : ThreeForm Polars) (i : Fin 3) (b : ℝ) := pull (liftBase (Face.base i b)) (pairForm A)

def Glues (A : ThreeForm Polars) (g : ℝ → E → E) : Prop :=
  (∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    Trace A 1 1 z = pull (pairMap g) (Trace A 1 0) z) ∧
  (∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → Trace A 2 1 z = Trace A 2 0 z)

theorem density_of_equal {B C : ThreeForm PolarChart} {z : Total} (hz : z ∈ configurations)
    (h : ∀ w : PairChart, w.1 ∈ square → w.2.1 ≠ w.2.2 → interior B w = interior C w) :
    density B z = density C z := by
  unfold density
  apply congrArg (fun f : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ ↦ DiskGraphForms.edgeWedge f _)
  exact funext (fun e ↦ pull_eq_of_value _ (h _ hz.1 (PanelCancellation.edge_distinct hz e)))

open PanelCoordinates in
theorem glued_integral {A : ThreeForm Polars} (T : CutTorus) (hg : Glues A (fun t ↦ T.clutch t)) :
    Face.integral A 1 1 = Face.integral A 1 0 := by
  let f := fiber T
  let χ := CutPanelMaps.fiberPair T
  have hf : ContDiff ℝ ∞ f := smooth_fiber T
  have hχ : ContDiff ℝ ∞ χ := CutPanelMaps.smooth_fiberPair T
  have mem (z : Total) : f z ∈ configurations ↔ z ∈ configurations := by
    change fiber T z ∈ configurations ↔ _
    rw [fiber_formula]
    simp only [configurations,mem_ofPred_eq,parameter_packConfiguration,PanelCancellation.vertices_pack]
    exact and_congr_right (fun _ ↦ ⟨fun h i j e ↦ h (congrArg _ e), fun h ↦ ((T.clutch _).injective.comp h)⟩)
  have him : f '' configurations = configurations := by
    ext z
    obtain ⟨w,rfl⟩ := fiber_surjective T z
    exact ⟨fun ⟨u,hu,eq⟩ ↦ eq ▸ (mem u).mpr hu, fun h ↦ ⟨w,(mem w).mp h,rfl⟩⟩
  let B := sliced A (Face.base 1 1)
  let C := sliced A (Face.base 1 0)
  change (∫ z in configurations, density B z) = ∫ z in configurations, density C z
  conv_rhs => rw [← him,integral_image_eq_integral_abs_det_fderiv_smul volume TetrahedronLocalization.measurableSet_configurations
    (fun z _ ↦ (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) (fiber_injective T).injOn]
  apply setIntegral_congr_fun TetrahedronLocalization.measurableSet_configurations
  intro z hz
  change density B z = |(fderiv ℝ f z).det| • density C (f z)
  rw [abs_of_pos (show 0 < (fderiv ℝ f z).det from fiber_det_pos T z),smul_eq_mul]
  apply DensityTransport.density_change
  intro e
  let w := edgeProjection e z
  have hd := PanelCancellation.edge_distinct hz e
  have he : interior B w = pull χ (interior C) w := by
    rw [interior_sliced _ (Face.smooth_base 1 1) hd]
    refine (hg.1 w hz.1 hd).trans ?_
    exact (pull_eq_of_value χ (interior_sliced _ (Face.smooth_base 1 0) ((T.clutch _).injective.ne hd))).symm
  have hs : ContDiff ℝ ∞ (edgeProjection e) := by unfold edgeProjection vertex parameter; fun_prop
  exact (pull_eq_of_value (edgeProjection e) he).trans (Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange.pull_commute _
    (fiber_projection T e) hs.contDiffAt hχ.contDiffAt hf.contDiffAt hs.contDiffAt)

private def constantLoop : SmoothLoop where
  path := Path.refl (FramedDisk.basepoint 4)
  motion := Prod.snd
  frame := fun _ ↦ ContinuousLinearMap.id ℝ E
  smooth_motion := contDiff_snd
  smooth_frame := contDiff_const
  motion_eq _ x := (add_zero x).symm
  frame_eq _ _ _ := rfl
  collar := ⟨0, zero_lt_one, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

theorem Cylinder.integral_eq {A} (H : Cylinder A) (T : CutTorus) (hg : Glues A (fun t ↦ T.clutch t)) :
    Face.integral A 0 1 = Face.integral A 0 0 := by
  have h := H.boundary constantLoop
  have ht : Face.integral A 2 1 = Face.integral A 2 0 := by
    apply setIntegral_congr_fun TetrahedronLocalization.measurableSet_configurations
    intro z hz
    apply density_of_equal hz
    intro w hq hd
    rw [interior_sliced _ (Face.smooth_base 2 1) hd,interior_sliced _ (Face.smooth_base 2 0) hd]
    exact hg.2 w hq hd
  rw [glued_integral T hg,ht] at h
  linarith

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization
