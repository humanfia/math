import Submission.Obl.Clifford__areaFormulas.ConeJac
import Submission.Obl.Clifford__areaFormulas.Directions

/-! # Area ratios and the two expectations -/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__areaFormulas
open CliffordGaussianReturn ProbabilityTheory Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift Submission.Lib.CliffordMean

open scoped RealInnerProductSpace
open Metric

variable {k : ℕ} {H : Profile} {J : Param}

theorem sphere_of_image {F : Rn (k+4) → Target k} {B : W k → ℝ}
    (hn : ∀ x, ‖F x‖ = ‖x‖) (he : range F = {u | B u.ofLp = 0}) :
    linkMass k B = μH[(k+3 : ℕ)] (F '' sphere (0 : Rn (k+4)) 1) := by
  have h : F '' sphere 0 1 = {u | ‖u‖ = 1 ∧ B u.ofLp = 0} := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(hn x).trans (mem_sphere_zero_iff_norm.mp hx),
        (show F x ∈ {u | B u.ofLp = 0} from he ▸ mem_range_self x)⟩
    · rintro ⟨hn',hu⟩
      obtain ⟨x,rfl⟩ : u ∈ range F := he.symm ▸ (show u ∈ {u | B u.ofLp = 0} from hu)
      exact ⟨x,mem_sphere_zero_iff_norm.mpr ((hn _).symm.trans hn'),rfl⟩
  rw [h]
  rfl

theorem link_equator (k : ℕ) :
    linkMass k (fun u => partX u 4) = μH[(k+3 : ℕ)] (sphere (0 : Rn (k+4)) 1) := by
  obtain ⟨L,hL⟩ := coord_isometry (Sum.inl 4 : Fin 5 ⊕ Fin k) (k+4) (by simp; omega)
  rw [sphere_of_image L.norm_map hL,L.isometry.hausdorffMeasure_image (.inl (by positivity))]

theorem coneMap_norm (hk : 2 ≤ k) (hj : Parametrizes H J) (x : Rn (k+4)) :
    ‖coneMap k J x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_dot,inner_dot]
  exact immersion_radius hk hj x.ofLp

theorem coneMap_image (hk : 2 ≤ k) (hj : Parametrizes H J) :
    range (coneMap k J) = {u | coneFn k H u.ofLp = 0} := by
  ext u
  change (∃ x, coneMap k J x = u) ↔ u.ofLp ∈ {w | coneFn k H w = 0}
  rw [← immersion_image hk hj]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.ofLp,rfl⟩
  · rintro ⟨d,hd⟩
    exact ⟨(forget _).symm d,congrArg (forgetT k).symm hd⟩

theorem coneMap_homog (hk : 2 ≤ k) (hj : Parametrizes H J) (a : ℝ) (ha : 0 < a)
    (x : Rn (k+4)) : coneMap k J (a • x) = a • coneMap k J x := by
  have h : immersion k J (a • x.ofLp) = a • immersion k J x.ofLp := by
    apply target_ext
    · change J (base k (a • x.ofLp),height (extra k (a • x.ofLp))) =
        a • J (base k x.ofLp,height (extra k x.ofLp))
      have hs : height (a • extra k x.ofLp) = a^2 * height (extra k x.ofLp) := by
        delta height
        rw [dot_left,dot_right]
        ring
      rw [map_smul,map_smul,hs,hj.homog _ _ (height_nonneg hk _) a ha]
    · exact map_smul (extra k) a x.ofLp
  exact (congrArg (forgetT k).symm h).trans (map_smul (forgetT k).symm _ _)

theorem volumeFactor_homog (hk : 2 ≤ k) (hj : Parametrizes H J)
    (a : ℝ) (ha : 0 < a) (x : Rn (k+4)) :
    volumeFactor (coneMap k J) (a • x) = volumeFactor (coneMap k J) x := by
  by_cases hx : x = 0
  · simp [hx]
  have he := fderiv_comp_smul (x := x) (f := coneMap k J) a
  rw [funext (coneMap_homog hk hj a ha), fderiv_fun_const_smul
    ((coneMap_smooth hk hj hx).differentiableAt one_ne_zero)] at he
  unfold volumeFactor
  rw [smul_right_injective _ ha.ne' he]

theorem link_mass (hk : 2 ≤ k) (hj : Parametrizes H J) :
    linkMass k (coneFn k H) =
      ∫⁻ x in sphere (0 : Rn (k+4)) 1, volumeFactor (coneMap k J) x ∂μH[(k+3 : ℕ)] := by
  have hne (x : Rn (k+4)) (hx : x ∈ sphere 0 1) : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi : Function.Injective (coneMap k J) :=
    (forgetT k).symm.injective.comp ((immersion_inj hk hj).comp (forget _).injective)
  let v := EuclideanSpace.single (0 : Fin (k+4)) (1 : ℝ)
  rw [sphere_of_image (coneMap_norm hk hj) (coneMap_image hk hj)]
  exact sphere_image (by omega) (by simp) (v := v) (by simp [v])
    (fun x hx => coneMap_smooth hk hj (hne x hx)) (fun x hx => coneMap_rank hk hj (hne x hx))
    hi.injOn (coneMap_norm hk hj) (coneMap_homog hk hj)

theorem split_standard (k : ℕ) :
    MeasurePreserving (fun d => (base k d, extra k d))
      (standard (k+4)) ((standard 4).prod (standard k)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin k => gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (k+4) => gaussianReal 0 1) (splitIndex k)).symm


theorem standard_ne {m : ℕ} (hm : 0 < m) : ∀ᵐ x ∂standard m, x ≠ 0 := by
  have h : (standard m).map (forget m).symm = stdGaussian (Rn m) := map_pi_eq_stdGaussian
  have h' := stdGaussian_ne hm
  rw [← h, ae_map_iff (p := fun x => x ≠ 0) (forget m).symm.continuous.aemeasurable
    (measurableSet_singleton (0 : Rn m)).compl] at h'
  filter_upwards [h'] with x hx
  exact (map_ne_zero_iff (forget m).symm (forget m).symm.injective).mp hx

theorem link_area (hk : 2 ≤ k) (hj : Parametrizes H J) :
    sphereArea k (coneFn k H) = linkMean k J := by
  have hp := linkMass_equator k
  rw [link_equator] at hp
  have hm : Measurable (volumeFactor (coneMap k J)) :=
    (continuous_normDet.measurable.comp (measurable_fderiv ℝ _)).ennreal_ofReal
  have hc : Measurable (fun p : Y × E (Fin k) => density k J p.1 p.2) := by
    simpa only [min_eq_right le_top] using measurable_cap k J ⊤
  have : IsProbabilityMeasure (standard k) := prob_standard k
  have hs := (split_standard k).lintegral_comp hc
  rw [lintegral_prod _ hc.aemeasurable] at hs
  delta sphereArea
  rw [link_mass hk hj,link_equator,
    homogeneous_mean (by omega) hp.1 hp.2 hm (volumeFactor_homog hk hj)]
  refine Eq.trans ?_ hs
  apply lintegral_congr_ae
  filter_upwards [standard_ne (m := k+4) (by omega)] with d hd
  exact coneMap_jac hk hj ((map_ne_zero_iff (forget _).symm (forget _).symm.injective).mpr hd)

theorem areaFormulas (H : Profile) (J : Param) (hj : Parametrizes H J) :
    gaussianArea (slice H) = diskMean J ∧ ∀ k : ℕ, 2 ≤ k →
    sphereArea k (coneFn k H) = linkMean k J :=
  ⟨disk_area hj,fun _ hk => link_area hk hj⟩

end Submission.Obl.Clifford__areaFormulas
