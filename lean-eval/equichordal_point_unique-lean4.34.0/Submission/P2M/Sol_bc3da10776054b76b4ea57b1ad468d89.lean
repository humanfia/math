import Submission.P2M.Context_d8e12c3db7914ebc896be2ac77cd6f15
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineMatching
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Submission.Theorems.Thm_Geometry_Equichordal_proper_compatible_normalization_lift
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiff_of_continuous_of_nonconstant_comp
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_complex_manifold
import Submission.Theorems.Thm_Geometry_Equichordal_regularAffineMatching_two_sided_shift
import Submission.Theorems.Thm_Geometry_Equichordal_regularAffineMatching_holomorphic_integer_iterates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
                                                                 
                                                                  
                                                                             
                                                                                    
                                                                                                  
                                                                              
                                                                                           
                                                                          
                                                
                                                      
                                                 

open Geometry.Equichordal Filter Topology Set Function TopologicalSpace
open scoped Manifold ContDiff

private theorem open_scalar_nonconstant {Z : Type*} [TopologicalSpace Z]
    (s : Z → ℂ) (hs : IsOpenMap s) (x : Z) :
    ¬ ∀ᶠ y in 𝓝 x, s y = s x := by
  intro h
  obtain ⟨V, hV, hVo, hx⟩ := eventually_nhds_iff.mp h
  have himage : s '' V = {s x} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hV y hy
    · rintro rfl
      exact ⟨x, hx, rfl⟩
  exact not_isOpen_singleton (s x) (himage ▸ hs V hVo)

theorem _root_.P2M_Sol_bc3da10776054b76b4ea57b1ad468d89.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M X : Type*}
    [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : Continuous P)
    (eM : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus)
    (heM : ∀ x, (eM x).val = P x.val)
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P))
    (hqo : IsOpenMap (T.parameter ∘ P))
    (hphaseN : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x))
    (J : CP2 ≃ₜ CP2)
    (hJ : ∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p))
    (π : X → M × M)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π) (hfinite : ∀ y, (π ⁻¹' {y}).Finite)
    (hlocal : ∀ x, ∃ V ∈ 𝓝 x, InjOn π V)
    (hsep : Injective (pointedImageGerm π))
    (hrange : range π = {p | T.phase (P p.1) = J (T.phase (P p.2)) ∧
      Filter.map (T.phase ∘ P) (𝓝 p.1) =
        Filter.map (J ∘ T.phase ∘ P) (𝓝 p.2)})
    (hfst : IsOpenMap (fun x => (π x).1))
    (hG : IsOpen {x | P (π x).1 ∈ T.regularAffineLocus ∧
      P (π x).2 ∈ T.regularAffineLocus}) :
    let G : Set X := {x | P (π x).1 ∈ T.regularAffineLocus ∧
      P (π x).2 ∈ T.regularAffineLocus}
    ∃ e : OpenPartialHomeomorph X X,
      e.source = G ∧ e.target = G ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e G ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm G ∧
      (∀ x ∈ G, P (π (e x)).1 = T.shift (P (π x).1) ∧
        T.shift (P (π (e x)).2) = P (π x).2) ∧
      (∀ x ∈ G, T.shift (P (π (e.symm x)).1) = P (π x).1 ∧
        P (π (e.symm x)).2 = T.shift (P (π x).2)) ∧
      (∀ x ∈ G,
        T.parameter (P (π (e x)).1) = (D.B.μ : ℂ) * T.parameter (P (π x).1) ∧
        T.parameter (P (π (e x)).2) = (D.B.μ : ℂ)⁻¹ * T.parameter (P (π x).2)) ∧
      ∀ x ∈ G,
        T.parameter (P (π (e.symm x)).1) = (D.B.μ : ℂ)⁻¹ * T.parameter (P (π x).1) ∧
        T.parameter (P (π (e.symm x)).2) = (D.B.μ : ℂ) * T.parameter (P (π x).2) := by
  classical
  let O : Opens X := ⟨_, hG⟩
  let L : T.regularAffineLocus → M := fun y => (eM.symm y).val
  have hLc : Continuous L := continuous_subtype_val.comp eM.symm.continuous
  have hLP (y : T.regularAffineLocus) : P (L y) = y.val := by
    exact (heM (eM.symm y)).symm.trans (congrArg Subtype.val (eM.apply_symm_apply y))
  have hPL (x : M) (hx : P x ∈ T.regularAffineLocus) : L ⟨P x, hx⟩ = x := by
    have he : eM ⟨x, hx⟩ = ⟨P x, hx⟩ := Subtype.ext (heM ⟨x, hx⟩)
    rw [← he]
    exact congrArg Subtype.val (eM.symm_apply_apply ⟨x, hx⟩)
  obtain ⟨_, _, _, cU, hcharts, hmU, htU, _, _, _, hphaseU, _⟩ :=
    rawBoundaryTrajectory_regularAffineLocus_complex_manifold cfg D T
  let := cU
  let := hmU
  have hphase (x : X) : T.phase (P (π x).1) = J (T.phase (P (π x).2)) := by
    have hx := mem_range_self (f := π) x
    rw [hrange] at hx
    exact hx.1
  let A : O → T.RegularAffineMatching := fun x =>
    ⟨(⟨P (π x.val).1, x.property.1⟩, ⟨P (π x.val).2, x.property.2⟩), by
      apply (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective
      rw [hphaseU, ← hJ, hphaseU]
      exact hphase x.val⟩
  have hAc : Continuous A := by
    apply Continuous.subtype_mk
    exact ((hP.comp hπ.continuous.fst).comp continuous_subtype_val).subtype_mk _ |>.prodMk
      (((hP.comp hπ.continuous.snd).comp continuous_subtype_val).subtype_mk _)
  have hqtN : ∀ x : M, ¬ ∀ᶠ y in 𝓝 x,
      (T.parameter ∘ P) y = (T.parameter ∘ P) x := open_scalar_nonconstant _ hqo
  have htUN : ∀ x : T.regularAffineLocus, ¬ ∀ᶠ y in 𝓝 x,
      T.parameter y.val = T.parameter x.val := by
    have htloc : IsLocalHomeomorph (fun u : T.regularAffineLocus => T.parameter u.val) := by
      intro x
      exact ⟨chartAt ℂ x, mem_chart_source ℂ x, (hcharts x).symm⟩
    exact open_scalar_nonconstant _ htloc.isOpenMap
  have hA₁ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : O => (A x).val.1) := by
    apply contMDiff_of_continuous_of_nonconstant_comp
      (fun u : T.regularAffineLocus => T.parameter u.val) _ htU htUN
      (continuous_fst.comp (continuous_subtype_val.comp hAc))
    exact (hq.comp hπ.fst).comp contMDiff_subtype_val
  have hA₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : O => (A x).val.2) := by
    apply contMDiff_of_continuous_of_nonconstant_comp
      (fun u : T.regularAffineLocus => T.parameter u.val) _ htU htUN
      (continuous_snd.comp (continuous_subtype_val.comp hAc))
    exact (hq.comp hπ.snd).comp contMDiff_subtype_val
  obtain ⟨S, hSraw, hSiraw, hSscale, hSiscale, _, _⟩ :=
    regularAffineMatching_two_sided_shift cfg D T
  have hiter := regularAffineMatching_holomorphic_integer_iterates cfg D T
    hcharts htU S hSscale hSiscale A hAc hA₁ hA₂
  let F : ℤ → O → M × M := fun n x =>
    (L ((S ^ n) (A x)).val.1, L ((S ^ n) (A x)).val.2)
  have hFc (n : ℤ) : Continuous (F n) :=
    (hLc.comp (hiter n).1.continuous).prodMk
      (hLc.comp (hiter n).2.1.continuous)
  have hFh (n : ℤ) :
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω (F n) := by
    apply ContMDiff.prodMk
    · apply contMDiff_of_continuous_of_nonconstant_comp
        (T.parameter ∘ P) _ hq hqtN (hFc n).fst
      have heq : (T.parameter ∘ P) ∘ (fun x => (F n x).1) =
          fun x => T.parameter ((S ^ n) (A x)).val.1.val := by
        funext x
        exact congrArg T.parameter (hLP _)
      rw [heq]
      exact htU.comp (hiter n).1
    · apply contMDiff_of_continuous_of_nonconstant_comp
        (T.parameter ∘ P) _ hq hqtN (hFc n).snd
      have heq : (T.parameter ∘ P) ∘ (fun x => (F n x).2) =
          fun x => T.parameter ((S ^ n) (A x)).val.2.val := by
        funext x
        exact congrArg T.parameter (hLP _)
      rw [heq]
      exact htU.comp (hiter n).2.1
  have hsO : IsOpenMap (fun x : O => T.parameter (P (π x.val).1)) :=
    (hqo.comp hfst).comp O.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hFn (n : ℤ) (x : O) : ¬ ∀ᶠ y in 𝓝 x, F n y = F n x := by
    intro h
    apply open_scalar_nonconstant _ hsO x
    filter_upwards [h] with y hy
    have heq := congrArg (fun p : M × M => T.parameter (P p.1)) hy
    change T.parameter (P (L _)) = T.parameter (P (L _)) at heq
    rw [hLP, hLP, (hiter n).2.2.1 y |>.1, (hiter n).2.2.1 x |>.1] at heq
    exact mul_left_cancel₀ (zpow_ne_zero _ (by exact_mod_cast ne_of_gt D.B.μ_mem.1)) heq
  have hFrel (n : ℤ) (x : O) :
      T.phase (P (F n x).1) = J (T.phase (P (F n x).2)) := by
    change T.phase (P (L _)) = J (T.phase (P (L _)))
    rw [hLP, hLP, ← hphaseU, ← hphaseU, hJ]
    exact congrArg affineToCP2 ((S ^ n) (A x)).property
  have hnegN (x : M) : ¬ ∀ᶠ y in 𝓝 x,
      (J ∘ T.phase ∘ P) y = (J ∘ T.phase ∘ P) x := by
    intro h
    exact hphaseN x (h.mono fun _ hy => J.injective hy)
  have hlift (n : ℤ) : ∃ r : O → X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧ IsOpenMap r ∧ π ∘ r = F n ∧
      ∀ k : O → X, Continuous k → π ∘ k = F n → k = r := by
    obtain ⟨r, hr, hro, heq, _, _, huniq⟩ :=
      proper_compatible_normalization_lift (T.phase ∘ P) (J ∘ T.phase ∘ P)
        hphaseN hnegN π hπ hproper hfinite hlocal hsep hrange
        (F n) (hFh n) (hFn n) (hFrel n)
    exact ⟨r, hr, hro, heq, huniq⟩
  choose r hr hro hrπ hruniq using hlift
  have hrπ' (n : ℤ) (x : O) : π (r n x) = F n x := congrFun (hrπ n) x
  have hrmem (n : ℤ) (x : O) : r n x ∈ O := by
    change P (π (r n x)).1 ∈ T.regularAffineLocus ∧
      P (π (r n x)).2 ∈ T.regularAffineLocus
    rw [hrπ' n x]
    change P (L _) ∈ _ ∧ P (L _) ∈ _
    rw [hLP, hLP]
    exact ⟨((S ^ n) (A x)).val.1.property, ((S ^ n) (A x)).val.2.property⟩
  let R : ℤ → O → O := fun n x => ⟨r n x, hrmem n x⟩
  have hRc (n : ℤ) : Continuous (R n) := (hr n).continuous.subtype_mk _
  have hAR (n : ℤ) (x : O) : A (R n x) = (S ^ n) (A x) := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change P (π (r n x)).1 = _
      rw [hrπ' n x]
      exact hLP _
    · change P (π (r n x)).2 = _
      rw [hrπ' n x]
      exact hLP _
  have hFzero : F 0 = fun x : O => π x.val := by
    funext x
    change (L ((S ^ (0 : ℤ)) (A x)).val.1, L ((S ^ (0 : ℤ)) (A x)).val.2) = π x.val
    simp only [zpow_zero, Homeomorph.one_apply]
    exact Prod.ext (hPL _ x.property.1) (hPL _ x.property.2)
  have hcomp (n m : ℤ) (hnm : n + m = 0) :
      (fun x => r n (R m x)) = (Subtype.val : O → X) := by
    apply (hruniq 0 _ ((hr n).continuous.comp (hRc m)) ?_).trans
      (hruniq 0 _ continuous_subtype_val hFzero.symm).symm
    funext x
    change π (r n (R m x)) = F 0 x
    rw [hrπ' n (R m x)]
    change (L ((S ^ n) (A (R m x))).val.1, L ((S ^ n) (A (R m x))).val.2) = F 0 x
    rw [hAR, ← Homeomorph.mul_apply, ← zpow_add, hnm]
  let f : X → X := fun x => if hx : x ∈ O then r 1 ⟨x, hx⟩ else x
  let g : X → X := fun x => if hx : x ∈ O then r (-1) ⟨x, hx⟩ else x
  have hf (x : O) : f x.val = r 1 x := by simp [f]
  have hg (x : O) : g x.val = r (-1) x := by simp [g]
  have hfh : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f O := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩)).mp
    exact (hr 1 ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall hf)
  have hgh : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g O := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩)).mp
    exact (hr (-1) ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall hg)
  let e : OpenPartialHomeomorph X X :=
    { toFun := f
      invFun := g
      source := O
      target := O
      map_source' := fun x hx => by rw [hf ⟨x, hx⟩]; exact hrmem 1 _
      map_target' := fun x hx => by rw [hg ⟨x, hx⟩]; exact hrmem (-1) _
      left_inv' := fun x hx => by
        rw [hf ⟨x, hx⟩, show g (r 1 ⟨x, hx⟩) = r (-1) (R 1 ⟨x, hx⟩) from hg (R 1 ⟨x, hx⟩)]
        exact congrFun (hcomp (-1) 1 (by norm_num)) ⟨x, hx⟩
      right_inv' := fun x hx => by
        rw [hg ⟨x, hx⟩, show f (r (-1) ⟨x, hx⟩) = r 1 (R (-1) ⟨x, hx⟩) from hf (R (-1) ⟨x, hx⟩)]
        exact congrFun (hcomp 1 (-1) (by norm_num)) ⟨x, hx⟩
      open_source := O.isOpen
      open_target := O.isOpen
      continuousOn_toFun := hfh.continuousOn
      continuousOn_invFun := hgh.continuousOn }
  have hAe (x : O) : A ⟨e x.val, e.map_source x.property⟩ = S (A x) := by
    change A ⟨f x.val, _⟩ = _
    simpa only [hf x, zpow_one] using hAR 1 x
  have hAei (x : O) : A ⟨e.symm x.val, e.map_target x.property⟩ = S.symm (A x) := by
    change A ⟨g x.val, _⟩ = _
    simpa only [hg x, zpow_neg_one, Homeomorph.inv_apply] using hAR (-1) x
  refine ⟨e, rfl, rfl, hfh, hgh, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := hSraw (A ⟨x, hx⟩)
    rw [← hAe ⟨x, hx⟩] at h
    exact h
  · intro x hx
    have h := hSiraw (A ⟨x, hx⟩)
    rw [← hAei ⟨x, hx⟩] at h
    exact h
  · intro x hx
    have h := hSscale (A ⟨x, hx⟩)
    rw [← hAe ⟨x, hx⟩] at h
    exact h
  · intro x hx
    have h := hSiscale (A ⟨x, hx⟩)
    rw [← hAei ⟨x, hx⟩] at h
    exact h

