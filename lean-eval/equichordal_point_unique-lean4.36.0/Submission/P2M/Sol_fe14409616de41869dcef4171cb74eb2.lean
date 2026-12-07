import Submission.P2M.Context_ef8515ac5cc2410ba81f38f8b4f3cef6
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_phase_charts
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_open
import Submission.Theorems.Thm_Geometry_Equichordal_isLocalHomeomorph_complex_manifold
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                              
                                                                                      
                                                                           
                                                                          
                                                      

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_fe14409616de41869dcef4171cb74eb2.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    Nonempty T.regularAffineLocus ∧ T2Space T.regularAffineLocus ∧
      SecondCountableTopology T.regularAffineLocus ∧
      ∃ c : ChartedSpace ℂ T.regularAffineLocus,
        (∀ x, (c.chartAt x : T.regularAffineLocus → ℂ) =
          fun u => T.parameter u.val) ∧
        (letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω T.regularAffineLocus ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun u : T.regularAffineLocus => T.parameter u.val) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω T.regularAffinePhase ∧
          IsLocallyInjective T.regularAffinePhase ∧
          (∀ u, ¬ ∀ᶠ v in 𝓝 u, T.regularAffinePhase v = T.regularAffinePhase u) ∧
          (∀ u, affineToCP2 (T.regularAffinePhase u) = T.phase u.val) ∧
          ∃ s : T.regularAffineLocus → T.regularAffineLocus,
            (∀ u, (s u).val = T.shift u.val) ∧ IsLocalHomeomorph s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧
            (∀ u, T.parameter (s u).val = (D.B.μ : ℂ) * T.parameter u.val) ∧
            ∀ u, CartesianAffineRelation (cfg.b : ℂ)
              (T.regularAffinePhase u) (T.regularAffinePhase (s u))) := by
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let U := T.regularAffineLocus
  let : T2Space X := T.hausdorff
  let : SecondCountableTopology X := T.secondCountable
  obtain ⟨hU, -, hmap, habsorb, hlocal, hshift⟩ :=
    rawBoundaryTrajectory_regularAffineLocus_open cfg D T
  have hnonempty : Nonempty U := by
    obtain ⟨x, -⟩ := T.parameter_surjective 0
    obtain ⟨n, hn⟩ := (habsorb {x} isCompact_singleton).exists
    exact ⟨⟨T.shift^[n] x, hn (mem_singleton x)⟩⟩
  have hrestr : IsLocalHomeomorph (fun u : U => T.parameter u.val) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact hlocal.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun u _ => u.property)
  obtain ⟨c, hc, hm, hp⟩ := isLocalHomeomorph_complex_manifold _ hrestr
  let : ChartedSpace ℂ U := c
  let : IsManifold 𝓘(ℂ, ℂ) ω U := hm
  let p : U → ℂ := fun u => T.parameter u.val
  have hg (u : U) : affineToCP2 (T.regularAffinePhase u) = T.phase u.val := by
    exact (Classical.choose_spec (u.property 0)).1.symm
  have hga : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω T.regularAffinePhase := by
    intro u
    obtain ⟨e, hue, he, -, -, P, hPa, -, hPe⟩ :=
      rawBoundaryTrajectory_regularAffineLocus_phase_charts cfg D T u.val u.property
    have hgood : ∀ᶠ v : U in 𝓝 u, v.val ∈ e.source :=
      continuous_subtype_val.continuousAt.eventually (e.open_source.mem_nhds hue)
    have hgoodP : ∀ᶠ v : U in 𝓝 u,
        affineToCP2 (P 0 (p v)) = T.phase (e.symm (p v)) :=
      hp.continuous.continuousAt.eventually (hPe 0)
    have heq : (fun v : U => P 0 (p v)) =ᶠ[𝓝 u] T.regularAffinePhase := by
      filter_upwards [hgood, hgoodP] with v hv hvP
      apply (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective
      rw [hg, hvP]
      change T.phase (e.symm (T.parameter v.val)) = T.phase v.val
      rw [← he, e.left_inv hv]
    have ha : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω (P 0) (p u) :=
      (hPa 0).contDiffAt.contMDiffAt
    exact (ha.comp u (hp u)).congr_of_eventuallyEq heq.symm
  have hginj : IsLocallyInjective T.regularAffinePhase := by
    intro u
    obtain ⟨e, hue, -, -, heinj, -⟩ :=
      rawBoundaryTrajectory_regularAffineLocus_phase_charts cfg D T u.val u.property
    refine ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val, hue, ?_⟩
    intro v hv w hw hvw
    apply Subtype.ext
    apply heinj hv hw
    rw [← hg v, ← hg w, hvw]
  have hgnonconst (u : U) :
      ¬ ∀ᶠ v in 𝓝 u, T.regularAffinePhase v = T.regularAffinePhase u := by
    intro hconst
    obtain ⟨V, hV, huV, hinj⟩ := hginj u
    have hsingleton : ({u} : Set U) ∈ 𝓝 u := by
      filter_upwards [hconst, hV.mem_nhds huV] with v hv hvV
      exact hinj hvV huV hv
    have hopen : IsOpen ({u} : Set U) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro v (rfl : v = u)
      exact hsingleton
    exact not_isOpen_singleton (p u) (by
      simpa only [image_singleton] using hrestr.isOpenMap {u} hopen)
  let s : U → U := fun u => ⟨T.shift u.val, hmap u.property⟩
  have hsc : Continuous s :=
    (T.shift_proper.continuous.comp continuous_subtype_val).subtype_mk _
  have hsl : IsLocalHomeomorph s := by
    have H : IsLocalHomeomorph ((Subtype.val : U → X) ∘ s) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact hshift.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun u _ => u.property)
    exact H.of_comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph hsc
  have hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s := by
    have hmul : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => (D.B.μ : ℂ) * z) :=
      (contDiff_const.mul contDiff_id).contMDiff
    intro u
    apply contMDiffAt_iff_target.mpr
    refine ⟨hsc.continuousAt, ?_⟩
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ((c.chartAt (s u) : U → ℂ) ∘ s) u
    rw [hc]
    have heq : p ∘ s = (fun z : ℂ => (D.B.μ : ℂ) * z) ∘ p :=
      funext fun v => T.parameter_shift v.val
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (p ∘ s) u
    rw [heq]
    exact (hmul.comp hp).contMDiffAt
  refine ⟨hnonempty, inferInstance, inferInstance, c, hc, hm, hp, hga, hginj, hgnonconst, hg,
    s, fun _ => rfl, hsl, hsa, fun u => T.parameter_shift u.val, ?_⟩
  intro u
  apply ((cartesian_projective_affine_chart (cfg.b : ℂ)).2.2 _ _).mp
  rw [hg, hg]
  exact T.phase_relation u.val

