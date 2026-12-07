import Submission.P2M.Context_59e7a327abf84293b839b0c775796798
import Submission.Theorems.Thm_Geometry_Equichordal_quotient_local_section_eq_action_germ
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Tactic
                                                                              
                                                
                                                      
                                                   
                     

open Geometry.Equichordal Topology Filter Set ChartedSpace IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_6f7aa79ba9854fc89e647d7412fe6db3.solution {M Q G : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [AddGroup G] [AddAction G M]
    (f : M → Q) (hf : IsAddQuotientCoveringMap f G)
    (hact : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : M => g +ᵥ x)) :
    letI : ChartedSpace ℂ Q :=
      hf.isCoveringMap.isLocalHomeomorph.chartedSpace hf.surjective
    IsManifold 𝓘(ℂ, ℂ) ω Q ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧
      ∀ e : OpenPartialHomeomorph Q M, (e.symm : M → Q) = f →
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source := by
  classical
  let hlocal := hf.isCoveringMap.isLocalHomeomorph
  let g : Q → M := hf.surjective.hasRightInverse.choose
  have hg : Function.RightInverse g f := hf.surjective.hasRightInverse.choose_spec
  letI : ChartedSpace ℂ Q := hlocal.chartedSpaceOfRightInverse hg
  have hsection (e : OpenPartialHomeomorph Q M) (he : (e.symm : M → Q) = f)
      (x : M) (hx : f x ∈ e.source) :
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => e (f z)) x := by
    obtain ⟨n, _, hn⟩ := quotient_local_section_eq_action_germ f hf e he x hx
    exact (hact n x).congr_of_eventuallyEq hn
  have hman : IsManifold 𝓘(ℂ, ℂ) ω Q := by
    apply isManifold_of_contDiffOn 𝓘(ℂ, ℂ) ω Q
    intro e e' he he'
    change ∃ q : Q, (hlocal.localInverseAt (g q)).trans (chartAt ℂ (g q)) = e at he
    change ∃ q : Q, (hlocal.localInverseAt (g q)).trans (chartAt ℂ (g q)) = e' at he'
    obtain ⟨q, rfl⟩ := he
    obtain ⟨q', rfl⟩ := he'
    let a := hlocal.localInverseAt (g q)
    let b := hlocal.localInverseAt (g q')
    let c := chartAt ℂ (g q)
    let d := chartAt ℂ (g q')
    have ha : (a.symm : M → Q) = f := hlocal.localInverseAt_symm (g q)
    change ContDiffOn ℂ ω
      ((modelWithCornersSelf ℂ ℂ) ∘ (a.trans c).symm.trans (b.trans d) ∘
        (modelWithCornersSelf ℂ ℂ).symm) _
    intro z hz
    have hz' : z ∈ ((a.trans c).symm.trans (b.trans d)).source := by
      simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        mem_inter_iff, mem_preimage, id_eq, mem_range, exists_apply_eq_apply, and_true] using hz
    have hcz : z ∈ c.target := hz'.1.1
    have hbf : f (c.symm z) ∈ b.source := by
      have h := hz'.2.1
      change a.symm (c.symm z) ∈ b.source at h
      simpa only [ha] using h
    have hdz : b (f (c.symm z)) ∈ d.source := by
      have h := hz'.2.2
      change b (a.symm (c.symm z)) ∈ d.source at h
      simpa only [ha] using h
    have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (g q)) hcz
    have hb : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => b (f x)) (c.symm z) :=
      hsection b (hlocal.localInverseAt_symm (g q')) _ hbf
    have hd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d (b (f (c.symm z))) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (g q')) hdz
    have hcomp : ContDiffAt ℂ ω (fun w => d (b (f (c.symm w)))) z :=
      (hd.comp z (hb.comp z hc)).contDiffAt
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_apply, id_eq, OpenPartialHomeomorph.trans_apply,
      OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
      ha, Function.comp_def] using hcomp.contDiffWithinAt
  haveI : IsManifold 𝓘(ℂ, ℂ) ω Q := hman
  have hginv (y : Q) : hlocal.localInverseAt (g y) y = g y := by
    simpa only [hg y] using hlocal.localInverseAt_apply_self (x := g y)
  have hinv (e : OpenPartialHomeomorph Q M) (he : (e.symm : M → Q) = f) :
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z => e ((hlocal.localInverseAt (g y)).symm ((chartAt ℂ (g y)).symm z)))
      ((chartAt ℂ (g y)) (hlocal.localInverseAt (g y) y))
    rw [hlocal.localInverseAt_symm, hginv]
    have hc := contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (g y))
      ((chartAt ℂ (g y)).map_source (mem_chart_source ℂ (g y)))
    have hs' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => e (f z))
        ((chartAt ℂ (g y)).symm ((chartAt ℂ (g y)) (g y))) := by
      rw [(chartAt ℂ (g y)).left_inv (mem_chart_source ℂ (g y))]
      exact hsection e he (g y) (by simpa only [hg y] using hy)
    exact hs'.comp _ hc
  refine ⟨hman, ?_, hinv⟩
  intro x
  apply (contMDiffAt_iff_target_of_mem_source (mem_chart_source ℂ (f x))).mpr
  refine ⟨hf.continuous.continuousAt, ?_⟩
  change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
    (fun z => (chartAt ℂ (g (f x))) (hlocal.localInverseAt (g (f x)) (f z))) x
  have hx' : f x ∈ (hlocal.localInverseAt (g (f x))).source := by
    simpa only [hg (f x)] using hlocal.apply_self_mem_localInverseAt_source (x := g (f x))
  have hs' := hsection (hlocal.localInverseAt (g (f x)))
    (hlocal.localInverseAt_symm (g (f x))) x hx'
  have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ (g (f x)))
      (hlocal.localInverseAt (g (f x)) (f x)) := by
    rw [hginv]
    exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (g (f x)))
      (mem_chart_source ℂ (g (f x)))
  exact hc.comp x hs'

