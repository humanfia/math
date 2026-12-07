import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.parabolic_basin_jordan_extension

open Filter Set Topology

/-- Uniform continuity gives a limit at every point of the closure. -/
theorem exists_limit_of_uniformContinuousOn {U : Set ℂ} {f : ℂ → ℂ}
    (hf : UniformContinuousOn f U) {x : ℂ} (hx : x ∈ closure U) :
    ∃ y : ℂ, Tendsto f (𝓝[U] x) (𝓝 y) := by
  let i : U → closure U := inclusion subset_closure
  have hi : IsUniformInducing i :=
    (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  have hc : UniformContinuous (fun v : U => f v) := hf.restrict
  obtain ⟨y, hy⟩ := uniformly_extend_exists hi hd hc ⟨x, hx⟩
  refine ⟨y, ?_⟩
  have hy' : Tendsto (f ∘ ((↑) : U → ℂ)) (comap ((↑) : U → ℂ) (𝓝 x)) (𝓝 y) := by
    simpa [nhds_subtype_eq_comap, Filter.comap_comap, i, Function.comp_def] using hy
  simpa only [Filter.map_comap_setCoe_val, nhdsWithin] using
    (tendsto_map'_iff.mpr hy')

/-- A uniformly continuous map extends continuously to the closure of its domain. -/
theorem continuousOn_extendFrom_of_uniformContinuousOn {U : Set ℂ} {f : ℂ → ℂ}
    (hf : UniformContinuousOn f U) : ContinuousOn (extendFrom U f) (closure U) :=
  continuousOn_extendFrom subset_rfl fun _ hx => exists_limit_of_uniformContinuousOn hf hx

/-- A continuous extension retains the original map on its domain. -/
theorem eqOn_extendFrom_of_uniformContinuousOn {U : Set ℂ} {f : ℂ → ℂ}
    (hf : UniformContinuousOn f U) : EqOn (extendFrom U f) f U :=
  extendFrom_extends hf.continuousOn

/-- Forward and inverse uniform continuity extend an equivalence to the closures. -/
theorem exists_bijective_closure_extension {U V : Set ℂ} {f g : ℂ → ℂ}
    (hf : UniformContinuousOn f U) (hg : UniformContinuousOn g V)
    (hfV : MapsTo f U V) (hgU : MapsTo g V U)
    (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ y ∈ V, f (g y) = y) :
    ∃ b : ℂ → ℂ, ContinuousOn b (closure U) ∧
      BijOn b (closure U) (closure V) ∧ EqOn b f U := by
  let b := extendFrom U f
  let d := extendFrom V g
  have hbc : ContinuousOn b (closure U) := continuousOn_extendFrom_of_uniformContinuousOn hf
  have hdc : ContinuousOn d (closure V) := continuousOn_extendFrom_of_uniformContinuousOn hg
  have hb : EqOn b f U := eqOn_extendFrom_of_uniformContinuousOn hf
  have hd : EqOn d g V := eqOn_extendFrom_of_uniformContinuousOn hg
  have hbV : MapsTo b U V := fun x hx => by rw [hb hx]; exact hfV hx
  have hdU : MapsTo d V U := fun y hy => by rw [hd hy]; exact hgU hy
  have hbcl : MapsTo b (closure U) (closure V) := hbV.closure_of_continuousOn hbc
  have hdcl : MapsTo d (closure V) (closure U) := hdU.closure_of_continuousOn hdc
  have hdb : EqOn (d ∘ b) id U := by
    intro x hx
    dsimp only [Function.comp_apply, id_eq]
    rw [hd (hbV hx), hb hx]
    exact hgf x hx
  have hbd : EqOn (b ∘ d) id V := by
    intro y hy
    dsimp only [Function.comp_apply, id_eq]
    rw [hb (hdU hy), hd hy]
    exact hfg y hy
  have hdbcl : EqOn (d ∘ b) id (closure U) :=
    hdb.of_subset_closure (hdc.comp hbc hbcl) continuousOn_id subset_closure subset_rfl
  have hbdcl : EqOn (b ∘ d) id (closure V) :=
    hbd.of_subset_closure (hbc.comp hdc hdcl) continuousOn_id subset_closure subset_rfl
  refine ⟨b, hbc, ⟨hbcl, ?_, ?_⟩, hb⟩
  · intro x hx y hy hxy
    calc
      x = d (b x) := (hdbcl hx).symm
      _ = d (b y) := congrArg d hxy
      _ = y := hdbcl hy
  · intro y hy
    exact ⟨d y, hdcl hy, hbdcl hy⟩

/-- Version for an open partial homeomorphism mapping a set onto another set. -/
theorem exists_closure_extension_of_uniformContinuousOn
    {U V : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hU : U ⊆ e.source) (heU : (fun w : ℂ => e w) '' U = V)
    (he : UniformContinuousOn (fun w : ℂ => e w) U)
    (hei : UniformContinuousOn (fun w : ℂ => e.symm w) V) :
    ∃ b : ℂ → ℂ, ContinuousOn b (closure U) ∧
      BijOn b (closure U) (closure V) ∧ EqOn b (fun w : ℂ => e w) U := by
  have hfV : MapsTo (fun w : ℂ => e w) U V := by
    intro x hx
    rw [← heU]
    exact mem_image_of_mem _ hx
  have hV : V ⊆ e.target := by
    rw [← heU]
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hU hx)
  have hgU : MapsTo (fun w : ℂ => e.symm w) V U := by
    rw [← heU]
    rintro _ ⟨x, hx, rfl⟩
    simpa only [e.left_inv (hU hx)] using hx
  exact exists_bijective_closure_extension he hei hfV hgU
    (fun _ hx => e.left_inv (hU hx)) (fun _ hy => e.right_inv (hV hy))

/-- A closure extension is unique on the closure. -/
theorem closure_extension_unique {U : Set ℂ} {f b₁ b₂ : ℂ → ℂ}
    (hb₁ : ContinuousOn b₁ (closure U)) (hb₂ : ContinuousOn b₂ (closure U))
    (h₁ : EqOn b₁ f U) (h₂ : EqOn b₂ f U) : EqOn b₁ b₂ (closure U) :=
  (h₁.trans h₂.symm).of_subset_closure hb₁ hb₂ subset_closure subset_rfl

/-- On a bounded domain, a continuous closure extension forces uniform continuity. -/
theorem uniformContinuousOn_of_closure_extension {U : Set ℂ} {f b : ℂ → ℂ}
    (hU : Bornology.IsBounded U) (hb : ContinuousOn b (closure U)) (heq : EqOn b f U) :
    UniformContinuousOn f U := by
  exact (hU.isCompact_closure.uniformContinuousOn_of_continuous hb).mono
    subset_closure |>.congr heq

/-- The inverse of a bijective closure extension is uniformly continuous on the image domain. -/
theorem uniformContinuousOn_symm_of_closure_extension {U V : Set ℂ}
    (e : OpenPartialHomeomorph ℂ ℂ) (hU : Bornology.IsBounded U)
    (hUs : U ⊆ e.source) (heU : (fun w : ℂ => e w) '' U = V)
    {b : ℂ → ℂ} (hb : ContinuousOn b (closure U))
    (hbij : BijOn b (closure U) (closure V)) (heq : EqOn b (fun w : ℂ => e w) U) :
    UniformContinuousOn (fun w : ℂ => e.symm w) V := by
  have hK : IsCompact (closure U) := hU.isCompact_closure
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hK
  let H : closure U ≃ₜ closure V :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv b) (hb.mapsToRestrict hbij.mapsTo)
  let : CompactSpace (closure V) := H.compactSpace
  have hi : UniformContinuous (fun y : closure V => ((H.symm y : closure U) : ℂ)) :=
    uniformContinuous_subtype_val.comp
      (CompactSpace.uniformContinuous_of_continuous H.symm.continuous)
  have hc : UniformContinuous (fun y : V => ((H.symm (inclusion subset_closure y) : closure U) : ℂ)) :=
    hi.comp (isUniformEmbedding_set_inclusion subset_closure).uniformContinuous
  rw [uniformContinuousOn_iff_restrict]
  convert hc using 1
  funext y
  obtain ⟨x, hx, hxy⟩ := heU.symm.subset y.property
  have hy : H ⟨x, subset_closure hx⟩ = inclusion subset_closure y := by
    apply Subtype.ext
    exact (heq hx).trans hxy
  rw [← hy, H.symm_apply_apply]
  exact (congrArg (fun w : ℂ => e.symm w) hxy).symm.trans (e.left_inv (hUs hx))

/-- Uniform continuity of the forward and inverse maps exactly characterizes
bijective continuous closure extensions for a bounded domain. -/
theorem closure_extension_iff_uniformContinuousOn {U V : Set ℂ}
    (e : OpenPartialHomeomorph ℂ ℂ) (hU : Bornology.IsBounded U)
    (hUs : U ⊆ e.source) (heU : (fun w : ℂ => e w) '' U = V) :
    (∃ b : ℂ → ℂ, ContinuousOn b (closure U) ∧
      BijOn b (closure U) (closure V) ∧ EqOn b (fun w : ℂ => e w) U) ↔
    UniformContinuousOn (fun w : ℂ => e w) U ∧
      UniformContinuousOn (fun w : ℂ => e.symm w) V := by
  constructor
  · rintro ⟨b, hb, hbij, heq⟩
    exact ⟨uniformContinuousOn_of_closure_extension hU hb heq,
      uniformContinuousOn_symm_of_closure_extension e hU hUs heU hb hbij heq⟩
  · rintro ⟨he, hei⟩
    exact exists_closure_extension_of_uniformContinuousOn e hUs heU he hei

end Submission.Obl.parabolic_basin_jordan_extension
