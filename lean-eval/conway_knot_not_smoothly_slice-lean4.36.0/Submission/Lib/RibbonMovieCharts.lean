import Submission.Lib.RibbonSurface

-- Adapted from: here:o046
-- Spatial Morse coordinates for an embedded surface in three-space times height.

namespace Submission.Lib.RibbonMovieCharts

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Function Filter Set
open scoped Topology ContDiff

/-- Thicken an immersed plane germ by a straight line transverse to its tangent plane. -/
private theorem thicken_plane {X : Plane → R3} {a : Plane} (hs : ContDiffAt ℝ ∞ X a)
    (hi : Injective (fderiv ℝ X a)) :
    ∃ Q : OpenPartialHomeomorph (Plane × ℝ) R3, (a,0) ∈ Q.source ∧
      (∀ p : Plane, Q (p,0) = X p) ∧ ContDiffAt ℝ ∞ Q (a,0) ∧
      ContDiffAt ℝ ∞ Q.symm (X a) := by
  let A := fderiv ℝ X a
  have rankP : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  have rankR : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have not_surj : ¬ Surjective A := by
    intro h
    have := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) h
    omega
  obtain ⟨n, hn⟩ := SetLike.exists_notMem_of_ne_top (LinearMap.range A.toLinearMap)
    (fun ht => not_surj (LinearMap.range_eq_top.mp ht))
  let g (u : Plane × ℝ) := X u.1 + u.2 • n
  let D := A.comp (ContinuousLinearMap.fst ℝ Plane ℝ) + (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight n
  have dg : HasFDerivAt g D (a,0) := ((hs.differentiableAt (by decide)).hasFDerivAt.comp (a,0)
    hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const n)
  have ker : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨p,t⟩ h
    change A p + t • n = 0 at h
    have ht : t = 0 := by
      by_contra ne
      apply hn ((LinearMap.range A.toLinearMap).smul_mem_iff ne |>.mp ?_)
      refine ⟨-p, ?_⟩
      change A (-p) = t • n
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right h
    subst t
    simp only [zero_smul, add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero A).symm)) rfl
  have dim : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ R3 := by
    rw [Module.finrank_prod, rankP, Module.finrank_self, rankR]
  let L := ContinuousLinearEquiv.ofBijective D ker (LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (LinearMap.ker_eq_bot.mp ker)))
  have de : HasFDerivAt g (L : (Plane × ℝ) →L[ℝ] R3) (a,0) := dg
  have sg : ContDiffAt ℝ ∞ g (a,0) := (hs.comp (a,0) contDiffAt_fst).add
    (contDiffAt_snd.smul contDiffAt_const)
  let Q := sg.toOpenPartialHomeomorph g de (by decide)
  have axis (p : Plane) : Q (p,0) = X p := by change X p + (0:ℝ) • n = X p; simp
  refine ⟨Q, sg.mem_toOpenPartialHomeomorph_source de (by decide), axis, sg, ?_⟩
  rw [← axis a]
  exact sg.to_localInverse de (by decide)

/-- On a compact embedded surface, a smooth spatial chart at a critical
point realizes the entire local movie as a family of conics in one plane. -/
theorem spatial_model {K : Set Plane} (compact : IsCompact K) {F : Plane → R3 × ℝ}
    (hs : ContDiff ℝ ∞ F) (emb : InjOn F K) {a : Plane} (ha : a ∈ interior K)
    (imm : Injective (fderiv ℝ F a)) (crit : fderiv ℝ (Prod.snd ∘ F) a = 0)
    {φ : Plane → Plane} {s : ℝ} (φa : φ a = 0) (sφ : ContDiffAt ℝ ∞ φ a)
    (dφ : Bijective (fderiv ℝ φ a))
    (form : ∀ᶠ x in 𝓝 a, (F x).2 = (F a).2 - (φ x).1^2 + s*(φ x).2^2) :
    ∃ (Q : OpenPartialHomeomorph (Plane × ℝ) R3) (U : Set Plane),
      IsOpen U ∧ 0 ∈ U ∧ (∀ p ∈ U, (p,0) ∈ Q.source) ∧ Q (0,0) = (F a).1 ∧
      ContDiffAt ℝ ∞ Q (0,0) ∧ ContDiffAt ℝ ∞ Q.symm (F a).1 ∧
      ∀ᶠ w in 𝓝 (F a), w ∈ F '' K ↔
        w ∈ (fun p : Plane => (Q (p,0), (F a).2 - p.1^2 + s*p.2^2)) '' U := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ φ a) (LinearMap.ker_eq_bot.mpr dφ.1)
    (LinearMap.range_eq_top.mpr dφ.2)
  have de : HasFDerivAt φ (L : Plane →L[ℝ] Plane) a := (sφ.differentiableAt (by decide)).hasFDerivAt
  let e := sφ.toOpenPartialHomeomorph φ de (by decide)
  have haS : a ∈ e.source := sφ.mem_toOpenPartialHomeomorph_source de (by decide)
  have e0 : e a = 0 := φa
  have inv0 : e.symm 0 = a := e0 ▸ e.left_inv haS
  have invS : ContDiffAt ℝ ∞ e.symm 0 := φa ▸ sφ.to_localInverse de (by decide)
  have invD : HasFDerivAt e.symm (L.symm : Plane →L[ℝ] Plane) 0 :=
    φa ▸ (sφ.hasStrictFDerivAt de (by decide)).to_localInverse.hasFDerivAt
  let X (p : Plane) := (F (e.symm p)).1
  have x0 : X 0 = (F a).1 := by simp [X, inv0]
  have spatial_reg : Injective (fderiv ℝ (Prod.fst ∘ F) a) := by
    have hd := (hs.differentiable (by decide) a).hasFDerivAt
    intro v w he
    apply imm
    apply Prod.ext
    · have hder : fderiv ℝ (Prod.fst ∘ F) a = _ := hd.fst.fderiv
      rw [hder] at he
      exact he
    · change fderiv ℝ (Prod.snd ∘ F) a = 0 at crit
      have hder : fderiv ℝ (Prod.snd ∘ F) a = _ := hd.snd.fderiv
      rw [hder] at crit
      exact (congrArg (fun T : Plane →L[ℝ] ℝ => T v) crit).trans
        (congrArg (fun T : Plane →L[ℝ] ℝ => T w) crit).symm
  have smX : ContDiffAt ℝ ∞ X 0 := hs.fst.contDiffAt.comp 0 invS
  have regX : Injective (fderiv ℝ X 0) := by
    have h := (hs.fst.differentiable (by decide) (e.symm 0)).hasFDerivAt.comp 0 invD
    rw [show fderiv ℝ X 0 = _ from h.fderiv, inv0]
    exact spatial_reg.comp L.symm.injective
  obtain ⟨Q, hQ, axis, sq, si⟩ := thicken_plane smX regX
  let model (p : Plane) := (Q (p,0), (F a).2 - p.1^2 + s*p.2^2)
  have eqM : ∀ᶠ x in 𝓝 a, model (e x) = F x := by
    filter_upwards [e.open_source.mem_nhds haS, form] with x hx hf
    exact Prod.ext (by change Q (e x,0) = (F x).1; rw [axis]; simp [X,e.left_inv hx]) hf.symm
  have ax_cont : ContinuousAt (fun x => (e x,(0:ℝ))) a :=
    (e.continuousAt haS).prodMk continuousAt_const
  have atQ : (e a, (0:ℝ)) ∈ Q.source := e0 ▸ hQ
  have nearby : ∀ᶠ x in 𝓝 a, model (e x) = F x ∧ x ∈ e.source ∧ x ∈ K ∧ (e x,0) ∈ Q.source := by
    filter_upwards [eqM, e.open_source.mem_nhds haS, mem_interior_iff_mem_nhds.mp ha,
      ax_cont (Q.open_source.mem_nhds atQ)] with x hx he hd hq using ⟨hx,he,hd,hq⟩
  obtain ⟨V, hV, oV, aV⟩ := mem_nhds_iff.mp nearby
  have sub : V ⊆ e.source := fun _ hx => (hV hx).2.1
  have subD : V ⊆ K := fun _ hx => (hV hx).2.2.1
  refine ⟨Q,e '' V,e.isOpen_image_of_subset_source oV sub, e0 ▸ mem_image_of_mem e aV,
    fun _ ⟨x,hx,ex⟩ => ex ▸ (hV hx).2.2.2, (axis 0).trans x0, sq, x0 ▸ si, ?_⟩
  have closed := (compact.diff oV).image hs.continuous
  have avoids : F a ∉ F '' (K \ V) := by
    rintro ⟨x,⟨hx,nx⟩,h⟩
    exact nx (emb hx (interior_subset ha) h ▸ aV)
  filter_upwards [closed.isClosed.isOpen_compl.mem_nhds avoids] with w hw
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hxV : x ∈ V := by by_contra hn; exact hw ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨e x,mem_image_of_mem e hxV,(hV hxV).1⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,subD hx,(hV hx).1.symm.trans he⟩

end Submission.Lib.RibbonMovieCharts
