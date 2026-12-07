-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedDoubleInvolution.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SingularSetOfCrossing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ProjectedDoublePoints
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.Covering.EmbeddedProjection
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskOfDoubleCell
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.InteriorTwoSided

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedDoubleInvolution.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def doublePointRelation {X Y : Type*} (f : X → Y) (P : Set X) : Set (X × X) :=
  {z | z.1 ∈ P ∧ z.2 ∈ P ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2}

theorem mem_doublePointPreimage_iff {X Y : Type*} {f : X → Y} {P : Set X} {x : X} :
    x ∈ doublePointPreimage f P ↔ x ∈ P ∧ ∃ z ∈ P, x ≠ z ∧ f x = f z := by
  constructor
  · rintro ⟨hx, a, ha, b, hb, hab, hax, hbx⟩
    by_cases hxa : x = a
    · exact ⟨hx, b, hb, hxa ▸ hab, hbx.symm⟩
    · exact ⟨hx, a, ha, hxa, hax.symm⟩
  · rintro ⟨hx, z, hz, hxz, hfxz⟩
    exact ⟨hx, x, hx, z, hz, hxz, rfl, hfxz.symm⟩

theorem image_fst_doublePointRelation {X Y : Type*} (f : X → Y) (P : Set X) :
    Prod.fst '' doublePointRelation f P = doublePointPreimage f P := by
  ext x
  rw [mem_doublePointPreimage_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab, hfab⟩, rfl⟩
    exact ⟨ha, b, hb, hab, hfab⟩
  · rintro ⟨hx, z, hz, hxz, hfxz⟩
    exact ⟨(x, z), ⟨hx, hz, hxz, hfxz⟩, rfl⟩

theorem image_doublePointPreimage {X Y : Type*} (f : X → Y) (P : Set X) :
    f '' doublePointPreimage f P = doublePointSet f P := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨a, ha, b, hb, hab, hay, hby⟩ := hy
    exact ⟨a, ⟨ha, a, ha, b, hb, hab, rfl, hby.trans hay.symm⟩, hay⟩

theorem bijOn_fst_doublePointRelation {X Y : Type*} {f : X → Y} {P : Set X}
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2) :
    BijOn Prod.fst (doublePointRelation f P) (doublePointPreimage f P) := by
  have hinj : InjOn Prod.fst (doublePointRelation f P) := by
    intro a ha b hb hab
    have hfiber : P ∩ f ⁻¹' {f a.1} = {a.1, a.2} :=
      fiber_eq_pair_of_encard_le_two f P ha.1 ha.2.1 ha.2.2.1 rfl ha.2.2.2.symm
        (hcard (f a.1))
    have hbmem : b.2 ∈ ({a.1, a.2} : Set X) :=
      hfiber ▸ ⟨hb.2.1, hb.2.2.2.symm.trans (congrArg f hab.symm)⟩
    rcases hbmem with hb₁ | hb₂
    · exact (hb.2.2.1 (hab.symm.trans hb₁.symm)).elim
    · exact Prod.ext hab hb₂.symm
  rw [← image_fst_doublePointRelation f P]
  exact hinj.bijOn_image

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPiecewiseAffineOn.isPolyhedron_doublePointRelation
    {f : E → F} {P : Set E} (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P)
    (hloc : IsLocallyInjective (P.domRestrict f)) : IsPolyhedron (doublePointRelation f P) := by
  obtain ⟨K, hKfin, hKP⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hfK : IsPiecewiseAffineOn f K.space := hKP.symm ▸ hf
  have hlocK : IsLocallyInjective (K.space.domRestrict f) := hKP.symm ▸ hloc
  obtain ⟨R, δ, hR, hRfin, heq, hδ, hstable⟩ :=
    exists_isSubdivision_stable_locallyInjective K f hfK hlocK
  let _ : Finite R.faces := hRfin.to_subtype
  have hRP : R.space = P := hR.space_eq.trans hKP
  have heqR : EqOn (simplicialMap R f) f R.space := hR.space_eq.symm ▸ heq
  obtain ⟨hstar, -⟩ := hstable f (fun _ _ => by simpa using hδ)
  have hstarf : ∀ v ∈ R.vertices, InjOn f (starComplex R v).space := by
    intro v hv x hx z hz hxz
    have hsub := space_mono_of_faces_subset (starComplex_faces_subset R v)
    exact hstar v hv hx hz ((heqR (hsub hx)).trans (hxz.trans (heqR (hsub hz)).symm))
  choose A hA using fun s : R.faces => exists_affineMap_eqOn_simplicialMap R f s.2
  have hAf : ∀ (s : R.faces), EqOn f (A s) (convexHull ℝ (s.1 : Set E)) := by
    intro s x hx
    exact (heqR (R.convexHull_subset_space s.2 hx)).symm.trans (hA s hx)
  let I := {p : R.faces × R.faces // Disjoint p.1.val p.2.val}
  let C : I → Set (E × E) := fun p =>
    (convexHull ℝ (p.1.1.val : Set E) ×ˢ convexHull ℝ (p.1.2.val : Set E)) ∩
      (A p.1.1 ∘ Prod.fst - A p.1.2 ∘ Prod.snd) ⁻¹' {0}
  have hC : ∀ p, IsHPolytope (C p) := by
    intro p
    exact ((isHPolytope_convexHull_of_affineIndependent _ (R.indep p.1.1.2)).prod
      (isHPolytope_convexHull_of_affineIndependent _ (R.indep p.1.2.2))).inter_preimage
      (isHPolytope_singleton (0 : F))
      ((A p.1.1).comp (LinearMap.fst ℝ E E).toAffineMap -
        (A p.1.2).comp (LinearMap.snd ℝ E E).toAffineMap)
  have hrel : doublePointRelation f P = ⋃ p, C p := by
    ext z
    constructor
    · rintro ⟨hxP, hyP, hxy, hfxy⟩
      obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp (hRP.symm ▸ hxP)
      obtain ⟨t, ht, hyt⟩ := R.mem_space_iff.mp (hRP.symm ▸ hyP)
      have hdisj := disjoint_faces_of_eq_of_injOn_starComplex R f hstarf hs ht hxs hyt hxy hfxy
      refine mem_iUnion.mpr ⟨⟨(⟨s, hs⟩, ⟨t, ht⟩), hdisj⟩, ⟨hxs, hyt⟩, ?_⟩
      change A ⟨s, hs⟩ z.1 - A ⟨t, ht⟩ z.2 = 0
      rw [← hAf ⟨s, hs⟩ hxs, ← hAf ⟨t, ht⟩ hyt, hfxy, sub_self]
    · intro hz
      obtain ⟨p, ⟨hx, hy⟩, hfeq⟩ := mem_iUnion.mp hz
      refine ⟨hRP ▸ R.convexHull_subset_space p.1.1.2 hx,
        hRP ▸ R.convexHull_subset_space p.1.2.2 hy, ?_, ?_⟩
      · intro hxy
        have hmem := R.inter_subset_convexHull p.1.1.2 p.1.2.2 ⟨hx, hxy.symm ▸ hy⟩
        rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.mp p.2,
          Finset.coe_empty, convexHull_empty] at hmem
        exact hmem
      · change A p.1.1 z.1 - A p.1.2 z.2 = 0 at hfeq
        rw [hAf p.1.1 hx, hAf p.1.2 hy]
        exact sub_eq_zero.mp hfeq
  rw [hrel]
  exact IsPolyhedron.iUnion (fun p => (hC p).isPolyhedron)

open Classical in
theorem IsPiecewiseAffineOn.isPolyhedron_doublePointPreimage
    {f : E → F} {P : Set E} (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P)
    (hloc : IsLocallyInjective (P.domRestrict f)) : IsPolyhedron (doublePointPreimage f P) := by
  rw [← image_fst_doublePointRelation f P]
  exact (hf.isPolyhedron_doublePointRelation hP hloc).image_affineMap
    (LinearMap.fst ℝ E E).toAffineMap

open Classical in
theorem IsPiecewiseAffineOn.isPolyhedron_doublePointSet
    {f : E → F} {P : Set E} (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P)
    (hloc : IsLocallyInjective (P.domRestrict f)) : IsPolyhedron (doublePointSet f P) := by
  have hQ := hf.isPolyhedron_doublePointPreimage hP hloc
  rw [← image_doublePointPreimage f P]
  exact (hf.mono_of_isPolyhedron hQ inter_subset_left).isPolyhedron_image hQ

open Classical in
theorem IsPiecewiseAffineOn.isPLHomeomorphOn_fst_doublePointRelation
    {f : E → F} {P : Set E} (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2) :
    IsPLHomeomorphOn Prod.fst (doublePointRelation f P) (doublePointPreimage f P) := by
  have hQ := hf.isPolyhedron_doublePointRelation hP hloc
  have hfst : IsPiecewiseAffineOn (Prod.fst : E × E → E) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ E E).toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ
    (hfst.mono_of_isPolyhedron hQ (subset_univ _)) (bijOn_fst_doublePointRelation hcard)

open Classical in
theorem IsPiecewiseAffineOn.exists_isPLHomeomorphOn_doublePointPreimage_involution
    {f : E → F} {P : Set E} (hf : IsPiecewiseAffineOn f P) (hP : IsPolyhedron P)
    (hloc : IsLocallyInjective (P.domRestrict f))
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2) :
    ∃ τ : E → E, IsPLHomeomorphOn τ (doublePointPreimage f P) (doublePointPreimage f P) ∧
      ∀ x ∈ doublePointPreimage f P, τ (τ x) = x ∧ τ x ≠ x ∧ f (τ x) = f x := by
  have hπ := hf.isPLHomeomorphOn_fst_doublePointRelation hP hloc hcard
  let g := Function.invFunOn Prod.fst (doublePointRelation f P)
  let τ : E → E := Prod.snd ∘ g
  have hpair : ∀ x ∈ doublePointPreimage f P, (x, τ x) ∈ doublePointRelation f P := by
    intro x hx
    have hg : g x ∈ doublePointRelation f P := hπ.bijOn.surjOn.mapsTo_invFunOn hx
    have hgx : (g x).1 = x := hπ.bijOn.invOn_invFunOn.2 hx
    have heq : (x, τ x) = g x := Prod.ext hgx.symm rfl
    exact heq.symm ▸ hg
  have hmap : MapsTo τ (doublePointPreimage f P) (doublePointPreimage f P) := by
    intro x hx
    have h := hpair x hx
    exact mem_doublePointPreimage_iff.mpr ⟨h.2.1, x, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  have hinvol : ∀ x ∈ doublePointPreimage f P, τ (τ x) = x := by
    intro x hx
    have hp := hpair x hx
    have hswap : (τ x, x) ∈ doublePointRelation f P :=
      ⟨hp.2.1, hp.1, hp.2.2.1.symm, hp.2.2.2.symm⟩
    exact congrArg Prod.snd (hπ.bijOn.injOn (hpair (τ x) (hmap hx)) hswap rfl)
  have hbij : BijOn τ (doublePointPreimage f P) (doublePointPreimage f P) := by
    refine ⟨hmap, ?_, fun x hx => ⟨τ x, hmap hx, hinvol x hx⟩⟩
    intro x hx y hy hxy
    exact (hinvol x hx).symm.trans ((congrArg τ hxy).trans (hinvol y hy))
  have hτ : IsPiecewiseAffineOn τ (doublePointPreimage f P) :=
    hπ.symm.isPiecewiseAffineOn.affine_comp (LinearMap.snd ℝ E E).toAffineMap
  exact ⟨τ, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (hf.isPolyhedron_doublePointPreimage hP hloc) hτ hbij,
    fun x hx => ⟨hinvol x hx, (hpair x hx).2.2.1.symm, (hpair x hx).2.2.2.symm⟩⟩

namespace NormalSystem

open Classical in
theorem DoubleCoverDiagram.exists_projected_doublePointInvolution
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (D : EmbeddedDisk T) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPolyhedron (doublePointSet (R.projection ∘ D.map) D.domain) ∧
      IsPolyhedron (doublePointPreimage (R.projection ∘ D.map) D.domain) ∧
      IsPLHomeomorphOn τ (doublePointPreimage (R.projection ∘ D.map) D.domain)
        (doublePointPreimage (R.projection ∘ D.map) D.domain) ∧
      ∀ x ∈ doublePointPreimage (R.projection ∘ D.map) D.domain,
        τ (τ x) = x ∧ τ x ≠ x ∧ R.projection (D.map (τ x)) = R.projection (D.map x) ∧
          (τ x ∈ frontier D.domain ↔ x ∈ frontier D.domain) := by
  obtain ⟨f, γ, q, rfl, -, hf, -, hloc, hcard, hpre, -, -, -, -, -⟩ :=
    R.exists_projected_map_of_embeddedDisk D
  obtain ⟨τ, hτ, hτspec⟩ := hf.exists_isPLHomeomorphOn_doublePointPreimage_involution
    D.isPLBall_domain.isPolyhedron hloc hcard
  refine ⟨τ, hf.isPolyhedron_doublePointSet D.isPLBall_domain.isPolyhedron hloc,
    hf.isPolyhedron_doublePointPreimage D.isPLBall_domain.isPolyhedron hloc,
    hτ, fun x hx => ?_⟩
  have hxτ := hτ.bijOn.mapsTo hx
  have hspec := hτspec x hx
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  constructor
  · intro hfront
    apply hpre.subset
    refine ⟨hx.1, ?_⟩
    change (R.projection ∘ D.map) x ∈ S.boundaryComplex.space
    rw [← hspec.2.2]
    exact (hpre.superset hfront).2
  · intro hfront
    apply hpre.subset
    refine ⟨hxτ.1, ?_⟩
    change (R.projection ∘ D.map) (τ x) ∈ S.boundaryComplex.space
    rw [hspec.2.2]
    exact (hpre.superset hfront).2

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedDoubleInvolution.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SingularSetOfCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem doublePointSet_comp_openPartialHomeomorph {X Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y) (P : Set X)
    (e : OpenPartialHomeomorph Y Z) :
    doublePointSet (e ∘ f) (P ∩ f ⁻¹' e.source) =
      e '' (doublePointSet f P ∩ e.source) := by
  ext z
  constructor
  · rintro ⟨a, ⟨haP, hae⟩, b, ⟨hbP, hbe⟩, hab, hfa, hfb⟩
    have heq : f a = f b := e.injOn hae hbe (hfa.trans hfb.symm)
    exact ⟨f a, ⟨⟨a, haP, b, hbP, hab, rfl, heq.symm⟩, hae⟩, hfa⟩
  · rintro ⟨w, ⟨⟨a, haP, b, hbP, hab, hfa, hfb⟩, hwe⟩, rfl⟩
    refine ⟨a, ⟨haP, ?_⟩, b, ⟨hbP, ?_⟩, hab, ?_, ?_⟩
    · change f a ∈ e.source
      rw [hfa]
      exact hwe
    · change f b ∈ e.source
      rw [hfb]
      exact hwe
    · exact congrArg e hfa
    · exact congrArg e hfb

section Germ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem HasPLDoubleCrossingAt.eventually_mem_doublePointSet_iff_mem_sheets
    {f : E → F} {P : Set E} {y : F} (hc : HasPLDoubleCrossingAt f P y) :
    ∃ A B : Set E, HasPLCrossingAt (f '' A) (f '' B) y ∧
      ∀ᶠ z in 𝓝 y, (z ∈ doublePointSet f P ↔ z ∈ f '' A ∩ f '' B) := by
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross, hfiber⟩ := hc
  refine ⟨A, B, hcross, ?_⟩
  filter_upwards [hfiber] with z hz
  exact mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hdisj
    hfA.bijOn.injOn hfB.bijOn.injOn hz

theorem HasPLBoundaryDoubleCrossingAt.eventually_mem_doublePointSet_iff_mem_sheets
    {f : E → F} {P : Set E} {N : Set F} {y : F}
    (hc : HasPLBoundaryDoubleCrossingAt f P N y) :
    ∃ A B : Set E, HasPLBoundaryCrossingAt N (f '' A) (f '' B) y ∧
      ∀ᶠ z in 𝓝 y, (z ∈ doublePointSet f P ↔ z ∈ f '' A ∩ f '' B) := by
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross, hfiber⟩ := hc
  refine ⟨A, B, hcross, ?_⟩
  filter_upwards [hfiber] with z hz
  exact mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hdisj
    hfA.bijOn.injOn hfB.bijOn.injOn hz

theorem HasPLTwoSidedDoubleCrossingAt.exists_eventually_mem_doublePointSet_iff_mem_line
    {f : E → F} {P : Set E} {y : F} (hc : HasPLTwoSidedDoubleCrossingAt f P y) :
    ∃ (h : F → F) (L : Submodule ℝ F), Module.finrank ℝ L = 1 ∧ h y = 0 ∧
      (∃ U V : Set F, IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ IsPLHomeomorphOn h U V) ∧
        ∀ᶠ z in 𝓝 y, (z ∈ doublePointSet f P ↔ h z ∈ L) := by
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross, hfiber⟩ := hc
  obtain ⟨U, V, h, R, S, hU, hV, hyU, hh, hhy, hRdim, hSdim, hIdim, hsup, hlocal⟩ := hcross
  refine ⟨h, R ⊓ S, hIdim, hhy, ⟨U, V, hU, hV, hyU, hh⟩, ?_⟩
  filter_upwards [hfiber, hlocal] with z hz hzloc
  rw [mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hdisj
    hfA.bijOn.injOn hfB.bijOn.injOn hz, Submodule.mem_inf]
  exact ⟨fun hmem => ⟨hzloc.1.mp hmem.1, hzloc.2.mp hmem.2⟩,
    fun hmem => ⟨hzloc.1.mpr hmem.1, hzloc.2.mpr hmem.2⟩⟩

theorem HasPLBoundaryDoubleCrossingAt.exists_eventually_mem_doublePointSet_iff_mem_halfLine
    {f : E → F} {P : Set E} {N : Set F} {y : F}
    (hc : HasPLBoundaryDoubleCrossingAt f P N y) :
    ∃ (h : F → F) (L : Submodule ℝ F) (ℓ : F →ₗ[ℝ] ℝ),
      Module.finrank ℝ L = 1 ∧ h y = 0 ∧ (∃ u ∈ L, ℓ u = 1) ∧
      (∃ U V : Set F, IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ IsPLHomeomorphOn h U V) ∧
        (∀ᶠ z in 𝓝 y, (z ∈ N ↔ 0 ≤ ℓ (h z))) ∧
          ∀ᶠ z in 𝓝 y, (z ∈ doublePointSet f P ↔ h z ∈ L ∧ 0 ≤ ℓ (h z)) := by
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross, hfiber⟩ := hc
  obtain ⟨U, V, h, R, S, ℓ, hU, hV, hyU, hh, hhy, hRdim, hSdim, hIdim, hsup, hu, hlocal⟩ :=
    hcross
  refine ⟨h, R ⊓ S, ℓ, hIdim, hhy, hu, ⟨U, V, hU, hV, hyU, hh⟩, ?_, ?_⟩
  · filter_upwards [hlocal] with z hzloc using hzloc.1
  · filter_upwards [hfiber, hlocal] with z hz hzloc
    rw [mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hdisj
      hfA.bijOn.injOn hfB.bijOn.injOn hz, Submodule.mem_inf]
    constructor
    · rintro ⟨hzA, hzB⟩
      exact ⟨⟨(hzloc.2.1.mp hzA).1, (hzloc.2.2.mp hzB).1⟩, (hzloc.2.1.mp hzA).2⟩
    · rintro ⟨⟨hzR, hzS⟩, hzℓ⟩
      exact ⟨hzloc.2.1.mpr ⟨hzR, hzℓ⟩, hzloc.2.2.mpr ⟨hzS, hzℓ⟩⟩

end Germ

section Cell

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

theorem SingularTwoCell.isCompact_doublePointSet [T2Space M] (D : SingularTwoCell M)
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, Set.InjOn D U) :
    IsCompact (doublePointSet D D.domain) :=
  isCompact_doublePointSet_of_isLocallyInjective D.isPLBall_domain.isPolyhedron.isCompact
    D.continuousOn (Covering.isLocallyInjective_domRestrict_iff.mpr hloc)

theorem SingularTwoCell.nonempty_boundary_of_image_inter_boundary
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary) : BdM.Nonempty := by
  obtain ⟨x, hx⟩ := D.isPLSphere_frontier.nonempty
  have hrange : D x ∈ Set.range D.boundary := ⟨⟨x, hx⟩, rfl⟩
  rw [← himage] at hrange
  exact ⟨D x, hrange.2⟩

theorem SingularTwoCell.mem_interior_domain_of_image_inter_boundary
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary) {y : M} (hyBd : y ∉ BdM)
    {x : EuclideanSpace ℝ (Fin 2)} (hxdom : x ∈ D.domain) (hxy : D x = y) :
    x ∈ interior D.domain := by
  by_contra hxnot
  have hxfront : x ∈ frontier D.domain := (mem_frontier_iff_notMem_interior hxdom).mpr hxnot
  have hmemrange : D x ∈ Set.range D.boundary := ⟨⟨x, hxfront⟩, rfl⟩
  rw [← himage] at hmemrange
  exact hyBd (hxy ▸ hmemrange.2)

theorem SingularTwoCell.exists_twoSidedCrossing_of_notMem_boundary
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary)
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∉ BdM) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLTwoSidedDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source) (e y) := by
  obtain ⟨e, he, hye, hc⟩ := hcross y hy
  refine ⟨e, he, hye, ?_⟩
  rcases hc with ⟨hmem, -⟩ | ⟨-, hdouble⟩
  · exfalso
    obtain ⟨z, ⟨hzsrc, hzBd⟩, hze⟩ := hmem
    exact hyBd (e.injOn hzsrc hye hze ▸ hzBd)
  · have hEdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    refine hdouble.hasPLTwoSidedDoubleCrossingAt hEdim ?_
    rintro x ⟨⟨hxdom, hxsrc⟩, hxy⟩
    have hxy' : e (D x) = e y := hxy
    have hxDy : D x = y := e.injOn hxsrc hye hxy'
    have hxint : x ∈ interior D.domain :=
      SingularTwoCell.mem_interior_domain_of_image_inter_boundary himage hyBd hxdom hxDy
    have hdomnhds : D.domain ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxint
    have hcont : ContinuousAt D x := (D.continuousOn x hxdom).continuousAt hdomnhds
    have hpre : D ⁻¹' e.source ∈ 𝓝 x := hcont (e.open_source.mem_nhds hxsrc)
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hdomnhds hpre)

theorem SingularTwoCell.preimage_boundary_eq_frontier_of_crossing
    (hfiber : ∀ y, (D.domain ∩ D ⁻¹' {y}).encard ≤ 2)
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary)
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y)) :
    D.domain ∩ D ⁻¹' BdM = frontier D.domain := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    have hrange : D x ∈ Set.range D.boundary := by
      rw [← himage]
      exact ⟨⟨x, hx, rfl⟩, hxb⟩
    obtain ⟨z, hz⟩ := hrange
    have hzx : D (z : EuclideanSpace ℝ (Fin 2)) = D x := by simpa using hz
    by_cases hxz : x = (z : EuclideanSpace ℝ (Fin 2))
    · rw [hxz]
      exact z.2
    · have hdouble : D x ∈ doublePointSet D D.domain :=
        ⟨x, hx, (z : EuclideanSpace ℝ (Fin 2)),
          D.frontier_subset_domain z.2, hxz, rfl, hzx⟩
      obtain ⟨e, -, hye, hc⟩ := hcross (D x) hdouble
      rcases hc with ⟨-, N, hboundary⟩ | ⟨hnot, -⟩
      · exact hboundary.fiber_subset_frontier_of_comp_openPartialHomeomorph
          D.continuousOn hye (hfiber (D x)) ⟨hx, rfl⟩
      · exact absurd ⟨D x, ⟨hye, hxb⟩, rfl⟩ hnot
  · intro z hz
    have hrange : D z ∈ Set.range D.boundary := ⟨⟨z, hz⟩, rfl⟩
    rw [← himage] at hrange
    exact ⟨D.frontier_subset_domain hz, hrange.2⟩

theorem SingularTwoCell.exists_boundaryCrossing_of_mem_boundary
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∈ BdM) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      ∃ N : Set (EuclideanSpace ℝ (Fin 3)),
        HasPLBoundaryDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source) N (e y) := by
  obtain ⟨e, he, hye, hc⟩ := hcross y hy
  refine ⟨e, he, hye, ?_⟩
  rcases hc with ⟨-, N, hb⟩ | ⟨hnot, -⟩
  · exact ⟨N, hb⟩
  · exact (hnot ⟨y, ⟨hye, hyBd⟩, rfl⟩).elim

theorem SingularTwoCell.exists_chart_germ_doublePointSet
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary)
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
        Module.finrank ℝ L = 1 ∧ h (e y) = 0 ∧
          (∃ U V : Set (EuclideanSpace ℝ (Fin 3)),
            IsOpen U ∧ IsOpen V ∧ e y ∈ U ∧ IsPLHomeomorphOn h U V) ∧
            ((y ∉ BdM ∧ ∀ᶠ z in 𝓝 (e y),
                (z ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔ h z ∈ L)) ∨
              (y ∈ BdM ∧ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, (∃ u ∈ L, ℓ u = 1) ∧
                ∀ᶠ z in 𝓝 (e y),
                  (z ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔
                    h z ∈ L ∧ 0 ≤ ℓ (h z)))) := by
  by_cases hyBd : y ∈ BdM
  · obtain ⟨e, he, hye, N, hb⟩ :=
      SingularTwoCell.exists_boundaryCrossing_of_mem_boundary hcross hy hyBd
    obtain ⟨h, L, ℓ, hLdim, hh0, hu, hPL, -, hgerm⟩ :=
      hb.exists_eventually_mem_doublePointSet_iff_mem_halfLine
    have hset := doublePointSet_comp_openPartialHomeomorph
      (D : EuclideanSpace ℝ (Fin 2) → M) D.domain e
    refine ⟨e, he, hye, h, L, hLdim, hh0, hPL, Or.inr ⟨hyBd, ℓ, hu, ?_⟩⟩
    filter_upwards [hgerm] with z hz
    rw [← hset]
    exact hz
  · obtain ⟨e, he, hye, htwo⟩ :=
      SingularTwoCell.exists_twoSidedCrossing_of_notMem_boundary himage hcross hy hyBd
    obtain ⟨h, L, hLdim, hh0, hPL, hgerm⟩ :=
      htwo.exists_eventually_mem_doublePointSet_iff_mem_line
    have hset := doublePointSet_comp_openPartialHomeomorph
      (D : EuclideanSpace ℝ (Fin 2) → M) D.domain e
    refine ⟨e, he, hye, h, L, hLdim, hh0, hPL, Or.inl ⟨hyBd, ?_⟩⟩
    filter_upwards [hgerm] with z hz
    rw [← hset]
    exact hz

open Classical in
theorem SingularTwoCell.nonempty_normalSingularSetTriangulation_of_isNonsingular
    (D : SingularTwoCell M) (BdM : Set M) (hD : D.IsNonsingular) :
    Nonempty (NormalSingularSetTriangulation D BdM) := by
  have : Nonempty M := ⟨D (0 : EuclideanSpace ℝ (Fin 2))⟩
  have hdouble : doublePointSet D D.domain = ∅ :=
    (doublePointSet_eq_empty_iff_injOn D D.domain).mpr hD
  refine ⟨{
    carrier := (∅ : Set M)
    piece := ⟨0, PLPieceIn.empty (EuclideanSpace ℝ (Fin 0))⟩
    complex := (⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0)))
    finite_faces := ?_
    faces_subset := ?_
    isManifoldWithBoundary := ?_
    map_space := ?_
    map_boundary := ?_ }⟩
  · rw [Geometry.SimplicialComplex.faces_bot]
    exact Set.finite_empty
  · rw [Geometry.SimplicialComplex.faces_bot]
    exact Set.empty_subset _
  · intro v hv
    rw [Geometry.SimplicialComplex.faces_bot] at hv
    exact absurd hv (Set.notMem_empty _)
  · rw [hdouble]
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨x, hx, rfl⟩
    rw [space_bot] at hx
    exact hx
  · rw [hdouble, Set.empty_inter]
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨x, hx, rfl⟩
    have hxbot := boundaryComplex_space_subset 1 _ hx
    rw [space_bot] at hxbot
    exact hxbot

end Cell

theorem SingularTwoCell.isPolyhedron_image_doublePointSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ D : SingularTwoCell K.space,
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, Set.InjOn D U) →
        IsPolyhedron (Subtype.val '' doublePointSet D D.domain) := by
  let _ := combinatorialChartedSpace K hK
  intro D hloc
  have hval : IsPiecewiseAffineOn ((Subtype.val : K.space → E) ∘ D.toFun) D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn K hK D.domain D.toFun D.isPLOn
  have hlocval :
      IsLocallyInjective (D.domain.domRestrict ((Subtype.val : K.space → E) ∘ D.toFun)) := by
    refine Covering.isLocallyInjective_domRestrict_iff.mpr ?_
    intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    exact ⟨U, hU, fun a ha b hb hab => hinj ha hb (Subtype.ext hab)⟩
  have heq : Subtype.val '' doublePointSet D D.domain
      = doublePointSet ((Subtype.val : K.space → E) ∘ D.toFun) D.domain :=
    (doublePointSet_comp_of_injOn D.toFun Subtype.val D.domain
      Subtype.val_injective.injOn).symm
  rw [heq]
  exact hval.isPolyhedron_doublePointSet D.isPLBall_domain.isPolyhedron hlocval

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SingularSetOfCrossing.lean ======
