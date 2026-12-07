-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianSeam.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryLongitudeCut.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianProjection.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34LongitudeFoliation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34MeridianDiskNormalization
import Submission.DG.Topology.PiecewiseLinear.CylindricalMeridian
import Submission.DG.Topology.PiecewiseLinear.Section34ProperLongitudeArc
import Submission.DG.Topology.PiecewiseLinear.PLImage

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianSeam.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.slice_chart_rim_eq
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f D.space S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : (Fin 3 → ℝ) → F}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (f '' (D.space ×ˢ {t}))) :
    q '' stdSimplexBoundary 2 = f '' ((boundaryComplex 2 D).space ×ˢ {t}) := by
  obtain ⟨d, hd⟩ := hD
  have hdBd := hd.image_stdSimplexBoundary_eq_boundaryComplex D rfl
  let p : (Fin 3 → ℝ) → F := fun x => f (d x, t)
  have hp : IsPLHomeomorphOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (f '' (D.space ×ˢ {t})) :=
    hd.trans (hf.isPLHomeomorphOn_slice (isPolyhedron_space D) ht)
  obtain ⟨K, hKfin, hKspace⟩ := (IsPLBall.isPolyhedron ⟨q, hq⟩).exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hqp : q '' stdSimplexBoundary 2 = p '' stdSimplexBoundary 2 := by
    rw [hq.image_stdSimplexBoundary_eq_boundaryComplex K hKspace,
      hp.image_stdSimplexBoundary_eq_boundaryComplex K hKspace]
  rw [hqp, ← hdBd, prod_singleton, image_image, image_image]

open Classical in
theorem IsCylindricalDiagram.exists_rotation_with_prescribed_meridian
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S J : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {q : (Fin 3 → ℝ) → F}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (f '' (D.space ×ˢ {t})))
    (hqJ : q '' stdSimplexBoundary 2 = J) :
    ∃ g : E × ℝ → F, IsCylindricalDiagram g D.space S ∧
      (∀ x ∈ D.space, g (x, 0) = g (x, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' (D.space ×ˢ {0})) ∧
      g '' ((boundaryComplex 2 D).space ×ˢ {0}) = J ∧
      g '' (D.space ×ˢ {0}) = f '' (D.space ×ˢ {t}) := by
  obtain ⟨g, hg, hcap, -, -⟩ := hf.exists_seam_rotation hD.isPolyhedron hends ht
  have hzero : g '' (D.space ×ˢ ({0} : Set ℝ)) = f '' (D.space ×ˢ {t}) := by
    rw [prod_singleton, prod_singleton, image_image, image_image]
    apply image_congr
    intro x hx
    exact (hcap x hx).1
  have hqg := hzero.symm ▸ hq
  exact ⟨g, hg, fun x hx => (hcap x hx).1.trans (hcap x hx).2.symm, hqg,
    (hg.slice_chart_rim_eq D hD (by norm_num) hqg).symm.trans hqJ, hzero⟩

open Classical in
theorem IsCylindricalDiagram.exists_unique_basepoint_of_singleton_seam
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hdim : Module.finrank ℝ F = 3)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    {J L : Set F} {p : F} (hLB : L ⊆ (boundaryComplex 3 M).space)
    (hJ : f '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) = J)
    (htrace : L ∩ J = {p}) :
    L ∩ f '' (D.space ×ˢ ({0} : Set ℝ)) = {p} ∧
      ∃! x, x ∈ (boundaryComplex 2 D).space ∧ f (x, 0) = p := by
  have hfull := hf.meridian_trace_eq_rim_trace D M hD hM hdim hLB
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  refine ⟨hfull.trans ((congrArg (L ∩ ·) hJ).trans htrace), ?_⟩
  have hpJ : p ∈ J := (htrace.symm.subset rfl).2
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, heq⟩ := hJ.symm.subset hpJ
  have ht0 : t = 0 := ht
  subst t
  refine ⟨x, ⟨hx, heq⟩, ?_⟩
  intro y hy
  exact (hf.isPLHomeomorphOn_slice hD.isPolyhedron (by norm_num)).bijOn.injOn
    (boundaryComplex_space_subset 2 D hy.1) (boundaryComplex_space_subset 2 D hx)
    (hy.2.trans heq.symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianSeam.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryLongitudeCut.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_proper_boundary_longitude_cut
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hdim : Module.finrank ℝ F = 3)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1)) {J : Set F}
    (hJ : IsPLSphere 1 J) (hJB : J ⊆ (boundaryComplex 3 M).space)
    (hnon : ¬ (⟨inclusion (hJB.trans (boundaryComplex_space_subset 3 M)),
      continuous_inclusion _⟩ : C(J, M.space)).Nullhomotopic) {p : F}
    (htrace : J ∩ f '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) = {p}) :
    ∃ (a : E) (γ : ℝ → E × ℝ), a ∈ (boundaryComplex 2 D).space ∧ f (a, 0) = p ∧
      IsPLHomeomorphOn γ (Icc 0 1) ((D.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J) ∧
      γ 0 = (a, 0) ∧ γ 1 = (a, 1) ∧
      γ '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
      γ '' Ioo 0 1 = (D.space ×ˢ Ioo (0 : ℝ) 1) ∩ f ⁻¹' J ∧
      (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) = {(a, 0)} ∧
      (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) = {(a, 1)} ∧
      (f ∘ γ) '' Ioo 0 1 = J \ {p} := by
  have hDbd := boundaryComplex_space_subset 2 D
  have hfull : J ∩ f '' (D.space ×ˢ ({0} : Set ℝ)) = {p} :=
    (hf.meridian_trace_eq_rim_trace D M hD hM hdim hJB (by norm_num)).trans htrace
  have hside : (D.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J ⊆
      (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 := by
    rintro z ⟨hz, hzJ⟩
    have hJside : J ⊆ f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) := by
      rw [hf.image_side_eq_boundaryComplex D M hD hM hdim]
      exact hJB
    obtain ⟨w, hw, heq⟩ := hJside hzJ
    have hfst := ((hf.eq_iff_fst_eq_and_circle_eq hends ⟨hDbd hw.1, hw.2⟩ hz).mp heq).1
    exact ⟨hfst ▸ hw.1, hz.2⟩
  obtain ⟨a, γ, -, hap, hγ, hγ0, hγ1, hopen, hcap, hmap⟩ :=
    hf.exists_proper_cut_arc_of_singleton_seam hD hends hJ
      (hJB.trans (boundaryComplex_space_subset 3 M)) hfull hnon
  have hγside : γ '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 :=
    hγ.image_eq.subset.trans hside
  have hzero : (a, (0 : ℝ)) ∈ γ '' Icc 0 1 :=
    ⟨0, by norm_num, hγ0⟩
  have hone : (a, (1 : ℝ)) ∈ γ '' Icc 0 1 :=
    ⟨1, by norm_num, hγ1⟩
  have ha := (hγside hzero).1
  refine ⟨a, γ, ha, hap, hγ, hγ0, hγ1, hγside, hopen, ?_, ?_, hmap⟩
  · ext z
    constructor
    · rintro ⟨hz, hzbot⟩
      rcases hcap.subset ⟨hz, hDbd hzbot.1, Or.inl hzbot.2⟩ with h | h
      · exact h
      · exact (one_ne_zero ((congrArg Prod.snd h).symm.trans hzbot.2)).elim
    · rintro rfl
      exact ⟨hzero, ha, rfl⟩
  · ext z
    constructor
    · rintro ⟨hz, hztop⟩
      rcases hcap.subset ⟨hz, hDbd hztop.1, Or.inr hztop.2⟩ with h | h
      · exact (zero_ne_one ((congrArg Prod.snd h).symm.trans hztop.2)).elim
      · exact h
    · rintro rfl
      exact ⟨hone, ha, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryLongitudeCut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianProjection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.projection_of_singleton_product_fibers
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {P : Set E} {J : Set F} {Q : Set G} {K S : Set H} {g : E → H} {f : F × G → H}
    (hg : IsPLHomeomorphOn g P K) (hP : IsPolyhedron P)
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) S) (hKS : K ⊆ S)
    (hmark : ∀ q ∈ Q, ∃ z ∈ J, K ∩ f '' (J ×ˢ {q}) = {f (z, q)}) :
    IsPLHomeomorphOn (fun x => (Function.invFunOn f (J ×ˢ Q) (g x)).2) P Q ∧
      ∀ x ∈ P, g x ∈ f '' (J ×ˢ {(Function.invFunOn f (J ×ˢ Q) (g x)).2}) := by
  let v := Function.invFunOn f (J ×ˢ Q)
  let π : E → G := fun x => (v (g x)).2
  have hv (x : E) (hx : x ∈ P) : v (g x) ∈ J ×ˢ Q :=
    hf.symm.bijOn.mapsTo (hKS (hg.bijOn.mapsTo hx))
  have hfv (x : E) (hx : x ∈ P) : f (v (g x)) = g x :=
    hf.bijOn.invOn_invFunOn.2 (hKS (hg.bijOn.mapsTo hx))
  have hπQ : MapsTo π P Q := fun x hx => (hv x hx).2
  have hfiber (x : E) (hx : x ∈ P) : g x ∈ f '' (J ×ˢ {π x}) :=
    ⟨v (g x), ⟨(hv x hx).1, rfl⟩, hfv x hx⟩
  have hK : IsPolyhedron K := hg.image_eq ▸
    hP.image_of_isPiecewiseAffineOn hg.isPiecewiseAffineOn hg.bijOn.injOn
  have hvPL := (hg.trans (hf.symm.restrict hK hKS)).isPiecewiseAffineOn
  have hsnd : IsPiecewiseAffineOn (Prod.snd : F × G → G) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ F G).toAffineMap isOpen_univ
  have hπPL : IsPiecewiseAffineOn π P := by
    simpa only [π, v, Function.comp_def, preimage_univ, inter_univ] using hsnd.comp hvPL
  have hinj : InjOn π P := by
    intro x hx y hy hxy
    obtain ⟨z, -, hz⟩ := hmark (π x) (hπQ hx)
    have hxf : g x = f (z, π x) := hz.subset ⟨hg.bijOn.mapsTo hx, hfiber x hx⟩
    have hyf : g y = f (z, π x) :=
      hz.subset ⟨hg.bijOn.mapsTo hy, hxy.symm ▸ hfiber y hy⟩
    exact hg.bijOn.injOn hx hy (hxf.trans hyf.symm)
  have hsurj : SurjOn π P Q := by
    intro q hq
    obtain ⟨z, hz, htrace⟩ := hmark q hq
    have hzK : f (z, q) ∈ K := (htrace.symm.subset rfl).1
    obtain ⟨x, hx, hxeq⟩ := hg.bijOn.surjOn hzK
    refine ⟨x, hx, ?_⟩
    change (Function.invFunOn f (J ×ˢ Q) (g x)).2 = q
    rw [hxeq, hf.bijOn.invOn_invFunOn.1 ⟨hz, hq⟩]
  exact ⟨isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP hπPL ⟨hπQ, hinj, hsurj⟩,
    hfiber⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianProjection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34LongitudeFoliation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_full_proper_longitude_family
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hdim : Module.finrank ℝ F = 3)
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g D.space M.space)
    (hends : ∀ x ∈ D.space, g (x, 0) = g (x, 1))
    {J Q : Set F} {f : F × F → F}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (boundaryComplex 3 M).space)
    (hL : ∀ q ∈ Q, IsPLSphere 1 (f '' (J ×ˢ {q})))
    (hnon : ∀ q ∈ Q, ∀ hLC : f '' (J ×ˢ {q}) ⊆ M.space,
      ¬ (⟨inclusion hLC, continuous_inclusion hLC⟩ :
        C(f '' (J ×ˢ {q}), M.space)).Nullhomotopic)
    (hmark : ∀ q ∈ Q, ∃ z ∈ J,
      (g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ))) ∩
        (f '' (J ×ˢ {q})) = {f (z, q)}) :
    ∃ (π : E → F) (γ : (boundaryComplex 2 D).space → ℝ → E × ℝ),
      IsPLHomeomorphOn π (boundaryComplex 2 D).space Q ∧
      Pairwise (fun x y => Disjoint (γ x '' Icc 0 1) (γ y '' Icc 0 1)) ∧
      (⋃ x, γ x '' Icc 0 1) = (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ x, IsPLHomeomorphOn (γ x) (Icc 0 1)
          ((D.space ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' (f '' (J ×ˢ {π x}))) ∧
        γ x 0 = ((x : E), 0) ∧ γ x 1 = ((x : E), 1) ∧
        γ x '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) =
          {((x : E), 0)} ∧
        (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) =
          {((x : E), 1)} := by
  have hbd := boundaryComplex_space_subset 2 D
  have hbdPL := isPolyhedron_space (boundaryComplex 2 D)
  have hslice := hg.isPLHomeomorphOn_slice hD.isPolyhedron (by norm_num :
    (0 : ℝ) ∈ Icc 0 1)
  have hbase : IsPLHomeomorphOn (fun x => g (x, 0)) (boundaryComplex 2 D).space
      (g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ))) := by
    simpa only [prod_singleton, image_image] using hslice.restrict hbdPL hbd
  have hside := hg.image_side_eq_boundaryComplex D M hD hM hdim
  have hKB : g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) ⊆
      (boundaryComplex 3 M).space := by
    rw [← hside]
    exact image_mono (prod_mono_right (by norm_num))
  obtain ⟨hπ, hfiber⟩ := hbase.projection_of_singleton_product_fibers hbdPL hf hKB hmark
  let π : E → F := fun x => (Function.invFunOn f (J ×ˢ Q) (g (x, 0))).2
  have hπ' : IsPLHomeomorphOn π (boundaryComplex 2 D).space Q := hπ
  have hLB (q : F) (hq : q ∈ Q) : f '' (J ×ˢ {q}) ⊆
      (boundaryComplex 3 M).space :=
    (image_mono (prod_mono_right (singleton_subset_iff.mpr hq))).trans hf.image_eq.subset
  have hex (x : (boundaryComplex 2 D).space) :
      ∃ γ : ℝ → E × ℝ, IsPLHomeomorphOn γ (Icc 0 1)
          ((D.space ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' (f '' (J ×ˢ {π x}))) ∧
        γ 0 = ((x : E), 0) ∧ γ 1 = ((x : E), 1) ∧
        γ '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) =
          {((x : E), 0)} ∧
        (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) =
          {((x : E), 1)} := by
    have hxQ := hπ'.bijOn.mapsTo x.2
    obtain ⟨z, -, hz⟩ := hmark (π x) hxQ
    have heq : g (x, 0) = f (z, π x) :=
      hz.subset ⟨hbase.bijOn.mapsTo x.2, hfiber x x.2⟩
    have htrace : (f '' (J ×ˢ {π x})) ∩
        (g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ))) = {g (x, 0)} := by
      rw [inter_comm, hz, heq]
    obtain ⟨a, γ, ha, hap, hγ, hγ0, hγ1, hγside, -, hγbot, hγtop, -⟩ :=
      hg.exists_proper_boundary_longitude_cut D M hD hM hdim hends
        (hL (π x) hxQ) (hLB (π x) hxQ) (hnon (π x) hxQ _) htrace
    have hax : a = x := hslice.bijOn.injOn (hbd ha) (hbd x.2) hap
    exact ⟨γ, hγ, hax ▸ hγ0, hax ▸ hγ1, hγside, hax ▸ hγbot, hax ▸ hγtop⟩
  choose γ hγ hγ0 hγ1 hγside hγbot hγtop using hex
  refine ⟨π, γ, hπ', ?_, ?_, fun x =>
    ⟨hγ x, hγ0 x, hγ1 x, hγside x, hγbot x, hγtop x⟩⟩
  · intro x y hxy
    refine disjoint_left.mpr ?_
    intro w hwx hwy
    obtain ⟨v, hv, hvw⟩ := ((hγ x).image_eq.subset hwx).2
    obtain ⟨v', hv', hvw'⟩ := ((hγ y).image_eq.subset hwy).2
    have hvQ := hv.2.symm ▸ hπ'.bijOn.mapsTo x.2
    have hvQ' := hv'.2.symm ▸ hπ'.bijOn.mapsTo y.2
    have heq := hf.bijOn.injOn ⟨hv.1, hvQ⟩ ⟨hv'.1, hvQ'⟩ (hvw.trans hvw'.symm)
    exact hxy (Subtype.ext (hπ'.bijOn.injOn x.2 y.2
      (hv.2.symm.trans ((congrArg Prod.snd heq).trans hv'.2))))
  · apply Subset.antisymm
    · exact iUnion_subset fun x => hγside x
    · intro w hw
      have hgw : g w ∈ (boundaryComplex 3 M).space := hside ▸ mem_image_of_mem g hw
      obtain ⟨v, hv, hvw⟩ := hf.bijOn.surjOn hgw
      obtain ⟨x, hx, hxv⟩ := hπ'.bijOn.surjOn hv.2
      apply mem_iUnion.mpr
      refine ⟨⟨x, hx⟩, (hγ ⟨x, hx⟩).image_eq.symm.subset ?_⟩
      exact ⟨⟨hbd hw.1, hw.2⟩, ⟨v, ⟨hv.1, hxv.symm⟩, hvw⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34LongitudeFoliation.lean ======
