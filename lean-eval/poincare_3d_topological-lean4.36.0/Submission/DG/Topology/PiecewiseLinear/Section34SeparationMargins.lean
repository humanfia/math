-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexScales.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34LensIsolation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34LensImages.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSeparationScales.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeparationMargins.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdgeFinite
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteSplittingDisks
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexScales.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}

theorem exists_section34_vertex_scales_with_sum_margins
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (cap : Section34VertexIndex 𝒦 𝒦' → ℝ) (hcap : ∀ w, 0 < cap w)
    (margin : Section34EdgeIndex 𝒦 𝒦' → ℝ) (hmargin : ∀ e, 0 < margin e) :
    ∃ ε : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < ε w) ∧ (∀ w, ε w < cap w) ∧
      ∀ e, ε (ends e).1 + ε (ends e).2 < margin e := by
  classical
  have hw (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ r : ℝ, 0 < r ∧ r < cap w ∧
        ∀ e, w = (ends e).1 ∨ w = (ends e).2 → r < margin e / 2 := by
    let I := {e : Section34EdgeIndex 𝒦 𝒦' // w = (ends e).1 ∨ w = (ends e).2}
    let : Finite I := section34_incident_edges_finite hends w
    let d : Option I → ℝ := fun i => i.elim (cap w) (fun e => margin e.1 / 2)
    have hd : ∀ i, 0 < d i := by
      intro i
      cases i with
      | none => exact hcap w
      | some e => exact half_pos (hmargin e.1)
    obtain ⟨i, hi⟩ := Finite.exists_min d
    refine ⟨d i / 2, half_pos (hd i), ?_, ?_⟩
    · exact (half_lt_self (hd i)).trans_le (hi none)
    · intro e he
      exact (half_lt_self (hd i)).trans_le (hi (some ⟨e, he⟩))
  choose ε hε hcapε hmarginε using hw
  refine ⟨ε, hε, hcapε, ?_⟩
  intro e
  have ha := hmarginε (ends e).1 e (Or.inl rfl)
  have hb := hmarginε (ends e).2 e (Or.inr rfl)
  linarith

variable {M₂ : Type u} [MetricSpace M₂]
  {h : M₁ → M₂} {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε δ : Section34VertexIndex 𝒦 𝒦' → ℝ}

theorem section34CellThickening_mono (hδε : ∀ w, δ w ≤ ε w)
    (w : Section34VertexIndex 𝒦 𝒦') :
    section34CellThickening h Cp δ w ⊆ section34CellThickening h Cp ε w := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_ball (hδε w) hxy⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]

theorem Section34VertexPreparation.mono
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hδ : ∀ w, 0 < δ w) (hδε : ∀ w, δ w ≤ ε w) :
    Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ δ := by
  rcases hprep with
    ⟨_, hcc, hsub, hchart, hcp, hmark, hQ, hlf, hends, hcircle, hreg, htorus,
      hincident, hdisj, haa, hbb, htb, hbs, hbc, hcirclebc, hab, hcomp, hgen,
      hball, hballSum, hccDist, hcpDist, hbbDist, haaDist, hbbDist', habDist,
      hbccDist, hbcsDist, hgraphDist, hmarkDist, hforeignDist, hdisjDist, hsnDist,
      hcore, hcover, hstable, hcoreDist, hvertexDist, hnonadj, hoverlap⟩
  have hsum (v w : Section34VertexIndex 𝒦 𝒦') : δ v + δ w ≤ ε v + ε w :=
    add_le_add (hδε v) (hδε w)
  refine ⟨hδ, hcc, hsub, hchart, hcp, hmark, hQ, hlf, hends, hcircle, hreg, htorus,
    hincident, hdisj, haa, hbb, htb, hbs, hbc, hcirclebc, hab, hcomp, hgen,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hcore, hcover, ?_, ?_, ?_, hnonadj, ?_⟩
  · intro w x hx
    exact (Metric.ball_subset_ball (hδε w)).trans (hball w x hx)
  · intro e x hx
    exact (Metric.ball_subset_ball (hsum _ _)).trans (hballSum e x hx)
  · intro w x hx y hy
    exact (hδε w).trans_lt (hccDist w x hx y hy)
  · intro w x hx y hy
    exact (hδε w).trans_lt (hcpDist w x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbbDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (haaDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbbDist' e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (habDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbccDist e x hx y hy)
  · intro e x hx y hy
    exact (hsum _ _).trans_lt (hbcsDist e x hx y hy)
  · intro e w hw x hx y hy
    exact (hδε w).trans_lt (hgraphDist e w hw x hx y hy)
  · intro e w x hx y hy
    exact (hsum _ _).trans_lt (hmarkDist e w x hx y hy)
  · intro e w hwa hwb x hx y hy
    exact (hsum _ _).trans_lt (hforeignDist e w hwa hwb x hx y hy)
  · intro w w' hd x hx y hy
    exact (hsum _ _).trans_lt (hdisjDist w w' hd x hx y hy)
  · intro e d hed x hx y hy
    exact (hsum _ _).trans_lt (hsnDist e d hed x hx y hy)
  · intro w F hF hdist
    exact hstable w F hF (fun z hz => (hdist z hz).trans_le (hδε w))
  · intro e w x hx y hy
    exact (hsum _ _).trans_lt (hcoreDist e w x hx y hy)
  · intro w w' hww' x hx y hy
    exact (hδε w').trans_lt (hvertexDist w w' hww' x hx y hy)
  · intro e d hed
    exact (hoverlap e d hed).mono
      (inter_subset_inter (section34CellThickening_mono hδε _)
        (section34CellThickening_mono hδε _))
      (inter_subset_inter (section34CellThickening_mono hδε _)
        (section34CellThickening_mono hδε _))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexScales.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34LensIsolation.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_pos_cthickening_inter_cthickening_subset {X : Type*}
    [PseudoEMetricSpace X] {A B O : Set X} (hA : IsCompact A) (hB : IsClosed B)
    (hO : IsOpen O) (hAB : A ∩ B ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ A ∩ cthickening δ B ⊆ O := by
  have hd : Disjoint (A \ O) B := by
    rw [Set.disjoint_left]
    exact fun x hxA hxB => hxA.2 (hAB ⟨hxA.1, hxB⟩)
  obtain ⟨r, hr, hdr⟩ := hd.exists_cthickenings (hA.diff hO) hB
  have hAO : A ⊆ O ∪ (cthickening r B)ᶜ := by
    intro x hxA
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr (Set.disjoint_left.mp hdr
        (self_subset_cthickening (A \ O) ⟨hxA, hxO⟩))
  obtain ⟨s, hs, hAs⟩ := hA.exists_cthickening_subset_open
    (hO.union isClosed_cthickening.isOpen_compl) hAO
  refine ⟨min s r, lt_min hs hr, ?_⟩
  intro x hx
  rcases hAs (cthickening_mono (min_le_left s r) A hx.1) with hxO | hxB
  · exact hxO
  · exact (hxB (cthickening_mono (min_le_right s r) B hx.2)).elim

theorem exists_locallyFinite_disjoint_cthickening_intersections {X V E : Type*} [MetricSpace X]
    (A : V → Set X) (ends : E → V × V) (hA : ∀ v, IsCompact (A v))
    {Ω : Set X} (hΩ : IsOpen Ω) (hAΩ : ∀ v, A v ⊆ Ω)
    (hlf : LocallyFinite fun e =>
      (Subtype.val : Ω → X) ⁻¹' (A (ends e).1 ∩ A (ends e).2))
    (hdisj : ∀ e d, e ≠ d →
      Disjoint (A (ends e).1 ∩ A (ends e).2) (A (ends d).1 ∩ A (ends d).2)) :
    ∃ (O : E → Set X) (δ : E → ℝ),
      (∀ e, IsOpen (O e)) ∧
      LocallyFinite (fun e => (Subtype.val : Ω → X) ⁻¹' O e) ∧
      (∀ e, A (ends e).1 ∩ A (ends e).2 ⊆ O e) ∧
      (∀ e, O e ⊆ Ω) ∧
      (∀ e d, e ≠ d → Disjoint (O e) (O d)) ∧
      (∀ e, 0 < δ e) ∧
      ∀ e, cthickening (δ e) (A (ends e).1) ∩
        cthickening (δ e) (A (ends e).2) ⊆ O e := by
  let L : E → Set Ω := fun e =>
    (Subtype.val : Ω → X) ⁻¹' (A (ends e).1 ∩ A (ends e).2)
  have hcl : ∀ e, IsClosed (L e) := fun e =>
    ((hA (ends e).1).isClosed.inter (hA (ends e).2).isClosed).preimage
      continuous_subtype_val
  have hLd : Pairwise (fun e d => Disjoint (L e) (L d)) := fun e d hed =>
    (hdisj e d hed).preimage Subtype.val
  obtain ⟨V, hVo, hLV, -, hVlf, hVd⟩ :=
    DifferentialGeometry.Topology.exists_locallyFinite_pairwise_disjoint_open_supersets
      L hcl hlf hLd isOpen_univ (fun _ => subset_univ _)
  let O : E → Set X := fun e => Subtype.val '' V e
  have hOo : ∀ e, IsOpen (O e) := fun e => hΩ.isOpenMap_subtype_val _ (hVo e)
  have hAO : ∀ e, A (ends e).1 ∩ A (ends e).2 ⊆ O e := by
    intro e x hx
    exact ⟨⟨x, hAΩ (ends e).1 hx.1⟩, hLV e hx, rfl⟩
  have hOlf : LocallyFinite fun e => (Subtype.val : Ω → X) ⁻¹' O e := by
    simpa only [O, preimage_image_eq _ Subtype.val_injective] using hVlf
  have hOd : ∀ e d, e ≠ d → Disjoint (O e) (O d) := fun e d hed =>
    (Set.disjoint_image_iff Subtype.val_injective).mpr (hVd hed)
  choose δ hδ hδO using fun e => exists_pos_cthickening_inter_cthickening_subset
    (hA (ends e).1) (hA (ends e).2).isClosed (hOo e) (hAO e)
  refine ⟨O, δ, hOo, hOlf, hAO, ?_, hOd, hδ, hδO⟩
  rintro e x ⟨y, -, rfl⟩
  exact y.property

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {M₂ : Type u} [MetricSpace M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

theorem exists_section34_vertex_scales_with_isolated_overlaps
    (h : M₁ → M₂) (Cp : Section34VertexIndex 𝒦 𝒦' → Set M₁)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hA : ∀ w, IsCompact (h '' Cp w)) {Ω : Set M₂} (hΩ : IsOpen Ω)
    (hAΩ : ∀ w, h '' Cp w ⊆ Ω)
    (hlf : LocallyFinite fun e => (Subtype.val : Ω → M₂) ⁻¹'
      ((h '' Cp (ends e).1) ∩ (h '' Cp (ends e).2)))
    (hdisj : ∀ e d, e ≠ d →
      Disjoint ((h '' Cp (ends e).1) ∩ (h '' Cp (ends e).2))
        ((h '' Cp (ends d).1) ∩ (h '' Cp (ends d).2)))
    (cap : Section34VertexIndex 𝒦 𝒦' → ℝ) (hcap : ∀ w, 0 < cap w)
    (margin : Section34EdgeIndex 𝒦 𝒦' → ℝ) (hmargin : ∀ e, 0 < margin e) :
    ∃ ε : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < ε w) ∧ (∀ w, ε w < cap w) ∧
      (∀ e, ε (ends e).1 + ε (ends e).2 < margin e) ∧
      ∀ e d, e ≠ d →
        Disjoint (section34CellThickening h Cp ε (ends e).1 ∩
          section34CellThickening h Cp ε (ends e).2)
        (section34CellThickening h Cp ε (ends d).1 ∩
          section34CellThickening h Cp ε (ends d).2) := by
  obtain ⟨O, δ, -, -, -, -, hOd, hδ, hδO⟩ :=
    exists_locallyFinite_disjoint_cthickening_intersections
      (fun w => h '' Cp w) ends hA hΩ hAΩ hlf hdisj
  obtain ⟨ε, hε, hεcap, hεsum⟩ := exists_section34_vertex_scales_with_sum_margins
    hends cap hcap (fun e => min (margin e) (δ e))
    (fun e => lt_min (hmargin e) (hδ e))
  have hthick (w : Section34VertexIndex 𝒦 𝒦') (r : ℝ) (hr : ε w ≤ r) :
      section34CellThickening h Cp ε w ⊆ cthickening r (h '' Cp w) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    exact thickening_subset_cthickening r _
      (thickening_mono hr _ (ball_subset_thickening (mem_image_of_mem h hx) _ hxy))
  have hinside (e : Section34EdgeIndex 𝒦 𝒦') :
      section34CellThickening h Cp ε (ends e).1 ∩
        section34CellThickening h Cp ε (ends e).2 ⊆ O e := by
    have hsum : ε (ends e).1 + ε (ends e).2 < δ e :=
      (hεsum e).trans_le (min_le_right _ _)
    apply (inter_subset_inter (hthick (ends e).1 (δ e) ?_)
      (hthick (ends e).2 (δ e) ?_)).trans (hδO e)
    · exact le_of_lt ((lt_add_of_pos_right _ (hε (ends e).2)).trans hsum)
    · exact le_of_lt ((lt_add_of_pos_left _ (hε (ends e).1)).trans hsum)
  exact ⟨ε, hε, hεcap, fun e => (hεsum e).trans_le (min_le_left _ _),
    fun e d hed => (hOd e d hed).mono (hinside e) (hinside d)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34LensIsolation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34LensImages.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem locallyFinite_image_of_embedding {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {h : X → Y}
    (hh : IsEmbedding (U.domRestrict h)) {A : ι → Set X} (hAU : ∀ i, A i ⊆ U)
    (hlf : LocallyFinite fun i => {x : U | (x : X) ∈ A i}) :
    LocallyFinite fun i => {y : h '' U | (y : Y) ∈ h '' A i} := by
  let f : U → h '' U := fun x => ⟨h x, x, x.2, rfl⟩
  have hf : IsEmbedding f := hh.codRestrict (h '' U) fun x => ⟨x, x.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let H := hf.toHomeomorphOfSurjective hsurj
  have heq : (fun i => {y : h '' U | (y : Y) ∈ h '' A i}) =
      fun i => H.symm ⁻¹' {x : U | (x : X) ∈ A i} := by
    funext i
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hfx : H ⟨x, hAU i hx⟩ = y := Subtype.ext hxy
      have hxinv : H.symm y = ⟨x, hAU i hx⟩ := (H.symm_apply_eq).mpr hfx.symm
      change (H.symm y : X) ∈ A i
      rw [hxinv]
      exact hx
    · intro hy
      refine ⟨H.symm y, hy, ?_⟩
      exact congrArg Subtype.val (H.apply_symm_apply y)
  rw [heq]
  exact hlf.preimage_continuous H.symm.continuous

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Cp : Section34VertexIndex 𝒦 𝒦' → Set M₁}

theorem section34_lens_images [TopologicalSpace M₂] (hh : IsEmbedding (U.domRestrict h))
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hcompact : ∀ w, IsCompact (Cp w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hlf : LocallyFinite fun w => {x : U | (x : M₁) ∈ Cp w})
    (hdisj : ∀ e d, e ≠ d →
      Disjoint (Cp (ends e).1 ∩ Cp (ends e).2) (Cp (ends d).1 ∩ Cp (ends d).2)) :
    (∀ w, IsCompact (h '' Cp w)) ∧ (∀ w, h '' Cp w ⊆ h '' U) ∧
      (LocallyFinite fun e => (Subtype.val : h '' U → M₂) ⁻¹'
        ((h '' Cp (ends e).1) ∩ (h '' Cp (ends e).2))) ∧
      ∀ e d, e ≠ d → Disjoint
        ((h '' Cp (ends e).1) ∩ (h '' Cp (ends e).2))
        ((h '' Cp (ends d).1) ∩ (h '' Cp (ends d).2)) := by
  have hcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have htarget := locallyFinite_image_of_embedding hh hCpU hlf
  have hfib : ∀ w, {e | (ends e).1 = w}.Finite := by
    intro w
    have hfin : {e | w = (ends e).1 ∨ w = (ends e).2}.Finite :=
      finite_coe_iff.mp (section34_incident_edges_finite hends w)
    exact hfin.subset fun e he => Or.inl he.symm
  have heq : ∀ e, h '' (Cp (ends e).1 ∩ Cp (ends e).2) =
      (h '' Cp (ends e).1) ∩ (h '' Cp (ends e).2) := fun e =>
    hinj.image_inter (hCpU (ends e).1) (hCpU (ends e).2)
  refine ⟨fun w => (hcompact w).image_of_continuousOn (hcont.mono (hCpU w)),
    fun w => image_mono (hCpU w), ?_, ?_⟩
  · exact locallyFinite_subtype_of_subset_of_finite_fibers
      (fun e => (h '' Cp (ends e).1) ∩ (h '' Cp (ends e).2)) (fun w => h '' Cp w)
      (fun e => (ends e).1) (fun e => inter_subset_left) hfib htarget
  · intro e d hed
    rw [← heq e, ← heq d]
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxz : x = z := hinj (hCpU (ends e).1 hx.1) (hCpU (ends d).1 hz.1)
      (hxy.trans hzy.symm)
    exact Set.disjoint_left.mp (hdisj e d hed) hx (hxz.symm ▸ hz)

theorem exists_section34_overlap_isolation_scales [MetricSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hcompact : ∀ w, IsCompact (Cp w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hlf : LocallyFinite fun w => {x : U | (x : M₁) ∈ Cp w})
    (hdisj : ∀ e d, e ≠ d →
      Disjoint (Cp (ends e).1 ∩ Cp (ends e).2) (Cp (ends d).1 ∩ Cp (ends d).2))
    (cap : Section34VertexIndex 𝒦 𝒦' → ℝ) (hcap : ∀ w, 0 < cap w) :
    ∃ ε : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < ε w) ∧ (∀ w, ε w < cap w) ∧
      ∀ e d, e ≠ d →
        Disjoint (section34CellThickening h Cp ε (ends e).1 ∩
          section34CellThickening h Cp ε (ends e).2)
        (section34CellThickening h Cp ε (ends d).1 ∩
          section34CellThickening h Cp ε (ends d).2) := by
  obtain ⟨hA, hAU, hAlf, hAd⟩ := section34_lens_images hh hends hcompact hCpU hlf hdisj
  have hcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hΩ : IsOpen (h '' U) :=
    isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) hU hcont hinj
  obtain ⟨ε, hε, hεcap, -, hεdisj⟩ :=
    exists_section34_vertex_scales_with_isolated_overlaps h Cp ends hends hA hΩ hAU hAlf hAd
      cap hcap (fun _ => 1) (fun _ => zero_lt_one)
  exact ⟨ε, hε, hεcap, hεdisj⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34LensImages.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSeparationScales.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_separation_scales_of_locallyFinite {X ι : Type*} [MetricSpace X]
    {A : ι → Set X} (hA : ∀ i, IsCompact (A i)) (hlf : LocallyFinite A)
    {cap : ι → ℝ} (hcap : ∀ i, 0 < cap i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i j, Disjoint (A i) (A j) → ∀ x ∈ A i, ∀ y ∈ A j,
        ε i + ε j < dist x y := by
  classical
  let F : ι → Set X := fun i => ⋃ j : {j // Disjoint (A i) (A j)}, A j
  have hFc : ∀ i, IsClosed (F i) := fun i =>
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hA j).isClosed
  have hAF : ∀ i, Disjoint (A i) (F i) := by
    intro i
    refine Set.disjoint_left.mpr ?_
    intro x hx hxF
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxF
    exact Set.disjoint_left.mp j.2 hx hj
  have hsep : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A i, ∀ y ∈ F i, r < dist x y := by
    intro i
    obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist (hA i) (hFc i) (hAF i)
    refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
    have hd := hdist x hx y hy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hd
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp hd
  choose r hr hdist using hsep
  refine ⟨fun i => min (cap i / 2) (r i / 3), fun i =>
    lt_min (by linarith [hcap i]) (by linarith [hr i]), fun i => ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith [hcap i])
  · intro i j hij x hx y hy
    have hxy := hdist i x hx y (mem_iUnion.mpr ⟨⟨j, hij⟩, hy⟩)
    have hyx := hdist j y hy x (mem_iUnion.mpr ⟨⟨i, hij.symm⟩, hx⟩)
    rw [dist_comm y x] at hyx
    have hi := min_le_right (cap i / 2) (r i / 3)
    have hj := min_le_right (cap j / 2) (r j / 3)
    linarith [hr i]

theorem exists_separation_scales_of_locallyFinite_on {X ι : Type*} [MetricSpace X]
    {Ω : Set X} {A : ι → Set X} (hA : ∀ i, IsCompact (A i))
    (hAΩ : ∀ i, A i ⊆ Ω)
    (hlf : LocallyFinite fun i => (Subtype.val : Ω → X) ⁻¹' A i)
    {cap : ι → ℝ} (hcap : ∀ i, 0 < cap i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i j, Disjoint (A i) (A j) → ∀ x ∈ A i, ∀ y ∈ A j,
        ε i + ε j < dist x y := by
  have hcompact : ∀ i, IsCompact ((Subtype.val : Ω → X) ⁻¹' A i) := by
    intro i
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (hA i)
      (by simpa only [Subtype.range_coe] using hAΩ i)
  obtain ⟨ε, hε, hεcap, hsep⟩ := exists_separation_scales_of_locallyFinite hcompact hlf hcap
  refine ⟨ε, hε, hεcap, ?_⟩
  intro i j hij x hx y hy
  exact hsep i j (hij.preimage Subtype.val) ⟨x, hAΩ i hx⟩ hx ⟨y, hAΩ j hy⟩ hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSeparationScales.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeparationMargins.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Cp CpBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_section34_separation_margins
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hcp : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hCpLF : LocallyFinite fun w => {x : U | (x : M₁) ∈ Cp w})
    (hSn : ∀ e, IsCompact (Sn e)) (hSnU : ∀ e, Sn e ⊆ U)
    (hSnLF : LocallyFinite fun e => {x : U | (x : M₁) ∈ Sn e})
    (hcore : ∀ w, IsCompact (Kcore w) ∧ simplexBody 𝒦' w.1 ⊆ Kcore w ∧
      Kcore w ⊆ Cp w \ CpBd w)
    (hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, Kcore w)
    (hSnK : ∀ e w, Disjoint (Sn e) (Kcore w))
    (hSnBd : ∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint (Sn e) (CpBd w))
    (hSnSn : ∀ e d, e ≠ d → Disjoint (Sn e) (Sn d))
    (hforeign : ∀ w w', w ≠ w' → Disjoint (Cp w') (simplexBody 𝒦' w.1))
    (cap : Section34VertexIndex 𝒦 𝒦' → ℝ) (hcap : ∀ w, 0 < cap w)
    (margin : Section34EdgeIndex 𝒦 𝒦' → ℝ) (hmargin : ∀ e, 0 < margin e) :
    ∃ ε : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < ε w) ∧ (∀ w, ε w < cap w) ∧
      (∀ e, ε (ends e).1 + ε (ends e).2 < margin e) ∧
      (∀ e w, w = (ends e).1 ∨ w = (ends e).2 → ∀ x ∈ Sn e,
        ∀ y ∈ graphSkeletonSpace 𝒦, ε w < dist (h x) (h y)) ∧
      (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ simplexBody 𝒦' w.1,
        ε (ends e).1 + ε w < dist (h x) (h y)) ∧
      (∀ e w, w ≠ (ends e).1 → w ≠ (ends e).2 → ∀ x ∈ Sn e, ∀ y ∈ CpBd w,
        ε (ends e).1 + ε w < dist (h x) (h y)) ∧
      (∀ w w', Disjoint (Cp w) (Cp w') → ∀ x ∈ Cp w, ∀ y ∈ Cp w',
        ε w + ε w' < dist (h x) (h y)) ∧
      (∀ e d, e ≠ d → ∀ x ∈ Sn e, ∀ y ∈ Sn d,
        ε (ends e).1 + ε (ends d).1 < dist (h x) (h y)) ∧
      (∀ e w, ∀ x ∈ Sn e, ∀ y ∈ Kcore w,
        ε (ends e).1 + ε w < dist (h x) (h y)) ∧
      ∀ w w', w ≠ w' → ∀ x ∈ Cp w', ∀ y ∈ simplexBody 𝒦' w.1,
        ε w' < dist (h x) (h y) := by
  let P (w : Section34VertexIndex 𝒦 𝒦') := simplexBody 𝒦' w.1
  let J := Section34VertexIndex 𝒦 𝒦' ⊕ Section34VertexIndex 𝒦 𝒦' ⊕
    Section34VertexIndex 𝒦 𝒦' ⊕ Section34VertexIndex 𝒦 𝒦' ⊕ Section34EdgeIndex 𝒦 𝒦'
  let F : J → Set M₁ := Sum.elim Cp (Sum.elim CpBd (Sum.elim Kcore (Sum.elim P Sn)))
  let iCp (w : Section34VertexIndex 𝒦 𝒦') : J := .inl w
  let iBd (w : Section34VertexIndex 𝒦 𝒦') : J := .inr (.inl w)
  let iK (w : Section34VertexIndex 𝒦 𝒦') : J := .inr (.inr (.inl w))
  let iP (w : Section34VertexIndex 𝒦 𝒦') : J := .inr (.inr (.inr (.inl w)))
  let iSn (e : Section34EdgeIndex 𝒦 𝒦') : J := .inr (.inr (.inr (.inr e)))
  have hBdCp (w : Section34VertexIndex 𝒦 𝒦') : CpBd w ⊆ Cp w := (hcp w).boundary_subset
  have hKCp (w : Section34VertexIndex 𝒦 𝒦') : Kcore w ⊆ Cp w :=
    (hcore w).2.2.trans sdiff_subset
  have hPCp (w : Section34VertexIndex 𝒦 𝒦') : P w ⊆ Cp w :=
    (hcore w).2.1.trans (hKCp w)
  have hFC : ∀ i, IsCompact (F i) := by
    rintro (w | w | w | w | e)
    · exact (hcp w).isCompact
    · change IsCompact (CpBd w)
      rw [(hcp w).boundary_eq_frontier]
      exact (hcp w).isCompact.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans (hcp w).isCompact.isClosed.closure_subset)
    · exact (hcore w).1
    · exact (w.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (𝒦'.continuousOn.mono (𝒦'.complex.convexHull_subset_space w.2.1))
    · exact hSn e
  have hFU : ∀ i, F i ⊆ U := by
    rintro (w | w | w | w | e)
    · exact hCpU w
    · exact (hBdCp w).trans (hCpU w)
    · exact (hKCp w).trans (hCpU w)
    · exact (hPCp w).trans (hCpU w)
    · exact hSnU e
  have hFLF : LocallyFinite fun i => {x : U | (x : M₁) ∈ F i} := by
    convert hCpLF.sumElim
      ((hCpLF.subset (g := fun w => {x : U | (x : M₁) ∈ CpBd w}) fun w _ hx => hBdCp w hx).sumElim
      ((hCpLF.subset (g := fun w => {x : U | (x : M₁) ∈ Kcore w}) fun w _ hx => hKCp w hx).sumElim
        ((hCpLF.subset (g := fun w => {x : U | (x : M₁) ∈ P w}) fun w _ hx => hPCp w hx).sumElim
          hSnLF))) using 1
    funext i
    rcases i with (w | w | w | w | e) <;> rfl
  have hcont : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hImgLF := locallyFinite_image_of_embedding hh hFU hFLF
  obtain ⟨r, hr, -, hsep⟩ := exists_separation_scales_of_locallyFinite_on
    (fun i => (hFC i).image_of_continuousOn (hcont.mono (hFU i)))
    (fun i => image_mono (hFU i)) hImgLF (fun _ => zero_lt_one)
  have hdist (i j : J) (hd : Disjoint (F i) (F j)) {x y : M₁}
      (hx : x ∈ F i) (hy : y ∈ F j) : r i + r j < dist (h x) (h y) := by
    apply hsep i j ?_ (h x) (mem_image_of_mem h hx) (h y) (mem_image_of_mem h hy)
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
    have hab : a = b := hinj (hFU i ha) (hFU j hb) (haz.trans hbz.symm)
    exact Set.disjoint_left.mp hd ha (hab.symm ▸ hb)
  let c (w : Section34VertexIndex 𝒦 𝒦') :=
    min (cap w) (min (r (iCp w)) (min (r (iBd w)) (min (r (iK w)) (r (iP w)))))
  have hc : ∀ w, 0 < c w := fun w =>
    lt_min (hcap w) (lt_min (hr _) (lt_min (hr _) (lt_min (hr _) (hr _))))
  obtain ⟨ε, hε, hεc, hsum⟩ := exists_section34_vertex_scales_with_sum_margins hends c hc
    (fun e => min (margin e) (r (iSn e))) (fun e => lt_min (hmargin e) (hr _))
  have hεcap (w) : ε w < cap w := (hεc w).trans_le (min_le_left _ _)
  have hεCp (w) : ε w ≤ r (iCp w) :=
    (hεc w).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεBd (w) : ε w ≤ r (iBd w) :=
    (hεc w).le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hεK (w) : ε w ≤ r (iK w) :=
    (hεc w).le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεP (w) : ε w ≤ r (iP w) :=
    (hεc w).le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hεSn (e w) (hw : w = (ends e).1 ∨ w = (ends e).2) : ε w ≤ r (iSn e) := by
    have he := (hsum e).trans_le (min_le_right _ _)
    rcases hw with rfl | rfl
    · linarith [hε (ends e).2]
    · linarith [hε (ends e).1]
  refine ⟨ε, hε, hεcap, fun e => (hsum e).trans_le (min_le_left _ _),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e w hw x hx y hy
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover hy)
    have hd := hdist (iSn e) (iK v) (hSnK e v) hx hv
    linarith [hεSn e w hw, hr (iK v)]
  · intro e w x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεP w)).trans_lt
      (hdist (iSn e) (iP w) ((hSnK e w).mono_right (hcore w).2.1) hx hy)
  · intro e w hwa hwb x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεBd w)).trans_lt
      (hdist (iSn e) (iBd w) (hSnBd e w hwa hwb) hx hy)
  · intro w w' hd x hx y hy
    exact (add_le_add (hεCp w) (hεCp w')).trans_lt (hdist (iCp w) (iCp w') hd hx hy)
  · intro e d hed x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεSn d _ (Or.inl rfl))).trans_lt
      (hdist (iSn e) (iSn d) (hSnSn e d hed) hx hy)
  · intro e w x hx y hy
    exact (add_le_add (hεSn e _ (Or.inl rfl)) (hεK w)).trans_lt
      (hdist (iSn e) (iK w) (hSnK e w) hx hy)
  · intro w w' hww x hx y hy
    have hd := hdist (iCp w') (iP w) (hforeign w w' hww) hx hy
    linarith [hεCp w', hr (iP w)]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeparationMargins.lean ======
