-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionGerm.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamBicollarExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionShortening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34SeamAnnulusExtensionComplement
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularCollarExtensionSupport
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.AnnulusBoundary
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_complement_of_rim_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ (z, c) = z)
    (hWA : W ⊆ A) (hWtop : Disjoint W (φ '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    ∃ η : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (closure (A \ W)) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {0}) =
        ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {d}) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {1}) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      closure (A \ W) ∩ W = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {d}) ∧
      W ∪ closure (A \ W) = A := by
  let V := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let B₀ := stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}
  let B₁ := stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}
  let τ := Function.invFunOn φ V
  let W₀ := τ '' W
  have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hV : IsPolyhedron V := hbd.prod isHPolytope_Icc.isPolyhedron
  have hB₀ : IsPolyhedron B₀ := hbd.prod (isHPolytope_singleton _).isPolyhedron
  have hB₀V : B₀ ⊆ V := fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
  have hbase := hφ.restrict hB₀ hB₀V
  have hW : IsPolyhedron W := by
    rw [← hρ.image_eq]
    exact ((hB₀.image_of_isPiecewiseAffineOn hbase.isPiecewiseAffineOn hbase.bijOn.injOn).prod
      isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
        hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  have hτW : IsPLHomeomorphOn τ W W₀ := hφ.symm.restrict hW hWA
  have hW₀ : IsPolyhedron W₀ :=
    hW.image_of_isPiecewiseAffineOn hτW.isPiecewiseAffineOn hτW.bijOn.injOn
  have hW₀V : W₀ ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hφ.symm.bijOn.mapsTo (hWA hz)
  have hback : φ '' W₀ = W := by
    rw [image_image]
    exact (image_congr fun z hz => hφ.bijOn.invOn_invFunOn.2 (hWA hz)).trans (image_id _)
  let ψ := τ ∘ ρ ∘ Prod.map φ id
  have hψ : IsPLHomeomorphOn ψ (B₀ ×ˢ Icc c d) W₀ :=
    ((hbase.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ).trans hτW
  have hψzero : ∀ z ∈ B₀, ψ (z, c) = z := by
    intro z hz
    change τ (ρ (φ z, c)) = z
    rw [hzero (φ z) (mem_image_of_mem φ hz)]
    exact hφ.bijOn.invOn_invFunOn.1 (hB₀V hz)
  have hdis : Disjoint W₀ B₁ := by
    apply disjoint_left.mpr
    intro z hzW hzB
    exact disjoint_left.mp hWtop (hback.subset (mem_image_of_mem φ hzW))
      (mem_image_of_mem φ hzB)
  have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨η, hη, hη₀, hη₁, hmeet, hcover⟩ :=
    hid.exists_lateral_complement_of_rim_collar (by norm_num : (0 : ℝ) < 1) hcd
      (by simpa only [image_id] using hψ) (by simpa only [image_id] using hψzero)
      (by simpa only [image_id] using hW₀V) (by simpa only [image_id] using hdis)
  simp only [image_id] at hη hη₀ hη₁ hmeet hcover
  let C := closure (V \ W₀)
  have hCV : C ⊆ V := closure_minimal sdiff_subset hV.isClosed
  have hC : IsPolyhedron C := hV.closure_sdiff hW₀
  have himage : φ '' C = closure (A \ W) := by
    rw [show C = closure (V \ W₀) from rfl,
      image_closure_of_isCompact (hV.isCompact.of_isClosed_subset isClosed_closure hCV)
        (hφ.isPiecewiseAffineOn.continuousOn.mono hCV),
      hφ.bijOn.injOn.image_sdiff_subset hW₀V, hφ.image_eq, hback]
  have hlevel : φ '' (ψ '' (B₀ ×ˢ {d})) = ρ '' ((φ '' B₀) ×ˢ {d}) := by
    rw [image_image]
    have heq : EqOn (φ ∘ ψ) (ρ ∘ Prod.map φ id) (B₀ ×ˢ {d}) := by
      intro z hz
      have hz' : z ∈ B₀ ×ˢ Icc c d := ⟨hz.1, hz.2.symm ▸ ⟨hcd.le, le_rfl⟩⟩
      exact hφ.bijOn.invOn_invFunOn.2 (hWA (hρ.bijOn.mapsTo
        ⟨mem_image_of_mem φ hz'.1, hz'.2⟩))
    change (φ ∘ ψ) '' (B₀ ×ˢ {d}) = _
    rw [heq.image_eq, image_comp, prodMap_image_prod, image_id]
  refine ⟨φ ∘ η, ?_, ?_, ?_, ?_, ?_⟩
  · exact himage ▸ hη.trans (hφ.restrict hC hCV)
  · rw [image_comp, hη₀]
    exact hlevel
  · rw [image_comp, hη₁]
  · rw [← himage, ← hback, ← hφ.bijOn.injOn.image_inter hCV hW₀V, hmeet, hlevel]
  · rw [← himage, ← hback, ← image_union, hcover, hφ.image_eq]


theorem IsPLHomeomorphOn.exists_short_rim_collar_annulus_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ (z, c) = z)
    (hWA : W ⊆ A) :
    ∃ e : ℝ, c < e ∧ e ≤ d ∧
      let W' := ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c e)
      ∃ η : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (closure (A \ W')) ∧
        η '' (stdSimplexBoundary 2 ×ˢ {0}) =
          ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {e}) ∧
        η '' (stdSimplexBoundary 2 ×ˢ {1}) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
        closure (A \ W') ∩ W' = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {e}) ∧
        W' ∪ closure (A \ W') = A := by
  let J₀ := φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})
  let J₁ := φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})
  have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsPolyhedron (φ '' (stdSimplexBoundary 2 ×ˢ {t})) := by
    have hpoly := hbd.prod (isHPolytope_singleton t).isPolyhedron
    have hsub : stdSimplexBoundary 2 ×ˢ {t} ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
      fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩
    exact hpoly.image_of_isPiecewiseAffineOn
      (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron hpoly hsub) (hφ.bijOn.injOn.mono hsub)
  have hdis : Disjoint J₀ J₁ := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have heq := hφ.bijOn.injOn
      (show x ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩)
      (show y ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hy.1, hy.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩) (hxz.trans hyz.symm)
    exact zero_ne_one (hx.2.symm.trans ((congrArg Prod.snd heq).trans hy.2))
  have hO : J₁ᶜ ∈ 𝓝ˢ[A] J₀ := mem_nhdsSetWithin.mpr
    ⟨J₁ᶜ, (hJ 1 (by norm_num)).isClosed.isOpen_compl,
      fun z hz => fun hz' => disjoint_left.mp hdis hz hz', inter_subset_left⟩
  obtain ⟨e, hce, hed, he⟩ := exists_short_product_image_subset_of_compact
    (hJ 0 (by norm_num)).isCompact hcd hρ.isPiecewiseAffineOn.continuousOn
    (hρ.bijOn.mapsTo.mono_right hWA) (fun z hz => by rw [hzero z hz]; exact hz) hO
  have hsub : J₀ ×ˢ Icc c e ⊆ J₀ ×ˢ Icc c d :=
    prod_mono_right (Icc_subset_Icc le_rfl hed)
  have hρ' := hρ.restrict ((hJ 0 (by norm_num)).prod isHPolytope_Icc.isPolyhedron) hsub
  refine ⟨e, hce, hed, hφ.exists_annulus_complement_of_rim_collar hce hρ' hzero
    ((image_mono hsub).trans hρ.image_eq.subset |>.trans hWA) ?_⟩
  exact disjoint_left.mpr fun z hz hz' => he hz hz'

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionMap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_lateral_map_matching_rim_collars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {W₀ W₁ : Set (E × ℝ)} {ρ₀ ρ₁ : (E × ℝ) × ℝ → E × ℝ}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W₁)
    (hzero₀ : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ₀ (z, c) = z)
    (hzero₁ : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ₁ (z, c) = z)
    (hW₀A : W₀ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hW₁A : W₁ ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hdis₀ : Disjoint W₀ ((r '' stdSimplexBoundary 2) ×ˢ {b}))
    (hdis₁ : Disjoint W₁ ((r '' stdSimplexBoundary 2) ×ˢ {b})) :
    ∃ F : E × ℝ → E × ℝ,
      IsPLHomeomorphOn F ((r '' stdSimplexBoundary 2) ×ˢ Icc a b)
        ((r '' stdSimplexBoundary 2) ×ˢ Icc a b) ∧
      EqOn F id ((r '' stdSimplexBoundary 2) ×ˢ {a}) ∧
      F '' ((r '' stdSimplexBoundary 2) ×ˢ {b}) = (r '' stdSimplexBoundary 2) ×ˢ {b} ∧
      ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ∀ t ∈ Icc c d,
        F (ρ₀ (z, t)) = ρ₁ (z, t) := by
  classical
  let J := r '' stdSimplexBoundary 2
  let A := J ×ˢ Icc a b
  let D₀ := P ×ˢ {a}
  let D₁ := P ×ˢ {b}
  let J₀ := J ×ˢ {a}
  let J₁ := J ×ˢ {b}
  let S := P ×ˢ {a, b} ∪ A
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hJ : IsPLSphere 1 J := hr.isPLSphere_image_stdSimplexBoundary
  have hJP : J ⊆ P := (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hS : IsPLSphere 2 S := hr.isPLSphere_prism_boundary hab
  have hA : IsPolyhedron A := hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hAS : A ⊆ S := subset_union_right
  have hr₀ := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hr₁ := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const b)
  have hb₀ : ((fun x : E => (x, a)) ∘ r) '' stdSimplexBoundary 2 = J₀ := by
    rw [image_comp, ← prod_singleton]
  have hD₀ : IsPLBall 2 D₀ := ⟨_, hr₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨_, hr₁⟩
  have hD₀S : D₀ ⊆ S := fun z hz => Or.inl ⟨hz.1, Or.inl hz.2⟩
  have hD₁S : D₁ ⊆ S := fun z hz => Or.inl ⟨hz.1, Or.inr hz.2⟩
  have hcap {W : Set (E × ℝ)} {ρ : (E × ℝ) × ℝ → E × ℝ}
      (hρ : IsPLHomeomorphOn ρ (J₀ ×ˢ Icc c d) W)
      (hzero : ∀ z ∈ J₀, ρ (z, c) = z) (hWA : W ⊆ A)
      (hdis : Disjoint W J₁) :
      IsPolyhedron W ∧ W ∩ D₀ = J₀ ∧ IsPLBall 2 (D₀ ∪ W) ∧
        Disjoint (D₀ ∪ W) D₁ := by
    have hW : IsPolyhedron W := by
      rw [← hρ.image_eq]
      exact (((hJ.isPolyhedron.prod (isHPolytope_singleton a).isPolyhedron).prod
        isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
          hρ.isPiecewiseAffineOn hρ.bijOn.injOn)
    have hWD : W ∩ D₀ = J₀ := by
      apply Subset.antisymm
      · exact fun z hz => ⟨(hWA hz.1).1, hz.2.2⟩
      · intro z hz
        exact ⟨hzero z hz ▸ hρ.bijOn.mapsTo ⟨hz, le_rfl, hcd.le⟩, hJP hz.1, hz.2⟩
    obtain ⟨q, hq, -, -⟩ := hr₀.exists_isPLHomeomorphOn_union_collar hcd
      (by rwa [hb₀]) (by simpa only [hb₀] using hzero) (by rwa [hb₀])
    refine ⟨hW, hWD, ⟨q, hq⟩, disjoint_left.mpr ?_⟩
    intro z hz hz₁
    rcases hz with hz | hz
    · exact hab.ne (hz.2.symm.trans hz₁.2)
    · exact disjoint_left.mp hdis hz ⟨(hWA hz).1, hz₁.2⟩
  obtain ⟨hW₀, hmeet₀, hcap₀, hcapdis₀⟩ := hcap hρ₀ hzero₀ hW₀A hdis₀
  obtain ⟨hW₁, hmeet₁, hcap₁, hcapdis₁⟩ := hcap hρ₁ hzero₁ hW₁A hdis₁
  let g := ρ₁ ∘ Function.invFunOn ρ₀ (J₀ ×ˢ Icc c d)
  have hg : IsPLHomeomorphOn g W₀ W₁ := hρ₀.symm.trans hρ₁
  have hgfix : EqOn g id J₀ := by
    intro z hz
    have hi := hρ₀.bijOn.invOn_invFunOn.1 (show (z, c) ∈ J₀ ×ˢ Icc c d from
      ⟨hz, le_rfl, hcd.le⟩)
    rw [hzero₀ z hz] at hi
    change ρ₁ (Function.invFunOn ρ₀ (J₀ ×ˢ Icc c d) z) = z
    rw [hi, hzero₁ z hz]
  have hsurj : SurjOn id (D₀ ∩ W₀) (D₀ ∩ W₁) := by
    intro z hz
    have hzJ := hmeet₁.subset ⟨hz.2, hz.1⟩
    exact ⟨z, ⟨hz.1, (hmeet₀.symm.subset hzJ).1⟩, rfl⟩
  obtain ⟨G, hG, hGbase, hGside⟩ := exists_isPLHomeomorphOn_union hD₀.isPolyhedron hW₀
    hD₀.isPolyhedron.isPLHomeomorphOn_id hg
    (fun z hz => (hgfix (hmeet₀.subset ⟨hz.2, hz.1⟩)).symm) hsurj
  have hcap₀S := union_subset hD₀S (hW₀A.trans hAS)
  have hcap₁S := union_subset hD₀S (hW₁A.trans hAS)
  obtain ⟨F, hF, hFG, hFD₁⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk
    hS hS hcap₀ hcap₀S hD₁ hD₁S hcapdis₀ hD₁ hD₁S hcapdis₁ hG hcap₁S
  have hFbase : EqOn F id D₀ :=
    (hFG.mono subset_union_left).trans hGbase
  have hFD₀ : F '' D₀ = D₀ := hFbase.image_eq.trans (image_id _)
  have hdiff : S \ (D₀ ∪ D₁) = J ×ˢ Ioo a b := by
    ext z
    constructor
    · rintro ⟨hz | hz, hn⟩
      · rcases hz with ⟨hzP, hza | hzb⟩
        · exact (hn (Or.inl ⟨hzP, hza⟩)).elim
        · exact (hn (Or.inr ⟨hzP, hzb⟩)).elim
      · exact ⟨hz.1, lt_of_le_of_ne hz.2.1
          (fun h => hn (Or.inl ⟨hJP hz.1, h.symm⟩)),
          lt_of_le_of_ne hz.2.2 (fun h => hn (Or.inr ⟨hJP hz.1, h⟩))⟩
    · intro hz
      refine ⟨Or.inr ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, ?_⟩
      rintro (hz₀ | hz₁)
      · exact hz.2.1.ne' hz₀.2
      · exact hz.2.2.ne hz₁.2
  have hcl : closure (S \ (D₀ ∪ D₁)) = A := by
    rw [hdiff, closure_prod_eq, hJ.isPolyhedron.isClosed.closure_eq, closure_Ioo hab.ne]
  have hFA : F '' A = A := by
    have hC := image_closure_of_isCompact (hcl.symm ▸ hA.isCompact)
      (hF.isPiecewiseAffineOn.continuousOn.mono (hcl ▸ hAS))
    rw [hcl, hF.bijOn.injOn.image_sdiff_subset (union_subset hD₀S hD₁S),
      hF.image_eq, image_union, hFD₀, hFD₁, hcl] at hC
    exact hC
  have htop : A ∩ D₁ = J₁ := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.1, hz.2.2⟩
    · intro hz
      exact ⟨⟨hz.1, hz.2.symm ▸ ⟨hab.le, le_rfl⟩⟩, hJP hz.1, hz.2⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · simpa only [hFA] using hF.restrict hA hAS
  · apply hFbase.mono
    intro z hz
    exact ⟨hJP hz.1, hz.2⟩
  · change F '' J₁ = J₁
    rw [← htop, hF.bijOn.injOn.image_inter hAS hD₁S, hFA, hFD₁]
  · intro z hz t ht
    have hzt : (z, t) ∈ J₀ ×ˢ Icc c d := ⟨hz, ht⟩
    have hw := hρ₀.bijOn.mapsTo hzt
    rw [hFG (Or.inr hw), hGside hw]
    exact congrArg ρ₁ (hρ₀.bijOn.invOn_invFunOn.1 hzt)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionMatching.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_map_matching_rim_collars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ₀ ρ₁ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W₁)
    (hzero₀ : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ₀ (z, c) = z)
    (hzero₁ : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ₁ (z, c) = z)
    (hW₀A : W₀ ⊆ A) (hW₁A : W₁ ⊆ A)
    (hdis₀ : Disjoint W₀ (φ '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hdis₁ : Disjoint W₁ (φ '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    ∃ F : E → E, IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {1})) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ∀ t ∈ Icc c d,
        F (ρ₀ (z, t)) = ρ₁ (z, t) := by
  let V := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let B₀ := stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}
  let B₁ := stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}
  let τ := Function.invFunOn φ V
  have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hB₀ : IsPolyhedron B₀ := hbd.prod (isHPolytope_singleton _).isPolyhedron
  have hB₀V : B₀ ⊆ V := fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
  have hB₁V : B₁ ⊆ V := fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
  have hbase := hφ.restrict hB₀ hB₀V
  have hJpoly := hB₀.image_of_isPiecewiseAffineOn hbase.isPiecewiseAffineOn hbase.bijOn.injOn
  have hpull {W : Set E} {ρ : E × ℝ → E}
      (hρ : IsPLHomeomorphOn ρ ((φ '' B₀) ×ˢ Icc c d) W)
      (hzero : ∀ z ∈ φ '' B₀, ρ (z, c) = z) (hWA : W ⊆ A)
      (hdis : Disjoint W (φ '' B₁)) :
      IsPLHomeomorphOn (τ ∘ ρ ∘ Prod.map φ id) (B₀ ×ˢ Icc c d) (τ '' W) ∧
      (∀ z ∈ B₀, (τ ∘ ρ ∘ Prod.map φ id) (z, c) = z) ∧
      τ '' W ⊆ V ∧ Disjoint (τ '' W) B₁ := by
    have hW : IsPolyhedron W := by
      rw [← hρ.image_eq]
      exact (hJpoly.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
        hρ.isPiecewiseAffineOn hρ.bijOn.injOn
    refine ⟨((hbase.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ).trans
      (hφ.symm.restrict hW hWA), ?_, ?_, ?_⟩
    · intro z hz
      change τ (ρ (φ z, c)) = z
      rw [hzero (φ z) (mem_image_of_mem φ hz)]
      exact hφ.bijOn.invOn_invFunOn.1 (hB₀V hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact hφ.symm.bijOn.mapsTo (hWA hz)
    · apply disjoint_left.mpr
      rintro z ⟨w, hw, hwz⟩ hz
      have hback : φ z = w := hwz ▸ hφ.bijOn.invOn_invFunOn.2 (hWA hw)
      exact disjoint_left.mp hdis hw ⟨z, hz, hback⟩
  obtain ⟨hψ₀, hψ₀zero, hψ₀V, hψ₀dis⟩ := hpull hρ₀ hzero₀ hW₀A hdis₀
  obtain ⟨hψ₁, hψ₁zero, hψ₁V, hψ₁dis⟩ := hpull hρ₁ hzero₁ hW₁A hdis₁
  have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨H, hH, hHbase, hHtop, hHmatch⟩ :=
    hid.exists_lateral_map_matching_rim_collars (by norm_num : (0 : ℝ) < 1) hcd
      (by simpa only [image_id] using hψ₀) (by simpa only [image_id] using hψ₁)
      (by simpa only [image_id] using hψ₀zero) (by simpa only [image_id] using hψ₁zero)
      (by simpa only [image_id] using hψ₀V) (by simpa only [image_id] using hψ₁V)
      (by simpa only [image_id] using hψ₀dis) (by simpa only [image_id] using hψ₁dis)
  simp only [image_id] at hH hHbase hHtop hHmatch
  refine ⟨φ ∘ H ∘ τ, (hφ.symm.trans hH).trans hφ, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change φ (H (τ (φ z))) = φ z
    rw [show τ (φ z) = z from hφ.bijOn.invOn_invFunOn.1 (hB₀V hz), hHbase hz]
    rfl
  · have hback : τ '' (φ '' B₁) = B₁ := by
      rw [image_image]
      exact (image_congr fun z hz => hφ.bijOn.invOn_invFunOn.1 (hB₁V hz)).trans (image_id _)
    change (φ ∘ H ∘ τ) '' (φ '' B₁) = φ '' B₁
    rw [image_comp, image_comp, hback, hHtop]
  · rintro _ ⟨z, hz, rfl⟩ t ht
    change φ (H (τ (ρ₀ (φ z, t)))) = ρ₁ (φ z, t)
    have hm := hHmatch z hz t ht
    change H (τ (ρ₀ (φ z, t))) = τ (ρ₁ (φ z, t)) at hm
    rw [hm]
    exact hφ.bijOn.invOn_invFunOn.2 (hW₁A (hρ₁.bijOn.mapsTo
      ⟨mem_image_of_mem φ hz, ht⟩))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionGerm.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_map_matching_short_core_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ ρ₀ ρ₁ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {d : ℝ} (hd : 0 < d)
    (hρ₀ : IsPLHomeomorphOn ρ₀ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) W₁)
    (hzero₀ : ∀ x ∈ stdSimplexBoundary 2, ρ₀ (x, 0) = φ (x, 0))
    (hzero₁ : ∀ x ∈ stdSimplexBoundary 2, ρ₁ (x, 0) = φ (x, 0))
    (hW₀A : W₀ ⊆ A) (hW₁A : W₁ ⊆ A) :
    ∃ (e : ℝ) (F : E → E), 0 < e ∧ e ≤ d ∧ IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {1})) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      ∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (0 : ℝ) e, F (ρ₀ (x, t)) = ρ₁ (x, t) := by
  let S := stdSimplexBoundary 2
  let J₀ := φ '' (S ×ˢ {(0 : ℝ)})
  let J₁ := φ '' (S ×ˢ {(1 : ℝ)})
  have hS : IsPolyhedron S := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hsub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S ×ˢ {t} ⊆ S ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩
  have hJ₁cl : IsClosed J₁ :=
    ((hS.prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron).image_of_isPiecewiseAffineOn
      (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron
        (hS.prod (isHPolytope_singleton _).isPolyhedron) (hsub 1 (by norm_num)))
      (hφ.bijOn.injOn.mono (hsub 1 (by norm_num)))).isClosed
  have hdis : Disjoint J₀ J₁ := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have heq := hφ.bijOn.injOn (hsub 0 (by norm_num) hx) (hsub 1 (by norm_num) hy)
      (hxz.trans hyz.symm)
    exact zero_ne_one (hx.2.symm.trans ((congrArg Prod.snd heq).trans hy.2))
  have hO : J₁ᶜ ∈ 𝓝ˢ[A] J₀ := mem_nhdsSetWithin.mpr
    ⟨J₁ᶜ, hJ₁cl.isOpen_compl,
      fun z hz => fun hz' => disjoint_left.mp hdis hz hz', inter_subset_left⟩
  have hshort {ρ : (Fin 3 → ℝ) × ℝ → E} {W : Set E}
      (hρ : IsPLHomeomorphOn ρ (S ×ˢ Icc (0 : ℝ) d) W)
      (hzero : ∀ x ∈ S, ρ (x, 0) = φ (x, 0)) (hWA : W ⊆ A) :
      ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ ρ '' (S ×ˢ Icc (0 : ℝ) e) ⊆ J₁ᶜ := by
    apply exists_short_product_image_subset_of_compact hS.isCompact hd
      hρ.isPiecewiseAffineOn.continuousOn (hρ.bijOn.mapsTo.mono_right hWA) _ hO
    intro x hx
    rw [hzero x hx]
    exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  obtain ⟨e₀, he₀, he₀d, he₀O⟩ := hshort hρ₀ hzero₀ hW₀A
  obtain ⟨e₁, he₁, he₁d, he₁O⟩ := hshort hρ₁ hzero₁ hW₁A
  let e := min e₀ e₁
  have he : 0 < e := lt_min he₀ he₁
  have hed : e ≤ d := (min_le_left _ _).trans he₀d
  let κ : (Fin 3 → ℝ) → E := fun x => φ (x, 0)
  have hκ : IsPLHomeomorphOn κ S J₀ :=
    (hS.isPLHomeomorphOn_prod_const 0).trans
      (hφ.restrict (hS.prod (isHPolytope_singleton _).isPolyhedron) (hsub 0 (by norm_num)))
  let ν := Function.invFunOn κ S
  let δ₀ := ρ₀ ∘ Prod.map ν id
  let δ₁ := ρ₁ ∘ Prod.map ν id
  have hsmall : S ×ˢ Icc (0 : ℝ) e ⊆ S ×ˢ Icc (0 : ℝ) d :=
    prod_mono_right (Icc_subset_Icc le_rfl hed)
  have hρ₀' := hρ₀.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hρ₁' := hρ₁.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hνprod := hκ.symm.prodMap
    (isHPolytope_Icc (a := (0 : ℝ)) (b := e)).isPolyhedron.isPLHomeomorphOn_id
  have hδ₀ : IsPLHomeomorphOn δ₀ (J₀ ×ˢ Icc (0 : ℝ) e)
      (ρ₀ '' (S ×ˢ Icc (0 : ℝ) e)) := hνprod.trans hρ₀'
  have hδ₁ : IsPLHomeomorphOn δ₁ (J₀ ×ˢ Icc (0 : ℝ) e)
      (ρ₁ '' (S ×ˢ Icc (0 : ℝ) e)) := hνprod.trans hρ₁'
  have hz₀ (z : E) (hz : z ∈ J₀) : δ₀ (z, 0) = z := by
    change ρ₀ (ν z, 0) = z
    rw [hzero₀ (ν z) (hκ.symm.bijOn.mapsTo hz)]
    exact hκ.bijOn.invOn_invFunOn.2 hz
  have hz₁ (z : E) (hz : z ∈ J₀) : δ₁ (z, 0) = z := by
    change ρ₁ (ν z, 0) = z
    rw [hzero₁ (ν z) (hκ.symm.bijOn.mapsTo hz)]
    exact hκ.bijOn.invOn_invFunOn.2 hz
  have hsmall₀ : ρ₀ '' (S ×ˢ Icc (0 : ℝ) e) ⊆ ρ₀ '' (S ×ˢ Icc (0 : ℝ) e₀) :=
    image_mono (prod_mono_right (Icc_subset_Icc le_rfl (min_le_left e₀ e₁)))
  have hsmall₁ : ρ₁ '' (S ×ˢ Icc (0 : ℝ) e) ⊆ ρ₁ '' (S ×ˢ Icc (0 : ℝ) e₁) :=
    image_mono (prod_mono_right (Icc_subset_Icc le_rfl (min_le_right e₀ e₁)))
  obtain ⟨F, hF, hFzero, hFtop, hFmatch⟩ :=
    hφ.exists_annulus_map_matching_rim_collars he hδ₀ hδ₁ hz₀ hz₁
      ((image_mono hsmall).trans hρ₀.image_eq.subset |>.trans hW₀A)
      ((image_mono hsmall).trans hρ₁.image_eq.subset |>.trans hW₁A)
      (disjoint_left.mpr fun z hz hz' => he₀O (hsmall₀ hz) hz')
      (disjoint_left.mpr fun z hz hz' => he₁O (hsmall₁ hz) hz')
  refine ⟨e, F, he, hed, hF, hFzero, hFtop, ?_⟩
  intro x hx t ht
  have h := hFmatch (κ x) (hκ.bijOn.mapsTo hx) t ht
  change F (ρ₀ (ν (κ x), t)) = ρ₁ (ν (κ x), t) at h
  rwa [show ν (κ x) = x from hκ.bijOn.invOn_invFunOn.1 hx] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamAnnulusExtensionGerm.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamBicollarExtension.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_map_matching_short_bicollar_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ σ₀ σ₁ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) A)
    {d : ℝ} (hd : 0 < d)
    (hσ₀ : IsPLHomeomorphOn σ₀ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W₀)
    (hσ₁ : IsPLHomeomorphOn σ₁ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W₁)
    (hzero₀ : ∀ x ∈ stdSimplexBoundary 2, σ₀ (x, 0) = φ (x, 0))
    (hzero₁ : ∀ x ∈ stdSimplexBoundary 2, σ₁ (x, 0) = φ (x, 0))
    (hpos₀ : σ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hpos₁ : σ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hneg₀ : σ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0))
    (hneg₁ : σ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0)) :
    ∃ (e : ℝ) (F : E → E), 0 < e ∧ e ≤ d ∧ IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {(-1 : ℝ)})) =
        φ '' (stdSimplexBoundary 2 ×ˢ {(-1 : ℝ)}) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) =
        φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0)) =
        φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) =
        φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e,
        F (σ₀ (x, t)) = σ₁ (x, t) := by
  let S := stdSimplexBoundary 2
  let P := φ '' (S ×ˢ Icc (0 : ℝ) 1)
  let N := φ '' (S ×ˢ Icc (-1 : ℝ) 0)
  let J := φ '' (S ×ˢ {(0 : ℝ)})
  let s : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ := fun z => (z.1, -z.2)
  have hS : IsPolyhedron S := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hsubp : S ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) le_rfl)
  have hsubn : S ×ˢ Icc (-1 : ℝ) 0 ⊆ S ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc le_rfl (by norm_num))
  have hφp : IsPLHomeomorphOn φ (S ×ˢ Icc (0 : ℝ) 1) P :=
    hφ.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsubp
  have hφn : IsPLHomeomorphOn φ (S ×ˢ Icc (-1 : ℝ) 0) N :=
    hφ.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsubn
  have hs (b : ℝ) :
      IsPLHomeomorphOn s (S ×ˢ Icc (0 : ℝ) b) (S ×ˢ Icc (-b) 0) := by
    have h := isPLHomeomorphOn_mul_add_Icc_of_neg (m := (-1 : ℝ)) (c := 0)
      (a := 0) (b := b) (a' := -b) (b' := 0) (by norm_num) (by ring) (by ring)
    exact (hS.isPLHomeomorphOn_id.prodMap h).congr (by
      rintro ⟨x, t⟩ _
      simp [s])
  have hσp {σ : (Fin 3 → ℝ) × ℝ → E} {W : Set E}
      (hσ : IsPLHomeomorphOn σ (S ×ˢ Icc (-d) d) W) :
      IsPLHomeomorphOn σ (S ×ˢ Icc (0 : ℝ) d) (σ '' (S ×ˢ Icc (0 : ℝ) d)) :=
    hσ.restrict (hS.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono_right (Icc_subset_Icc (by linarith) le_rfl))
  have hσn {σ : (Fin 3 → ℝ) × ℝ → E} {W : Set E}
      (hσ : IsPLHomeomorphOn σ (S ×ˢ Icc (-d) d) W) :
      IsPLHomeomorphOn (σ ∘ s) (S ×ˢ Icc (0 : ℝ) d)
        (σ '' (S ×ˢ Icc (-d) 0)) :=
    (hs d).trans (hσ.restrict (hS.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono_right (Icc_subset_Icc le_rfl hd.le)))
  obtain ⟨ep, Fp, hep, hepd, hFp, hFpJ, hFptop, hFpmatch⟩ :=
    hφp.exists_annulus_map_matching_short_core_charts hd
      (hσp hσ₀) (hσp hσ₁) hzero₀ hzero₁ hpos₀ hpos₁
  have hcore : (φ ∘ s) '' (S ×ˢ {(0 : ℝ)}) = J := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨_, ht⟩
    simp only [mem_singleton_iff] at ht
    simp [s, ht]
  have htop : (φ ∘ s) '' (S ×ˢ {(1 : ℝ)}) = φ '' (S ×ˢ {(-1 : ℝ)}) := by
    rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      change t = 1 at ht
      subst t
      simpa [s] using hx
    · intro hz
      refine ⟨(z.1, 1), ⟨hz.1, rfl⟩, ?_⟩
      ext <;> simp_all [s]
  obtain ⟨en, Fn, hen, hend, hFn, hFnJ, hFnbot, hFnmatch⟩ :=
    ((hs 1).trans hφn).exists_annulus_map_matching_short_core_charts hd
      (hσn hσ₀) (hσn hσ₁)
      (fun x hx => by simpa [s] using hzero₀ x hx)
      (fun x hx => by simpa [s] using hzero₁ x hx) hneg₀ hneg₁
  rw [hcore] at hFnJ
  rw [htop] at hFnbot
  have hPN : P ∩ N = J := by
    apply Subset.antisymm
    · rintro z ⟨⟨x, hx, hxeq⟩, ⟨y, hy, hyeq⟩⟩
      have heq := hφ.bijOn.injOn (hsubp hx) (hsubn hy) (hxeq.trans hyeq.symm)
      subst y
      exact ⟨x, ⟨hx.1, le_antisymm hy.2.2 hx.2.1⟩, hxeq⟩
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, hx.2.symm ▸ (by norm_num : (0 : ℝ) ∈ Icc 0 1)⟩, rfl⟩,
        ⟨x, ⟨hx.1, hx.2.symm ▸ (by norm_num : (0 : ℝ) ∈ Icc (-1) 0)⟩, rfl⟩⟩
  have hPA : P ∪ N = A := by
    rw [← hφ.image_eq, ← image_union]
    congr 1
    ext z
    constructor
    · rintro (hz | hz)
      · exact hsubp hz
      · exact hsubn hz
    · intro hz
      rcases le_total 0 z.2 with ht | ht
      · exact Or.inl ⟨hz.1, ht, hz.2.2⟩
      · exact Or.inr ⟨hz.1, hz.2.1, ht⟩
  have hP : IsPolyhedron P :=
    (hS.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hφp.isPiecewiseAffineOn hφp.bijOn.injOn
  have hN : IsPolyhedron N :=
    (hS.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hφn.isPiecewiseAffineOn hφn.bijOn.injOn
  have hagree : EqOn Fp Fn (P ∩ N) := fun z hz =>
    (hFpJ (hPN.subset hz)).trans (hFnJ (hPN.subset hz)).symm
  have hsurj : SurjOn Fp (P ∩ N) (P ∩ N) := fun z hz =>
    ⟨z, hz, hFpJ (hPN.subset hz)⟩
  obtain ⟨F, hF, hFFp, hFFn⟩ :=
    exists_isPLHomeomorphOn_union hP hN hFp hFn hagree hsurj
  rw [hPA] at hF
  let e := min ep en
  have hep' : e ≤ ep := min_le_left _ _
  have hen' : e ≤ en := min_le_right _ _
  refine ⟨e, F, lt_min hep hen, hep'.trans hepd, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hFFp.mono (fun _ hz => (hPN.symm.subset hz).1)).trans hFpJ
  · exact (hFFn.mono (image_mono (prod_mono_right (by
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      norm_num)))).image_eq.trans hFnbot
  · exact (hFFp.mono (image_mono (prod_mono_right (by
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      norm_num)))).image_eq.trans hFptop
  · exact hFFn.image_eq.trans hFn.image_eq
  · exact hFFp.image_eq.trans hFp.image_eq
  · intro x hx t ht
    by_cases ht0 : 0 ≤ t
    · have htd : t ∈ Icc (0 : ℝ) d := ⟨ht0, ht.2.trans (hep'.trans hepd)⟩
      rw [hFFp (hpos₀ ⟨(x, t), ⟨hx, htd⟩, rfl⟩)]
      exact hFpmatch x hx t ⟨ht0, ht.2.trans hep'⟩
    · have htd : t ∈ Icc (-d) 0 := ⟨by linarith [ht.1, hep'.trans hepd], le_of_not_ge ht0⟩
      rw [hFFn (hneg₀ ⟨(x, t), ⟨hx, htd⟩, rfl⟩)]
      have h := hFnmatch x hx (-t) ⟨by linarith, by linarith [ht.1]⟩
      simpa [s] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamBicollarExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionShortening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_short_bicollar_image_subset_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsCompact S) {T V O : Set Y} {d : ℝ} (hd : 0 < d)
    {f : X × ℝ → Y} (hf : ContinuousOn f (S ×ˢ Icc (-d) d))
    (hV : MapsTo f (S ×ˢ Icc (-d) d) V) (hzero : ∀ x ∈ S, f (x, 0) ∈ T)
    (hO : O ∈ 𝓝ˢ[V] T) :
    ∃ c : ℝ, 0 < c ∧ c ≤ d ∧ f '' (S ×ˢ Icc (-c) c) ⊆ O := by
  have hpre := hf.preimage_mem_nhdsSetWithin hO
  rw [show (S ×ˢ Icc (-d) d) ∩ f ⁻¹' V = S ×ˢ Icc (-d) d from
    inter_eq_left.mpr hV] at hpre
  have hcenter : S ×ˢ {(0 : ℝ)} ⊆ (S ×ˢ Icc (-d) d) ∩ f ⁻¹' T := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨hx, by constructor <;> linarith⟩, hzero x hx⟩
  obtain ⟨U, hU, hSU⟩ := generalized_tube_lemma_right hS isCompact_singleton
    ((nhdsSetWithin_mono_left hcenter) hpre)
  rw [nhdsSetWithin_singleton,
    nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith : -d < 0) hd)] at hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min d (r / 2), lt_min hd (by linarith), min_le_left _ _, ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  apply hSU ⟨hx, hrU ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hcr := min_le_right d (r / 2)
  constructor <;> linarith [ht.1, ht.2]

open Classical in
theorem IsPLHomeomorphOn.annulus_mem_nhdsSetWithin_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {A : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) A)
    (hAL : A ⊆ L.space) :
    A ∈ 𝓝ˢ[L.space] (φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) := by
  have hS : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  obtain ⟨K, hKfin, hK, -, hKA, hKbd⟩ :=
    hφ.exists_annulus_complex hS (by norm_num : (-1 : ℝ) < 1)
  let _ : Finite K.faces := hKfin.to_subtype
  have hKL : K.space ⊆ L.space := hKA.subset.trans hAL
  rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
  rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  have hyK : φ (z, 0) ∈ K.space := hKA.symm.subset (hφ.bijOn.mapsTo ⟨hz, by norm_num⟩)
  have hynot : φ (z, 0) ∉ (boundaryComplex 2 K).space := by
    rw [hKbd]
    rintro ⟨⟨w, s⟩, ⟨hw, hs⟩, heq⟩
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsame := congrArg Prod.snd (hφ.bijOn.injOn ⟨hw, hsI⟩ ⟨hz, by norm_num⟩ heq)
    rcases hs with h | h <;> change s = _ at h <;> simp_all
  have hnot : φ (z, 0) ∉ closure (L.space \ K.space) := fun h => hynot
    (inter_closure_sdiff_subset_boundaryComplex L K hL hK hKL ⟨hyK, h⟩)
  apply Filter.mem_inf_principal.mp
  refine mem_nhdsWithin.mpr ⟨(closure (L.space \ K.space))ᶜ,
    isClosed_closure.isOpen_compl, hnot, ?_⟩
  intro x hx
  apply hKA.subset
  by_contra hxK
  exact hx.1 (subset_closure ⟨hx.2, hxK⟩)

theorem IsPLHomeomorphOn.exists_bicollar_matching_from_surface_sides
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {A W P N : Set E} {φ ρ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) A)
    (hAL : A ⊆ L.space) {d : ℝ} (hd : 0 < d)
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W)
    (hWL : W ⊆ L.space)
    (hzero : ∀ z ∈ stdSimplexBoundary 2, ρ (z, 0) = φ (z, 0))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆ P)
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆ N)
    (hAP : A ∩ P = φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hAN : A ∩ N = φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0)) :
    ∃ (e : ℝ) (F : E → E), 0 < e ∧ e ≤ d ∧ e ≤ 1 ∧ IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      (∀ r ∈ ({-1, 1} : Set ℝ), F '' (φ '' (stdSimplexBoundary 2 ×ˢ {r})) =
        φ '' (stdSimplexBoundary 2 ×ˢ {r})) ∧
      F '' (A ∩ N) = A ∩ N ∧ F '' (A ∩ P) = A ∩ P ∧
      ∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e, F (φ (z, t)) = ρ (z, t) := by
  have hS : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  obtain ⟨c, hc, hcd, hcA⟩ := exists_short_bicollar_image_subset_of_compact hS.isCompact hd
    hρ.isPiecewiseAffineOn.continuousOn (hρ.bijOn.mapsTo.mono_right hWL)
    (fun z hz => by rw [hzero z hz]; exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩)
    (hφ.annulus_mem_nhdsSetWithin_core L hL hAL)
  let q := min c 1
  have hq : 0 < q := lt_min hc zero_lt_one
  have hq1 : q ≤ 1 := min_le_right _ _
  have hqc : q ≤ c := min_le_left _ _
  have hqd : q ≤ d := hqc.trans hcd
  have hsmall : stdSimplexBoundary 2 ×ˢ Icc (-q) q ⊆
      stdSimplexBoundary 2 ×ˢ Icc (-d) d :=
    prod_mono_right (Icc_subset_Icc (neg_le_neg hqd) hqd)
  have hφs := hφ.restrict (hS.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono_right (Icc_subset_Icc (neg_le_neg hq1) hq1))
  have hρs := hρ.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hposq : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) q) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    apply hAP.subset
    exact ⟨hcA ⟨(z, t), ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩,
      hpos ⟨(z, t), ⟨hz, ht.1, ht.2.trans hqd⟩, rfl⟩⟩
  have hnegq : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-q) 0) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) := by
    rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    apply hAN.subset
    exact ⟨hcA ⟨(z, t), ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩,
      hneg ⟨(z, t), ⟨hz, by linarith [ht.1], ht.2⟩, rfl⟩⟩
  obtain ⟨e, F, he, heq, hF, hFcore, hFm, hFp, hFN, hFP, hmatch⟩ :=
    hφ.exists_annulus_map_matching_short_bicollar_charts hq hφs hρs
      (fun _ _ => rfl) hzero
      (image_mono (prod_mono_right (Icc_subset_Icc le_rfl hq1))) hposq
      (image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg hq1) le_rfl))) hnegq
  refine ⟨e, F, he, heq.trans hqd, heq.trans hq1, hF, hFcore, ?_, ?_, ?_, hmatch⟩
  · intro r hr
    rcases hr with rfl | rfl
    · exact hFm
    · exact hFp
  · rwa [← hAN] at hFN
  · rwa [← hAP] at hFP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionShortening.lean ======
