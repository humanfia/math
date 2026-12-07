-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/IsomorphicSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplexLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/BallSphereLink.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLImage
import Submission.DG.Topology.PiecewiseLinear.SubdivisionTransport
import Submission.DG.Topology.PiecewiseLinear.LinkRadial
import Submission.DG.Topology.PiecewiseLinear.PLBallSphere
import Submission.DG.Topology.PiecewiseLinear.StellarSphere
import Submission.DG.Topology.PiecewiseLinear.FaceLink
import Submission.DG.Topology.PiecewiseLinear.StdSimplexCone

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IsomorphicSubdivision.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_isSubdivision_singleton_mem [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x : E} (hx : x ∈ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ({x} : Finset E) ∈ K'.faces := by
  have : Subsingleton {u // u ∈ ({x} : Finset E)} :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
      (Finset.mem_singleton.mp b.2).symm)⟩
  have hpoly : IsPolyhedron ({x} : Set E) := by
    have h := isPolyhedron_convexHull_of_affineIndependent ({x} : Finset E)
      (affineIndependent_of_subsingleton ℝ _)
    rwa [Finset.coe_singleton, convexHull_singleton] at h
  obtain ⟨K', hsub, hfin, hunion⟩ := exists_isSubdivision_subcomplexes K
    (fun _ : Unit => ({x} : Set E)) (fun _ => hpoly) fun _ => singleton_subset_iff.mpr hx
  have hxmem : x ∈ ({x} : Set E) := rfl
  obtain ⟨s, ⟨hs, hsx⟩, -⟩ := mem_iUnion₂.mp ((hunion ()).subset hxmem)
  have hmem : ∀ w ∈ s, w = x := fun w hw =>
    Set.mem_singleton_iff.mp (hsx (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)))
  obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs
  have hseq : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem v hv ▸ hv, hmem⟩
  exact ⟨K', hsub, hfin, hseq ▸ hs⟩

theorem exists_isGlueIso_of_isPLHomeomorphOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] (K₀ : Geometry.SimplicialComplex ℝ E) [Finite K₀.faces]
    (K : Geometry.SimplicialComplex ℝ F) [Finite K.faces] {f : E → F}
    (hf : IsPLHomeomorphOn f K₀.space K.space) :
    ∃ (K₀' : Geometry.SimplicialComplex ℝ E) (K' : Geometry.SimplicialComplex ℝ F) (φ' : F → E),
      IsSubdivision K₀' K₀ ∧ K₀'.faces.Finite ∧ IsSubdivision K' K ∧ K'.faces.Finite ∧
        IsGlueIso K₀' K' f φ' ∧ EqOn (simplicialMap K₀' f) f K₀.space := by
  obtain ⟨K₁, hK₁, hfin₁, hunion⟩ := exists_isSubdivision_subcomplexes K₀
    (fun τ : K.faces => K₀.space ∩ f ⁻¹' convexHull ℝ ((τ : Finset F) : Set F))
    (fun τ => hf.isPolyhedron_preimage
      (isPolyhedron_convexHull_of_affineIndependent _ (K.indep τ.2))
      (K.convexHull_subset_space τ.2))
    fun _ => inter_subset_left
  have : Finite K₁.faces := hfin₁.to_subtype
  have hspace₁ : K₁.space = K₀.space := hK₁.space_eq
  have hpa : IsPiecewiseAffineOn f K₁.space := by
    rw [hspace₁]
    exact hf.isPiecewiseAffineOn
  obtain ⟨K₂, hK₂, hfin₂, hAff⟩ := hpa.exists_isSubdivision_affineOn_faces K₁
  have : Finite K₂.faces := hfin₂.to_subtype
  have hspace₂ : K₂.space = K₀.space := hK₂.space_eq.trans hspace₁
  have hinj : InjOn f K₀.space := hf.bijOn.injOn
  choose A hA using hAff
  have hsm : EqOn (simplicialMap K₂ f) f K₂.space := by
    intro y hy
    obtain ⟨σ, hσ, hyσ⟩ := K₂.mem_space_iff.mp hy
    rw [simplicialMap_eq_of_mem K₂ f hσ hyσ, hA _ hσ hyσ]
    conv_rhs => rw [← sum_weights_smul hyσ]
    rw [affineMap_apply_sum_smul (A _ hσ) (sum_weights hyσ)]
    exact Finset.sum_congr rfl fun v hv => by
      rw [hA _ hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
  have hind : ∀ σ ∈ K₂.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image f} → F) := by
    intro σ hσ
    have himg : σ.image f = σ.image (A σ hσ) :=
      Finset.image_congr fun v hv => hA σ hσ (subset_convexHull ℝ _ hv)
    rw [himg]
    refine affineIndependent_image_of_injOn_convexHull (A σ hσ) (K₂.indep hσ) ?_
    intro y hy z hz hyz
    have hyK : y ∈ K₀.space := hspace₂ ▸ K₂.convexHull_subset_space hσ hy
    have hzK : z ∈ K₀.space := hspace₂ ▸ K₂.convexHull_subset_space hσ hz
    exact hinj hyK hzK (by rw [hA σ hσ hy, hA σ hσ hz, hyz])
  have hinj' : InjOn (simplicialMap K₂ f) K₂.space := by
    intro y hy z hz hyz
    rw [hsm hy, hsm hz] at hyz
    exact hinj (hspace₂ ▸ hy) (hspace₂ ▸ hz) hyz
  have hsm₀ : EqOn (simplicialMap K₂ f) f K₀.space := by
    rw [← hspace₂]
    exact hsm
  obtain ⟨φ', hglue⟩ := exists_isGlueIso_simplicialImage K₂ f hind hinj'
  refine ⟨K₂, simplicialImage K₂ f hind hinj', φ', hK₂.trans hK₁, hfin₂, ⟨?_, ?_⟩,
    simplicialImage_faces_finite K₂ f hind hinj', hglue, hsm₀⟩
  · rw [simplicialImage_space K₂ f hind hinj', hsm.image_eq, hspace₂, hf.image_eq]
  · rintro t ⟨σ, hσ, rfl⟩
    obtain ⟨σ₁, hσ₁, hσσ₁⟩ := hK₂.exists_face_subset hσ
    have hxo : σ₁.centroid ℝ id ∈ openSimplex σ₁ :=
      centroid_mem_openSimplex (K₁.nonempty_of_mem_faces hσ₁)
    have hxσ₁ : σ₁.centroid ℝ id ∈ convexHull ℝ ((σ₁ : Finset E) : Set E) :=
      openSimplex_subset_convexHull σ₁ hxo
    have hx₀ : σ₁.centroid ℝ id ∈ K₀.space :=
      hspace₁ ▸ K₁.convexHull_subset_space hσ₁ hxσ₁
    obtain ⟨τ, hτ, hfxτ⟩ := K.mem_space_iff.mp (hf.bijOn.mapsTo hx₀)
    obtain ⟨s, ⟨hs, hsP⟩, hxs⟩ := mem_iUnion₂.mp ((hunion ⟨τ, hτ⟩).subset ⟨hx₀, hfxτ⟩)
    have hsubs : σ₁ ⊆ s := face_subset_of_mem_openSimplex_of_mem_convexHull K₁ hσ₁ hs hxo hxs
    refine ⟨τ, hτ, ?_⟩
    have himg : convexHull ℝ ((σ.image f : Finset F) : Set F) =
        f '' convexHull ℝ ((σ : Finset E) : Set E) := by
      rw [← image_convexHull_simplicialMap K₂ f hσ (injOn_of_injOn_simplicialMap K₂ f hinj' hσ)]
      exact (hsm.mono (K₂.convexHull_subset_space hσ)).image_eq
    rw [himg]
    rintro _ ⟨y, hy, rfl⟩
    exact (hsP (convexHull_mono (Finset.coe_subset.mpr hsubs) (hσσ₁ hy))).2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IsomorphicSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem geometricLink_simplexComplex [DecidableEq E] {T t : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (ht : t ⊆ T) :
    SimplicialComplex.geometricLink (simplexComplex T hT) t =
      simplexComplex (T \ t) (affineIndependent_of_subset hT Finset.sdiff_subset) := by
  ext s
  change (s.Nonempty ∧ Disjoint t s ∧ (t ∪ s).Nonempty ∧ t ∪ s ⊆ T) ↔
    s.Nonempty ∧ s ⊆ T \ t
  constructor
  · rintro ⟨hs, hts, -, hsub⟩
    refine ⟨hs, fun x hx => Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_right _ hx), ?_⟩⟩
    exact fun hxt => Finset.disjoint_left.mp hts hxt hx
  · rintro ⟨hs, hsub⟩
    refine ⟨hs, Finset.disjoint_left.mpr (fun x hxt hxs =>
      (Finset.mem_sdiff.mp (hsub hxs)).2 hxt), hs.mono Finset.subset_union_right, ?_⟩
    exact Finset.union_subset ht (hsub.trans Finset.sdiff_subset)

variable [FiniteDimensional ℝ E] [DecidableEq E] {T : Finset E}
  (hT : AffineIndependent ℝ ((↑) : T → E))
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]

include hT

theorem exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_simplexComplex
    (hK : IsSubdivision K (simplexComplex T hT)) {u : E} (hu : {u} ∈ K.faces) {σ₀ : Finset E}
    (hσ₀T : σ₀ ⊆ T) (huσ : u ∈ openSimplex σ₀) :
    ∃ f : E → E, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K {u}).space
      (simplexAvoiding T hT {σ₀}).space := by
  have hfin := (simplexAvoiding_faces_finite T hT {σ₀}).to_subtype
  have hspace : K.space = convexHull ℝ (T : Set E) := by
    rw [hK.space_eq]
    exact simplexComplex_space T hT ((nonempty_of_mem_openSimplex huσ).mono hσ₀T)
  refine exists_isPLHomeomorphOn_geometricLink_of_isConeBase K hu _
    (isConeBase_simplexAvoiding hT (Finset.mem_singleton_self σ₀) hσ₀T huσ) ?_ ?_
  · intro x hx hxu
    have hxT : x ∈ convexHull ℝ (T : Set E) := hspace ▸ closedStar_subset_space K u hx
    obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase_of_mem_openSimplex hT hσ₀T huσ hxT
    refine ⟨T.erase v, ⟨?_, Finset.erase_subset v T, ?_⟩, hxv⟩
    · rcases (T.erase v).eq_empty_or_nonempty with h | h
      · exfalso
        rw [h, Finset.insert_empty, Finset.coe_singleton, convexHull_singleton] at hxv
        exact hxu hxv
      · exact h
    · intro σ hσ
      rw [Finset.mem_singleton] at hσ
      subst hσ
      exact fun h => Finset.notMem_erase v T (h hv)
  · intro y hy t ht0 ht1
    rw [hspace, add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _)
      (convexHull_mono (Finset.coe_subset.mpr hσ₀T) (openSimplex_subset_convexHull _ huσ))
      (simplexAvoiding_space_subset T hT _ hy) (by linarith) ht0.le (by ring)

theorem exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_simplexBoundary
    (hK : IsSubdivision K (simplexBoundary T hT)) {u : E} (hu : {u} ∈ K.faces) {σ₀ : Finset E}
    (hσ₀T : σ₀ ⊆ T) (huσ : u ∈ openSimplex σ₀) :
    ∃ f : E → E, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K {u}).space
      (simplexAvoiding T hT {σ₀, T \ σ₀}).space := by
  have hfin := (simplexAvoiding_faces_finite T hT {σ₀, T \ σ₀}).to_subtype
  have hσ₀A : σ₀ ∈ ({σ₀, T \ σ₀} : Finset (Finset E)) := Finset.mem_insert_self _ _
  have hτ₀A : T \ σ₀ ∈ ({σ₀, T \ σ₀} : Finset (Finset E)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine exists_isPLHomeomorphOn_geometricLink_of_isConeBase K hu _
    (isConeBase_simplexAvoiding hT hσ₀A hσ₀T huσ) ?_ ?_
  · intro x hx hxu
    obtain ⟨t, ⟨ht, hut⟩, hxt⟩ := mem_iUnion₂.mp hx
    obtain ⟨F, hF, hsub⟩ := hK.exists_face_subset ht
    obtain ⟨hFT, -, hFne⟩ := mem_simplexBoundary_faces_iff.mp hF
    have huF : u ∈ convexHull ℝ (F : Set E) := hsub hut
    have hσ₀F : σ₀ ⊆ F := subset_of_mem_openSimplex_of_mem_convexHull hT hσ₀T hFT huσ huF
    have hxF : x ∈ convexHull ℝ (F : Set E) := hsub hxt
    have hF' : AffineIndependent ℝ ((↑) : F → E) := affineIndependent_of_subset hT hFT
    obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase_of_mem_openSimplex hF' hσ₀F huσ hxF
    refine ⟨F.erase v, ⟨?_, (Finset.erase_subset v F).trans hFT, ?_⟩, hxv⟩
    · rcases (F.erase v).eq_empty_or_nonempty with h | h
      · exfalso
        rw [h, Finset.insert_empty, Finset.coe_singleton, convexHull_singleton] at hxv
        exact hxu hxv
      · exact h
    · intro σ hσ hσsub
      rcases Finset.mem_insert.mp hσ with h | hσ
      · rw [h] at hσsub
        exact Finset.notMem_erase v F (hσsub hv)
      · rw [Finset.mem_singleton] at hσ
        subst hσ
        apply hFne
        refine Finset.Subset.antisymm hFT fun w hw => ?_
        by_cases hwσ : w ∈ σ₀
        · exact hσ₀F hwσ
        · exact Finset.mem_of_mem_erase (hσsub (Finset.mem_sdiff.mpr ⟨hw, hwσ⟩))
  · intro y hy t ht0 ht1
    obtain ⟨s, ⟨hsne, hsT, hA⟩, hys⟩ := (simplexAvoiding T hT _).mem_space_iff.mp hy
    rw [hK.space_eq]
    refine (simplexBoundary T hT).convexHull_subset_space (s := σ₀ ∪ s) ?_ ?_
    · refine mem_simplexBoundary_faces_iff.mpr ⟨Finset.union_subset hσ₀T hsT,
        (nonempty_of_mem_openSimplex huσ).mono Finset.subset_union_left, fun h => ?_⟩
      apply hA (T \ σ₀) hτ₀A
      intro w hw
      obtain ⟨hwT, hwσ⟩ := Finset.mem_sdiff.mp hw
      have hw' : w ∈ σ₀ ∪ s := by
        rw [h]
        exact hwT
      rcases Finset.mem_union.mp hw' with h' | h'
      · exact absurd h' hwσ
      · exact h'
    · rw [add_smul_sub_eq_combo]
      exact (convex_convexHull ℝ _)
        (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)
          (openSimplex_subset_convexHull _ huσ))
        (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hys)
        (by linarith) ht0.le (by ring)

theorem isPLBall_geometricLink_of_isSubdivision_simplexComplex {n : ℕ} (hcard : T.card = n + 2)
    (hK : IsSubdivision K (simplexComplex T hT)) {u : E} (hu : {u} ∈ K.faces) {σ₀ : Finset E}
    (hσ₀T : σ₀ ⊆ T) (huσ : u ∈ openSimplex σ₀) (hne : σ₀ ≠ T) :
    IsPLBall n (SimplicialComplex.geometricLink K {u}).space := by
  obtain ⟨f, hf⟩ :=
    exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_simplexComplex hT hK hu hσ₀T huσ
  exact (isPLBall_simplexAvoiding_singleton hT hcard hσ₀T (nonempty_of_mem_openSimplex huσ)
    hne).of_isPLHomeomorphOn hf.symm

theorem isPLSphere_geometricLink_of_isSubdivision_simplexComplex_of_mem_openSimplex {n : ℕ}
    (hcard : T.card = n + 2) (hK : IsSubdivision K (simplexComplex T hT)) {u : E}
    (hu : {u} ∈ K.faces) (huT : u ∈ openSimplex T) :
    IsPLSphere n (SimplicialComplex.geometricLink K {u}).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_simplexComplex hT hK hu
    (Finset.Subset.refl T) huT
  rw [simplexAvoiding_singleton_self, simplexBoundary_space T hT (by omega)] at hf
  exact (isPLSphere_biUnion_erase T hT hcard).of_isPLHomeomorphOn hf.symm

theorem isPLSphere_geometricLink_of_isSubdivision_simplexBoundary {n : ℕ}
    (hcard : T.card = n + 3) (hK : IsSubdivision K (simplexBoundary T hT)) {u : E}
    (hu : {u} ∈ K.faces) : IsPLSphere n (SimplicialComplex.geometricLink K {u}).space := by
  have huK : u ∈ K.space := K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
  rw [hK.space_eq, simplexBoundary_space T hT (by omega)] at huK
  obtain ⟨w, hw, huw⟩ := mem_iUnion₂.mp huK
  obtain ⟨σ₀, hσ₀w, hσ₀ne, huσ⟩ := exists_openSimplex_of_mem_convexHull huw
  have hσ₀T : σ₀ ⊆ T := hσ₀w.trans (Finset.erase_subset w T)
  have hσ₀ : σ₀ ≠ T := fun h => Finset.notMem_erase w T (hσ₀w (h ▸ hw))
  obtain ⟨f, hf⟩ :=
    exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_simplexBoundary hT hK hu hσ₀T huσ
  exact (isPLSphere_simplexAvoiding_pair hT hcard hσ₀T hσ₀ne hσ₀).of_isPLHomeomorphOn hf.symm

theorem isPLBall_geometricLink_iff_of_isSubdivision_simplexComplex {n : ℕ}
    (hcard : T.card = n + 2) (hK : IsSubdivision K (simplexComplex T hT)) {u : E}
    (hu : {u} ∈ K.faces) :
    IsPLBall n (SimplicialComplex.geometricLink K {u}).space ↔
      u ∈ (simplexBoundary T hT).space := by
  have huK : u ∈ K.space := K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
  rw [hK.space_eq, simplexComplex_space T hT (Finset.card_pos.mp (by omega))] at huK
  obtain ⟨σ₀, hσ₀T, hσ₀ne, huσ⟩ := exists_openSimplex_of_mem_convexHull huK
  rw [simplexBoundary_space T hT (by omega)]
  by_cases hσ₀ : σ₀ = T
  · subst hσ₀
    have hsph := isPLSphere_geometricLink_of_isSubdivision_simplexComplex_of_mem_openSimplex hT
      hcard hK hu huσ
    refine ⟨fun hB => (hB.not_isPLSphere hsph).elim, fun h => ?_⟩
    obtain ⟨w, hw, huw⟩ := mem_iUnion₂.mp h
    exact absurd (subset_of_mem_openSimplex_of_mem_convexHull hT (Finset.Subset.refl _)
      (Finset.erase_subset w _) huσ huw hw) (Finset.notMem_erase w _)
  · refine ⟨fun _ => ?_, fun _ =>
      isPLBall_geometricLink_of_isSubdivision_simplexComplex hT hcard hK hu hσ₀T huσ hσ₀⟩
    obtain ⟨w, hwT, hwσ⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hσ₀T, hσ₀⟩)
    refine mem_iUnion₂.mpr ⟨w, hwT, convexHull_mono (Finset.coe_subset.mpr fun v hv => ?_)
      (openSimplex_subset_convexHull _ huσ)⟩
    exact Finset.mem_erase.mpr ⟨fun h => hwσ (h ▸ hv), hσ₀T hv⟩

theorem isPLSphere_geometricLink_iff_of_isSubdivision_simplexComplex {n : ℕ}
    (hcard : T.card = n + 2) (hK : IsSubdivision K (simplexComplex T hT)) {u : E}
    (hu : {u} ∈ K.faces) :
    IsPLSphere n (SimplicialComplex.geometricLink K {u}).space ↔
      u ∉ (simplexBoundary T hT).space := by
  have huK : u ∈ K.space := K.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp))
  rw [hK.space_eq, simplexComplex_space T hT (Finset.card_pos.mp (by omega))] at huK
  obtain ⟨σ₀, hσ₀T, hσ₀ne, huσ⟩ := exists_openSimplex_of_mem_convexHull huK
  rw [← isPLBall_geometricLink_iff_of_isSubdivision_simplexComplex hT hcard hK hu]
  by_cases hσ₀ : σ₀ = T
  · subst hσ₀
    have hsph := isPLSphere_geometricLink_of_isSubdivision_simplexComplex_of_mem_openSimplex hT
      hcard hK hu huσ
    exact ⟨fun _ hB => hB.not_isPLSphere hsph, fun _ => hsph⟩
  · have hB := isPLBall_geometricLink_of_isSubdivision_simplexComplex hT hcard hK hu hσ₀T huσ hσ₀
    exact ⟨fun hS => (hB.not_isPLSphere hS).elim, fun h => (h hB).elim⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallSphereLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

theorem isPLBall_geometricLink_iff_of_isSubdivision {K' K : Geometry.SimplicialComplex ℝ E}
    [Finite K'.faces] (h : IsSubdivision K' K) {p : E} (hp : {p} ∈ K.faces) {n : ℕ} :
    IsPLBall n (SimplicialComplex.geometricLink K' {p}).space ↔
      IsPLBall n (SimplicialComplex.geometricLink K {p}).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_geometricLink_of_isSubdivision h hp
  exact ⟨fun hs => hs.of_isPLHomeomorphOn hf, fun hs => hs.of_isPLHomeomorphOn hf.symm⟩

theorem isPLSphere_geometricLink_of_isPLSphere {n : ℕ} (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsPLSphere (n + 1) K.space) {u : E} (hu : {u} ∈ K.faces) :
    IsPLSphere n (SimplicialComplex.geometricLink K {u}).space := by
  classical
  obtain ⟨f, hf⟩ := hK
  obtain ⟨g, hg⟩ := isPLSphere_simplexBoundary_std (n + 1)
  have hfin₀ : Finite (simplexBoundary (stdVertices (n + 1))
      (stdVertices_affineIndependent (n + 1))).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  obtain ⟨K₀', K', φ', hK₀', hfin₀', hK', hfin', hiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn _ K (hg.symm.trans hf)
  have : Finite K₀'.faces := hfin₀'.to_subtype
  have : Finite K'.faces := hfin'.to_subtype
  have hu' : {u} ∈ K'.faces := hK'.singleton_mem hu
  have hφ'u : {φ' u} ∈ K₀'.faces := hiso.symm.singleton_mem hu'
  have hcard : (stdVertices (n + 1)).card = n + 3 := by
    have := card_stdVertices (n + 1)
    omega
  have hsph : IsPLSphere n (SimplicialComplex.geometricLink K₀' {φ' u}).space :=
    isPLSphere_geometricLink_of_isSubdivision_simplexBoundary _ hcard hK₀' hφ'u
  rw [← isPLSphere_geometricLink_iff_of_isSubdivision hK' hu]
  exact hsph.of_isPLHomeomorphOn (hiso.symm.geometricLink hu').isPLHomeomorphOn.symm

theorem isPLBall_geometricLink_iff_of_isPLHomeomorphOn_stdSimplex {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space) {u : E} (hu : {u} ∈ K.faces) :
    IsPLBall n (SimplicialComplex.geometricLink K {u}).space ↔
      u ∈ f '' (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space := by
  classical
  have hT := stdVertices_affineIndependent n
  have hcard : (stdVertices n).card = n + 2 := card_stdVertices n
  have hspace : (simplexComplex (stdVertices n) hT).space = Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) := by
    rw [simplexComplex_space _ hT (Finset.card_pos.mp (by omega)), convexHull_stdVertices]
  have hfin₀ : Finite (simplexComplex (stdVertices n) hT).faces :=
    (simplexComplex_faces_finite _ hT).to_subtype
  rw [← hspace] at hf
  obtain ⟨K₀', K', φ', hK₀', hfin₀', hK', hfin', hiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn _ K hf
  have : Finite K₀'.faces := hfin₀'.to_subtype
  have : Finite K'.faces := hfin'.to_subtype
  have hu' : {u} ∈ K'.faces := hK'.singleton_mem hu
  have hφ'u : {φ' u} ∈ K₀'.faces := hiso.symm.singleton_mem hu'
  have hfφ' : f (φ' u) = u := hiso.right _ hu' u (Finset.mem_singleton_self u)
  have hφ'K₀ : φ' u ∈ (simplexComplex (stdVertices n) hT).space := by
    rw [← hK₀'.space_eq]
    exact K₀'.convexHull_subset_space hφ'u (subset_convexHull ℝ _ (by simp))
  have hg := (hiso.symm.geometricLink hu').isPLHomeomorphOn
  have hlink : IsPLBall n (SimplicialComplex.geometricLink K {u}).space ↔
      IsPLBall n (SimplicialComplex.geometricLink K₀' {φ' u}).space := by
    rw [← isPLBall_geometricLink_iff_of_isSubdivision hK' hu]
    exact ⟨fun h => h.of_isPLHomeomorphOn hg, fun h => h.of_isPLHomeomorphOn hg.symm⟩
  rw [hlink, isPLBall_geometricLink_iff_of_isSubdivision_simplexComplex hT hcard hK₀' hφ'u]
  constructor
  · intro h
    exact ⟨φ' u, h, hfφ'⟩
  · rintro ⟨y, hy, hyu⟩
    have hyK₀ : y ∈ (simplexComplex (stdVertices n) hT).space := by
      obtain ⟨s, hs, hys⟩ := (simplexBoundary _ hT).mem_space_iff.mp hy
      exact (simplexComplex _ hT).convexHull_subset_space
        (simplexBoundary_faces_subset_simplexComplex _ hT hs) hys
    have heq : y = φ' u := hf.1.injOn hyK₀ hφ'K₀ (by rw [hyu, hfφ'])
    exact heq ▸ hy

theorem isPLSphere_geometricLink_iff_of_isPLHomeomorphOn_stdSimplex {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space) {u : E} (hu : {u} ∈ K.faces) :
    IsPLSphere n (SimplicialComplex.geometricLink K {u}).space ↔
      u ∉ f '' (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space := by
  classical
  have hT := stdVertices_affineIndependent n
  have hcard : (stdVertices n).card = n + 2 := card_stdVertices n
  have hspace : (simplexComplex (stdVertices n) hT).space = Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) := by
    rw [simplexComplex_space _ hT (Finset.card_pos.mp (by omega)), convexHull_stdVertices]
  have hfin₀ : Finite (simplexComplex (stdVertices n) hT).faces :=
    (simplexComplex_faces_finite _ hT).to_subtype
  rw [← isPLBall_geometricLink_iff_of_isPLHomeomorphOn_stdSimplex K hf hu]
  rw [← hspace] at hf
  obtain ⟨K₀', K', φ', hK₀', hfin₀', hK', hfin', hiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn _ K hf
  have : Finite K₀'.faces := hfin₀'.to_subtype
  have : Finite K'.faces := hfin'.to_subtype
  have hu' : {u} ∈ K'.faces := hK'.singleton_mem hu
  have hφ'u : {φ' u} ∈ K₀'.faces := hiso.symm.singleton_mem hu'
  have hg := (hiso.symm.geometricLink hu').isPLHomeomorphOn
  rw [← isPLBall_geometricLink_iff_of_isSubdivision hK' hu,
    ← isPLSphere_geometricLink_iff_of_isSubdivision hK' hu]
  have hball : IsPLBall n (SimplicialComplex.geometricLink K' {u}).space ↔
      IsPLBall n (SimplicialComplex.geometricLink K₀' {φ' u}).space :=
    ⟨fun h => h.of_isPLHomeomorphOn hg, fun h => h.of_isPLHomeomorphOn hg.symm⟩
  have hsph : IsPLSphere n (SimplicialComplex.geometricLink K' {u}).space ↔
      IsPLSphere n (SimplicialComplex.geometricLink K₀' {φ' u}).space :=
    ⟨fun h => h.of_isPLHomeomorphOn hg, fun h => h.of_isPLHomeomorphOn hg.symm⟩
  rw [hball, hsph, isPLBall_geometricLink_iff_of_isSubdivision_simplexComplex hT hcard hK₀' hφ'u,
    isPLSphere_geometricLink_iff_of_isSubdivision_simplexComplex hT hcard hK₀' hφ'u]

theorem isPLBall_geometricLink_iff_of_isPLHomeomorphOn_simplexComplex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {T : Finset F}
    (hT : AffineIndependent ℝ ((↑) : T → F)) (hcard : T.card = n + 2) {f : F → E}
    (hf : IsPLHomeomorphOn f (simplexComplex T hT).space K.space) {u : E} (hu : {u} ∈ K.faces) :
    IsPLBall n (SimplicialComplex.geometricLink K {u}).space ↔
      u ∈ f '' (simplexBoundary T hT).space := by
  classical
  have hfin₀ : Finite (simplexComplex T hT).faces := (simplexComplex_faces_finite _ hT).to_subtype
  obtain ⟨K₀', K', φ', hK₀', hfin₀', hK', hfin', hiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn _ K hf
  have : Finite K₀'.faces := hfin₀'.to_subtype
  have : Finite K'.faces := hfin'.to_subtype
  have hu' : {u} ∈ K'.faces := hK'.singleton_mem hu
  have hφ'u : {φ' u} ∈ K₀'.faces := hiso.symm.singleton_mem hu'
  have hfφ' : f (φ' u) = u := hiso.right _ hu' u (Finset.mem_singleton_self u)
  have hφ'K₀ : φ' u ∈ (simplexComplex T hT).space := by
    rw [← hK₀'.space_eq]
    exact K₀'.convexHull_subset_space hφ'u (subset_convexHull ℝ _ (by simp))
  have hg := (hiso.symm.geometricLink hu').isPLHomeomorphOn
  have hlink : IsPLBall n (SimplicialComplex.geometricLink K {u}).space ↔
      IsPLBall n (SimplicialComplex.geometricLink K₀' {φ' u}).space := by
    rw [← isPLBall_geometricLink_iff_of_isSubdivision hK' hu]
    exact ⟨fun h => h.of_isPLHomeomorphOn hg, fun h => h.of_isPLHomeomorphOn hg.symm⟩
  rw [hlink, isPLBall_geometricLink_iff_of_isSubdivision_simplexComplex hT hcard hK₀' hφ'u]
  constructor
  · intro h
    exact ⟨φ' u, h, hfφ'⟩
  · rintro ⟨y, hy, hyu⟩
    have hyK₀ : y ∈ (simplexComplex T hT).space := by
      obtain ⟨s, hs, hys⟩ := (simplexBoundary _ hT).mem_space_iff.mp hy
      exact (simplexComplex _ hT).convexHull_subset_space
        (simplexBoundary_faces_subset_simplexComplex _ hT hs) hys
    have heq : y = φ' u := hf.1.injOn hyK₀ hφ'K₀ (by rw [hyu, hfφ'])
    exact heq ▸ hy

theorem isPLSphere_or_isPLBall_geometricLink_of_isPLBall {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall (n + 1) K.space) {u : E}
    (hu : {u} ∈ K.faces) :
    IsPLSphere n (SimplicialComplex.geometricLink K {u}).space ∨
      IsPLBall n (SimplicialComplex.geometricLink K {u}).space := by
  classical
  obtain ⟨f, hf⟩ := hK
  by_cases h : u ∈ f '' (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space
  · exact Or.inr ((isPLBall_geometricLink_iff_of_isPLHomeomorphOn_stdSimplex K hf hu).mpr h)
  · exact Or.inl ((isPLSphere_geometricLink_iff_of_isPLHomeomorphOn_stdSimplex K hf hu).mpr h)

theorem isPLSphere_geometricLink_faces_of_isPLSphere {m : ℕ} (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsPLSphere (m + 1) K.space) {s : Finset E} (hs : s ∈ K.faces) {k : ℕ}
    (hcard : s.card = k + 1) (hk : k ≤ m) :
    IsPLSphere (m - k) (SimplicialComplex.geometricLink K s).space := by
  induction k generalizing K m s with
  | zero =>
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Nat.sub_zero]
    exact isPLSphere_geometricLink_of_isPLSphere K hK hs
  | succ k ih =>
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨s', hvs', rfl⟩ : ∃ s', v ∉ s' ∧ s = insert v s' :=
      ⟨s.erase v, Finset.notMem_erase v s, (Finset.insert_erase hv).symm⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hcard' : s'.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hvs'] at hcard
      omega
    have hv' : {v} ∈ K.faces :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hL : IsPLSphere (m' + 1) (SimplicialComplex.geometricLink K {v}).space :=
      isPLSphere_geometricLink_of_isPLSphere K hK hv'
    have hsL : s' ∈ (SimplicialComplex.geometricLink K {v}).faces :=
      (SimplicialComplex.mem_geometricLink_singleton K v s').mpr
        ⟨Finset.card_pos.mp (by omega), hvs', hs⟩
    rw [geometricLink_insert K hvs', show m' + 1 - (k + 1) = m' - k by omega]
    exact ih _ hL hsL hcard' (by omega)

theorem isPLSphere_or_isPLBall_geometricLink_faces_of_isPLBall {m : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall (m + 1) K.space)
    {s : Finset E} (hs : s ∈ K.faces) {k : ℕ} (hcard : s.card = k + 1) (hk : k ≤ m) :
    IsPLSphere (m - k) (SimplicialComplex.geometricLink K s).space ∨
      IsPLBall (m - k) (SimplicialComplex.geometricLink K s).space := by
  induction k generalizing K m s with
  | zero =>
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Nat.sub_zero]
    exact isPLSphere_or_isPLBall_geometricLink_of_isPLBall K hK hs
  | succ k ih =>
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨s', hvs', rfl⟩ : ∃ s', v ∉ s' ∧ s = insert v s' :=
      ⟨s.erase v, Finset.notMem_erase v s, (Finset.insert_erase hv).symm⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hcard' : s'.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hvs'] at hcard
      omega
    have hv' : {v} ∈ K.faces :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hsL : s' ∈ (SimplicialComplex.geometricLink K {v}).faces :=
      (SimplicialComplex.mem_geometricLink_singleton K v s').mpr
        ⟨Finset.card_pos.mp (by omega), hvs', hs⟩
    rw [geometricLink_insert K hvs', show m' + 1 - (k + 1) = m' - k by omega]
    rcases isPLSphere_or_isPLBall_geometricLink_of_isPLBall K hK hv' with hL | hL
    · exact Or.inl (isPLSphere_geometricLink_faces_of_isPLSphere _ hL hsL hcard' (by omega))
    · exact ih _ hL hsL hcard' (by omega)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallSphereLink.lean ======
