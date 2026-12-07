-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/StarAvoiding.lean, DifferentialGeometry/Topology/PiecewiseLinear/JoinTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/JoinStandard.lean, DifferentialGeometry/Topology/PiecewiseLinear/JoinInvariance.lean, DifferentialGeometry/Topology/PiecewiseLinear/JoinInternal.lean, DifferentialGeometry/Topology/PiecewiseLinear/StarJoin.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LinkRadial
import Submission.DG.Topology.PiecewiseLinear.SimplexAvoiding
import Submission.DG.Topology.PiecewiseLinear.Join
import Submission.DG.Topology.PiecewiseLinear.StellarSphere
import Submission.DG.Topology.PiecewiseLinear.BallSphereLink
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundary
import Submission.DG.Topology.PiecewiseLinear.StarComplex

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StarAvoiding.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def starAvoiding [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (t : Finset E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ s ∪ t ∈ K.faces ∧ ¬ t ⊆ s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hst, hts⟩
    refine ⟨K.nonempty_of_mem_faces hs, fun u hus hu => ⟨K.down_closed hs hus hu, ?_, ?_⟩⟩
    · exact K.down_closed hst (Finset.union_subset_union_left hus)
        (hu.mono Finset.subset_union_left)
    · exact fun h => hts (h.trans hus)
  indep hs := K.indep hs.1
  inter_subset_convexHull hs hu := K.inter_subset_convexHull hs.1 hu.1

theorem mem_starAvoiding_faces_iff [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}
    {t s : Finset E} :
    s ∈ (starAvoiding K t).faces ↔ s ∈ K.faces ∧ s ∪ t ∈ K.faces ∧ ¬ t ⊆ s := Iff.rfl

theorem starAvoiding_faces_subset [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    (t : Finset E) : (starAvoiding K t).faces ⊆ K.faces := fun _ hs => hs.1

theorem starAvoiding_faces_finite [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (t : Finset E) : (starAvoiding K t).faces.Finite :=
  (Set.toFinite K.faces).subset (starAvoiding_faces_subset K t)

theorem starAvoiding_space_subset [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    (t : Finset E) : (starAvoiding K t).space ⊆ K.space := by
  intro y hy
  obtain ⟨s, hs, hys⟩ := (starAvoiding K t).mem_space_iff.mp hy
  exact K.convexHull_subset_space hs.1 hys

theorem not_radial_lt_one_starAvoiding [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    {t : Finset E} {x : E} (hx : x ∈ openSimplex t) {x₁ x₂ : E}
    (h₁ : x₁ ∈ (starAvoiding K t).space) (h₂ : x₂ ∈ (starAvoiding K t).space) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hx₂ : x₂ = x + r • (x₁ - x)) : False := by
  obtain ⟨s₁, hs₁, hx₁s⟩ := (starAvoiding K t).mem_space_iff.mp h₁
  obtain ⟨s₂, hs₂, hx₂s⟩ := (starAvoiding K t).mem_space_iff.mp h₂
  have hTK : s₁ ∪ t ∈ K.faces := hs₁.2.1
  have hTi : AffineIndependent ℝ ((↑) : (s₁ ∪ t : Finset E) → E) := K.indep hTK
  have hxT : x ∈ convexHull ℝ ((s₁ ∪ t : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
      (openSimplex_subset_convexHull _ hx)
  have hx₁T : x₁ ∈ convexHull ℝ ((s₁ ∪ t : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hx₁s
  have hx₂T : x₂ ∈ convexHull ℝ ((s₁ ∪ t : Finset E) : Set E) := by
    rw [hx₂, add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hxT hx₁T (by linarith) hr0.le (by ring)
  obtain ⟨v, hvt, hvs₂⟩ := Finset.not_subset.mp hs₂.2.2
  have hvT : v ∈ s₁ ∪ t := Finset.mem_union_right _ hvt
  have hcombo := weights_combo hTi hxT hx₁T (by linarith : (0 : ℝ) ≤ 1 - r) hr0.le (by ring) v hvT
  rw [← add_smul_sub_eq_combo, ← hx₂] at hcombo
  have hpos : 0 < weights (s₁ ∪ t) x v :=
    weights_pos_of_mem_openSimplex_of_subset hTi Finset.subset_union_right hx hvt
  have hnn : 0 ≤ weights (s₁ ∪ t) x₁ v := weights_nonneg hx₁T hvT
  have hinter : x₂ ∈ convexHull ℝ ((s₂ ∩ (s₁ ∪ t) : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs₂.1 hTK ⟨hx₂s, hx₂T⟩
  have hzero : weights (s₁ ∪ t) x₂ v = 0 :=
    weights_eq_zero_of_subset_of_notMem hTi Finset.inter_subset_right hinter hvT fun h =>
      hvs₂ (Finset.mem_inter.mp h).1
  rw [hzero] at hcombo
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - r) hpos, mul_nonneg hr0.le hnn]

theorem isConeBase_starAvoiding [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    {t : Finset E} (ht : t ∈ K.faces) {x : E} (hx : x ∈ openSimplex t) :
    IsConeBase x (starAvoiding K t) where
  notMem_space := by
    intro hmem
    obtain ⟨s, hs, hxs⟩ := (starAvoiding K t).mem_space_iff.mp hmem
    exact hs.2.2 (face_subset_of_mem_openSimplex_of_mem_convexHull K ht hs.1 hx hxs)
  indep s hs := by
    have h : AffineIndependent ℝ ((↑) : ((insert x s : Finset E) : Set E) → E) :=
      affineIndependent_insert_of_not_subset (K.indep hs.2.1) Finset.subset_union_right hx
        Finset.subset_union_left hs.2.2
    rwa [Finset.coe_insert] at h
  radial := by
    intro x₁ h₁ x₂ h₂ r hr hx₂
    rcases lt_trichotomy r 1 with h | h | h
    · exact (not_radial_lt_one_starAvoiding K hx h₁ h₂ hr h hx₂).elim
    · rw [hx₂, h, one_smul, add_sub_cancel]
    · have hinv : x₁ = x + r⁻¹ • (x₂ - x) := by
        rw [hx₂, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, add_sub_cancel]
      exact (not_radial_lt_one_starAvoiding K hx h₂ h₁ (inv_pos.mpr hr)
        (inv_lt_one_of_one_lt₀ h) hinv).elim

theorem exists_isPLHomeomorphOn_geometricLink_starAvoiding [FiniteDimensional ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {t : Finset E} (ht : t ∈ K.faces)
    {x : E} (hx : x ∈ openSimplex t) {K' : Geometry.SimplicialComplex ℝ E} [Finite K'.faces]
    (hK' : IsSubdivision K' K) (hx' : {x} ∈ K'.faces) :
    ∃ f : E → E, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K' {x}).space
      (starAvoiding K t).space := by
  have : Finite (starAvoiding K t).faces := (starAvoiding_faces_finite K t).to_subtype
  refine exists_isPLHomeomorphOn_geometricLink_of_isConeBase K' hx' (starAvoiding K t)
    (isConeBase_starAvoiding K ht hx) ?_ ?_
  · intro y hy hyx
    obtain ⟨s, ⟨hs, hxs⟩, hys⟩ := mem_iUnion₂.mp (closedStar_subset_of_isSubdivision hK' x hy)
    have hts : t ⊆ s := face_subset_of_mem_openSimplex_of_mem_convexHull K ht hs hx hxs
    obtain ⟨w, hwt, hyw⟩ :=
      exists_mem_convexHull_insert_erase_of_mem_openSimplex (K.indep hs) hts hx hys
    have hne : (s.erase w).Nonempty := by
      rcases (s.erase w).eq_empty_or_nonempty with h | h
      · rw [h, Finset.insert_empty, Finset.coe_singleton, convexHull_singleton,
          Set.mem_singleton_iff] at hyw
        exact absurd hyw hyx
      · exact h
    have hunion : s.erase w ∪ t = s := by
      refine Finset.Subset.antisymm (Finset.union_subset (Finset.erase_subset w s) hts)
        fun u hu => ?_
      by_cases huw : u = w
      · refine Finset.mem_union_right _ ?_
        rw [huw]
        exact hwt
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huw, hu⟩)
    refine ⟨s.erase w, mem_starAvoiding_faces_iff.mpr
      ⟨K.down_closed hs (Finset.erase_subset w s) hne, ?_, ?_⟩, hyw⟩
    · rw [hunion]
      exact hs
    · exact fun h => Finset.notMem_erase w s (h hwt)
  · intro y hy r hr0 hr1
    obtain ⟨s, hs, hys⟩ := (starAvoiding K t).mem_space_iff.mp hy
    rw [hK'.space_eq, add_smul_sub_eq_combo]
    refine K.convexHull_subset_space hs.2.1 ((convex_convexHull ℝ _) ?_ ?_ (by linarith) hr0.le
      (by ring))
    · exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
        (openSimplex_subset_convexHull _ hx)
    · exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hys

theorem exists_isPLHomeomorphOn_geometricLink_of_mem_openSimplex [FiniteDimensional ℝ E]
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {t : Finset E}
    (ht : t ∈ K.faces) {x y : E} (hx : x ∈ openSimplex t) (hy : y ∈ openSimplex t)
    {K₁ K₂ : Geometry.SimplicialComplex ℝ E} [Finite K₁.faces] [Finite K₂.faces]
    (hK₁ : IsSubdivision K₁ K) (hK₂ : IsSubdivision K₂ K) (hx' : {x} ∈ K₁.faces)
    (hy' : {y} ∈ K₂.faces) :
    ∃ f : E → E, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K₁ {x}).space
      (SimplicialComplex.geometricLink K₂ {y}).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_geometricLink_starAvoiding K ht hx hK₁ hx'
  obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_geometricLink_starAvoiding K ht hy hK₂ hy'
  exact ⟨_, hf.trans hg.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StarAvoiding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/JoinTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

noncomputable def joinVertexMap (φ : E → E') (ψ : F → F') (z : E × F × ℝ) : E' × F' × ℝ :=
  if glueHeight E F z = 0 then joinFst E' F' (φ (glueFst E F z))
  else joinSnd E' F' (ψ (glueSnd E F z))

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
theorem joinVertexMap_joinFst (φ : E → E') (ψ : F → F') (v : E) :
    joinVertexMap φ ψ (joinFst E F v) = joinFst E' F' (φ v) := by
  rw [joinVertexMap, ite_eq_left (glueHeight_joinFst v), glueFst_joinFst]

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
theorem joinVertexMap_joinSnd (φ : E → E') (ψ : F → F') (w : F) :
    joinVertexMap φ ψ (joinSnd E F w) = joinSnd E' F' (ψ w) := by
  rw [joinVertexMap, ite_eq_right (by rw [glueHeight_joinSnd]; exact one_ne_zero), glueSnd_joinSnd]

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
theorem image_joinVertexMap [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F']
    (φ : E → E') (ψ : F → F') (σ : Finset E) (τ : Finset F) :
    (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).image (joinVertexMap φ ψ) =
      (σ.image φ).image (joinFst E' F') ∪ (τ.image ψ).image (joinSnd E' F') := by
  have hfst : (σ.image (joinFst E F)).image (joinVertexMap φ ψ) =
      (σ.image φ).image (joinFst E' F') := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => joinVertexMap_joinFst φ ψ v
  have hsnd : (τ.image (joinSnd E F)).image (joinVertexMap φ ψ) =
      (τ.image ψ).image (joinSnd E' F') := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun w _ => joinVertexMap_joinSnd φ ψ w
  rw [Finset.image_union, hfst, hsnd]

theorem image_joinVertexMap_mem_joinComplex [DecidableEq E] [DecidableEq E'] [DecidableEq F]
    [DecidableEq F'] {K₁ : Geometry.SimplicialComplex ℝ E} {K₂ : Geometry.SimplicialComplex ℝ E'}
    {L₁ : Geometry.SimplicialComplex ℝ F} {L₂ : Geometry.SimplicialComplex ℝ F'} {φ : E → E'}
    {ψ : F → F'} (hφ : ∀ s ∈ K₁.faces, s.image φ ∈ K₂.faces)
    (hψ : ∀ t ∈ L₁.faces, t.image ψ ∈ L₂.faces) {s : Finset (E × F × ℝ)}
    (hs : s ∈ (joinComplex K₁ L₁).faces) :
    s.image (joinVertexMap φ ψ) ∈ (joinComplex K₂ L₂).faces := by
  obtain ⟨σ, τ, hσ, hτ, hne, rfl⟩ := hs
  rw [image_joinVertexMap]
  refine union_image_mem_joinComplex K₂ L₂ ?_ ?_ ?_
  · rcases hσ with rfl | hσ
    · exact Or.inl (Finset.image_empty φ)
    · exact Or.inr (hφ σ hσ)
  · rcases hτ with rfl | hτ
    · exact Or.inl (Finset.image_empty ψ)
    · exact Or.inr (hψ τ hτ)
  · rcases hne with hne | hne
    · exact Or.inl (hne.image φ)
    · exact Or.inr (hne.image ψ)

theorem joinVertexMap_joinVertexMap [DecidableEq E] [DecidableEq F]
    {K₁ : Geometry.SimplicialComplex ℝ E} {L₁ : Geometry.SimplicialComplex ℝ F} {φ : E → E'}
    {φ' : E' → E} {ψ : F → F'} {ψ' : F' → F} (hφ : ∀ s ∈ K₁.faces, ∀ v ∈ s, φ' (φ v) = v)
    (hψ : ∀ t ∈ L₁.faces, ∀ w ∈ t, ψ' (ψ w) = w) {s : Finset (E × F × ℝ)}
    (hs : s ∈ (joinComplex K₁ L₁).faces) {z : E × F × ℝ} (hz : z ∈ s) :
    joinVertexMap φ' ψ' (joinVertexMap φ ψ z) = z := by
  obtain ⟨σ, τ, hσ, hτ, -, rfl⟩ := hs
  rcases Finset.mem_union.mp hz with h | h
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    have hσK : σ ∈ K₁.faces := by
      rcases hσ with rfl | hσ
      · exact absurd hv (Finset.notMem_empty v)
      · exact hσ
    rw [joinVertexMap_joinFst, joinVertexMap_joinFst, hφ σ hσK v hv]
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    have hτL : τ ∈ L₁.faces := by
      rcases hτ with rfl | hτ
      · exact absurd hw (Finset.notMem_empty w)
      · exact hτ
    rw [joinVertexMap_joinSnd, joinVertexMap_joinSnd, hψ τ hτL w hw]

theorem IsGlueIso.joinComplex [DecidableEq E] [DecidableEq E'] [DecidableEq F] [DecidableEq F']
    {K₁ : Geometry.SimplicialComplex ℝ E} {K₂ : Geometry.SimplicialComplex ℝ E'}
    {L₁ : Geometry.SimplicialComplex ℝ F} {L₂ : Geometry.SimplicialComplex ℝ F'} {φ : E → E'}
    {φ' : E' → E} {ψ : F → F'} {ψ' : F' → F} (h₁ : IsGlueIso K₁ K₂ φ φ')
    (h₂ : IsGlueIso L₁ L₂ ψ ψ') :
    IsGlueIso (joinComplex K₁ L₁) (joinComplex K₂ L₂) (joinVertexMap φ ψ)
      (joinVertexMap φ' ψ') where
  image₁ _ hs := image_joinVertexMap_mem_joinComplex h₁.image₁ h₂.image₁ hs
  image₂ _ ht := image_joinVertexMap_mem_joinComplex h₁.image₂ h₂.image₂ ht
  left _ hs _ hz := joinVertexMap_joinVertexMap h₁.left h₂.left hs hz
  right _ ht _ hu := joinVertexMap_joinVertexMap h₁.right h₂.right ht hu

theorem isGlueIso_id [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    IsGlueIso K K id id where
  image₁ _ hs := by rwa [Finset.image_id]
  image₂ _ hs := by rwa [Finset.image_id]
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl

theorem IsSubdivision.joinComplex_right [DecidableEq E] [DecidableEq F]
    {K : Geometry.SimplicialComplex ℝ E} {L' L : Geometry.SimplicialComplex ℝ F}
    (h : IsSubdivision L' L) : IsSubdivision (joinComplex K L') (joinComplex K L) := by
  refine ⟨by rw [joinComplex_space, joinComplex_space, h.space_eq], ?_⟩
  rintro t ⟨σ, τ', hσ, hτ', hne, rfl⟩
  rcases hτ' with rfl | hτ'
  · exact ⟨_, union_image_mem_joinComplex K L hσ (Or.inl rfl) hne, subset_rfl⟩
  obtain ⟨τ, hτ, hsub⟩ := h.exists_face_subset hτ'
  refine ⟨σ.image (joinFst E F) ∪ τ.image (joinSnd E F),
    union_image_mem_joinComplex K L hσ (Or.inr hτ) (Or.inr (L.nonempty_of_mem_faces hτ)), ?_⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro u hu
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h' | h'
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ h'))
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h'
    exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)
      (joinSnd_mem_convexHull_image (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))))

theorem IsSubdivision.joinComplex [DecidableEq E] [DecidableEq F]
    {K' K : Geometry.SimplicialComplex ℝ E} {L' L : Geometry.SimplicialComplex ℝ F}
    (hK : IsSubdivision K' K) (hL : IsSubdivision L' L) :
    IsSubdivision (joinComplex K' L') (joinComplex K L) :=
  (IsSubdivision.joinComplex_left K L' hK).trans (IsSubdivision.joinComplex_right hL)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/JoinTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/JoinStandard.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F] {σ : Finset E}
  (hσ : AffineIndependent ℝ ((↑) : σ → E)) {τ : Finset F}
  (hτ : AffineIndependent ℝ ((↑) : τ → F))

include hσ hτ in
theorem affineIndependent_image_joinFst_union_image_joinSnd :
    AffineIndependent ℝ
      ((↑) : (σ.image (joinFst E F) ∪ τ.image (joinSnd E F) : Finset (E × F × ℝ)) →
        E × F × ℝ) := by
  rcases τ.eq_empty_or_nonempty with hτe | hτne
  · rcases σ.eq_empty_or_nonempty with hσe | hσne
    · rw [hσe, hτe, Finset.image_empty, Finset.image_empty, Finset.union_empty]
      have : IsEmpty {x // x ∈ (∅ : Finset (E × F × ℝ))} := Finset.isEmpty_coe_sort.mpr rfl
      exact affineIndependent_of_subsingleton ℝ _
    · exact joinFaces_indep (simplexComplex σ hσ) (simplexComplex τ hτ)
        ⟨σ, τ, Or.inr ⟨hσne, subset_rfl⟩, Or.inl hτe, Or.inl hσne, rfl⟩
  · rcases σ.eq_empty_or_nonempty with hσe | hσne
    · exact joinFaces_indep (simplexComplex σ hσ) (simplexComplex τ hτ)
        ⟨σ, τ, Or.inl hσe, Or.inr ⟨hτne, subset_rfl⟩, Or.inr hτne, rfl⟩
    · exact joinFaces_indep (simplexComplex σ hσ) (simplexComplex τ hτ)
        ⟨σ, τ, Or.inr ⟨hσne, subset_rfl⟩, Or.inr ⟨hτne, subset_rfl⟩, Or.inl hσne, rfl⟩

theorem image_joinFst_subset_of_subset_union {σ₁ σ₂ : Finset E} {t : Finset (E × F × ℝ)}
    {τ' : Finset F} (h : σ₁.image (joinFst E F) ⊆ t) (ht : t ⊆ σ₂.image (joinFst E F) ∪
      τ'.image (joinSnd E F)) : σ₁ ⊆ σ₂ := by
  intro v hv
  have hmem := ht (h (Finset.mem_image_of_mem _ hv))
  rcases Finset.mem_union.mp hmem with h' | h'
  · obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp h'
    rw [joinFst_injective huv] at hu
    exact hu
  · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h'
    exact absurd hw (joinFst_ne_joinSnd v w).symm

theorem image_joinSnd_subset_of_subset_union {τ₁ τ₂ : Finset F} {t : Finset (E × F × ℝ)}
    {σ' : Finset E} (h : τ₁.image (joinSnd E F) ⊆ t) (ht : t ⊆ σ'.image (joinFst E F) ∪
      τ₂.image (joinSnd E F)) : τ₁ ⊆ τ₂ := by
  intro w hw
  have hmem := ht (h (Finset.mem_image_of_mem _ hw))
  rcases Finset.mem_union.mp hmem with h' | h'
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h'
    exact absurd hv (joinFst_ne_joinSnd v w)
  · obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp h'
    rw [joinSnd_injective huw] at hu
    exact hu

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem eq_image_filter_union_image_filter {t : Finset (E × F × ℝ)}
    (ht : t ⊆ σ.image (joinFst E F) ∪ τ.image (joinSnd E F)) :
    t = (σ.filter fun v => joinFst E F v ∈ t).image (joinFst E F) ∪
      (τ.filter fun w => joinSnd E F w ∈ t).image (joinSnd E F) := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp (ht hz) with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hz⟩))
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, hz⟩))
  · intro hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hv).2
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hw).2

include hσ hτ in
theorem joinComplex_simplexBoundary_simplexBoundary (hσne : σ.Nonempty) (hτne : τ.Nonempty) :
    joinComplex (simplexBoundary σ hσ) (simplexBoundary τ hτ) =
      simplexAvoiding (σ.image (joinFst E F) ∪ τ.image (joinSnd E F))
        (affineIndependent_image_joinFst_union_image_joinSnd hσ hτ)
        {σ.image (joinFst E F), τ.image (joinSnd E F)} := by
  ext t
  rw [mem_joinComplex_faces_iff, mem_simplexAvoiding_faces_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨σ', τ', hσ', hτ', hne, rfl⟩
    have hσ'σ : σ' ⊆ σ := by
      rcases hσ' with rfl | h
      · exact Finset.empty_subset σ
      · exact h.1
    have hτ'τ : τ' ⊆ τ := by
      rcases hτ' with rfl | h
      · exact Finset.empty_subset τ
      · exact h.1
    refine ⟨?_, Finset.union_subset_union (Finset.image_subset_image hσ'σ)
      (Finset.image_subset_image hτ'τ), ?_, ?_⟩
    · rcases hne with h | h
      · exact (h.image _).mono Finset.subset_union_left
      · exact (h.image _).mono Finset.subset_union_right
    · intro h
      have hσσ' : σ ⊆ σ' := image_joinFst_subset_of_subset_union h subset_rfl
      rcases hσ' with rfl | h'
      · exact hσne.ne_empty (Finset.subset_empty.mp hσσ')
      · exact h'.2.2 (Finset.Subset.antisymm h'.1 hσσ')
    · intro h
      have hττ' : τ ⊆ τ' := image_joinSnd_subset_of_subset_union h subset_rfl
      rcases hτ' with rfl | h'
      · exact hτne.ne_empty (Finset.subset_empty.mp hττ')
      · exact h'.2.2 (Finset.Subset.antisymm h'.1 hττ')
  · rintro ⟨htne, ht, hσt, hτt⟩
    refine ⟨σ.filter fun v => joinFst E F v ∈ t, τ.filter fun w => joinSnd E F w ∈ t, ?_, ?_, ?_,
      eq_image_filter_union_image_filter ht⟩
    · rcases (σ.filter fun v => joinFst E F v ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.filter_subset _ _, h, fun heq => hσt ?_⟩
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        have hv' : v ∈ σ.filter fun v => joinFst E F v ∈ t := by
          rw [heq]
          exact hv
        exact (Finset.mem_filter.mp hv').2
    · rcases (τ.filter fun w => joinSnd E F w ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.filter_subset _ _, h, fun heq => hτt ?_⟩
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        have hw' : w ∈ τ.filter fun w => joinSnd E F w ∈ t := by
          rw [heq]
          exact hw
        exact (Finset.mem_filter.mp hw').2
    · obtain ⟨z, hz⟩ := htne
      rcases Finset.mem_union.mp (ht hz) with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨hv, hz⟩⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, hz⟩⟩

include hσ hτ in
theorem joinComplex_simplexBoundary_simplexComplex (hσne : σ.Nonempty) :
    joinComplex (simplexBoundary σ hσ) (simplexComplex τ hτ) =
      simplexAvoiding (σ.image (joinFst E F) ∪ τ.image (joinSnd E F))
        (affineIndependent_image_joinFst_union_image_joinSnd hσ hτ) {σ.image (joinFst E F)} := by
  ext t
  rw [mem_joinComplex_faces_iff, mem_simplexAvoiding_faces_iff]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨σ', τ', hσ', hτ', hne, rfl⟩
    have hσ'σ : σ' ⊆ σ := by
      rcases hσ' with rfl | h
      · exact Finset.empty_subset σ
      · exact h.1
    have hτ'τ : τ' ⊆ τ := by
      rcases hτ' with rfl | h
      · exact Finset.empty_subset τ
      · exact h.2
    refine ⟨?_, Finset.union_subset_union (Finset.image_subset_image hσ'σ)
      (Finset.image_subset_image hτ'τ), ?_⟩
    · rcases hne with h | h
      · exact (h.image _).mono Finset.subset_union_left
      · exact (h.image _).mono Finset.subset_union_right
    · intro h
      have hσσ' : σ ⊆ σ' := image_joinFst_subset_of_subset_union h subset_rfl
      rcases hσ' with rfl | h'
      · exact hσne.ne_empty (Finset.subset_empty.mp hσσ')
      · exact h'.2.2 (Finset.Subset.antisymm h'.1 hσσ')
  · rintro ⟨htne, ht, hσt⟩
    refine ⟨σ.filter fun v => joinFst E F v ∈ t, τ.filter fun w => joinSnd E F w ∈ t, ?_, ?_, ?_,
      eq_image_filter_union_image_filter ht⟩
    · rcases (σ.filter fun v => joinFst E F v ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.filter_subset _ _, h, fun heq => hσt ?_⟩
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        have hv' : v ∈ σ.filter fun v => joinFst E F v ∈ t := by
          rw [heq]
          exact hv
        exact (Finset.mem_filter.mp hv').2
    · rcases (τ.filter fun w => joinSnd E F w ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.filter_subset _ _⟩
    · obtain ⟨z, hz⟩ := htne
      rcases Finset.mem_union.mp (ht hz) with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨hv, hz⟩⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, hz⟩⟩

theorem card_image_joinFst_union_image_joinSnd (σ : Finset E) (τ : Finset F) :
    (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).card = σ.card + τ.card := by
  rw [Finset.card_union_of_disjoint (disjoint_image_joinFst_joinSnd σ τ),
    Finset.card_image_of_injective _ joinFst_injective,
    Finset.card_image_of_injective _ joinSnd_injective]

theorem union_sdiff_image_joinFst (σ : Finset E) (τ : Finset F) :
    (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)) \ σ.image (joinFst E F) =
      τ.image (joinSnd E F) :=
  Finset.union_sdiff_cancel_left (disjoint_image_joinFst_joinSnd σ τ)

include hσ hτ in
theorem isPLSphere_joinComplex_simplexBoundary_simplexBoundary [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {a b : ℕ} (hσcard : σ.card = a + 2) (hτcard : τ.card = b + 2) :
    IsPLSphere (a + b + 1) (joinComplex (simplexBoundary σ hσ) (simplexBoundary τ hτ)).space := by
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  rw [joinComplex_simplexBoundary_simplexBoundary hσ hτ hσne hτne]
  have hcard : (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).card = a + b + 1 + 3 := by
    rw [card_image_joinFst_union_image_joinSnd]
    omega
  have hne : σ.image (joinFst E F) ≠ σ.image (joinFst E F) ∪ τ.image (joinSnd E F) := by
    intro h
    obtain ⟨w, hw⟩ := hτne
    have hmem : joinSnd E F w ∈ σ.image (joinFst E F) ∪ τ.image (joinSnd E F) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    rw [← h] at hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    exact joinFst_ne_joinSnd v w hv
  have h := isPLSphere_simplexAvoiding_pair (affineIndependent_image_joinFst_union_image_joinSnd hσ
      hτ)
    hcard Finset.subset_union_left (hσne.image _) hne
  rwa [union_sdiff_image_joinFst] at h

include hσ hτ in
theorem isPLBall_joinComplex_simplexBoundary_simplexComplex [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {a b : ℕ} (hσcard : σ.card = a + 2) (hτcard : τ.card = b + 1) :
    IsPLBall (a + b + 1) (joinComplex (simplexBoundary σ hσ) (simplexComplex τ hτ)).space := by
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  rw [joinComplex_simplexBoundary_simplexComplex hσ hτ hσne]
  refine isPLBall_simplexAvoiding_singleton _ ?_ Finset.subset_union_left (hσne.image _) ?_
  · rw [card_image_joinFst_union_image_joinSnd]
    omega
  · intro h
    obtain ⟨w, hw⟩ := hτne
    have hmem : joinSnd E F w ∈ σ.image (joinFst E F) ∪ τ.image (joinSnd E F) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
    rw [← h] at hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    exact joinFst_ne_joinSnd v w hv

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/JoinStandard.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/JoinInvariance.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem exists_isPLHomeomorphOn_joinComplex [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] [DecidableEq E] [DecidableEq E']
    [DecidableEq F] [DecidableEq F'] {K₁ : Geometry.SimplicialComplex ℝ E} [Finite K₁.faces]
    {K₂ : Geometry.SimplicialComplex ℝ E'} [Finite K₂.faces]
    {L₁ : Geometry.SimplicialComplex ℝ F} [Finite L₁.faces]
    {L₂ : Geometry.SimplicialComplex ℝ F'} [Finite L₂.faces] {f : E → E'}
    (hf : IsPLHomeomorphOn f K₁.space K₂.space) {g : F → F'}
    (hg : IsPLHomeomorphOn g L₁.space L₂.space) :
    ∃ h : E × F × ℝ → E' × F' × ℝ,
      IsPLHomeomorphOn h (joinComplex K₁ L₁).space (joinComplex K₂ L₂).space := by
  obtain ⟨K₁', K₂', _, hKsub₁, hKfin₁, hKsub₂, hKfin₂, hKiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn K₁ K₂ hf
  obtain ⟨L₁', L₂', _, hLsub₁, hLfin₁, hLsub₂, hLfin₂, hLiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn L₁ L₂ hg
  have hK₁' : Finite K₁'.faces := hKfin₁.to_subtype
  have hK₂' : Finite K₂'.faces := hKfin₂.to_subtype
  have hL₁' : Finite L₁'.faces := hLfin₁.to_subtype
  have hL₂' : Finite L₂'.faces := hLfin₂.to_subtype
  have hJ₁ : Finite (joinComplex K₁' L₁').faces := (joinComplex_faces_finite K₁' L₁').to_subtype
  have hJ₂ : Finite (joinComplex K₂' L₂').faces := (joinComplex_faces_finite K₂' L₂').to_subtype
  refine ⟨simplicialMap (joinComplex K₁' L₁') (joinVertexMap f g), ?_⟩
  rw [← (hKsub₁.joinComplex hLsub₁).space_eq, ← (hKsub₂.joinComplex hLsub₂).space_eq]
  exact (hKiso.joinComplex hLiso).isPLHomeomorphOn

theorem exists_simplexComplex_isPLBall (b : ℕ) :
    ∃ (T : Finset (Fin (b + 2) → ℝ)) (hT : AffineIndependent ℝ ((↑) : T → (Fin (b + 2) → ℝ))),
      T.card = b + 1 ∧ IsPLBall b (simplexComplex T hT).space := by
  obtain ⟨v, hv⟩ : (stdVertices b).Nonempty :=
    Finset.card_pos.mp (by rw [card_stdVertices]; omega)
  have hcard : ((stdVertices b).erase v).card = b + 1 := by
    rw [Finset.card_erase_of_mem hv, card_stdVertices]
    omega
  have hne : ((stdVertices b).erase v).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hindep : AffineIndependent ℝ ((↑) : ((stdVertices b).erase v) → (Fin (b + 2) → ℝ)) :=
    affineIndependent_of_subset (stdVertices_affineIndependent b) (Finset.erase_subset v _)
  refine ⟨(stdVertices b).erase v, hindep, hcard, ?_⟩
  rw [simplexComplex_space _ _ hne]
  exact isPLBall_convexHull_of_affineIndependent _ hindep hcard

theorem exists_isPLHomeomorphOn_simplexBoundary_stdVertices [FiniteDimensional ℝ E] {n : ℕ}
    {P : Set E} (h : IsPLSphere n P) :
    ∃ f : (Fin (n + 2) → ℝ) → E, IsPLHomeomorphOn f
      (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space P := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := isPLSphere_simplexBoundary_std n
  exact ⟨f ∘ Function.invFunOn g (stdSimplexBoundary (n + 1)), hg.symm.trans hf⟩

theorem exists_isPLHomeomorphOn_simplexComplex [FiniteDimensional ℝ E] {n : ℕ} {P : Set E}
    (h : IsPLBall n P) :
    ∃ (T : Finset (Fin (n + 2) → ℝ)) (hT : AffineIndependent ℝ ((↑) : T → (Fin (n + 2) → ℝ)))
      (f : (Fin (n + 2) → ℝ) → E), T.card = n + 1 ∧
        IsPLHomeomorphOn f (simplexComplex T hT).space P := by
  obtain ⟨T, hT, hcard, hball⟩ := exists_simplexComplex_isPLBall n
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := hball
  exact ⟨T, hT, f ∘ Function.invFunOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))), hcard, hg.symm.trans hf⟩

theorem isPLSphere_joinComplex_of_isPLSphere [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b : ℕ} (hK : IsPLSphere a K.space)
    (hL : IsPLSphere b L.space) : IsPLSphere (a + b + 1) (joinComplex K L).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_simplexBoundary_stdVertices hK
  obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_simplexBoundary_stdVertices hL
  have hfinA : Finite (simplexBoundary (stdVertices a) (stdVertices_affineIndependent a)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hfinB : Finite (simplexBoundary (stdVertices b) (stdVertices_affineIndependent b)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  obtain ⟨h, hh⟩ := exists_isPLHomeomorphOn_joinComplex hf hg
  exact (isPLSphere_joinComplex_simplexBoundary_simplexBoundary
    (stdVertices_affineIndependent a) (stdVertices_affineIndependent b) (card_stdVertices a)
    (card_stdVertices b)).of_isPLHomeomorphOn hh

theorem isPLBall_joinComplex_of_isPLSphere_of_isPLBall [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b : ℕ} (hK : IsPLSphere a K.space)
    (hL : IsPLBall b L.space) : IsPLBall (a + b + 1) (joinComplex K L).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_simplexBoundary_stdVertices hK
  obtain ⟨T, hT, g, hTcard, hg⟩ := exists_isPLHomeomorphOn_simplexComplex hL
  have hfinA : Finite (simplexBoundary (stdVertices a) (stdVertices_affineIndependent a)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hfinB : Finite (simplexComplex T hT).faces := (simplexComplex_faces_finite T hT).to_subtype
  obtain ⟨h, hh⟩ := exists_isPLHomeomorphOn_joinComplex hf hg
  exact (isPLBall_joinComplex_simplexBoundary_simplexComplex
    (stdVertices_affineIndependent a) hT (card_stdVertices a) hTcard).of_isPLHomeomorphOn hh

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/JoinInvariance.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/JoinInternal.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section InternalJoin

variable [DecidableEq E] (K A B : Geometry.SimplicialComplex ℝ E)

def internalJoinFaces : Set (Finset E) :=
  {u | ∃ s t : Finset E, (s = ∅ ∨ s ∈ A.faces) ∧ (t = ∅ ∨ t ∈ B.faces) ∧
    (s.Nonempty ∨ t.Nonempty) ∧ u = s ∪ t}

theorem mem_internalJoinFaces_iff {u : Finset E} :
    u ∈ internalJoinFaces A B ↔ ∃ s t : Finset E, (s = ∅ ∨ s ∈ A.faces) ∧
      (t = ∅ ∨ t ∈ B.faces) ∧ (s.Nonempty ∨ t.Nonempty) ∧ u = s ∪ t := Iff.rfl

theorem internalJoinFaces_isRelLowerSet :
    IsRelLowerSet (internalJoinFaces A B) Finset.Nonempty := by
  rintro u ⟨s, t, hs, ht, hne, rfl⟩
  refine ⟨?_, fun w hwu hw => ?_⟩
  · rcases hne with h | h
    · exact h.mono Finset.subset_union_left
    · exact h.mono Finset.subset_union_right
  · refine ⟨w ∩ s, w ∩ t, ?_, ?_, ?_, ?_⟩
    · rcases hs with rfl | hs
      · exact Or.inl (Finset.inter_empty w)
      · rcases (w ∩ s).eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · exact Or.inr (A.down_closed hs Finset.inter_subset_right h)
    · rcases ht with rfl | ht
      · exact Or.inl (Finset.inter_empty w)
      · rcases (w ∩ t).eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · exact Or.inr (B.down_closed ht Finset.inter_subset_right h)
    · obtain ⟨x, hx⟩ := hw
      rcases Finset.mem_union.mp (hwu hx) with h | h
      · exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩
      · exact Or.inr ⟨x, Finset.mem_inter.mpr ⟨hx, h⟩⟩
    · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hwu]

variable (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces)
  (hunion : ∀ s ∈ A.faces, ∀ t ∈ B.faces, s ∪ t ∈ K.faces)

include hA hB hunion in
theorem internalJoinFaces_subset : internalJoinFaces A B ⊆ K.faces := by
  rintro u ⟨s, t, hs, ht, hne, rfl⟩
  rcases hs with rfl | hs
  · rcases ht with rfl | ht
    · exact absurd (hne.elim id id) Finset.not_nonempty_empty
    · rw [Finset.empty_union]
      exact hB ht
  · rcases ht with rfl | ht
    · rw [Finset.union_empty]
      exact hA hs
    · exact hunion s hs t ht

def internalJoin : Geometry.SimplicialComplex ℝ E where
  faces := internalJoinFaces A B
  isRelLowerSet_faces := internalJoinFaces_isRelLowerSet A B
  indep hs := K.indep (internalJoinFaces_subset K A B hA hB hunion hs)
  inter_subset_convexHull hs ht :=
    K.inter_subset_convexHull (internalJoinFaces_subset K A B hA hB hunion hs)
      (internalJoinFaces_subset K A B hA hB hunion ht)

theorem mem_internalJoin_faces_iff {u : Finset E} :
    u ∈ (internalJoin K A B hA hB hunion).faces ↔ ∃ s t : Finset E, (s = ∅ ∨ s ∈ A.faces) ∧
      (t = ∅ ∨ t ∈ B.faces) ∧ (s.Nonempty ∨ t.Nonempty) ∧ u = s ∪ t := Iff.rfl

theorem internalJoin_faces_subset : (internalJoin K A B hA hB hunion).faces ⊆ K.faces :=
  internalJoinFaces_subset K A B hA hB hunion

theorem internalJoin_space_subset : (internalJoin K A B hA hB hunion).space ⊆ K.space :=
  space_mono_of_faces_subset (internalJoin_faces_subset K A B hA hB hunion)

theorem internalJoin_faces_finite [Finite A.faces] [Finite B.faces] :
    (internalJoin K A B hA hB hunion).faces.Finite := by
  refine ((((Set.toFinite A.faces).insert ∅).prod ((Set.toFinite B.faces).insert ∅)).image
    fun p : Finset E × Finset E => p.1 ∪ p.2).subset ?_
  rintro u ⟨s, t, hs, ht, -, rfl⟩
  refine ⟨(s, t), ⟨?_, ?_⟩, rfl⟩
  · rcases hs with rfl | h
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ h
  · rcases ht with rfl | h
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ h

theorem union_mem_internalJoin {s t : Finset E} (hs : s = ∅ ∨ s ∈ A.faces)
    (ht : t = ∅ ∨ t ∈ B.faces) (hne : s.Nonempty ∨ t.Nonempty) :
    s ∪ t ∈ (internalJoin K A B hA hB hunion).faces := ⟨s, t, hs, ht, hne, rfl⟩

end InternalJoin

section VertexMap

variable (A : Geometry.SimplicialComplex ℝ E)

open Classical in
noncomputable def internalJoinVertex (v : E) : E × E × ℝ :=
  if {v} ∈ A.faces then joinFst E E v else joinSnd E E v

noncomputable def internalJoinVertexInv (z : E × E × ℝ) : E :=
  if glueHeight E E z = 0 then glueFst E E z else glueSnd E E z

theorem internalJoinVertex_of_mem {v : E} (hv : {v} ∈ A.faces) :
    internalJoinVertex A v = joinFst E E v := by
  rw [internalJoinVertex, ite_eq_left hv]

theorem internalJoinVertex_of_notMem {v : E} (hv : {v} ∉ A.faces) :
    internalJoinVertex A v = joinSnd E E v := by
  rw [internalJoinVertex, ite_eq_right hv]

theorem internalJoinVertexInv_joinFst (v : E) : internalJoinVertexInv (joinFst E E v) = v := by
  rw [internalJoinVertexInv, ite_eq_left (glueHeight_joinFst (F := E) v), glueFst_joinFst]

theorem internalJoinVertexInv_joinSnd (w : E) : internalJoinVertexInv (joinSnd E E w) = w := by
  have h : ¬glueHeight E E (joinSnd E E w) = 0 := by
    rw [glueHeight_joinSnd]
    exact one_ne_zero
  rw [internalJoinVertexInv, ite_eq_right h, glueSnd_joinSnd]

theorem internalJoinVertexInv_comp_joinFst :
    internalJoinVertexInv ∘ joinFst E E = (id : E → E) :=
  funext internalJoinVertexInv_joinFst

theorem internalJoinVertexInv_comp_joinSnd :
    internalJoinVertexInv ∘ joinSnd E E = (id : E → E) :=
  funext internalJoinVertexInv_joinSnd

end VertexMap

section GlueIso

theorem singleton_notMem_of_mem_faces (A B : Geometry.SimplicialComplex ℝ E)
    (hdisj : ∀ s ∈ A.faces, ∀ t ∈ B.faces, Disjoint s t)
    {t : Finset E} (ht : t ∈ B.faces) {w : E} (hw : w ∈ t) : {w} ∉ A.faces := fun hmem =>
  Finset.disjoint_left.mp (hdisj _ hmem _ ht) (Finset.mem_singleton_self w) hw

theorem isGlueIso_internalJoin [DecidableEq E] (K A B : Geometry.SimplicialComplex ℝ E)
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces)
    (hunion : ∀ s ∈ A.faces, ∀ t ∈ B.faces, s ∪ t ∈ K.faces)
    (hdisj : ∀ s ∈ A.faces, ∀ t ∈ B.faces, Disjoint s t) :
    IsGlueIso (internalJoin K A B hA hB hunion) (joinComplex A B) (internalJoinVertex A)
      internalJoinVertexInv where
  image₁ := by
    rintro u ⟨s, t, hs, ht, hne, rfl⟩
    have hsimg : s.image (internalJoinVertex A) = s.image (joinFst E E) := by
      refine Finset.image_congr fun v hv => ?_
      have hvs : v ∈ s := Finset.mem_coe.mp hv
      rcases hs with rfl | hs'
      · exact absurd hvs (Finset.notMem_empty v)
      · exact internalJoinVertex_of_mem A
          (A.down_closed hs' (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v))
    have htimg : t.image (internalJoinVertex A) = t.image (joinSnd E E) := by
      refine Finset.image_congr fun w hw => ?_
      have hwt : w ∈ t := Finset.mem_coe.mp hw
      rcases ht with rfl | ht'
      · exact absurd hwt (Finset.notMem_empty w)
      · exact internalJoinVertex_of_notMem A
          (singleton_notMem_of_mem_faces A B hdisj ht' hwt)
    rw [Finset.image_union, hsimg, htimg]
    exact union_image_mem_joinComplex A B hs ht hne
  image₂ := by
    rintro z ⟨σ, τ, hσ, hτ, hne, rfl⟩
    rw [Finset.image_union, Finset.image_image, Finset.image_image,
      internalJoinVertexInv_comp_joinFst, internalJoinVertexInv_comp_joinSnd, Finset.image_id,
      Finset.image_id]
    exact ⟨σ, τ, hσ, hτ, hne, rfl⟩
  left := by
    rintro u ⟨s, t, hs, ht, -, rfl⟩ v hv
    rcases Finset.mem_union.mp hv with h | h
    · rcases hs with rfl | hs'
      · exact absurd h (Finset.notMem_empty v)
      · rw [internalJoinVertex_of_mem A
          (A.down_closed hs' (Finset.singleton_subset_iff.mpr h) (Finset.singleton_nonempty v)),
          internalJoinVertexInv_joinFst]
    · rcases ht with rfl | ht'
      · exact absurd h (Finset.notMem_empty v)
      · rw [internalJoinVertex_of_notMem A (singleton_notMem_of_mem_faces A B hdisj ht' h),
          internalJoinVertexInv_joinSnd]
  right := by
    rintro z ⟨σ, τ, hσ, hτ, -, rfl⟩ y hy
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp h
      rcases hσ with rfl | hσ'
      · exact absurd hvσ (Finset.notMem_empty v)
      · rw [internalJoinVertexInv_joinFst, internalJoinVertex_of_mem A
          (A.down_closed hσ' (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v))]
    · obtain ⟨w, hwτ, rfl⟩ := Finset.mem_image.mp h
      rcases hτ with rfl | hτ'
      · exact absurd hwτ (Finset.notMem_empty w)
      · rw [internalJoinVertexInv_joinSnd,
          internalJoinVertex_of_notMem A (singleton_notMem_of_mem_faces A B hdisj hτ' hwτ)]

end GlueIso

section SimplexInstances

theorem disjoint_of_subset_sdiff {α : Type*} [DecidableEq α] {T S s t : Finset α} (hs : s ⊆ S)
    (ht : t ⊆ T \ S) : Disjoint s t :=
  Finset.disjoint_of_subset_left hs (Finset.disjoint_of_subset_right ht Finset.disjoint_sdiff)

theorem simplexComplex_faces_subset_of_subset {T S : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hS : AffineIndependent ℝ ((↑) : S → E))
    (hST : S ⊆ T) : (simplexComplex S hS).faces ⊆ (simplexComplex T hT).faces :=
  fun _ hs => ⟨hs.1, hs.2.trans hST⟩

theorem simplexBoundary_faces_subset_simplexComplex_of_subset {T S : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hS : AffineIndependent ℝ ((↑) : S → E))
    (hST : S ⊆ T) : (simplexBoundary S hS).faces ⊆ (simplexComplex T hT).faces :=
  fun _ hs => ⟨hs.2.1, hs.1.trans hST⟩

theorem union_mem_simplexComplex_faces [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {s t : Finset E}
    (hs : s ∈ (simplexComplex T hT).faces) (ht : t ∈ (simplexComplex T hT).faces) :
    s ∪ t ∈ (simplexComplex T hT).faces :=
  ⟨hs.1.mono Finset.subset_union_left, Finset.union_subset hs.2 ht.2⟩

theorem union_mem_simplexComplex_of_faces_subset [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {A B : Geometry.SimplicialComplex ℝ E}
    (hA : A.faces ⊆ (simplexComplex T hT).faces) (hB : B.faces ⊆ (simplexComplex T hT).faces) :
    ∀ s ∈ A.faces, ∀ t ∈ B.faces, s ∪ t ∈ (simplexComplex T hT).faces :=
  fun _ hs _ ht => union_mem_simplexComplex_faces hT (hA hs) (hB ht)

theorem disjoint_faces_simplexBoundary_pair [DecidableEq E] {T σ₀ : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hσ₀T : σ₀ ⊆ T) :
    ∀ s ∈ (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T)).faces,
      ∀ t ∈ (simplexBoundary (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset)).faces,
        Disjoint s t :=
  fun _ hs _ ht => disjoint_of_subset_sdiff hs.1 ht.1

theorem disjoint_faces_simplexBoundary_simplexComplex [DecidableEq E] {T σ₀ : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hσ₀T : σ₀ ⊆ T) :
    ∀ s ∈ (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T)).faces,
      ∀ t ∈ (simplexComplex (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset)).faces,
        Disjoint s t :=
  fun _ hs _ ht => disjoint_of_subset_sdiff hs.1 ht.2

theorem simplexAvoiding_pair_eq_internalJoin [DecidableEq E] {T σ₀ : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hσ₀T : σ₀ ⊆ T) (hσ₀ne : σ₀.Nonempty)
    (hσ₀T' : σ₀ ≠ T)
    (hA : (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T)).faces ⊆
      (simplexComplex T hT).faces)
    (hB : (simplexBoundary (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset)).faces ⊆
      (simplexComplex T hT).faces)
    (hunion : ∀ s ∈ (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T)).faces,
      ∀ t ∈ (simplexBoundary (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset)).faces,
        s ∪ t ∈ (simplexComplex T hT).faces) :
    simplexAvoiding T hT {σ₀, T \ σ₀} =
      internalJoin (simplexComplex T hT)
        (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T))
        (simplexBoundary (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset))
        hA hB hunion := by
  have hTσ₀ : (T \ σ₀).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hσ₀T' (Finset.Subset.antisymm hσ₀T h)
  ext s
  rw [mem_simplexAvoiding_faces_iff, mem_internalJoin_faces_iff]
  constructor
  · rintro ⟨hne, hsT, havoid⟩
    have h₁ : ¬σ₀ ⊆ s := havoid σ₀ (Finset.mem_insert_self _ _)
    have h₂ : ¬T \ σ₀ ⊆ s :=
      havoid (T \ σ₀) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨s ∩ σ₀, s ∩ (T \ σ₀), ?_, ?_, ?_, ?_⟩
    · rcases (s ∩ σ₀).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.inter_subset_right, h, fun heq => h₁ ?_⟩
        rw [← heq]
        exact Finset.inter_subset_left
    · rcases (s ∩ (T \ σ₀)).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.inter_subset_right, h, fun heq => h₂ ?_⟩
        rw [← heq]
        exact Finset.inter_subset_left
    · obtain ⟨v, hv⟩ := hne
      by_cases hvσ : v ∈ σ₀
      · exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨hv, hvσ⟩⟩
      · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hsT hv, hvσ⟩⟩⟩
    · rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hσ₀T,
        Finset.inter_eq_left.mpr hsT]
  · rintro ⟨a, b, ha, hb, hne, rfl⟩
    have haσ : a ⊆ σ₀ := by
      rcases ha with rfl | h
      · exact Finset.empty_subset _
      · exact h.1
    have hbσ : b ⊆ T \ σ₀ := by
      rcases hb with rfl | h
      · exact Finset.empty_subset _
      · exact h.1
    refine ⟨?_, Finset.union_subset (haσ.trans hσ₀T) (hbσ.trans Finset.sdiff_subset), ?_⟩
    · rcases hne with h | h
      · exact h.mono Finset.subset_union_left
      · exact h.mono Finset.subset_union_right
    · intro σ hσ hsub
      rw [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with h | h
      · rw [h] at hsub
        have hσa : σ₀ ⊆ a := fun v hv => by
          rcases Finset.mem_union.mp (hsub hv) with hv' | hv'
          · exact hv'
          · exact absurd hv (Finset.mem_sdiff.mp (hbσ hv')).2
        rcases ha with rfl | ha'
        · exact hσ₀ne.ne_empty (Finset.subset_empty.mp hσa)
        · exact ha'.2.2 (Finset.Subset.antisymm haσ hσa)
      · rw [h] at hsub
        have hσb : T \ σ₀ ⊆ b := fun v hv => by
          rcases Finset.mem_union.mp (hsub hv) with hv' | hv'
          · exact absurd (haσ hv') (Finset.mem_sdiff.mp hv).2
          · exact hv'
        rcases hb with rfl | hb'
        · exact hTσ₀.ne_empty (Finset.subset_empty.mp hσb)
        · exact hb'.2.2 (Finset.Subset.antisymm hbσ hσb)

theorem simplexAvoiding_singleton_eq_internalJoin [DecidableEq E] {T σ₀ : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hσ₀T : σ₀ ⊆ T) (hσ₀ne : σ₀.Nonempty)
    (hA : (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T)).faces ⊆
      (simplexComplex T hT).faces)
    (hB : (simplexComplex (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset)).faces ⊆
      (simplexComplex T hT).faces)
    (hunion : ∀ s ∈ (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T)).faces,
      ∀ t ∈ (simplexComplex (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset)).faces,
        s ∪ t ∈ (simplexComplex T hT).faces) :
    simplexAvoiding T hT {σ₀} =
      internalJoin (simplexComplex T hT)
        (simplexBoundary σ₀ (affineIndependent_of_subset hT hσ₀T))
        (simplexComplex (T \ σ₀) (affineIndependent_of_subset hT Finset.sdiff_subset))
        hA hB hunion := by
  ext s
  rw [mem_simplexAvoiding_faces_iff, mem_internalJoin_faces_iff]
  constructor
  · rintro ⟨hne, hsT, havoid⟩
    have h₁ : ¬σ₀ ⊆ s := havoid σ₀ (Finset.mem_singleton_self _)
    refine ⟨s ∩ σ₀, s ∩ (T \ σ₀), ?_, ?_, ?_, ?_⟩
    · rcases (s ∩ σ₀).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.inter_subset_right, h, fun heq => h₁ ?_⟩
        rw [← heq]
        exact Finset.inter_subset_left
    · rcases (s ∩ (T \ σ₀)).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.inter_subset_right⟩
    · obtain ⟨v, hv⟩ := hne
      by_cases hvσ : v ∈ σ₀
      · exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨hv, hvσ⟩⟩
      · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hsT hv, hvσ⟩⟩⟩
    · rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hσ₀T,
        Finset.inter_eq_left.mpr hsT]
  · rintro ⟨a, b, ha, hb, hne, rfl⟩
    have haσ : a ⊆ σ₀ := by
      rcases ha with rfl | h
      · exact Finset.empty_subset _
      · exact h.1
    have hbσ : b ⊆ T \ σ₀ := by
      rcases hb with rfl | h
      · exact Finset.empty_subset _
      · exact h.2
    refine ⟨?_, Finset.union_subset (haσ.trans hσ₀T) (hbσ.trans Finset.sdiff_subset), ?_⟩
    · rcases hne with h | h
      · exact h.mono Finset.subset_union_left
      · exact h.mono Finset.subset_union_right
    · intro σ hσ hsub
      rw [Finset.mem_singleton] at hσ
      rw [hσ] at hsub
      have hσa : σ₀ ⊆ a := fun v hv => by
        rcases Finset.mem_union.mp (hsub hv) with hv' | hv'
        · exact hv'
        · exact absurd hv (Finset.mem_sdiff.mp (hbσ hv')).2
      rcases ha with rfl | ha'
      · exact hσ₀ne.ne_empty (Finset.subset_empty.mp hσa)
      · exact ha'.2.2 (Finset.Subset.antisymm haσ hσa)

end SimplexInstances

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/JoinInternal.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StarJoin.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_of_mem_openSimplex_singleton {x v : E} (hx : x ∈ openSimplex {v}) : x = v := by
  obtain ⟨w, -, hw1, hwx⟩ := hx
  rw [Finset.sum_singleton] at hw1 hwx
  rw [← hwx, hw1, one_smul]

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces)

include ht

omit [DecidableEq E] in
theorem simplexBoundary_faces_subset_of_mem_faces :
    (simplexBoundary t (K.indep ht)).faces ⊆ K.faces := fun _ hs =>
  K.down_closed ht hs.1 hs.2.1

theorem union_mem_of_mem_simplexBoundary_of_mem_geometricLink :
    ∀ s ∈ (simplexBoundary t (K.indep ht)).faces,
      ∀ u ∈ (SimplicialComplex.geometricLink K t).faces, s ∪ u ∈ K.faces := by
  intro s hs u hu
  exact K.down_closed hu.2.2 (Finset.union_subset_union hs.1 subset_rfl)
    (hs.2.1.mono Finset.subset_union_left)

omit ht in
theorem disjoint_of_mem_simplexBoundary_of_mem_geometricLink
    {hT : AffineIndependent ℝ ((↑) : t → E)} :
    ∀ s ∈ (simplexBoundary t hT).faces, ∀ u ∈ (SimplicialComplex.geometricLink K t).faces,
      Disjoint s u :=
  fun _ hs _ hu => hu.2.1.mono_left hs.1

theorem starAvoiding_eq_internalJoin :
    starAvoiding K t = internalJoin K (simplexBoundary t (K.indep ht))
      (SimplicialComplex.geometricLink K t) (simplexBoundary_faces_subset_of_mem_faces K ht)
      (geometricLink_faces_subset K t)
      (union_mem_of_mem_simplexBoundary_of_mem_geometricLink K ht) := by
  ext u
  rw [mem_starAvoiding_faces_iff, mem_internalJoin_faces_iff]
  constructor
  · rintro ⟨hu, hut, htu⟩
    refine ⟨u ∩ t, u \ t, ?_, ?_, ?_, ?_⟩
    · rcases (u ∩ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨Finset.inter_subset_right, h, fun heq => htu ?_⟩
        rw [← heq]
        exact Finset.inter_subset_left
    · rcases (u \ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, Finset.disjoint_sdiff, ?_⟩
        rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
        exact hut
    · obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces hu
      by_cases hwt : w ∈ t
      · exact Or.inl ⟨w, Finset.mem_inter.mpr ⟨hw, hwt⟩⟩
      · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwt⟩⟩
    · rw [Finset.union_comm, Finset.sdiff_union_inter]
  · rintro ⟨s, r, hs, hr, hne, rfl⟩
    have hst : s ⊆ t := by
      rcases hs with rfl | hs
      · exact Finset.empty_subset t
      · exact hs.1
    have htr : t ∪ r ∈ K.faces := by
      rcases hr with rfl | hr
      · rwa [Finset.union_empty]
      · exact hr.2.2
    have hsub : s ∪ r ⊆ t ∪ r := Finset.union_subset_union hst subset_rfl
    refine ⟨K.down_closed htr hsub ?_, ?_, ?_⟩
    · rcases hne with h | h
      · exact h.mono Finset.subset_union_left
      · exact h.mono Finset.subset_union_right
    · have heq : s ∪ r ∪ t = t ∪ r := by
        ext w
        simp only [Finset.mem_union]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (hst h)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
      rwa [heq]
    · intro htsr
      have hts : t ⊆ s := by
        intro w hw
        rcases Finset.mem_union.mp (htsr hw) with h | h
        · exact h
        · exfalso
          rcases hr with rfl | hr
          · exact Finset.notMem_empty w h
          · exact Finset.disjoint_left.mp hr.2.1 hw h
      rcases hs with rfl | hs
      · exact (K.nonempty_of_mem_faces ht).ne_empty (Finset.subset_empty.mp hts)
      · exact hs.2.2 (Finset.Subset.antisymm hs.1 hts)

omit ht in
theorem starAvoiding_singleton (v : E) :
    starAvoiding K {v} = SimplicialComplex.geometricLink K {v} := by
  ext s
  rw [mem_starAvoiding_faces_iff, SimplicialComplex.mem_geometricLink_singleton,
    Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hs, hsv, hvs⟩
    exact ⟨K.nonempty_of_mem_faces hs, hvs, by rwa [Finset.insert_eq, Finset.union_comm]⟩
  · rintro ⟨hne, hvs, hins⟩
    refine ⟨K.down_closed hins (Finset.subset_insert v s) hne, ?_, hvs⟩
    rwa [Finset.insert_eq, Finset.union_comm] at hins

theorem exists_isPLHomeomorphOn_starAvoiding [FiniteDimensional ℝ E] [Finite K.faces] :
    ∃ f : E → E × E × ℝ, IsPLHomeomorphOn f (starAvoiding K t).space
      (joinComplex (simplexBoundary t (K.indep ht))
        (SimplicialComplex.geometricLink K t)).space := by
  have hfinA := (simplexBoundary_faces_finite t (K.indep ht)).to_subtype
  have hfin := (internalJoin_faces_finite K _ _ (simplexBoundary_faces_subset_of_mem_faces K ht)
    (geometricLink_faces_subset K t)
    (union_mem_of_mem_simplexBoundary_of_mem_geometricLink K ht)).to_subtype
  have hfinJ := (joinComplex_faces_finite (simplexBoundary t (K.indep ht))
    (SimplicialComplex.geometricLink K t)).to_subtype
  rw [starAvoiding_eq_internalJoin K ht]
  exact ⟨_, (isGlueIso_internalJoin K _ _ _ _ _
    (disjoint_of_mem_simplexBoundary_of_mem_geometricLink K)).isPLHomeomorphOn⟩

theorem isPLBall_geometricLink_of_isPLBall_geometricLink [FiniteDimensional ℝ E] [Finite K.faces]
    {x : E} (hx : x ∈ openSimplex t) {K' : Geometry.SimplicialComplex ℝ E} [Finite K'.faces]
    (hK' : IsSubdivision K' K) (hx' : {x} ∈ K'.faces) {k b : ℕ} (hcard : t.card = k + 1)
    (hball : IsPLBall b (SimplicialComplex.geometricLink K t).space) :
    IsPLBall (k + b) (SimplicialComplex.geometricLink K' {x}).space := by
  cases k with
  | zero =>
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain rfl := eq_of_mem_openSimplex_singleton hx
    rw [isPLBall_geometricLink_iff_of_isSubdivision hK' ht, Nat.zero_add]
    exact hball
  | succ k =>
    obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_geometricLink_starAvoiding K ht hx hK' hx'
    obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_starAvoiding K ht
    have hfinA := (simplexBoundary_faces_finite t (K.indep ht)).to_subtype
    have hsph : IsPLSphere k (simplexBoundary t (K.indep ht)).space := by
      rw [simplexBoundary_space t (K.indep ht) (by omega)]
      exact isPLSphere_biUnion_erase t (K.indep ht) hcard
    have h := (isPLBall_joinComplex_of_isPLSphere_of_isPLBall hsph hball).of_isPLHomeomorphOn
      (hf.trans hg).symm
    rwa [show k + b + 1 = k + 1 + b by omega] at h

theorem isPLSphere_geometricLink_of_isPLSphere_geometricLink [FiniteDimensional ℝ E]
    [Finite K.faces] {x : E} (hx : x ∈ openSimplex t) {K' : Geometry.SimplicialComplex ℝ E}
    [Finite K'.faces] (hK' : IsSubdivision K' K) (hx' : {x} ∈ K'.faces) {k b : ℕ}
    (hcard : t.card = k + 1) (hsph : IsPLSphere b (SimplicialComplex.geometricLink K t).space) :
    IsPLSphere (k + b) (SimplicialComplex.geometricLink K' {x}).space := by
  cases k with
  | zero =>
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain rfl := eq_of_mem_openSimplex_singleton hx
    rw [isPLSphere_geometricLink_iff_of_isSubdivision hK' ht, Nat.zero_add]
    exact hsph
  | succ k =>
    obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_geometricLink_starAvoiding K ht hx hK' hx'
    obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_starAvoiding K ht
    have hfinA := (simplexBoundary_faces_finite t (K.indep ht)).to_subtype
    have hsph' : IsPLSphere k (simplexBoundary t (K.indep ht)).space := by
      rw [simplexBoundary_space t (K.indep ht) (by omega)]
      exact isPLSphere_biUnion_erase t (K.indep ht) hcard
    have h := (isPLSphere_joinComplex_of_isPLSphere hsph' hsph).of_isPLHomeomorphOn
      (hf.trans hg).symm
    rwa [show k + b + 1 = k + 1 + b by omega] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StarJoin.lean ======
