-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/JoinBall.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedWeights.lean, DifferentialGeometry/Topology/PiecewiseLinear/FaceNeighborhoodBall.lean, DifferentialGeometry/Topology/PiecewiseLinear/FaceNeighborhoodLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/UpperLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodManifold.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.StarJoin
import Submission.DG.Topology.PiecewiseLinear.Derived
import Submission.DG.Topology.PiecewiseLinear.SimplexComplex
import Submission.DG.Topology.PiecewiseLinear.RadialProjection
import Submission.DG.Topology.PiecewiseLinear.SimplexAvoiding
import Submission.DG.Topology.PiecewiseLinear.BallSphereLink
import Submission.DG.Topology.PiecewiseLinear.ConeExtension
import Submission.DG.Topology.PiecewiseLinear.FaceLink
import Submission.DG.Topology.PiecewiseLinear.Mesh
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhood
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubdivision

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/JoinBall.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable (E F) in
def joinSwap : E × F × ℝ → F × E × ℝ := fun z => (z.2.1, z.1, 1 - z.2.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem joinSwap_joinFst (v : E) : joinSwap E F (joinFst E F v) = joinSnd F E v := by
  change ((0 : F), v, (1 : ℝ) - 0) = ((0 : F), v, (1 : ℝ))
  rw [sub_zero]

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem joinSwap_joinSnd (w : F) : joinSwap E F (joinSnd E F w) = joinFst F E w := by
  change (w, (0 : E), (1 : ℝ) - 1) = (w, (0 : E), (0 : ℝ))
  rw [sub_self]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem joinSwap_joinSwap (z : E × F × ℝ) : joinSwap F E (joinSwap E F z) = z := by
  change (z.1, z.2.1, (1 : ℝ) - (1 - z.2.2)) = z
  rw [sub_sub_cancel]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem image_joinSwap_image_joinFst [DecidableEq E] [DecidableEq F] (σ : Finset E) :
    (σ.image (joinFst E F)).image (joinSwap E F) = σ.image (joinSnd F E) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun v _ => joinSwap_joinFst v

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem image_joinSwap_image_joinSnd [DecidableEq E] [DecidableEq F] (τ : Finset F) :
    (τ.image (joinSnd E F)).image (joinSwap E F) = τ.image (joinFst F E) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun w _ => joinSwap_joinSnd w

theorem isGlueIso_joinComplex_swap [DecidableEq E] [DecidableEq F]
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F) :
    IsGlueIso (joinComplex K L) (joinComplex L K) (joinSwap E F) (joinSwap F E) where
  image₁ := by
    rintro s ⟨σ, τ, hσ, hτ, hne, rfl⟩
    rw [Finset.image_union, image_joinSwap_image_joinFst, image_joinSwap_image_joinSnd,
      Finset.union_comm]
    exact union_image_mem_joinComplex L K hτ hσ hne.symm
  image₂ := by
    rintro t ⟨τ, σ, hτ, hσ, hne, rfl⟩
    rw [Finset.image_union, image_joinSwap_image_joinFst, image_joinSwap_image_joinSnd,
      Finset.union_comm]
    exact union_image_mem_joinComplex K L hσ hτ hne.symm
  left _ _ _ _ := joinSwap_joinSwap _
  right _ _ _ _ := joinSwap_joinSwap _

theorem exists_isPLHomeomorphOn_joinComplex_swap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces] :
    ∃ f, IsPLHomeomorphOn f (joinComplex K L).space (joinComplex L K).space := by
  have hKL : Finite (joinComplex K L).faces := (joinComplex_faces_finite K L).to_subtype
  have hLK : Finite (joinComplex L K).faces := (joinComplex_faces_finite L K).to_subtype
  exact ⟨_, (isGlueIso_joinComplex_swap K L).isPLHomeomorphOn⟩

theorem joinComplex_simplexComplex_simplexComplex [DecidableEq E] [DecidableEq F] {σ : Finset E}
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) {τ : Finset F}
    (hτ : AffineIndependent ℝ ((↑) : τ → F)) :
    joinComplex (simplexComplex σ hσ) (simplexComplex τ hτ) =
      simplexComplex (σ.image (joinFst E F) ∪ τ.image (joinSnd E F))
        (affineIndependent_image_joinFst_union_image_joinSnd hσ hτ) := by
  ext t
  constructor
  · rintro ⟨σ', τ', hσ', hτ', hne, rfl⟩
    have hσ'σ : σ' ⊆ σ := by
      rcases hσ' with rfl | h
      · exact Finset.empty_subset σ
      · exact h.2
    have hτ'τ : τ' ⊆ τ := by
      rcases hτ' with rfl | h
      · exact Finset.empty_subset τ
      · exact h.2
    refine ⟨?_, Finset.union_subset_union (Finset.image_subset_image hσ'σ)
      (Finset.image_subset_image hτ'τ)⟩
    rcases hne with h | h
    · exact (h.image _).mono Finset.subset_union_left
    · exact (h.image _).mono Finset.subset_union_right
  · rintro ⟨htne, ht⟩
    refine ⟨σ.filter fun v => joinFst E F v ∈ t, τ.filter fun w => joinSnd E F w ∈ t, ?_, ?_, ?_,
      eq_image_filter_union_image_filter ht⟩
    · rcases (σ.filter fun v => joinFst E F v ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.filter_subset _ _⟩
    · rcases (τ.filter fun w => joinSnd E F w ∈ t).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.filter_subset _ _⟩
    · obtain ⟨z, hz⟩ := htne
      rcases Finset.mem_union.mp (ht hz) with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨hv, hz⟩⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hw, hz⟩⟩

theorem isPLBall_joinComplex_simplexComplex_simplexComplex [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] {σ : Finset E}
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) {τ : Finset F}
    (hτ : AffineIndependent ℝ ((↑) : τ → F)) {a b : ℕ} (hσcard : σ.card = a + 1)
    (hτcard : τ.card = b + 1) :
    IsPLBall (a + b + 1) (joinComplex (simplexComplex σ hσ) (simplexComplex τ hτ)).space := by
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hne : (σ.image (joinFst E F) ∪ τ.image (joinSnd E F)).Nonempty :=
    (hσne.image _).mono Finset.subset_union_left
  rw [joinComplex_simplexComplex_simplexComplex hσ hτ, simplexComplex_space _ _ hne]
  refine isPLBall_convexHull_of_affineIndependent _
    (affineIndependent_image_joinFst_union_image_joinSnd hσ hτ) ?_
  rw [card_image_joinFst_union_image_joinSnd]
  omega

theorem isPLBall_joinComplex_of_isPLBall_of_isPLBall [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b : ℕ} (hK : IsPLBall a K.space)
    (hL : IsPLBall b L.space) : IsPLBall (a + b + 1) (joinComplex K L).space := by
  obtain ⟨T, hT, f, hTcard, hf⟩ := exists_isPLHomeomorphOn_simplexComplex hK
  obtain ⟨S, hS, g, hScard, hg⟩ := exists_isPLHomeomorphOn_simplexComplex hL
  have hfinT : Finite (simplexComplex T hT).faces := (simplexComplex_faces_finite T hT).to_subtype
  have hfinS : Finite (simplexComplex S hS).faces := (simplexComplex_faces_finite S hS).to_subtype
  obtain ⟨h, hh⟩ := exists_isPLHomeomorphOn_joinComplex hf hg
  exact (isPLBall_joinComplex_simplexComplex_simplexComplex hT hS hTcard
    hScard).of_isPLHomeomorphOn hh

theorem isPLBall_joinComplex_of_isPLBall_of_isPLSphere [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    {L : Geometry.SimplicialComplex ℝ F} [Finite L.faces] {a b : ℕ} (hK : IsPLBall a K.space)
    (hL : IsPLSphere b L.space) : IsPLBall (a + b + 1) (joinComplex K L).space := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_joinComplex_swap L K
  have h := (isPLBall_joinComplex_of_isPLSphere_of_isPLBall hL hK).of_isPLHomeomorphOn hf
  have hab : b + a + 1 = a + b + 1 := by omega
  rwa [hab] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/JoinBall.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedWeights.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_min_of_chain {α : Type*} {d : Finset (Finset α)}
    (hd : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) (hne : d.Nonempty) : ∃ m ∈ d, ∀ s ∈ d, m ⊆ s := by
  obtain ⟨m, hm, hmin⟩ := d.exists_min_image Finset.card hne
  refine ⟨m, hm, fun s hs => ?_⟩
  rcases hd s hs m hm with hsm | hms
  · exact (Finset.eq_of_subset_of_card_le hsm (hmin s hs)).ge
  · exact hms

theorem centroid_eq_sum (s : Finset E) (hs : s.Nonempty) :
    s.centroid ℝ id = ∑ v ∈ s, (s.card : ℝ)⁻¹ • v := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
  exact Finset.sum_congr rfl fun v _ => by rw [Finset.centroidWeights_apply]; rfl

theorem weights_centroid [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {s : Finset E} (hsT : s ⊆ T) (hs : s.Nonempty)
    {v : E} (hv : v ∈ T) :
    weights T (s.centroid ℝ id) v = if v ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hmem : s.centroid ℝ id ∈ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hsT)
      (openSimplex_subset_convexHull s (centroid_mem_openSimplex hs))
  have h₁ : ∑ u ∈ T, (if u ∈ s then (s.card : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsT, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne']
  have h₂ : ∑ u ∈ T, (if u ∈ s then (s.card : ℝ)⁻¹ else 0) • u = s.centroid ℝ id := by
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsT]
    exact (centroid_eq_sum s hs).symm
  exact weights_eq hT hmem h₁ h₂ v hv

theorem weights_sum_centroid [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {μ : Finset E → ℝ} (hμ₀ : ∀ s ∈ d, 0 ≤ μ s)
    (hμ₁ : ∑ s ∈ d, μ s = 1) {v : E} (hv : v ∈ T) :
    weights T (∑ s ∈ d, μ s • s.centroid ℝ id) v =
      ∑ s ∈ d, if v ∈ s then μ s * (s.card : ℝ)⁻¹ else 0 := by
  have hp : ∀ s ∈ d, s.centroid ℝ id ∈ convexHull ℝ (T : Set E) := fun s hs =>
    convexHull_mono (Finset.coe_subset.mpr (hd s hs).2)
      (openSimplex_subset_convexHull s (centroid_mem_openSimplex (hd s hs).1))
  rw [weights_sum_smul hT d hp hμ₀ hμ₁ v hv]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [weights_centroid hT (hd s hs).2 (hd s hs).1 hv, mul_ite, mul_zero]

theorem weights_sum_centroid_le_of_mem_min {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {m : Finset E} (hm : m ∈ d) (hmin : ∀ s ∈ d, m ⊆ s)
    {μ : Finset E → ℝ} (hμ₀ : ∀ s ∈ d, 0 ≤ μ s) (hμ₁ : ∑ s ∈ d, μ s = 1) {v v₀ : E}
    (hv : v ∈ T) (hv₀ : v₀ ∈ m) :
    weights T (∑ s ∈ d, μ s • s.centroid ℝ id) v ≤
      weights T (∑ s ∈ d, μ s • s.centroid ℝ id) v₀ := by
  classical
  rw [weights_sum_centroid hT hd hμ₀ hμ₁ hv,
    weights_sum_centroid hT hd hμ₀ hμ₁ ((hd m hm).2 hv₀)]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [ite_eq_left (hmin s hs hv₀)]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hμ₀ s hs) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem weights_sum_centroid_lt_of_notMem_min {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {m : Finset E} (hm : m ∈ d) (hmin : ∀ s ∈ d, m ⊆ s)
    {μ : Finset E → ℝ} (hμ₀ : ∀ s ∈ d, 0 ≤ μ s) (hμ₁ : ∑ s ∈ d, μ s = 1) (hμm : 0 < μ m)
    {v v₀ : E} (hv : v ∈ T) (hvm : v ∉ m) (hv₀ : v₀ ∈ m) :
    weights T (∑ s ∈ d, μ s • s.centroid ℝ id) v <
      weights T (∑ s ∈ d, μ s • s.centroid ℝ id) v₀ := by
  classical
  rw [weights_sum_centroid hT hd hμ₀ hμ₁ hv,
    weights_sum_centroid hT hd hμ₀ hμ₁ ((hd m hm).2 hv₀)]
  refine Finset.sum_lt_sum (fun s hs => ?_) ⟨m, hm, ?_⟩
  · rw [ite_eq_left (hmin s hs hv₀)]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hμ₀ s hs) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [ite_eq_right hvm, ite_eq_left hv₀]
    exact mul_pos hμm (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (hd m hm).1)))

theorem exists_weights_of_mem_openSimplex_image [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hdf : IsFlag (simplexComplex T hT) d) {x : E}
    (hx : x ∈ openSimplex (d.image fun s => s.centroid ℝ id)) :
    ∃ μ : Finset E → ℝ, (∀ s ∈ d, 0 < μ s) ∧ ∑ s ∈ d, μ s = 1 ∧
      ∑ s ∈ d, μ s • s.centroid ℝ id = x :=
  (mem_openSimplex_image_iff (hdf.injOn (simplexComplex T hT)
    (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT)))).mp hx

theorem weights_lt_of_notMem_min [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hdf : IsFlag (simplexComplex T hT) d) {m : Finset E} (hm : m ∈ d)
    (hmin : ∀ s ∈ d, m ⊆ s) {x : E}
    (hx : x ∈ openSimplex (d.image fun s => s.centroid ℝ id)) :
    ∀ v ∈ T, v ∉ m → ∀ v₀ ∈ m, weights T x v < weights T x v₀ := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := exists_weights_of_mem_openSimplex_image hT hdf hx
  have hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T := fun s hs =>
    (mem_simplexComplex_faces_iff T hT).mp (hdf.mem_faces hs)
  intro v hv hvm v₀ hv₀
  rw [← hμx]
  exact weights_sum_centroid_lt_of_notMem_min hT hd hm hmin (fun s hs => (hμ₀ s hs).le) hμ₁
    (hμ₀ m hm) hv hvm hv₀

theorem weights_eq_of_mem_min [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hdf : IsFlag (simplexComplex T hT) d) {m : Finset E} (hm : m ∈ d)
    (hmin : ∀ s ∈ d, m ⊆ s) {x : E}
    (hx : x ∈ openSimplex (d.image fun s => s.centroid ℝ id)) :
    ∀ v ∈ m, ∀ v₀ ∈ m, weights T x v = weights T x v₀ := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := exists_weights_of_mem_openSimplex_image hT hdf hx
  have hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T := fun s hs =>
    (mem_simplexComplex_faces_iff T hT).mp (hdf.mem_faces hs)
  intro v hv v₀ hv₀
  rw [← hμx, weights_sum_centroid hT hd (fun s hs => (hμ₀ s hs).le) hμ₁ ((hd m hm).2 hv),
    weights_sum_centroid hT hd (fun s hs => (hμ₀ s hs).le) hμ₁ ((hd m hm).2 hv₀)]
  exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_left (hmin s hs hv), ite_eq_left (hmin s hs hv₀)]

def faceNeighborhoodFaces [DecidableEq E] (T : Finset E) (f : Finset E) : Set (Finset E) :=
  {u | ∃ d : Finset (Finset E), (∀ s ∈ d, s.Nonempty ∧ s ⊆ T) ∧
    (∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) ∧ d.Nonempty ∧ (∀ s ∈ d, (s ∩ f).Nonempty) ∧
    u = d.image fun s => s.centroid ℝ id}

theorem faceNeighborhoodFaces_subset [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) :
    faceNeighborhoodFaces T f ⊆ (barycentricSubdivision (simplexComplex T hT)).faces := by
  rintro u ⟨d, hd, hchain, hne, -, rfl⟩
  exact ⟨d, ⟨fun s hs => hd s hs, hchain⟩, hne, rfl⟩

def faceNeighborhood [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (f : Finset E) : Geometry.SimplicialComplex ℝ E where
  faces := faceNeighborhoodFaces T f
  isRelLowerSet_faces := by
    rintro u ⟨d, hd, hchain, hne, hmeet, rfl⟩
    refine ⟨hne.image _, fun u' hu' hu'ne => ?_⟩
    refine ⟨d.filter fun s => s.centroid ℝ id ∈ u',
      fun s hs => hd s (Finset.mem_of_mem_filter s hs),
      fun s hs t ht => hchain s (Finset.mem_of_mem_filter s hs) t (Finset.mem_of_mem_filter t ht),
      ?_, fun s hs => hmeet s (Finset.mem_of_mem_filter s hs), (image_filter_mem_eq hu').symm⟩
    obtain ⟨p, hp⟩ := hu'ne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hu' hp)
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
  indep hs := (barycentricSubdivision (simplexComplex T hT)).indep
    (faceNeighborhoodFaces_subset T hT f hs)
  inter_subset_convexHull hs ht :=
    (barycentricSubdivision (simplexComplex T hT)).inter_subset_convexHull
      (faceNeighborhoodFaces_subset T hT f hs) (faceNeighborhoodFaces_subset T hT f ht)

theorem mem_faceNeighborhood_faces_iff [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) {u : Finset E} :
    u ∈ (faceNeighborhood T hT f).faces ↔ ∃ d : Finset (Finset E),
      (∀ s ∈ d, s.Nonempty ∧ s ⊆ T) ∧ (∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) ∧ d.Nonempty ∧
        (∀ s ∈ d, (s ∩ f).Nonempty) ∧ u = d.image fun s => s.centroid ℝ id := Iff.rfl

theorem faceNeighborhood_faces_subset [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) :
    (faceNeighborhood T hT f).faces ⊆ (barycentricSubdivision (simplexComplex T hT)).faces :=
  faceNeighborhoodFaces_subset T hT f

theorem faceNeighborhood_faces_finite [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) :
    (faceNeighborhood T hT f).faces.Finite := by
  refine (Set.toFinite ((((T.powerset.image fun s => s.centroid ℝ id).powerset) :
    Finset (Finset E)) : Set (Finset E))).subset ?_
  rintro u ⟨d, hd, -, -, -, rfl⟩
  refine Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun p hp => ?_)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr (hd s hs).2)

theorem mem_faceNeighborhood_space_iff [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty)
    {x : E} :
    x ∈ (faceNeighborhood T hT f).space ↔
      x ∈ convexHull ℝ (T : Set E) ∧ ∃ v ∈ f, ∀ w ∈ T, weights T x w ≤ weights T x v := by
  obtain ⟨v₁, hv₁⟩ := hf
  have hTne : T.Nonempty := ⟨v₁, hfT hv₁⟩
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := (faceNeighborhood T hT f).mem_space_iff.mp hx
    obtain ⟨d, hd, hchain, hne, hmeet, rfl⟩ := hu
    have hflag : IsFlag (simplexComplex T hT) d := ⟨fun s hs => hd s hs, hchain⟩
    refine ⟨convexHull_image_subset (simplexComplex T hT)
      (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT)) hflag
      (fun s hs => (hd s hs).2) hxu, ?_⟩
    obtain ⟨m, hm, hmin⟩ := exists_min_of_chain hchain hne
    obtain ⟨v, hv⟩ := hmeet m hm
    rw [Finset.mem_inter] at hv
    refine ⟨v, hv.2, ?_⟩
    obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp hxu
    have hinj : Set.InjOn (fun s : Finset E => s.centroid ℝ id) (d : Set (Finset E)) :=
      hflag.injOn (simplexComplex T hT)
        (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT))
    have himg₁ : ∑ p ∈ d.image fun s => s.centroid ℝ id, w p =
        ∑ s ∈ d, w (s.centroid ℝ id) := Finset.sum_image hinj
    have himg₂ : ∑ p ∈ d.image fun s => s.centroid ℝ id, w p • p =
        ∑ s ∈ d, w (s.centroid ℝ id) • s.centroid ℝ id := Finset.sum_image hinj
    have hμ₀ : ∀ s ∈ d, 0 ≤ w (s.centroid ℝ id) := fun s hs =>
      hw₀ _ (Finset.mem_image_of_mem _ hs)
    have hμx : ∑ s ∈ d, w (s.centroid ℝ id) • s.centroid ℝ id = x := himg₂.symm.trans hwx
    intro q hq
    rw [← hμx]
    exact weights_sum_centroid_le_of_mem_min hT hd hm hmin hμ₀ (himg₁.symm.trans hw₁) hq hv.1
  · rintro ⟨hxT, v, hvf, hmax⟩
    have hxsp : x ∈ (barycentricSubdivision (simplexComplex T hT)).space := by
      rw [(barycentricSubdivision_isSubdivision (simplexComplex T hT)).space_eq]
      exact (simplexComplex T hT).convexHull_subset_space ⟨hTne, Finset.Subset.refl T⟩ hxT
    obtain ⟨u, hu, hxu⟩ :=
      exists_face_mem_openSimplex (barycentricSubdivision (simplexComplex T hT)) hxsp
    obtain ⟨d, hflag, hne, rfl⟩ := (mem_derived_faces_iff (simplexComplex T hT)
      (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT))).mp hu
    have hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T := fun s hs =>
      (mem_simplexComplex_faces_iff T hT).mp (hflag.mem_faces hs)
    obtain ⟨m, hm, hmin⟩ := exists_min_of_chain hflag.2 hne
    have hvm : v ∈ m := by
      by_contra hvm
      obtain ⟨v₀, hv₀⟩ := (hd m hm).1
      exact absurd (hmax v₀ ((hd m hm).2 hv₀))
        (not_le.mpr (weights_lt_of_notMem_min hT hflag hm hmin hxu v (hfT hvf) hvm v₀ hv₀))
    refine (faceNeighborhood T hT f).mem_space_iff.mpr
      ⟨d.image fun s => s.centroid ℝ id, ⟨d, hd, hflag.2, hne, fun s hs =>
        ⟨v, Finset.mem_inter.mpr ⟨hmin s hs hvm, hvf⟩⟩, rfl⟩, ?_⟩
    exact openSimplex_subset_convexHull _ hxu

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedWeights.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FaceNeighborhoodBall.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def faceRadialFrontierFaces [DecidableEq E] (T : Finset E) (f : Finset E) : Set (Finset E) :=
  {u | ∃ d : Finset (Finset E), (∀ s ∈ d, s.Nonempty ∧ s ⊆ T) ∧
    (∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) ∧ d.Nonempty ∧ (∀ s ∈ d, (s ∩ f).Nonempty) ∧
    ((∀ s ∈ d, (s ∩ (T \ f)).Nonempty) ∨ ∃ v ∈ f, ∀ s ∈ d, v ∉ s) ∧
    u = d.image fun s => s.centroid ℝ id}

theorem faceRadialFrontierFaces_subset [DecidableEq E] (T : Finset E) (f : Finset E) :
    faceRadialFrontierFaces T f ⊆ faceNeighborhoodFaces T f := by
  rintro u ⟨d, hd, hchain, hne, hmeet, -, rfl⟩
  exact ⟨d, hd, hchain, hne, hmeet, rfl⟩

def faceRadialFrontier [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (f : Finset E) : Geometry.SimplicialComplex ℝ E where
  faces := faceRadialFrontierFaces T f
  isRelLowerSet_faces := by
    rintro u ⟨d, hd, hchain, hne, hmeet, htype, rfl⟩
    refine ⟨hne.image _, fun u' hu' hu'ne => ?_⟩
    refine ⟨d.filter fun s => s.centroid ℝ id ∈ u',
      fun s hs => hd s (Finset.mem_of_mem_filter s hs),
      fun s hs t ht => hchain s (Finset.mem_of_mem_filter s hs) t (Finset.mem_of_mem_filter t ht),
      ?_, fun s hs => hmeet s (Finset.mem_of_mem_filter s hs), ?_,
      (image_filter_mem_eq hu').symm⟩
    · obtain ⟨q, hq⟩ := hu'ne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hu' hq)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hq⟩⟩
    · rcases htype with hM | ⟨v, hvf, hv⟩
      · exact Or.inl fun s hs => hM s (Finset.mem_of_mem_filter s hs)
      · exact Or.inr ⟨v, hvf, fun s hs => hv s (Finset.mem_of_mem_filter s hs)⟩
  indep hs := (faceNeighborhood T hT f).indep (faceRadialFrontierFaces_subset T f hs)
  inter_subset_convexHull hs ht :=
    (faceNeighborhood T hT f).inter_subset_convexHull (faceRadialFrontierFaces_subset T f hs)
      (faceRadialFrontierFaces_subset T f ht)

theorem mem_faceRadialFrontier_faces_iff [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) {u : Finset E} :
    u ∈ (faceRadialFrontier T hT f).faces ↔ ∃ d : Finset (Finset E),
      (∀ s ∈ d, s.Nonempty ∧ s ⊆ T) ∧ (∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) ∧ d.Nonempty ∧
        (∀ s ∈ d, (s ∩ f).Nonempty) ∧
        ((∀ s ∈ d, (s ∩ (T \ f)).Nonempty) ∨ ∃ v ∈ f, ∀ s ∈ d, v ∉ s) ∧
        u = d.image fun s => s.centroid ℝ id := Iff.rfl

theorem faceRadialFrontier_faces_subset [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) :
    (faceRadialFrontier T hT f).faces ⊆ (faceNeighborhood T hT f).faces :=
  faceRadialFrontierFaces_subset T f

theorem faceRadialFrontier_faces_finite [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) :
    (faceRadialFrontier T hT f).faces.Finite :=
  (faceNeighborhood_faces_finite T hT f).subset (faceRadialFrontier_faces_subset T hT f)

theorem faceRadialFrontier_space_subset [DecidableEq E] (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (f : Finset E) :
    (faceRadialFrontier T hT f).space ⊆ (faceNeighborhood T hT f).space := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := (faceRadialFrontier T hT f).mem_space_iff.mp hx
  exact (faceNeighborhood T hT f).convexHull_subset_space
    (faceRadialFrontier_faces_subset T hT f hu) hxu

theorem weights_sum_centroid_of_sum_eq_one [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {a : Finset E → ℝ} (ha : ∑ s ∈ d, a s = 1)
    (hx : ∑ s ∈ d, a s • s.centroid ℝ id ∈ convexHull ℝ (T : Set E)) {v : E} (hv : v ∈ T) :
    weights T (∑ s ∈ d, a s • s.centroid ℝ id) v =
      ∑ s ∈ d, if v ∈ s then a s * (s.card : ℝ)⁻¹ else 0 := by
  have hcard : ∀ s ∈ d, ((s.card : ℝ)) ≠ 0 := fun s hs =>
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (hd s hs).1)).ne'
  refine weights_eq hT hx (w := fun u => ∑ s ∈ d, if u ∈ s then a s * (s.card : ℝ)⁻¹ else 0)
    ?_ ?_ v hv
  · rw [Finset.sum_comm, ← ha]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hd s hs).2, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, mul_comm (s.card : ℝ) (a s), mul_assoc, mul_inv_cancel₀ (hcard s hs), mul_one]
  · simp_rw [Finset.sum_smul, Finset.sum_comm (s := T)]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp_rw [ite_smul, zero_smul, mul_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hd s hs).2, ← Finset.smul_sum,
      centroid_eq_sum s (hd s hs).1]

theorem centroid_mem_convexHull_of_subset {T : Finset E} {f : Finset E} (hfT : f ⊆ T)
    (hf : f.Nonempty) : f.centroid ℝ id ∈ convexHull ℝ (T : Set E) :=
  convexHull_mono (Finset.coe_subset.mpr hfT)
    (openSimplex_subset_convexHull f (centroid_mem_openSimplex hf))

theorem weights_centroid_of_mem {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty) {v : E} (hv : v ∈ f) :
    weights T (f.centroid ℝ id) v = (f.card : ℝ)⁻¹ := by
  classical
  rw [weights_centroid hT hfT hf (hfT hv), ite_eq_left hv]

theorem weights_centroid_of_notMem {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty) {v : E} (hv : v ∈ T) (hvf : v ∉ f) :
    weights T (f.centroid ℝ id) v = 0 := by
  classical
  rw [weights_centroid hT hfT hf hv, ite_eq_right hvf]

theorem exists_weights_of_mem_convexHull_image [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {x : E}
    (hx : x ∈ convexHull ℝ ((d.image fun s => s.centroid ℝ id : Finset E) : Set E)) :
    ∃ μ : Finset E → ℝ, (∀ s ∈ d, 0 ≤ μ s) ∧ ∑ s ∈ d, μ s = 1 ∧
      ∑ s ∈ d, μ s • s.centroid ℝ id = x := by
  obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp hx
  have hinj : Set.InjOn (fun s : Finset E => s.centroid ℝ id) (d : Set (Finset E)) :=
    (injOn_faces_of_mem_openSimplex (simplexComplex T hT)
      (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT))).mono
      fun s hs => hd s (Finset.mem_coe.mp hs)
  have h₁ : ∑ p ∈ d.image fun s => s.centroid ℝ id, w p = ∑ s ∈ d, w (s.centroid ℝ id) :=
    Finset.sum_image hinj
  have h₂ : ∑ p ∈ d.image fun s => s.centroid ℝ id, w p • p =
      ∑ s ∈ d, w (s.centroid ℝ id) • s.centroid ℝ id := Finset.sum_image hinj
  exact ⟨fun s => w (s.centroid ℝ id), fun s hs => hw₀ _ (Finset.mem_image_of_mem _ hs),
    h₁.symm.trans hw₁, h₂.symm.trans hwx⟩

theorem weights_le_of_mem_convexHull_image [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {m : Finset E} (hm : m ∈ d) (hmin : ∀ s ∈ d, m ⊆ s)
    {x : E} (hx : x ∈ convexHull ℝ ((d.image fun s => s.centroid ℝ id : Finset E) : Set E))
    {v v₀ : E} (hv : v ∈ T) (hv₀ : v₀ ∈ m) : weights T x v ≤ weights T x v₀ := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := exists_weights_of_mem_convexHull_image hT hd hx
  rw [← hμx]
  exact weights_sum_centroid_le_of_mem_min hT hd hm hmin hμ₀ hμ₁ hv hv₀

theorem weights_eq_zero_of_mem_convexHull_image [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {d : Finset (Finset E)}
    (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) {x : E}
    (hx : x ∈ convexHull ℝ ((d.image fun s => s.centroid ℝ id : Finset E) : Set E)) {v : E}
    (hv : v ∈ T) (hvd : ∀ s ∈ d, v ∉ s) : weights T x v = 0 := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := exists_weights_of_mem_convexHull_image hT hd hx
  rw [← hμx, weights_sum_centroid hT hd hμ₀ hμ₁ hv]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right (hvd s hs)

theorem exists_of_mem_faceRadialFrontier_space [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) {x : E}
    (hx : x ∈ (faceRadialFrontier T hT f).space) :
    (∃ w ∈ T \ f, ∀ v ∈ T, weights T x v ≤ weights T x w) ∨ ∃ v ∈ f, weights T x v = 0 := by
  obtain ⟨u, ⟨d, hd, hchain, hne, -, htype, rfl⟩, hxu⟩ :=
    (faceRadialFrontier T hT f).mem_space_iff.mp hx
  rcases htype with hM | ⟨v, hvf, hvd⟩
  · obtain ⟨m, hm, hmin⟩ := exists_min_of_chain hchain hne
    obtain ⟨w, hw⟩ := hM m hm
    rw [Finset.mem_inter] at hw
    exact Or.inl ⟨w, hw.2,
      fun v hv => weights_le_of_mem_convexHull_image hT hd hm hmin hxu hv hw.1⟩
  · exact Or.inr ⟨v, hvf, weights_eq_zero_of_mem_convexHull_image hT hd hxu (hfT hvf) hvd⟩

theorem notMem_faceRadialFrontier_space [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty) :
    f.centroid ℝ id ∉ (faceRadialFrontier T hT f).space := by
  intro hp
  have hk : (0 : ℝ) < (f.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hf)
  obtain ⟨v₀, hv₀⟩ := id hf
  rcases exists_of_mem_faceRadialFrontier_space hT hfT hp with ⟨w, hw, hmax⟩ | ⟨v, hvf, hv0⟩
  · rw [Finset.mem_sdiff] at hw
    have h1 := hmax v₀ (hfT hv₀)
    rw [weights_centroid_of_mem hT hfT hf hv₀,
      weights_centroid_of_notMem hT hfT hf hw.1 hw.2] at h1
    exact absurd h1 (not_le.mpr (inv_pos.mpr hk))
  · rw [weights_centroid_of_mem hT hfT hf hvf] at hv0
    exact (inv_pos.mpr hk).ne' hv0

theorem not_radial_lt_one_faceRadialFrontier [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty)
    {x y : E} (hx : x ∈ (faceRadialFrontier T hT f).space)
    (hy : y ∈ (faceRadialFrontier T hT f).space) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hyx : y = f.centroid ℝ id + t • (x - f.centroid ℝ id)) : False := by
  have hk : (0 : ℝ) < (f.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hf)
  have hkpos : (0 : ℝ) < (f.card : ℝ)⁻¹ := inv_pos.mpr hk
  have hp : f.centroid ℝ id ∈ convexHull ℝ (T : Set E) := centroid_mem_convexHull_of_subset hfT hf
  obtain ⟨hxT, v₁, hv₁f, hv₁max⟩ := (mem_faceNeighborhood_space_iff hT hfT hf).mp
    (faceRadialFrontier_space_subset T hT f hx)
  have hcombo : ∀ v ∈ T,
      weights T y v = (1 - t) * weights T (f.centroid ℝ id) v + t * weights T x v := by
    intro v hv
    rw [hyx, add_smul_sub_eq_combo]
    exact weights_combo hT hp hxT (by linarith) ht0.le (by ring) v hv
  rcases exists_of_mem_faceRadialFrontier_space hT hfT hy with ⟨w, hw, hmax⟩ | ⟨v, hvf, hv0⟩
  · rw [Finset.mem_sdiff] at hw
    have h1 := hmax v₁ (hfT hv₁f)
    rw [hcombo v₁ (hfT hv₁f), hcombo w hw.1, weights_centroid_of_mem hT hfT hf hv₁f,
      weights_centroid_of_notMem hT hfT hf hw.1 hw.2] at h1
    have h2 := hv₁max w hw.1
    linarith [mul_pos (show (0 : ℝ) < 1 - t by linarith) hkpos,
      mul_nonneg ht0.le (sub_nonneg.mpr h2)]
  · rw [hcombo v (hfT hvf), weights_centroid_of_mem hT hfT hf hvf] at hv0
    linarith [mul_pos (show (0 : ℝ) < 1 - t by linarith) hkpos,
      mul_nonneg ht0.le (weights_nonneg hxT (hfT hvf))]

theorem isRadiallyInjective_faceRadialFrontier [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty) :
    IsRadiallyInjective (f.centroid ℝ id) (faceRadialFrontier T hT f).space := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with h | h | h
  · exact (not_radial_lt_one_faceRadialFrontier hT hfT hf hx hy ht h hyx).elim
  · rw [hyx, h, one_smul, add_sub_cancel]
  · have hxy : x = f.centroid ℝ id + t⁻¹ • (y - f.centroid ℝ id) := by
      rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (not_radial_lt_one_faceRadialFrontier hT hfT hf hy hx (inv_pos.mpr ht)
      (inv_lt_one_of_one_lt₀ h) hxy).elim

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem notMem_of_faceRadialFrontier_type [DecidableEq E] {T f : Finset E}
    {d : Finset (Finset E)}
    (htype : (∀ s ∈ d, (s ∩ (T \ f)).Nonempty) ∨ ∃ v ∈ f, ∀ s ∈ d, v ∉ s) : f ∉ d := by
  intro hfd
  rcases htype with hM | ⟨v, hvf, hvd⟩
  · obtain ⟨w, hw⟩ := hM f hfd
    rw [Finset.mem_inter, Finset.mem_sdiff] at hw
    exact hw.2.2 hw.1
  · exact hvd f hfd hvf

theorem centroid_notMem_image [DecidableEq E] {T f : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hfT : f ⊆ T) (hf : f.Nonempty)
    {d : Finset (Finset E)} (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T) (hfd : f ∉ d) :
    f.centroid ℝ id ∉ d.image fun s => s.centroid ℝ id := by
  intro hmem
  obtain ⟨s, hs, hsf⟩ := Finset.mem_image.mp hmem
  have hinj := injOn_faces_of_mem_openSimplex (simplexComplex T hT)
    (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT))
  have hsf' : s = f := hinj (hd s hs) ⟨hf, hfT⟩ hsf
  exact hfd (hsf' ▸ hs)

theorem affineIndependent_insert_centroid [DecidableEq E] {T f : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hfT : f ⊆ T) (hf : f.Nonempty)
    {d : Finset (Finset E)} (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T)
    (hchain : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) (hne : d.Nonempty)
    (hmeet : ∀ s ∈ d, (s ∩ f).Nonempty)
    (htype : (∀ s ∈ d, (s ∩ (T \ f)).Nonempty) ∨ ∃ v ∈ f, ∀ s ∈ d, v ∉ s)
    (hindep : AffineIndependent ℝ ((↑) : (d.image fun s => s.centroid ℝ id) → E)) :
    AffineIndependent ℝ
      ((↑) : {x // x ∈ insert (f.centroid ℝ id) (d.image fun s => s.centroid ℝ id)} → E) := by
  have hk : (0 : ℝ) < (f.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hf)
  have hp := centroid_notMem_image hT hfT hf hd (notMem_of_faceRadialFrontier_type htype)
  rw [affineIndependent_insert_iff hp hindep]
  rintro ⟨b, hb1, hbp⟩
  have hinj : Set.InjOn (fun s : Finset E => s.centroid ℝ id) (d : Set (Finset E)) :=
    (injOn_faces_of_mem_openSimplex (simplexComplex T hT)
      (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT))).mono
      fun s hs => hd s (Finset.mem_coe.mp hs)
  have e₁ : ∑ p ∈ d.image fun s => s.centroid ℝ id, b p = ∑ s ∈ d, b (s.centroid ℝ id) :=
    Finset.sum_image hinj
  have e₂ : ∑ p ∈ d.image fun s => s.centroid ℝ id, b p • p =
      ∑ s ∈ d, b (s.centroid ℝ id) • s.centroid ℝ id := Finset.sum_image hinj
  have h1 : ∑ s ∈ d, b (s.centroid ℝ id) = 1 := e₁.symm.trans hb1
  have h2 : ∑ s ∈ d, b (s.centroid ℝ id) • s.centroid ℝ id = f.centroid ℝ id :=
    e₂.symm.trans hbp
  have hmem : ∑ s ∈ d, b (s.centroid ℝ id) • s.centroid ℝ id ∈ convexHull ℝ (T : Set E) := by
    rw [h2]
    exact centroid_mem_convexHull_of_subset hfT hf
  have hw : ∀ v ∈ T, weights T (f.centroid ℝ id) v =
      ∑ s ∈ d, if v ∈ s then b (s.centroid ℝ id) * (s.card : ℝ)⁻¹ else 0 := fun v hv => by
    rw [← h2]
    exact weights_sum_centroid_of_sum_eq_one hT hd h1 hmem hv
  rcases htype with hM | ⟨v, hvf, hvd⟩
  · obtain ⟨m, hm, hmin⟩ := exists_min_of_chain hchain hne
    obtain ⟨v, hv⟩ := hmeet m hm
    rw [Finset.mem_inter] at hv
    obtain ⟨w, hwm⟩ := hM m hm
    rw [Finset.mem_inter, Finset.mem_sdiff] at hwm
    have g₁ := hw v (hfT hv.2)
    have g₂ := hw w hwm.2.1
    rw [weights_centroid_of_mem hT hfT hf hv.2,
      Finset.sum_congr rfl fun s hs => ite_eq_left (hmin s hs hv.1)] at g₁
    rw [weights_centroid_of_notMem hT hfT hf hwm.2.1 hwm.2.2,
      Finset.sum_congr rfl fun s hs => ite_eq_left (hmin s hs hwm.1)] at g₂
    exact (inv_pos.mpr hk).ne' (g₁.trans g₂.symm)
  · have g₁ := hw v (hfT hvf)
    rw [weights_centroid_of_mem hT hfT hf hvf,
      Finset.sum_congr rfl fun s hs => ite_eq_right (hvd s hs), Finset.sum_const_zero] at g₁
    exact (inv_pos.mpr hk).ne' g₁

theorem isConeBase_faceRadialFrontier [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty) :
    IsConeBase (f.centroid ℝ id) (faceRadialFrontier T hT f) where
  notMem_space := notMem_faceRadialFrontier_space hT hfT hf
  indep := by
    rintro u hu
    obtain ⟨d, hd, hchain, hne, hmeet, htype, rfl⟩ := hu
    have h : AffineIndependent ℝ ((↑) : ((insert (f.centroid ℝ id)
        (d.image fun s => s.centroid ℝ id) : Finset E) : Set E) → E) :=
      affineIndependent_insert_centroid hT hfT hf hd hchain hne hmeet htype
        ((faceRadialFrontier T hT f).indep ⟨d, hd, hchain, hne, hmeet, htype, rfl⟩)
    rwa [Finset.coe_insert] at h
  radial := isRadiallyInjective_faceRadialFrontier hT hfT hf

theorem smul_add_smul_sub_smul_eq {A B : E} {k r n : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) (hn : n ≠ 0)
    (hc : r + k = n) : k⁻¹ • A + (n / r) • (n⁻¹ • (B + A) - k⁻¹ • A) = r⁻¹ • B := by
  subst hc
  have h1 : k⁻¹ + (r + k) / r * (r + k)⁻¹ - (r + k) / r * k⁻¹ = 0 := by
    field_simp
    ring
  have h2 : (r + k) / r * (r + k)⁻¹ = r⁻¹ := by
    field_simp
  have expand : k⁻¹ • A + ((r + k) / r) • ((r + k)⁻¹ • (B + A) - k⁻¹ • A)
      = (k⁻¹ + (r + k) / r * (r + k)⁻¹ - (r + k) / r * k⁻¹) • A
        + ((r + k) / r * (r + k)⁻¹) • B := by
    simp only [smul_sub, smul_add, smul_smul, add_smul, sub_smul]
    abel
  rw [expand, h1, h2, zero_smul, zero_add]

theorem centroid_sdiff_eq_add_smul_sub [DecidableEq E] {s f : Finset E} (hfs : f ⊆ s)
    (hf : f.Nonempty) (hne : f ≠ s) :
    f.centroid ℝ id + ((s.card : ℝ) / ((s \ f).card : ℝ)) • (s.centroid ℝ id - f.centroid ℝ id)
      = (s \ f).centroid ℝ id := by
  have hg : (s \ f).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hfs h)
  have hs : s.Nonempty := hf.mono hfs
  have hcard : ((s \ f).card : ℝ) + (f.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hfs
  have hsum : ∑ v ∈ s \ f, v + ∑ v ∈ f, v = ∑ v ∈ s, v := Finset.sum_sdiff hfs
  have hAf : ∑ v ∈ f, ((f.card : ℝ))⁻¹ • v = ((f.card : ℝ))⁻¹ • ∑ v ∈ f, v := Finset.smul_sum.symm
  have hAs : ∑ v ∈ s, ((s.card : ℝ))⁻¹ • v = ((s.card : ℝ))⁻¹ • ∑ v ∈ s, v := Finset.smul_sum.symm
  have hAg : ∑ v ∈ s \ f, (((s \ f).card : ℝ))⁻¹ • v
      = (((s \ f).card : ℝ))⁻¹ • ∑ v ∈ s \ f, v := Finset.smul_sum.symm
  rw [centroid_eq_sum f hf, centroid_eq_sum s hs, centroid_eq_sum (s \ f) hg, hAf, hAs, hAg,
    ← hsum]
  exact smul_add_smul_sub_smul_eq (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hf).ne')
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hg).ne')
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne') hcard

theorem exists_max_of_chain {α : Type*} {d : Finset (Finset α)}
    (hd : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) (hne : d.Nonempty) : ∃ m ∈ d, ∀ s ∈ d, s ⊆ m := by
  obtain ⟨m, hm, hmax⟩ := d.exists_max_image Finset.card hne
  refine ⟨m, hm, fun s hs => ?_⟩
  rcases hd s hs m hm with hsm | hms
  · exact hsm
  · exact (Finset.eq_of_subset_of_card_le hms (hmax s hs)).ge

theorem exists_ray_centroid_mem_convexHull [DecidableEq E] {f s τ : Finset E} (hfs : f ⊆ s)
    (hf : f.Nonempty) (hne : f ≠ s) (hsub : s \ f ⊆ τ) :
    ∃ σ : ℝ, 0 < σ ∧
      f.centroid ℝ id + σ • (s.centroid ℝ id - f.centroid ℝ id) ∈ convexHull ℝ (τ : Set E) := by
  have hg : (s \ f).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hne (Finset.Subset.antisymm hfs h)
  have hs : s.Nonempty := hf.mono hfs
  refine ⟨(s.card : ℝ) / ((s \ f).card : ℝ), div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hg)), ?_⟩
  rw [centroid_sdiff_eq_add_smul_sub hfs hf hne]
  exact convexHull_mono (Finset.coe_subset.mpr hsub)
    (openSimplex_subset_convexHull _ (centroid_mem_openSimplex hg))

theorem exists_ray_of_mem_image [DecidableEq E] {f τ : Finset E} {d : Finset (Finset E)}
    (hf : f.Nonempty) (hd : ∀ s ∈ d, s.Nonempty) (hfd : f ∉ d)
    (hsub : ∀ s ∈ d, ¬ f ⊆ s → s ⊆ τ) (hsub' : ∀ s ∈ d, f ⊆ s → s \ f ⊆ τ) {z : E}
    (hz : z ∈ d.image fun s => s.centroid ℝ id) :
    ∃ σ : ℝ, 0 < σ ∧
      f.centroid ℝ id + σ • (z - f.centroid ℝ id) ∈ convexHull ℝ (τ : Set E) := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
  by_cases hfs : f ⊆ s
  · exact exists_ray_centroid_mem_convexHull hfs hf (fun h => hfd (by rw [h]; exact hs))
      (hsub' s hs hfs)
  · refine ⟨1, one_pos, ?_⟩
    rw [one_smul, add_sub_cancel]
    exact convexHull_mono (Finset.coe_subset.mpr (hsub s hs hfs))
      (openSimplex_subset_convexHull _ (centroid_mem_openSimplex (hd s hs)))

theorem exists_adapted_face [DecidableEq E] {T f : Finset E} (hf : f.Nonempty)
    {d : Finset (Finset E)} (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T)
    (hchain : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) (hne : d.Nonempty)
    (htype : (∀ s ∈ d, (s ∩ (T \ f)).Nonempty) ∨ ∃ v ∈ f, ∀ s ∈ d, v ∉ s) :
    ∃ τ : Finset E, (τ.Nonempty ∧ τ ⊆ T ∧ ¬ f ⊆ τ) ∧
      ∀ z ∈ d.image fun s => s.centroid ℝ id, ∃ σ : ℝ, 0 < σ ∧
        f.centroid ℝ id + σ • (z - f.centroid ℝ id) ∈ convexHull ℝ (τ : Set E) := by
  classical
  obtain ⟨u, hu, htop⟩ := exists_max_of_chain hchain hne
  have hfd : f ∉ d := notMem_of_faceRadialFrontier_type htype
  by_cases hk : (d.filter fun s => ¬ f ⊆ s).Nonempty
  · obtain ⟨sk, hsk, hskmax⟩ := exists_max_of_chain
      (fun s hs t ht => hchain s (Finset.mem_of_mem_filter s hs) t (Finset.mem_of_mem_filter t ht))
      hk
    obtain ⟨hskd, hskf⟩ := Finset.mem_filter.mp hsk
    obtain ⟨v, hvf, hvsk⟩ := Finset.not_subset.mp hskf
    refine ⟨sk ∪ (u \ f), ⟨(hd sk hskd).1.mono Finset.subset_union_left,
      Finset.union_subset (hd sk hskd).2 (Finset.sdiff_subset.trans (hd u hu).2), ?_⟩, ?_⟩
    · intro hsub
      rcases Finset.mem_union.mp (hsub hvf) with h | h
      · exact hvsk h
      · exact (Finset.mem_sdiff.mp h).2 hvf
    · refine fun z hz => exists_ray_of_mem_image hf (fun s hs => (hd s hs).1) hfd
        (fun s hs hfs => ?_) (fun s hs _ => ?_) hz
      · exact (hskmax s (Finset.mem_filter.mpr ⟨hs, hfs⟩)).trans Finset.subset_union_left
      · exact (Finset.sdiff_subset_sdiff (htop s hs) (Finset.Subset.refl f)).trans
          Finset.subset_union_right
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hk
    have hall : ∀ s ∈ d, f ⊆ s := fun s hs => not_not.mp (hk hs)
    have hM : ∀ s ∈ d, (s ∩ (T \ f)).Nonempty := by
      rcases htype with h | ⟨v, hvf, hvd⟩
      · exact h
      · exact absurd (hall u hu hvf) (hvd u hu)
    obtain ⟨w, hw⟩ := hM u hu
    rw [Finset.mem_inter, Finset.mem_sdiff] at hw
    refine ⟨u \ f, ⟨⟨w, Finset.mem_sdiff.mpr ⟨hw.1, hw.2.2⟩⟩,
      Finset.sdiff_subset.trans (hd u hu).2, ?_⟩, ?_⟩
    · intro hsub
      obtain ⟨v, hvf⟩ := id hf
      exact (Finset.mem_sdiff.mp (hsub hvf)).2 hvf
    · refine fun z hz => exists_ray_of_mem_image hf (fun s hs => (hd s hs).1) hfd
        (fun s hs hfs => absurd (hall s hs) hfs)
        (fun s hs _ => Finset.sdiff_subset_sdiff (htop s hs) (Finset.Subset.refl f)) hz

theorem mem_convexHull_ray_and_weights {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    {p x : E} (hp : p ∈ convexHull ℝ (T : Set E)) (hx : x ∈ convexHull ℝ (T : Set E)) {σ : ℝ}
    (hσ : ∀ v ∈ T, 0 ≤ (1 - σ) * weights T p v + σ * weights T x v) :
    p + σ • (x - p) ∈ convexHull ℝ (T : Set E) ∧ ∀ v ∈ T,
      weights T (p + σ • (x - p)) v = (1 - σ) * weights T p v + σ * weights T x v := by
  have hsum : ∑ v ∈ T, ((1 - σ) * weights T p v + σ * weights T x v) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights hp, sum_weights hx,
      mul_one, mul_one]
    ring
  have hsmul : ∑ v ∈ T, ((1 - σ) * weights T p v + σ * weights T x v) • v = p + σ • (x - p) := by
    simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_weights_smul hp,
      sum_weights_smul hx, ← add_smul_sub_eq_combo]
  have hmem : p + σ • (x - p) ∈ convexHull ℝ (T : Set E) :=
    mem_convexHull_iff_exists_weights.mpr
      ⟨fun v => (1 - σ) * weights T p v + σ * weights T x v, hσ, hsum, hsmul⟩
  exact ⟨hmem, weights_eq hT hmem
    (w := fun v => (1 - σ) * weights T p v + σ * weights T x v) hsum hsmul⟩

theorem mem_faceRadialFrontier_space_of_frontier [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty)
    {y : E} (hy : y ∈ (faceNeighborhood T hT f).space)
    (hfront : (∃ v ∈ f, weights T y v = 0) ∨
      ∃ w ∈ T \ f, ∀ u ∈ T, weights T y u ≤ weights T y w) :
    y ∈ (faceRadialFrontier T hT f).space := by
  obtain ⟨hyT, v₁, hv₁f, hv₁max⟩ := (mem_faceNeighborhood_space_iff hT hfT hf).mp hy
  have hTne : T.Nonempty := ⟨v₁, hfT hv₁f⟩
  have hysp : y ∈ (barycentricSubdivision (simplexComplex T hT)).space := by
    rw [(barycentricSubdivision_isSubdivision (simplexComplex T hT)).space_eq]
    exact (simplexComplex T hT).convexHull_subset_space ⟨hTne, Finset.Subset.refl T⟩ hyT
  obtain ⟨u, hu, hyu⟩ :=
    exists_face_mem_openSimplex (barycentricSubdivision (simplexComplex T hT)) hysp
  obtain ⟨d, hflag, hne, rfl⟩ := (mem_derived_faces_iff (simplexComplex T hT)
    (centroid_mem_openSimplex_of_mem_faces (simplexComplex T hT))).mp hu
  have hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ T := fun s hs =>
    (mem_simplexComplex_faces_iff T hT).mp (hflag.mem_faces hs)
  obtain ⟨m, hm, hmin⟩ := exists_min_of_chain hflag.2 hne
  have hmem_min : ∀ z ∈ T, (∀ u ∈ T, weights T y u ≤ weights T y z) → z ∈ m := by
    intro z hz hzmax
    by_contra hzm
    obtain ⟨v₀, hv₀⟩ := (hd m hm).1
    exact absurd (hzmax v₀ ((hd m hm).2 hv₀))
      (not_le.mpr (weights_lt_of_notMem_min hT hflag hm hmin hyu z hz hzm v₀ hv₀))
  have hmeet : ∀ s ∈ d, (s ∩ f).Nonempty := fun s hs =>
    ⟨v₁, Finset.mem_inter.mpr ⟨hmin s hs (hmem_min v₁ (hfT hv₁f) hv₁max), hv₁f⟩⟩
  refine (faceRadialFrontier T hT f).mem_space_iff.mpr
    ⟨d.image fun s => s.centroid ℝ id, ⟨d, hd, hflag.2, hne, hmeet, ?_, rfl⟩,
      openSimplex_subset_convexHull _ hyu⟩
  rcases hfront with ⟨v, hvf, hv0⟩ | ⟨w, hw, hwmax⟩
  · refine Or.inr ⟨v, hvf, fun s hs hvs => ?_⟩
    obtain ⟨μ, hμ₀, hμ₁, hμy⟩ := exists_weights_of_mem_openSimplex_image hT hflag hyu
    have hpos : 0 < weights T y v := by
      rw [← hμy, weights_sum_centroid hT hd (fun t ht => (hμ₀ t ht).le) hμ₁ (hfT hvf)]
      refine Finset.sum_pos' (fun t ht => ?_) ⟨s, hs, ?_⟩
      · split_ifs
        · exact mul_nonneg (hμ₀ t ht).le (inv_nonneg.mpr (Nat.cast_nonneg _))
        · exact le_rfl
      · rw [ite_eq_left hvs]
        exact mul_pos (hμ₀ s hs) (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (hd s hs).1)))
    exact absurd hv0 hpos.ne'
  · rw [Finset.mem_sdiff] at hw
    exact Or.inl fun s hs => ⟨w, Finset.mem_inter.mpr
      ⟨hmin s hs (hmem_min w hw.1 hwmax), Finset.mem_sdiff.mpr hw⟩⟩

theorem exists_ray_mem_faceRadialFrontier_space [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty)
    (hfne : f ≠ T) {x : E} (hx : x ∈ convexHull ℝ (T : Set E)) (hxp : x ≠ f.centroid ℝ id) :
    ∃ σ : ℝ, 0 < σ ∧
      f.centroid ℝ id + σ • (x - f.centroid ℝ id) ∈ (faceRadialFrontier T hT f).space ∧
      (x ∈ (faceNeighborhood T hT f).space → 1 ≤ σ) := by
  have hk : (0 : ℝ) < (f.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hf)
  have hkinv : (0 : ℝ) < (f.card : ℝ)⁻¹ := inv_pos.mpr hk
  have hp : f.centroid ℝ id ∈ convexHull ℝ (T : Set E) := centroid_mem_convexHull_of_subset hfT hf
  have hg : (T \ f).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hfne (Finset.Subset.antisymm hfT h)
  have hone : ∑ _v ∈ f, ((f.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
  obtain ⟨vc, hvc, hcmin⟩ := Finset.exists_min_image f (weights T x) hf
  obtain ⟨va, hva, hamax⟩ := Finset.exists_max_image f (weights T x) hf
  obtain ⟨wb, hwb, hbmax⟩ := Finset.exists_max_image (T \ f) (weights T x) hg
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min (weights T x vc - (f.card : ℝ)⁻¹)
      (weights T x va - weights T x wb - (f.card : ℝ)⁻¹) := ⟨_, rfl⟩
  have hbnd₁ : β ≤ weights T x vc - (f.card : ℝ)⁻¹ := by
    rw [hβdef]
    exact min_le_left _ _
  have hbnd₂ : β ≤ weights T x va - weights T x wb - (f.card : ℝ)⁻¹ := by
    rw [hβdef]
    exact min_le_right _ _
  have hβneg : β < 0 := by
    by_contra hcon'
    have hcon : 0 ≤ β := not_lt.mp hcon'
    have hall : ∀ v ∈ f, (f.card : ℝ)⁻¹ ≤ weights T x v := fun v hv => by
      have := hcmin v hv
      linarith
    have hsumf : (1 : ℝ) ≤ ∑ v ∈ f, weights T x v := by
      rw [← hone]
      exact Finset.sum_le_sum hall
    have hsumT : ∑ v ∈ T \ f, weights T x v + ∑ v ∈ f, weights T x v = 1 := by
      rw [Finset.sum_sdiff hfT]
      exact sum_weights hx
    have hnn : ∀ w ∈ T \ f, 0 ≤ weights T x w := fun w hw =>
      weights_nonneg hx (Finset.mem_sdiff.mp hw).1
    have hgsum : ∑ v ∈ T \ f, weights T x v = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hnn)
    have hfsum : ∑ v ∈ f, weights T x v = 1 := by linarith
    have hzero : ∑ v ∈ f, (weights T x v - (f.card : ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, hfsum, hone, sub_self]
    have hg0 : ∀ w ∈ T \ f, weights T x w = 0 :=
      fun w hw => (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hgsum w hw
    have hf0 : ∀ v ∈ f, weights T x v = (f.card : ℝ)⁻¹ := fun v hv => by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun u hu => sub_nonneg.mpr (hall u hu))).mp hzero v hv
      linarith
    refine hxp (((sum_weights_smul hx).symm.trans (Finset.sum_congr rfl fun v hv => ?_)).trans
      (sum_weights_smul hp))
    by_cases hvf : v ∈ f
    · rw [hf0 v hvf, weights_centroid_of_mem hT hfT hf hvf]
    · rw [hg0 v (Finset.mem_sdiff.mpr ⟨hv, hvf⟩), weights_centroid_of_notMem hT hfT hf hv hvf]
  obtain ⟨σ, hσ0, hkey⟩ : ∃ σ : ℝ, 0 < σ ∧ (f.card : ℝ)⁻¹ + σ * β = 0 := by
    have hβ0 : β ≠ 0 := ne_of_lt hβneg
    refine ⟨(f.card : ℝ)⁻¹ / (-β), div_pos hkinv (neg_pos.mpr hβneg), ?_⟩
    field_simp
    ring
  have hW : ∀ v ∈ T, 0 ≤ (1 - σ) * weights T (f.centroid ℝ id) v + σ * weights T x v := by
    intro v hv
    by_cases hvf : v ∈ f
    · rw [weights_centroid_of_mem hT hfT hf hvf]
      have h2 : β ≤ weights T x v - (f.card : ℝ)⁻¹ := by
        have := hcmin v hvf
        linarith
      linarith [mul_le_mul_of_nonneg_left h2 hσ0.le]
    · rw [weights_centroid_of_notMem hT hfT hf hv hvf]
      linarith [mul_nonneg hσ0.le (weights_nonneg hx hv)]
  obtain ⟨hmem, hwts⟩ := mem_convexHull_ray_and_weights hT hp hx hW
  have hD : f.centroid ℝ id + σ • (x - f.centroid ℝ id) ∈ (faceNeighborhood T hT f).space := by
    refine (mem_faceNeighborhood_space_iff hT hfT hf).mpr ⟨hmem, va, hva, fun w hw => ?_⟩
    rw [hwts w hw, hwts va (hfT hva), weights_centroid_of_mem hT hfT hf hva]
    by_cases hwf : w ∈ f
    · rw [weights_centroid_of_mem hT hfT hf hwf]
      linarith [mul_le_mul_of_nonneg_left (hamax w hwf) hσ0.le]
    · rw [weights_centroid_of_notMem hT hfT hf hw hwf]
      linarith [mul_le_mul_of_nonneg_left (hbmax w (Finset.mem_sdiff.mpr ⟨hw, hwf⟩)) hσ0.le,
        mul_le_mul_of_nonneg_left hbnd₂ hσ0.le]
  have hfront : (∃ v ∈ f, weights T (f.centroid ℝ id + σ • (x - f.centroid ℝ id)) v = 0) ∨
      ∃ w ∈ T \ f, ∀ u ∈ T, weights T (f.centroid ℝ id + σ • (x - f.centroid ℝ id)) u
        ≤ weights T (f.centroid ℝ id + σ • (x - f.centroid ℝ id)) w := by
    rcases min_choice (weights T x vc - (f.card : ℝ)⁻¹)
      (weights T x va - weights T x wb - (f.card : ℝ)⁻¹) with h | h
    · refine Or.inl ⟨vc, hvc, ?_⟩
      have hβ' : σ * β = σ * (weights T x vc - (f.card : ℝ)⁻¹) := by rw [hβdef, h]
      rw [hwts vc (hfT hvc), weights_centroid_of_mem hT hfT hf hvc]
      linarith
    · refine Or.inr ⟨wb, hwb, fun u hu => ?_⟩
      have hβ' : σ * β = σ * (weights T x va - weights T x wb - (f.card : ℝ)⁻¹) := by
        rw [hβdef, h]
      rw [hwts u hu, hwts wb (Finset.mem_sdiff.mp hwb).1,
        weights_centroid_of_notMem hT hfT hf (Finset.mem_sdiff.mp hwb).1
          (Finset.mem_sdiff.mp hwb).2]
      by_cases huf : u ∈ f
      · rw [weights_centroid_of_mem hT hfT hf huf]
        linarith [mul_le_mul_of_nonneg_left (hamax u huf) hσ0.le]
      · rw [weights_centroid_of_notMem hT hfT hf hu huf]
        linarith [mul_le_mul_of_nonneg_left (hbmax u (Finset.mem_sdiff.mpr ⟨hu, huf⟩)) hσ0.le]
  refine ⟨σ, hσ0, mem_faceRadialFrontier_space_of_frontier hT hfT hf hD hfront, fun hxD => ?_⟩
  by_contra hcon'
  have hcon : σ < 1 := not_le.mp hcon'
  obtain ⟨-, v₁, hv₁f, hv₁max⟩ := (mem_faceNeighborhood_space_iff hT hfT hf).mp hxD
  have hβge : -(f.card : ℝ)⁻¹ ≤ β := by
    rw [hβdef, le_min_iff]
    refine ⟨by linarith [weights_nonneg hx (hfT hvc)], ?_⟩
    have h1 := hamax v₁ hv₁f
    have h2 := hv₁max wb (Finset.mem_sdiff.mp hwb).1
    linarith
  linarith [mul_lt_mul_of_pos_right hcon (neg_pos.mpr hβneg)]

theorem exists_ray_mem_faceRadialFrontier_space_of_mem_simplexAvoiding [DecidableEq E]
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T)
    (hf : f.Nonempty) (hfne : f ≠ T) {x : E} (hx : x ∈ (simplexAvoiding T hT {f}).space) :
    ∃ σ : ℝ, 0 < σ ∧
      f.centroid ℝ id + σ • (x - f.centroid ℝ id) ∈ (faceRadialFrontier T hT f).space := by
  have hxT : x ∈ convexHull ℝ (T : Set E) := simplexAvoiding_space_subset T hT {f} hx
  obtain ⟨v, hvf, hv0⟩ := exists_weights_eq_zero_of_mem_simplexAvoiding_space hT
    (Finset.mem_singleton_self f) hfT hx
  have hne : x ≠ f.centroid ℝ id := by
    intro h
    rw [h, weights_centroid_of_mem hT hfT hf hvf] at hv0
    exact (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hf) : (0 : ℝ) < f.card)).ne' hv0
  obtain ⟨σ, hσ0, hmem, -⟩ := exists_ray_mem_faceRadialFrontier_space hT hfT hf hfne hxT hne
  exact ⟨σ, hσ0, hmem⟩

theorem faceNeighborhood_space_eq_coneComplex [DecidableEq E] {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty)
    (hfne : f ≠ T) : (faceNeighborhood T hT f).space
      = (coneComplex (isConeBase_faceRadialFrontier hT hfT hf)).space := by
  have hk : (0 : ℝ) < (f.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hf)
  have hp : f.centroid ℝ id ∈ convexHull ℝ (T : Set E) := centroid_mem_convexHull_of_subset hfT hf
  ext y
  rw [mem_coneComplex_space_iff]
  constructor
  · intro hy
    by_cases hyp : y = f.centroid ℝ id
    · exact Or.inl hyp
    · obtain ⟨hyT, -⟩ := (mem_faceNeighborhood_space_iff hT hfT hf).mp hy
      obtain ⟨σ, hσ0, hmem, hσ1⟩ := exists_ray_mem_faceRadialFrontier_space hT hfT hf hfne hyT hyp
      refine Or.inr ⟨f.centroid ℝ id + σ • (y - f.centroid ℝ id), hmem, σ⁻¹, inv_pos.mpr hσ0,
        inv_le_one_of_one_le₀ (hσ1 hy), ?_⟩
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hσ0.ne', one_smul, add_sub_cancel]
  · rintro (rfl | ⟨z, hz, s, hs0, hs1, rfl⟩)
    · refine (mem_faceNeighborhood_space_iff hT hfT hf).mpr ⟨hp, ?_⟩
      obtain ⟨v, hvf⟩ := id hf
      refine ⟨v, hvf, fun w hw => ?_⟩
      by_cases hwf : w ∈ f
      · exact le_of_eq ((weights_centroid_of_mem hT hfT hf hwf).trans
          (weights_centroid_of_mem hT hfT hf hvf).symm)
      · rw [weights_centroid_of_notMem hT hfT hf hw hwf, weights_centroid_of_mem hT hfT hf hvf]
        exact (inv_pos.mpr hk).le
    · obtain ⟨hzT, v₁, hv₁f, hv₁max⟩ := (mem_faceNeighborhood_space_iff hT hfT hf).mp
        (faceRadialFrontier_space_subset T hT f hz)
      have hcombo : ∀ v ∈ T, weights T (f.centroid ℝ id + s • (z - f.centroid ℝ id)) v
          = (1 - s) * weights T (f.centroid ℝ id) v + s * weights T z v := by
        intro v hv
        rw [add_smul_sub_eq_combo]
        exact weights_combo hT hp hzT (by linarith) hs0.le (by ring) v hv
      have hmemT : f.centroid ℝ id + s • (z - f.centroid ℝ id) ∈ convexHull ℝ (T : Set E) := by
        rw [add_smul_sub_eq_combo]
        exact (convex_convexHull ℝ (T : Set E)) hp hzT (by linarith) hs0.le (by ring)
      refine (mem_faceNeighborhood_space_iff hT hfT hf).mpr ⟨hmemT, v₁, hv₁f, fun w hw => ?_⟩
      rw [hcombo w hw, hcombo v₁ (hfT hv₁f), weights_centroid_of_mem hT hfT hf hv₁f]
      have h1 := hv₁max w hw
      by_cases hwf : w ∈ f
      · rw [weights_centroid_of_mem hT hfT hf hwf]
        linarith [mul_le_mul_of_nonneg_left h1 hs0.le]
      · rw [weights_centroid_of_notMem hT hfT hf hw hwf]
        linarith [mul_le_mul_of_nonneg_left h1 hs0.le,
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) (inv_pos.mpr hk).le]

theorem isPLBall_faceNeighborhood_space [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
    {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = n + 2)
    {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty) (hfT' : f ≠ T) :
    IsPLBall (n + 1) (faceNeighborhood T hT f).space := by
  have hcone := isConeBase_faceRadialFrontier hT hfT hf
  have : Finite (faceRadialFrontier T hT f).faces :=
    (faceRadialFrontier_faces_finite T hT f).to_subtype
  have hadapt : ∀ u ∈ (faceRadialFrontier T hT f).faces, ∃ τ ∈ (simplexAvoiding T hT {f}).faces,
      ∀ w ∈ u, ∃ s : ℝ, 0 < s ∧
        f.centroid ℝ id + s • (w - f.centroid ℝ id) ∈ convexHull ℝ (τ : Set E) := by
    rintro u ⟨d, hd, hchain, hne, hmeet, htype, rfl⟩
    obtain ⟨τ, ⟨hτne, hτT, hτf⟩, hray⟩ := exists_adapted_face hf hd hchain hne htype
    refine ⟨τ, ⟨hτne, hτT, fun σ hσ => ?_⟩, hray⟩
    rw [Finset.mem_singleton.mp hσ]
    exact hτf
  have hsurj : ∀ x ∈ (simplexAvoiding T hT {f}).space, ∃ s : ℝ, 0 < s ∧
      f.centroid ℝ id + s • (x - f.centroid ℝ id) ∈ (faceRadialFrontier T hT f).space :=
    fun x hx => exists_ray_mem_faceRadialFrontier_space_of_mem_simplexAvoiding hT hfT hf hfT' hx
  obtain ⟨φ, hφ⟩ := exists_isPLHomeomorphOn_of_radial (f.centroid ℝ id)
    (simplexAvoiding T hT {f}) (faceRadialFrontier T hT f)
    (isRadiallyInjective_simplexAvoiding hT (Finset.mem_singleton_self f) hfT
      (centroid_mem_openSimplex hf)) hcone hadapt hsurj
  have hball : IsPLBall n (simplexAvoiding T hT {f}).space :=
    isPLBall_simplexAvoiding_singleton hT hcard hfT hf hfT'
  rw [faceNeighborhood_space_eq_coneComplex hT hfT hf hfT']
  exact hcone.isPLBall_of_isPLBall (hball.of_isPLHomeomorphOn hφ.symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FaceNeighborhoodBall.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FaceNeighborhoodLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Finset E}
  (hT : AffineIndependent ℝ ((↑) : T → E))

include hT in
theorem weights_vertex {u : E} (hu : u ∈ T) : weights T u u = 1 := by
  classical
  have h := weights_eq hT (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
    (w := fun x => if x = u then (1 : ℝ) else 0) (by rw [Finset.sum_ite_eq' T u]; simp [hu])
    (by simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' T u]; simp [hu]) u hu
  rw [h, ite_eq_left rfl]

variable [FiniteDimensional ℝ E] [DecidableEq E] {f : Finset E} (hfT : f ⊆ T) (hf : f.Nonempty)
  (hfne : f ≠ T)

include hT hfT hf hfne

theorem exists_isPLHomeomorphOn_faceRadialFrontier :
    ∃ φ : E → E, IsPLHomeomorphOn φ (faceRadialFrontier T hT f).space
      (simplexAvoiding T hT {f}).space := by
  have hfinR := (faceRadialFrontier_faces_finite T hT f).to_subtype
  refine exists_isPLHomeomorphOn_of_radial (f.centroid ℝ id) (simplexAvoiding T hT {f})
    (faceRadialFrontier T hT f)
    (isRadiallyInjective_simplexAvoiding hT (Finset.mem_singleton_self f) hfT
      (centroid_mem_openSimplex hf))
    (isConeBase_faceRadialFrontier hT hfT hf) ?_ ?_
  · rintro u ⟨d, hd, hchain, hne, -, htype, rfl⟩
    obtain ⟨τ, ⟨hτne, hτT, hfτ⟩, hτ⟩ := exists_adapted_face hf hd hchain hne htype
    refine ⟨τ, ⟨hτne, hτT, ?_⟩, hτ⟩
    intro σ hσ
    rw [Finset.mem_singleton] at hσ
    subst hσ
    exact hfτ
  · intro x hx
    exact exists_ray_mem_faceRadialFrontier_space_of_mem_simplexAvoiding hT hfT hf hfne hx

omit [FiniteDimensional ℝ E] hfne in
theorem centroid_notMem_erase {v : E} (hv : v ∈ f) : f.centroid ℝ id ∉ T.erase v := by
  intro hmem
  have hpT : f.centroid ℝ id ∈ T := Finset.mem_of_mem_erase hmem
  have h1 : weights T (f.centroid ℝ id) (f.centroid ℝ id) = 1 := weights_vertex hT hpT
  by_cases hpf : f.centroid ℝ id ∈ f
  · rw [weights_centroid_of_mem hT hfT hf hpf] at h1
    have hcard : f.card = 1 := by
      have := inv_eq_one.mp h1
      exact_mod_cast this
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    subst ha
    rw [Finset.mem_singleton] at hpf hv
    rw [hpf, hv] at hmem
    exact Finset.notMem_erase a T hmem
  · rw [weights_centroid_of_notMem hT hfT hf hpT hpf] at h1
    exact zero_ne_one h1

omit [FiniteDimensional ℝ E] hfne in
theorem coneComplex_simplexAvoiding_singleton_space :
    (coneComplex (isConeBase_simplexAvoiding hT (Finset.mem_singleton_self f) hfT
      (centroid_mem_openSimplex hf))).space = convexHull ℝ (T : Set E) := by
  have hp : f.centroid ℝ id ∈ convexHull ℝ (T : Set E) := centroid_mem_convexHull_of_subset hfT hf
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · rintro (rfl | ⟨z, hz, s, hs0, hs1, rfl⟩)
    · exact hp
    · rw [add_smul_sub_eq_combo]
      exact (convex_convexHull ℝ _) hp (simplexAvoiding_space_subset T hT _ hz) (by linarith)
        hs0.le (by ring)
  · intro hx
    obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase_of_mem_openSimplex hT hfT
      (centroid_mem_openSimplex hf) hx
    rcases exists_combo_of_mem_convexHull_insert (centroid_notMem_erase hT hfT hf hv) hxv with
      rfl | ⟨z, hz, s, hs0, hs1, rfl⟩
    · exact Or.inl rfl
    · rcases (T.erase v).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.coe_empty, convexHull_empty] at hz
        exact hz.elim
      · refine Or.inr ⟨z, (simplexAvoiding T hT {f}).convexHull_subset_space
          ⟨hne, Finset.erase_subset v T, ?_⟩ hz, s, hs0, hs1, rfl⟩
        intro σ hσ
        rw [Finset.mem_singleton] at hσ
        subst hσ
        exact fun h => Finset.notMem_erase v T (h hv)

theorem isPLBall_geometricLink_faceNeighborhood_centroid {n : ℕ} (hcard : T.card = n + 2) :
    IsPLBall n (SimplicialComplex.geometricLink (faceNeighborhood T hT f)
      {T.centroid ℝ id}).space := by
  obtain ⟨φ, hφ⟩ := exists_isPLHomeomorphOn_faceRadialFrontier hT hfT hf hfne
  have hfinR := (faceRadialFrontier_faces_finite T hT f).to_subtype
  have hfinU := (simplexAvoiding_faces_finite T hT {f}).to_subtype
  have hfinD := (faceNeighborhood_faces_finite T hT f).to_subtype
  obtain ⟨g, hg, hgR, -, -⟩ := exists_isPLHomeomorphOn_coneComplex
    (isConeBase_faceRadialFrontier hT hfT hf)
    (isConeBase_simplexAvoiding hT (Finset.mem_singleton_self f) hfT (centroid_mem_openSimplex hf))
    hφ
  rw [← faceNeighborhood_space_eq_coneComplex hT hfT hf hfne,
    coneComplex_simplexAvoiding_singleton_space hT hfT hf] at hg
  have hTne : T.Nonempty := hf.mono hfT
  have hg' : IsPLHomeomorphOn (Function.invFunOn g (faceNeighborhood T hT f).space)
      (simplexComplex T hT).space (faceNeighborhood T hT f).space := by
    rw [simplexComplex_space T hT hTne]
    exact hg.symm
  obtain ⟨w, hwT, hwf⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hfT, hfne⟩)
  have hchain : ∀ s ∈ ({T} : Finset (Finset E)), ∀ t ∈ ({T} : Finset (Finset E)), s ⊆ t ∨ t ⊆ s :=
    fun s hs t ht => Or.inl ((Finset.mem_singleton.mp hs).trans
      (Finset.mem_singleton.mp ht).symm ▸ Finset.Subset.refl _)
  have hu : {T.centroid ℝ id} ∈ (faceNeighborhood T hT f).faces :=
    ⟨{T}, fun s hs => (Finset.mem_singleton.mp hs).symm ▸ ⟨hTne, subset_rfl⟩, hchain,
      Finset.singleton_nonempty T, fun s hs => (Finset.mem_singleton.mp hs).symm ▸
        hf.mono (Finset.subset_inter hfT (Finset.Subset.refl f)), by rw [Finset.image_singleton]⟩
  have hR : T.centroid ℝ id ∈ (faceRadialFrontier T hT f).space := by
    refine (faceRadialFrontier T hT f).convexHull_subset_space
      ⟨{T}, fun s hs => (Finset.mem_singleton.mp hs).symm ▸ ⟨hTne, subset_rfl⟩, hchain,
        Finset.singleton_nonempty T, fun s hs => (Finset.mem_singleton.mp hs).symm ▸
          hf.mono (Finset.subset_inter hfT (Finset.Subset.refl f)),
        Or.inl fun s hs => (Finset.mem_singleton.mp hs).symm ▸
          ⟨w, Finset.mem_inter.mpr ⟨hwT, Finset.mem_sdiff.mpr ⟨hwT, hwf⟩⟩⟩,
        by rw [Finset.image_singleton]⟩ (subset_convexHull ℝ _ (by simp))
  have hD : T.centroid ℝ id ∈ (faceNeighborhood T hT f).space :=
    faceRadialFrontier_space_subset T hT f hR
  rw [isPLBall_geometricLink_iff_of_isPLHomeomorphOn_simplexComplex _ hT hcard hg' hu]
  refine ⟨g (T.centroid ℝ id), ?_, hg.1.injOn.leftInvOn_invFunOn hD⟩
  rw [hgR hR]
  have hφU : φ (T.centroid ℝ id) ∈ (simplexAvoiding T hT {f}).space := hφ.1.mapsTo hR
  obtain ⟨s, hs, hφs⟩ := (simplexAvoiding T hT {f}).mem_space_iff.mp hφU
  exact (simplexBoundary T hT).convexHull_subset_space
    ⟨hs.2.1, hs.1, fun h => hs.2.2 f (Finset.mem_singleton_self f) (h ▸ hfT)⟩ hφs

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FaceNeighborhoodLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/UpperLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_inv_card_smul_eq_centroid {s : Finset E} (hs : s.Nonempty) :
    ∑ v ∈ s, ((s.card : ℝ))⁻¹ • v = s.centroid ℝ id := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
  exact Finset.sum_congr rfl fun v _ => by rw [Finset.centroidWeights_apply]; rfl

theorem card_smul_centroid {s : Finset E} (hs : s.Nonempty) :
    (s.card : ℝ) • s.centroid ℝ id = ∑ v ∈ s, v := by
  have hcard : ((s.card : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)).ne'
  rw [← sum_inv_card_smul_eq_centroid hs, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_inv_cancel₀ hcard, one_smul]

theorem card_add_card_smul_centroid_union [DecidableEq E] {e t : Finset E} (he : e.Nonempty)
    (ht : t.Nonempty) (hdj : Disjoint e t) :
    ((e.card : ℝ) + (t.card : ℝ)) • (e ∪ t).centroid ℝ id
      = (e.card : ℝ) • e.centroid ℝ id + (t.card : ℝ) • t.centroid ℝ id := by
  have hcard : (((e ∪ t).card : ℝ)) = (e.card : ℝ) + (t.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdj, Nat.cast_add]
  rw [← hcard, card_smul_centroid (he.mono Finset.subset_union_left), card_smul_centroid he,
    card_smul_centroid ht, Finset.sum_union hdj]

theorem smul_centroid_union [DecidableEq E] {e t : Finset E} (he : e.Nonempty) (ht : t.Nonempty)
    (hdj : Disjoint e t) (k : ℝ) :
    (k * (e.card : ℝ) + k * (t.card : ℝ)) • (e ∪ t).centroid ℝ id
      = (k * (e.card : ℝ)) • e.centroid ℝ id + (k * (t.card : ℝ)) • t.centroid ℝ id := by
  rw [← mul_add, mul_smul, card_add_card_smul_centroid_union he ht hdj, smul_add, smul_smul,
    smul_smul]

theorem centroid_add_smul_sub_centroid [DecidableEq E] {e s : Finset E} (he : e.Nonempty)
    (hes : e ⊂ s) :
    e.centroid ℝ id
        + ((((s \ e).card : ℝ))⁻¹ * (s.card : ℝ)) • (s.centroid ℝ id - e.centroid ℝ id)
      = (s \ e).centroid ℝ id := by
  obtain ⟨v, hvs, hve⟩ := Finset.exists_of_ssubset hes
  have hne : (s \ e).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvs, hve⟩⟩
  have hb : (((s \ e).card : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)).ne'
  have hdj : Disjoint e (s \ e) := Finset.disjoint_sdiff
  have hunion : e ∪ (s \ e) = s := Finset.union_sdiff_of_subset hes.subset
  have hC := card_add_card_smul_centroid_union he hne hdj
  rw [hunion] at hC
  have hcard : (s.card : ℝ) = (e.card : ℝ) + ((s \ e).card : ℝ) := by
    have hcu : (e ∪ (s \ e)).card = e.card + (s \ e).card := Finset.card_union_of_disjoint hdj
    rw [hunion] at hcu
    exact_mod_cast hcu
  have hstep : ((e.card : ℝ) + ((s \ e).card : ℝ)) • (s.centroid ℝ id - e.centroid ℝ id)
      = ((s \ e).card : ℝ) • ((s \ e).centroid ℝ id - e.centroid ℝ id) := by
    simp only [smul_sub]
    rw [hC, add_smul]
    abel
  rw [hcard, mul_smul, hstep, inv_smul_smul₀ hb]
  abel

def upperLinkFaces [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (e : Finset E) :
    Set (Finset E) :=
  {u | ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, e ⊂ s) ∧
    u = d.image fun s => s.centroid ℝ id}

theorem upperLinkFaces_subset [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    (e : Finset E) : upperLinkFaces K e ⊆ (barycentricSubdivision K).faces := by
  rintro f ⟨d, hd, hne, -, rfl⟩
  exact ⟨d, hd, hne, rfl⟩

def upperLink [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (e : Finset E) :
    Geometry.SimplicialComplex ℝ E where
  faces := upperLinkFaces K e
  isRelLowerSet_faces := by
    rintro f ⟨d, hd, hne, hlt, rfl⟩
    refine ⟨hne.image _, fun g hgf hg => ?_⟩
    refine ⟨d.filter fun s => s.centroid ℝ id ∈ g, hd.mono (Finset.filter_subset _ _), ?_, ?_,
      (image_filter_mem_eq hgf).symm⟩
    · obtain ⟨p, hp⟩ := hg
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hgf hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    · exact fun s hs => hlt s (Finset.mem_of_mem_filter s hs)
  indep hf := (barycentricSubdivision K).indep (upperLinkFaces_subset K e hf)
  inter_subset_convexHull hf hg := (barycentricSubdivision K).inter_subset_convexHull
    (upperLinkFaces_subset K e hf) (upperLinkFaces_subset K e hg)

theorem mem_upperLink_faces_iff [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    (e : Finset E) {u : Finset E} :
    u ∈ (upperLink K e).faces ↔ ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧
      (∀ s ∈ d, e ⊂ s) ∧ u = d.image fun s => s.centroid ℝ id := Iff.rfl

theorem upperLink_faces_subset [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    (e : Finset E) : (upperLink K e).faces ⊆ (barycentricSubdivision K).faces :=
  upperLinkFaces_subset K e

theorem upperLink_faces_finite [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (e : Finset E) : (upperLink K e).faces.Finite :=
  (Set.toFinite (barycentricSubdivision K).faces).subset (upperLink_faces_subset K e)

theorem upperLink_faces_subset_geometricLink [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces) :
    (upperLink K e).faces ⊆
      (SimplicialComplex.geometricLink (barycentricSubdivision K) {e.centroid ℝ id}).faces := by
  rintro f ⟨d, hd, hne, hlt, rfl⟩
  refine (SimplicialComplex.mem_geometricLink_singleton _ _ _).mpr ⟨hne.image _, ?_, ?_⟩
  · intro hmem
    obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp hmem
    exact absurd (injOn_faces_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K)
      (hd.mem_faces hs) he hcs).symm (hlt s hs).ne
  · refine ⟨insert e d, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩, Finset.insert_nonempty e d,
      (Finset.image_insert _ _ _).symm⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact he
      · exact hd.mem_faces hs'
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inl (hlt t ht').subset
      · rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact Or.inr (hlt s hs').subset
        · exact hd.subset_or_subset hs' ht'

theorem exists_isPLHomeomorphOn_upperLink_of_faces_finite [FiniteDimensional ℝ E]
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces)
    (hfinite : (upperLink K e).faces.Finite) :
    ∃ f : E → E, IsPLHomeomorphOn f (upperLink K e).space
      (SimplicialComplex.geometricLink K e).space := by
  let _ : Finite (upperLink K e).faces := hfinite.to_subtype
  have hene : e.Nonempty := K.nonempty_of_mem_faces he
  have hapos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hene)
  have hlinksub : (SimplicialComplex.geometricLink K e).faces ⊆ (starAvoiding K e).faces := by
    intro r hr
    obtain ⟨hrne, hdisj, hunion⟩ := (mem_geometricLink_faces_iff K).mp hr
    refine ⟨K.down_closed hunion Finset.subset_union_right hrne, ?_, ?_⟩
    · rwa [Finset.union_comm]
    · intro hsub
      obtain ⟨v, hv⟩ := hene
      exact Finset.disjoint_left.mp hdisj hv (hsub hv)
  have hrayL := ((isConeBase_starAvoiding K he
    (centroid_mem_openSimplex hene)).of_faces_subset hlinksub).radial
  have hL' : IsConeBase (e.centroid ℝ id) (upperLink K e) :=
    (isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
      (upperLink_faces_subset_geometricLink K he)
  refine exists_isPLHomeomorphOn_of_radial (e.centroid ℝ id) _ _ hrayL hL' ?_ ?_
  · rintro f ⟨d, hd, hne, hlt, rfl⟩
    obtain ⟨utop, hutop, htop⟩ := hd.exists_top hne
    obtain ⟨v0, hv0s, hv0e⟩ := Finset.exists_of_ssubset (hlt utop hutop)
    refine ⟨utop \ e, (mem_geometricLink_faces_iff K).mpr
      ⟨⟨v0, Finset.mem_sdiff.mpr ⟨hv0s, hv0e⟩⟩, Finset.disjoint_sdiff, ?_⟩, ?_⟩
    · rw [Finset.union_sdiff_of_subset (hlt utop hutop).subset]
      exact hd.mem_faces hutop
    · intro w hw
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v1, hv1s, hv1e⟩ := Finset.exists_of_ssubset (hlt s hs)
      have hsne : (s \ e).Nonempty := ⟨v1, Finset.mem_sdiff.mpr ⟨hv1s, hv1e⟩⟩
      refine ⟨(((s \ e).card : ℝ))⁻¹ * (s.card : ℝ), mul_pos
        (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hsne)))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr
          (K.nonempty_of_mem_faces (hd.mem_faces hs)))), ?_⟩
      rw [centroid_add_smul_sub_centroid hene (hlt s hs)]
      refine convexHull_mono (fun q hq => ?_)
        (openSimplex_subset_convexHull _ (centroid_mem_openSimplex hsne))
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hq ⊢
      exact ⟨htop s hs hq.1, hq.2⟩
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := (SimplicialComplex.geometricLink K e).mem_space_iff.mp hx
    obtain ⟨hrne, hdisj, hunion⟩ := (mem_geometricLink_faces_iff K).mp hr
    obtain ⟨r₀, hr₀r, hr₀ne, hxr₀⟩ := exists_openSimplex_of_mem_convexHull hxr
    have hrK : r ∈ K.faces := K.down_closed hunion Finset.subset_union_right hrne
    have hr₀K : r₀ ∈ K.faces := K.down_closed hrK hr₀r hr₀ne
    obtain ⟨d₀, hd₀, hd₀ne, hd₀sub, hxd₀⟩ :=
      exists_flag_of_mem_openSimplex K (centroid_mem_openSimplex_of_mem_faces K) hr₀K hxr₀
    obtain ⟨wt, hw0, hw1, hwx⟩ := mem_convexHull_iff_exists_weights.mp hxd₀
    have hinj : Set.InjOn (fun s : Finset E => s.centroid ℝ id) (d₀ : Set (Finset E)) :=
      IsFlag.injOn K (centroid_mem_openSimplex_of_mem_faces K) hd₀
    rw [Finset.sum_image hinj] at hw1 hwx
    have hcardpos : ∀ t ∈ d₀, (0 : ℝ) < (t.card : ℝ) := fun t ht =>
      Nat.cast_pos.mpr (Finset.card_pos.mpr (K.nonempty_of_mem_faces (hd₀.mem_faces ht)))
    have hlam0 : ∀ t ∈ d₀, 0 ≤ wt (t.centroid ℝ id) := fun t ht =>
      hw0 _ (Finset.mem_image_of_mem _ ht)
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, ∑ t ∈ d₀, wt (t.centroid ℝ id) / (t.card : ℝ) = S := ⟨_, rfl⟩
    have hSpos : 0 < S := by
      rw [← hSdef]
      have hlt : ∑ _t ∈ d₀, (0 : ℝ) < ∑ t ∈ d₀, wt (t.centroid ℝ id) := by
        rw [Finset.sum_const_zero, hw1]
        exact one_pos
      obtain ⟨t₀, ht₀, ht₀pos⟩ := Finset.exists_lt_of_sum_lt hlt
      exact Finset.sum_pos' (fun t ht => div_nonneg (hlam0 t ht) (hcardpos t ht).le)
        ⟨t₀, ht₀, div_pos ht₀pos (hcardpos t₀ ht₀)⟩
    have hden : (0 : ℝ) < 1 + (e.card : ℝ) * S :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg hapos.le hSpos.le)
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, (1 + (e.card : ℝ) * S)⁻¹ = σ := ⟨_, rfl⟩
    have hσpos : 0 < σ := by
      rw [← hσdef]
      exact inv_pos.mpr hden
    have hσmul : σ * (1 + (e.card : ℝ) * S) = 1 := by
      rw [← hσdef]
      exact inv_mul_cancel₀ hden.ne'
    have hone : (1 : ℝ) - σ = σ * (e.card : ℝ) * S := by
      have h : σ + σ * (e.card : ℝ) * S = σ * (1 + (e.card : ℝ) * S) := by ring
      rw [hσmul] at h
      linarith
    have hkey : ∀ t ∈ d₀,
        σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (e.card : ℝ)
            = σ * (e.card : ℝ) * (wt (t.centroid ℝ id) / (t.card : ℝ)) ∧
          σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (t.card : ℝ)
            = σ * wt (t.centroid ℝ id) := by
      intro t ht
      have hcne : ((t.card : ℝ)) ≠ 0 := (hcardpos t ht).ne'
      exact ⟨by ring, by field_simp⟩
    have hstep : ∀ t ∈ d₀, (σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (e.card : ℝ)
          + σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (t.card : ℝ)) • (e ∪ t).centroid ℝ id
        = (σ * (e.card : ℝ) * (wt (t.centroid ℝ id) / (t.card : ℝ))) • e.centroid ℝ id
          + (σ * wt (t.centroid ℝ id)) • t.centroid ℝ id := by
      intro t ht
      rw [smul_centroid_union hene (K.nonempty_of_mem_faces (hd₀.mem_faces ht))
        (hdisj.mono_right ((hd₀sub t ht).trans hr₀r)), (hkey t ht).1, (hkey t ht).2]
    have hsumrhs : ∑ t ∈ d₀, ((σ * (e.card : ℝ) * (wt (t.centroid ℝ id) / (t.card : ℝ)))
          • e.centroid ℝ id + (σ * wt (t.centroid ℝ id)) • t.centroid ℝ id)
        = (σ * (e.card : ℝ) * S) • e.centroid ℝ id + σ • x := by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hSdef, ← hwx,
        Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ =>
        mul_smul σ (wt (t.centroid ℝ id)) (t.centroid ℝ id)
    have hfinal : e.centroid ℝ id + σ • (x - e.centroid ℝ id)
        = ∑ t ∈ d₀, (σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (e.card : ℝ)
            + σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (t.card : ℝ))
              • (e ∪ t).centroid ℝ id := by
      rw [Finset.sum_congr rfl hstep, hsumrhs, add_smul_sub_eq_combo, hone]
    have hdflag : IsFlag K (d₀.image fun t => e ∪ t) := by
      refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        exact K.down_closed hunion (Finset.union_subset_union (Finset.Subset.refl e)
          ((hd₀sub t ht).trans hr₀r)) (hene.mono Finset.subset_union_left)
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
        rcases hd₀.subset_or_subset hs' ht' with h | h
        · exact Or.inl (Finset.union_subset_union (Finset.Subset.refl e) h)
        · exact Or.inr (Finset.union_subset_union (Finset.Subset.refl e) h)
    have hdlt : ∀ s ∈ d₀.image fun t => e ∪ t, e ⊂ s := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => ?_⟩
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hd₀.mem_faces ht)
      have hvu : v ∈ e ∪ t := Finset.mem_union_right _ hv
      rw [← heq] at hvu
      exact Finset.disjoint_left.mp (hdisj.mono_right ((hd₀sub t ht).trans hr₀r)) hvu hv
    refine ⟨σ, hσpos, ?_⟩
    rw [hfinal]
    refine (upperLink K e).convexHull_subset_space
      ⟨d₀.image fun t => e ∪ t, hdflag, hd₀ne.image _, hdlt, rfl⟩
      ((convex_convexHull ℝ _).sum_mem (fun t ht => add_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg hσpos.le (hlam0 t ht)) (hcardpos t ht).le) hapos.le)
        (mul_nonneg (div_nonneg (mul_nonneg hσpos.le (hlam0 t ht)) (hcardpos t ht).le)
          (hcardpos t ht).le)) ?_ (fun t ht => subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ht)))))
    have hcongr : ∀ t ∈ d₀, σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (e.card : ℝ)
        + σ * wt (t.centroid ℝ id) / (t.card : ℝ) * (t.card : ℝ)
        = σ * (e.card : ℝ) * (wt (t.centroid ℝ id) / (t.card : ℝ))
          + σ * wt (t.centroid ℝ id) := fun t ht => by rw [(hkey t ht).1, (hkey t ht).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hSdef, hw1, mul_one]
    linarith

theorem exists_isPLHomeomorphOn_upperLink [FiniteDimensional ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {e : Finset E} (he : e ∈ K.faces) :
    ∃ f : E → E, IsPLHomeomorphOn f (upperLink K e).space
      (SimplicialComplex.geometricLink K e).space :=
  exists_isPLHomeomorphOn_upperLink_of_faces_finite K he (upperLink_faces_finite K e)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/UpperLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : Geometry.SimplicialComplex ℝ E)

theorem centroid_injOn_barycentricSubdivision {e e' : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (he' : e' ∈ (barycentricSubdivision K).faces)
    (h : e.centroid ℝ id = e'.centroid ℝ id) : e = e' :=
  injOn_faces_of_mem_openSimplex (barycentricSubdivision K)
    (centroid_mem_openSimplex_of_mem_faces _) he he' h

theorem subset_mem_barycentricSubdivision {e s : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hs : s ⊆ e) (hne : s.Nonempty) :
    s ∈ (barycentricSubdivision K).faces :=
  (barycentricSubdivision K).down_closed he hs hne

theorem isFlag_of_subsets_of_chain {e : Finset E} (he : e ∈ (barycentricSubdivision K).faces)
    {d : Finset (Finset E)} (hd : ∀ s ∈ d, s.Nonempty ∧ s ⊆ e)
    (hchain : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) : IsFlag (barycentricSubdivision K) d :=
  ⟨fun s hs => subset_mem_barycentricSubdivision K he (hd s hs).2 (hd s hs).1, hchain⟩

theorem image_centroid_erase {D : Finset (Finset E)} (hD : IsFlag (barycentricSubdivision K) D)
    {e : Finset E} (he : e ∈ (barycentricSubdivision K).faces) :
    ((D.image fun s => s.centroid ℝ id).erase (e.centroid ℝ id)) =
      (D.erase e).image fun s => s.centroid ℝ id := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hz, s, hs, rfl⟩
    exact ⟨s, ⟨fun h => hz (h ▸ rfl), hs⟩, rfl⟩
  · rintro ⟨s, ⟨hse, hs⟩, rfl⟩
    refine ⟨fun h => hse (centroid_injOn_barycentricSubdivision K (hD.mem_faces hs) he h),
      s, hs, rfl⟩

theorem centroid_notMem_image_of_ssubset {D : Finset (Finset E)}
    (hD : IsFlag (barycentricSubdivision K) D) {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hD' : ∀ s ∈ D, s ≠ e) :
    e.centroid ℝ id ∉ D.image fun s => s.centroid ℝ id := by
  intro h
  obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp h
  exact hD' s hs (centroid_injOn_barycentricSubdivision K (hD.mem_faces hs) he heq)

theorem mem_of_centroid_mem_image {D : Finset (Finset E)}
    (hD : IsFlag (barycentricSubdivision K) D) {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces)
    (h : e.centroid ℝ id ∈ D.image fun s => s.centroid ℝ id) : e ∈ D := by
  obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp h
  exact (centroid_injOn_barycentricSubdivision K (hD.mem_faces hs) he heq) ▸ hs

variable (L : Geometry.SimplicialComplex ℝ E)

open Classical in
theorem mem_filter_centroid_iff {e s : Finset E} (hs : s ⊆ e) :
    (s ∩ e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v).Nonempty ↔
      ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ s := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hvs, hvf⟩ := Finset.mem_inter.mp hv
    obtain ⟨-, σ, hσ, rfl⟩ := Finset.mem_filter.mp hvf
    exact ⟨σ, hσ, hvs⟩
  · rintro ⟨σ, hσ, hσs⟩
    exact ⟨σ.centroid ℝ id, Finset.mem_inter.mpr ⟨hσs, Finset.mem_filter.mpr ⟨hs hσs, σ, hσ, rfl⟩⟩⟩

open Classical in
theorem mem_geometricLink_faceNeighborhood_iff {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e)
    {s : Finset E} :
    s ∈ (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).faces ↔
      ∃ D₁ : Finset (Finset E), IsFlag (barycentricSubdivision K) D₁ ∧ D₁.Nonempty ∧
        (∀ x ∈ D₁, x ⊂ e) ∧ (∀ x ∈ D₁, ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ x) ∧
        s = D₁.image fun x => x.centroid ℝ id := by
  rw [SimplicialComplex.mem_geometricLink_singleton, mem_faceNeighborhood_faces_iff]
  constructor
  · rintro ⟨hsne, hcs, d, hd, hchain, -, hdf, hins⟩
    have hdflag := isFlag_of_subsets_of_chain K he hd hchain
    have hed : e ∈ d := mem_of_centroid_mem_image K hdflag he (hins ▸ Finset.mem_insert_self _ _)
    refine ⟨d.erase e, hdflag.mono (Finset.erase_subset e d), ?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hsne
      have hz' : z ∈ (d.image fun x => x.centroid ℝ id).erase (e.centroid ℝ id) := by
        rw [Finset.mem_erase, ← hins]
        exact ⟨fun h => hcs (h ▸ hz), Finset.mem_insert_of_mem hz⟩
      rw [image_centroid_erase K hdflag he] at hz'
      obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hz'
      exact ⟨x, hx⟩
    · intro x hx
      exact Finset.ssubset_iff_subset_ne.mpr ⟨(hd x (Finset.mem_of_mem_erase hx)).2,
        (Finset.mem_erase.mp hx).1⟩
    · intro x hx
      exact (mem_filter_centroid_iff L (hd x (Finset.mem_of_mem_erase hx)).2).mp
        (hdf x (Finset.mem_of_mem_erase hx))
    · rw [← image_centroid_erase K hdflag he, ← hins, Finset.erase_insert hcs]
  · rintro ⟨D₁, hD₁, hne, hlt, hL, rfl⟩
    refine ⟨hne.image _, centroid_notMem_image_of_ssubset K hD₁ he fun x hx => (hlt x hx).ne, ?_⟩
    refine ⟨insert e D₁, ?_, ?_, Finset.insert_nonempty e D₁, ?_, by rw [Finset.image_insert]⟩
    · rw [Finset.forall_mem_insert]
      exact ⟨⟨(barycentricSubdivision K).nonempty_of_mem_faces he, subset_rfl⟩, fun x hx =>
        ⟨(barycentricSubdivision K).nonempty_of_mem_faces (hD₁.mem_faces hx), (hlt x hx).subset⟩⟩
    · rw [Finset.forall_mem_insert]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [Finset.forall_mem_insert]
        exact ⟨Or.inl subset_rfl, fun y hy => Or.inr (hlt y hy).subset⟩
      · rw [Finset.forall_mem_insert]
        exact ⟨Or.inl (hlt x hx).subset, fun y hy => hD₁.subset_or_subset hx hy⟩
    · rw [Finset.forall_mem_insert]
      exact ⟨(mem_filter_centroid_iff L subset_rfl).mpr hef, fun x hx =>
        (mem_filter_centroid_iff L (hlt x hx).subset).mpr (hL x hx)⟩

open Classical in
theorem geometricLink_derivedNeighborhood_eq_internalJoin {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces)
    (hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e)
    (hA : (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).faces ⊆
        (secondDerived K).faces)
    (hB : (upperLink (barycentricSubdivision K) e).faces ⊆ (secondDerived K).faces)
    (hunion : ∀ s ∈ (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).faces,
      ∀ t ∈ (upperLink (barycentricSubdivision K) e).faces, s ∪ t ∈ (secondDerived K).faces) :
    SimplicialComplex.geometricLink (derivedNeighborhood K L) {e.centroid ℝ id} =
      internalJoin (secondDerived K)
        (SimplicialComplex.geometricLink
          (faceNeighborhood e ((barycentricSubdivision K).indep he)
            (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id})
        (upperLink (barycentricSubdivision K) e) hA hB hunion := by
  ext t
  rw [SimplicialComplex.mem_geometricLink_singleton, mem_derivedNeighborhood_faces_iff,
    mem_internalJoin_faces_iff]
  constructor
  · rintro ⟨htne, hct, D, hD, -, hDL, hins⟩
    have heD : e ∈ D := mem_of_centroid_mem_image K hD he (hins ▸ Finset.mem_insert_self _ _)
    have ht : t = (D.erase e).image fun s => s.centroid ℝ id := by
      rw [← image_centroid_erase K hD he, ← hins, Finset.erase_insert hct]
    have hsplit : D.erase e = D.filter (· ⊂ e) ∪ D.filter (e ⊂ ·) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxe, hx⟩
        rcases hD.subset_or_subset hx heD with h | h
        · exact Or.inl ⟨hx, Finset.ssubset_iff_subset_ne.mpr ⟨h, hxe⟩⟩
        · exact Or.inr ⟨hx, Finset.ssubset_iff_subset_ne.mpr ⟨h, fun h' => hxe h'.symm⟩⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact ⟨h.ne, hx⟩
        · exact ⟨fun h' => h.ne h'.symm, hx⟩
    rw [ht, hsplit, Finset.image_union]
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩
    · rcases (D.filter (· ⊂ e)).eq_empty_or_nonempty with h | h
      · rw [h, Finset.image_empty]
        exact Or.inl rfl
      · refine Or.inr ((mem_geometricLink_faceNeighborhood_iff K L he hef).mpr
          ⟨_, hD.mono (Finset.filter_subset _ _), h, fun x hx => (Finset.mem_filter.mp hx).2,
            fun x hx => hDL x (Finset.mem_of_mem_filter x hx), rfl⟩)
    · rcases (D.filter (e ⊂ ·)).eq_empty_or_nonempty with h | h
      · rw [h, Finset.image_empty]
        exact Or.inl rfl
      · exact Or.inr ⟨_, hD.mono (Finset.filter_subset _ _), h,
          fun x hx => (Finset.mem_filter.mp hx).2, rfl⟩
    · obtain ⟨z, hz⟩ := htne
      rw [ht, hsplit, Finset.image_union] at hz
      rcases Finset.mem_union.mp hz with h | h
      · exact Or.inl ⟨z, h⟩
      · exact Or.inr ⟨z, h⟩
  · rintro ⟨s, r, hs, hr, hne, rfl⟩
    obtain ⟨D₁, hD₁, hlt, hL₁, rfl⟩ : ∃ D₁ : Finset (Finset E),
        IsFlag (barycentricSubdivision K) D₁ ∧ (∀ x ∈ D₁, x ⊂ e) ∧
        (∀ x ∈ D₁, ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ x) ∧
        s = D₁.image fun x => x.centroid ℝ id := by
      rcases hs with rfl | hs
      · exact ⟨∅, ⟨fun x hx => absurd hx (Finset.notMem_empty x),
          fun x hx => absurd hx (Finset.notMem_empty x)⟩, fun x hx => absurd hx (Finset.notMem_empty
              x),
          fun x hx => absurd hx (Finset.notMem_empty x), by rw [Finset.image_empty]⟩
      · obtain ⟨D₁, hD₁, -, hlt, hL₁, rfl⟩ :=
          (mem_geometricLink_faceNeighborhood_iff K L he hef).mp hs
        exact ⟨D₁, hD₁, hlt, hL₁, rfl⟩
    obtain ⟨D₂, hD₂, hgt, rfl⟩ : ∃ D₂ : Finset (Finset E),
        IsFlag (barycentricSubdivision K) D₂ ∧ (∀ x ∈ D₂, e ⊂ x) ∧
        r = D₂.image fun x => x.centroid ℝ id := by
      rcases hr with rfl | hr
      · exact ⟨∅, ⟨fun x hx => absurd hx (Finset.notMem_empty x),
          fun x hx => absurd hx (Finset.notMem_empty x)⟩, fun x hx => absurd hx (Finset.notMem_empty
              x),
          by rw [Finset.image_empty]⟩
      · obtain ⟨D₂, hD₂, -, hgt, rfl⟩ := (mem_upperLink_faces_iff _ _).mp hr
        exact ⟨D₂, hD₂, hgt, rfl⟩
    have hflag : IsFlag (barycentricSubdivision K) (insert e (D₁ ∪ D₂)) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.forall_mem_insert]
        refine ⟨he, fun x hx => ?_⟩
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hD₁.mem_faces hx
        · exact hD₂.mem_faces hx
      · rw [Finset.forall_mem_insert]
        refine ⟨?_, fun x hx => ?_⟩
        · rw [Finset.forall_mem_insert]
          refine ⟨Or.inl subset_rfl, fun y hy => ?_⟩
          rcases Finset.mem_union.mp hy with hy | hy
          · exact Or.inr (hlt y hy).subset
          · exact Or.inl (hgt y hy).subset
        · rw [Finset.forall_mem_insert]
          refine ⟨?_, fun y hy => ?_⟩
          · rcases Finset.mem_union.mp hx with hx | hx
            · exact Or.inl (hlt x hx).subset
            · exact Or.inr (hgt x hx).subset
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases Finset.mem_union.mp hy with hy | hy
              · exact hD₁.subset_or_subset hx hy
              · exact Or.inl ((hlt x hx).subset.trans (hgt y hy).subset)
            · rcases Finset.mem_union.mp hy with hy | hy
              · exact Or.inr ((hlt y hy).subset.trans (hgt x hx).subset)
              · exact hD₂.subset_or_subset hx hy
    refine ⟨?_, ?_, insert e (D₁ ∪ D₂), hflag, Finset.insert_nonempty _ _, ?_, ?_⟩
    · rcases hne with h | h
      · exact h.mono Finset.subset_union_left
      · exact h.mono Finset.subset_union_right
    · rw [← Finset.image_union]
      exact centroid_notMem_image_of_ssubset K (hflag.mono (Finset.subset_insert _ _)) he
        fun x hx => by
          rcases Finset.mem_union.mp hx with hx | hx
          · exact (hlt x hx).ne
          · exact fun h => (hgt x hx).ne h.symm
    · rw [Finset.forall_mem_insert]
      refine ⟨hef, fun x hx => ?_⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hL₁ x hx
      · obtain ⟨σ, hσ, hσe⟩ := hef
        exact ⟨σ, hσ, (hgt x hx).subset hσe⟩
    · rw [Finset.image_insert, Finset.image_union]

theorem faceNeighborhood_faces_subset_secondDerived {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (f : Finset E) :
    (faceNeighborhood e ((barycentricSubdivision K).indep he) f).faces ⊆ (secondDerived K).faces :=
        by
  rintro u ⟨d, hd, hchain, hne, -, rfl⟩
  exact ⟨d, isFlag_of_subsets_of_chain K he hd hchain, hne, rfl⟩

open Classical in
theorem geometricLink_faceNeighborhood_faces_subset_secondDerived {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) :
    (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).faces ⊆
      (secondDerived K).faces :=
  (SimplicialComplex.geometricLink_le _ _).trans (faceNeighborhood_faces_subset_secondDerived K he
      _)

open Classical in
theorem union_mem_secondDerived_of_lower_upper {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e) :
    ∀ s ∈ (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).faces,
      ∀ t ∈ (upperLink (barycentricSubdivision K) e).faces, s ∪ t ∈ (secondDerived K).faces := by
  intro s hs t ht
  obtain ⟨D₁, hD₁, hne₁, hlt, -, rfl⟩ := (mem_geometricLink_faceNeighborhood_iff K L he hef).mp hs
  obtain ⟨D₂, hD₂, -, hgt, rfl⟩ := (mem_upperLink_faces_iff _ _).mp ht
  refine ⟨D₁ ∪ D₂, ⟨fun x hx => ?_, fun x hx y hy => ?_⟩, hne₁.mono Finset.subset_union_left,
    by rw [Finset.image_union]⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact hD₁.mem_faces hx
    · exact hD₂.mem_faces hx
  · rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact hD₁.subset_or_subset hx hy
      · exact Or.inl ((hlt x hx).subset.trans (hgt y hy).subset)
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact Or.inr ((hlt y hy).subset.trans (hgt x hx).subset)
      · exact hD₂.subset_or_subset hx hy

open Classical in
theorem disjoint_lower_upper {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e) :
    ∀ s ∈ (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).faces,
      ∀ t ∈ (upperLink (barycentricSubdivision K) e).faces, Disjoint s t := by
  intro s hs t ht
  obtain ⟨D₁, hD₁, -, hlt, -, rfl⟩ := (mem_geometricLink_faceNeighborhood_iff K L he hef).mp hs
  obtain ⟨D₂, hD₂, -, hgt, rfl⟩ := (mem_upperLink_faces_iff _ _).mp ht
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz₂
  have hxy := centroid_injOn_barycentricSubdivision K (hD₂.mem_faces hy) (hD₁.mem_faces hx) heq
  exact (hlt x hx).ne (Finset.Subset.antisymm (hlt x hx).subset (hxy ▸ (hgt y hy).subset))

open Classical in
theorem geometricLink_derivedNeighborhood_eq {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e) :
    SimplicialComplex.geometricLink (derivedNeighborhood K L) {e.centroid ℝ id} =
      internalJoin (secondDerived K)
        (SimplicialComplex.geometricLink
          (faceNeighborhood e ((barycentricSubdivision K).indep he)
            (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id})
        (upperLink (barycentricSubdivision K) e)
        (geometricLink_faceNeighborhood_faces_subset_secondDerived K L he)
        (upperLink_faces_subset _ _) (union_mem_secondDerived_of_lower_upper K L he hef) :=
  geometricLink_derivedNeighborhood_eq_internalJoin K L he hef _ _ _

theorem geometricLink_derivedNeighborhood_eq_of_subset {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces)
    (hsub : ∀ v ∈ e, ∃ σ ∈ L.faces, σ.centroid ℝ id = v) :
    SimplicialComplex.geometricLink (derivedNeighborhood K L) {e.centroid ℝ id} =
      SimplicialComplex.geometricLink (secondDerived K) {e.centroid ℝ id} := by
  ext t
  rw [SimplicialComplex.mem_geometricLink_singleton, SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨htne, hct, hins⟩
    exact ⟨htne, hct, derivedNeighborhood_faces_subset K L hins⟩
  · rintro ⟨htne, hct, D, hD, hne, hins⟩
    have heD : e ∈ D := mem_of_centroid_mem_image K hD he (hins ▸ Finset.mem_insert_self _ _)
    refine ⟨htne, hct, D, hD, hne, fun e' he' => ?_, hins⟩
    obtain ⟨v, hv⟩ := (barycentricSubdivision K).nonempty_of_mem_faces (hD.mem_faces he')
    rcases hD.subset_or_subset he' heD with h | h
    · obtain ⟨σ, hσ, hσv⟩ := hsub v (h hv)
      exact ⟨σ, hσ, hσv ▸ hv⟩
    · obtain ⟨w, hw⟩ := (barycentricSubdivision K).nonempty_of_mem_faces he
      obtain ⟨σ, hσ, hσw⟩ := hsub w hw
      exact ⟨σ, hσ, hσw ▸ h hw⟩

theorem exists_eq_centroid_of_singleton_mem_barycentricSubdivision {v : E}
    (hv : {v} ∈ (barycentricSubdivision K).faces) : ∃ e ∈ K.faces, e.centroid ℝ id = v := by
  obtain ⟨d, hd, hne, hdv⟩ := hv
  obtain ⟨e, he⟩ := hne
  have : e.centroid ℝ id ∈ ({v} : Finset E) := by
    rw [hdv]
    exact Finset.mem_image_of_mem _ he
  exact ⟨e, hd.mem_faces he, Finset.mem_singleton.mp this⟩

theorem internalJoin_eq_left_of_faces_eq_empty {A B : Geometry.SimplicialComplex ℝ E}
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces)
    (hunion : ∀ s ∈ A.faces, ∀ t ∈ B.faces, s ∪ t ∈ K.faces) (hBe : B.faces = ∅) :
    internalJoin K A B hA hB hunion = A := by
  ext u
  rw [mem_internalJoin_faces_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hne, rfl⟩
    rcases ht with rfl | ht
    · rw [Finset.union_empty]
      rcases hs with rfl | hs
      · rcases hne with h | h
        · exact absurd h Finset.not_nonempty_empty
        · exact absurd h Finset.not_nonempty_empty
      · exact hs
    · rw [hBe] at ht
      exact absurd ht (Set.notMem_empty t)
  · intro hu
    exact ⟨u, ∅, Or.inr hu, Or.inl rfl, Or.inl (A.nonempty_of_mem_faces hu), by rw
        [Finset.union_empty]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodManifold.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem singleton_centroid_mem_barycentricSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {e : Finset E} (he : e ∈ K.faces) :
    {e.centroid ℝ id} ∈ (barycentricSubdivision K).faces :=
  ⟨{e}, ⟨fun s hs => (Finset.mem_singleton.mp hs).symm ▸ he, fun s hs t ht =>
    Or.inl ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm ▸
      Finset.Subset.refl _)⟩, Finset.singleton_nonempty e, by rw [Finset.image_singleton]⟩

open Classical in
theorem upperLink_faces_eq_empty_of_card [FiniteDimensional ℝ E] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (h : IsCombinatorialManifoldWithBoundary (n + 1) K) {e : Finset E} (hcard : e.card = n + 2) :
    (upperLink K e).faces = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro u ⟨d, hd, hne, hgt, -⟩
  obtain ⟨s, hs⟩ := hne
  have h1 := Finset.card_lt_card (hgt s hs)
  have h2 := h.card_le K (hd.mem_faces hs)
  omega

open Classical in
theorem isPLSphere_or_isPLBall_geometricLink_derivedNeighborhood_of_subset
    [FiniteDimensional ℝ E] {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (h : IsCombinatorialManifoldWithBoundary (n + 1) K) {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces)
    (hsub : ∀ v ∈ e, ∃ σ ∈ L.faces, σ.centroid ℝ id = v) :
    IsPLSphere n (SimplicialComplex.geometricLink (derivedNeighborhood K L)
      {e.centroid ℝ id}).space ∨
      IsPLBall n (SimplicialComplex.geometricLink (derivedNeighborhood K L)
        {e.centroid ℝ id}).space := by
  rw [geometricLink_derivedNeighborhood_eq_of_subset K L he hsub]
  exact h.secondDerived _ (singleton_centroid_mem_barycentricSubdivision _ he)

open Classical in
theorem isPLBall_geometricLink_derivedNeighborhood_of_lower [FiniteDimensional ℝ E] {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (h : IsCombinatorialManifoldWithBoundary (n + 1) K) {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e)
    {k : ℕ} (hcard : e.card = k + 2)
    (hlower : IsPLBall k (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id}).space) :
    IsPLBall n (SimplicialComplex.geometricLink (derivedNeighborhood K L)
      {e.centroid ℝ id}).space := by
  have hK' : IsCombinatorialManifoldWithBoundary (n + 1) (barycentricSubdivision K) :=
    h.barycentricSubdivision
  have hfinU := (upperLink_faces_finite (barycentricSubdivision K) e).to_subtype
  have hfinF := (faceNeighborhood_faces_finite e ((barycentricSubdivision K).indep he)
    (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)).to_subtype
  rw [geometricLink_derivedNeighborhood_eq K L he hef]
  have hcardle : e.card ≤ n + 2 := hK'.card_le _ he
  rcases Nat.lt_or_ge k n with hkn | hkn
  · have hfinJ := (internalJoin_faces_finite (secondDerived K) _ _
      (geometricLink_faceNeighborhood_faces_subset_secondDerived K L he)
      (upperLink_faces_subset _ _) (union_mem_secondDerived_of_lower_upper K L he hef)).to_subtype
    have hfinJ' := (joinComplex_faces_finite (SimplicialComplex.geometricLink
      (faceNeighborhood e ((barycentricSubdivision K).indep he)
        (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id})
      (upperLink (barycentricSubdivision K) e)).to_subtype
    have hiso := (isGlueIso_internalJoin (secondDerived K) _ _
      (geometricLink_faceNeighborhood_faces_subset_secondDerived K L he)
      (upperLink_faces_subset _ _) (union_mem_secondDerived_of_lower_upper K L he hef)
      (disjoint_lower_upper K L he hef)).isPLHomeomorphOn
    obtain ⟨g, hg⟩ := exists_isPLHomeomorphOn_upperLink (barycentricSubdivision K) he
    have hupper := hK'.isPLSphere_or_isPLBall_geometricLink _ he
      (show e.card = (k + 1) + 1 by omega) (by omega)
    have hjoin : IsPLBall n (joinComplex (SimplicialComplex.geometricLink
        (faceNeighborhood e ((barycentricSubdivision K).indep he)
          (e.filter fun v => ∃ σ ∈ L.faces, σ.centroid ℝ id = v)) {e.centroid ℝ id})
        (upperLink (barycentricSubdivision K) e)).space := by
      have hdim : k + (n - (k + 1)) + 1 = n := by omega
      rcases hupper with hs | hb
      · have := isPLBall_joinComplex_of_isPLBall_of_isPLSphere hlower (hs.of_isPLHomeomorphOn
          hg.symm)
        rwa [hdim] at this
      · have := isPLBall_joinComplex_of_isPLBall_of_isPLBall hlower (hb.of_isPLHomeomorphOn hg.symm)
        rwa [hdim] at this
    exact hjoin.of_isPLHomeomorphOn hiso.symm
  · have hk : k = n := by omega
    subst hk
    have hempty := upperLink_faces_eq_empty_of_card _ hK' hcard
    have heq := internalJoin_eq_left_of_faces_eq_empty (secondDerived K)
      (geometricLink_faceNeighborhood_faces_subset_secondDerived K L he)
      (upperLink_faces_subset _ _) (union_mem_secondDerived_of_lower_upper K L he hef) hempty
    rw [heq]
    exact hlower

open Classical in
theorem IsCombinatorialManifoldWithBoundary.derivedNeighborhood [FiniteDimensional ℝ E] {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (h : IsCombinatorialManifoldWithBoundary (n + 1) K) (L : Geometry.SimplicialComplex ℝ E) :
    IsCombinatorialManifoldWithBoundary (n + 1)
      (DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhood K L) := by
  intro v hv
  have hvK'' : {v} ∈ (PiecewiseLinear.secondDerived K).faces := derivedNeighborhood_faces_subset K L
      hv
  obtain ⟨e, he, rfl⟩ :=
    exists_eq_centroid_of_singleton_mem_barycentricSubdivision
        (PiecewiseLinear.barycentricSubdivision K) hvK''
  have hef : ∃ σ ∈ L.faces, σ.centroid ℝ id ∈ e :=
    (singleton_centroid_mem_derivedNeighborhood_iff K L he).mp hv
  by_cases hsub : ∀ w ∈ e, ∃ σ ∈ L.faces, σ.centroid ℝ id = w
  · exact isPLSphere_or_isPLBall_geometricLink_derivedNeighborhood_of_subset K L h he hsub
  · obtain ⟨w, hw⟩ := not_forall.mp hsub
    obtain ⟨hwe, hwL⟩ := Classical.not_imp.mp hw
    have hfT : (e.filter fun x => ∃ σ ∈ L.faces, σ.centroid ℝ id = x) ⊆ e :=
      Finset.filter_subset _ _
    have hfne : (e.filter fun x => ∃ σ ∈ L.faces, σ.centroid ℝ id = x).Nonempty := by
      obtain ⟨σ, hσ, hσe⟩ := hef
      exact ⟨_, Finset.mem_filter.mpr ⟨hσe, σ, hσ, rfl⟩⟩
    have hfe : (e.filter fun x => ∃ σ ∈ L.faces, σ.centroid ℝ id = x) ≠ e := by
      intro heq
      have hwf : w ∈ e.filter fun x => ∃ σ ∈ L.faces, σ.centroid ℝ id = x := by
        rw [heq]
        exact hwe
      exact hwL (Finset.mem_filter.mp hwf).2
    obtain ⟨k, hk⟩ : ∃ k, e.card = k + 2 := by
      refine ⟨e.card - 2, ?_⟩
      have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfT, hfe⟩)
      have h2 := Finset.card_pos.mpr hfne
      omega
    exact Or.inr (isPLBall_geometricLink_derivedNeighborhood_of_lower K L h he hef hk
      (isPLBall_geometricLink_faceNeighborhood_centroid ((PiecewiseLinear.barycentricSubdivision
          K).indep he)
        hfT hfne hfe hk))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodManifold.lean ======
