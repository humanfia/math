-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SimplicialMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/Cone.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Star
import Submission.DG.Topology.PiecewiseLinear.Polyhedron
import Submission.DG.Topology.SimplicialComplex.GeometricLink

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplicialMap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
noncomputable def carrierFace (K : Geometry.SimplicialComplex ℝ E) (x : E) : Finset E :=
  if h : x ∈ K.space then Classical.choose (exists_face_mem_openSimplex K h) else ∅

theorem carrierFace_spec {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces ∧ x ∈ openSimplex (carrierFace K x) := by
  rw [carrierFace, dite_eq_left hx]
  exact Classical.choose_spec (exists_face_mem_openSimplex K hx)

theorem carrierFace_mem {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces :=
  (carrierFace_spec hx).1

theorem mem_openSimplex_carrierFace {K : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ K.space) : x ∈ openSimplex (carrierFace K x) :=
  (carrierFace_spec hx).2

theorem mem_convexHull_carrierFace {K : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ K.space) : x ∈ convexHull ℝ ((carrierFace K x : Finset E) : Set E) :=
  openSimplex_subset_convexHull _ (mem_openSimplex_carrierFace hx)

theorem carrierFace_subset {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hxs : x ∈ convexHull ℝ (s : Set E)) :
    carrierFace K x ⊆ s :=
  face_subset_of_mem_openSimplex_of_mem_convexHull K (carrierFace_mem hx) hs
    (mem_openSimplex_carrierFace hx) hxs

theorem weights_eq_of_subset [DecidableEq E] {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∀ v ∈ s, weights s x v = if v ∈ t then weights t x v else 0 := by
  have hxs : x ∈ convexHull ℝ (s : Set E) := convexHull_mono (Finset.coe_subset.mpr hts) hxt
  refine weights_eq hs hxs ?_ ?_
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights hxt
  · simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights_smul hxt

theorem weights_eq_of_subset_of_mem {s t : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hts : t ⊆ s) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hv : v ∈ t) :
    weights s x v = weights t x v := by
  classical
  rw [weights_eq_of_subset hs hts hxt v (hts hv), ite_eq_left hv]

theorem weights_eq_zero_of_subset_of_notMem {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hvs : v ∈ s) (hvt : v ∉ t) :
    weights s x v = 0 := by
  classical
  rw [weights_eq_of_subset hs hts hxt v hvs, ite_eq_right hvt]

noncomputable def simplicialMap (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) (x : E) : F :=
  ∑ v ∈ carrierFace K x, weights (carrierFace K x) x v • φ v

theorem simplicialMap_eq_of_mem (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) :
    simplicialMap K φ x = ∑ v ∈ s, weights s x v • φ v := by
  classical
  have hx : x ∈ K.space := K.convexHull_subset_space hs hxs
  have hts := carrierFace_subset hx hs hxs
  have hxt := mem_convexHull_carrierFace hx
  unfold simplicialMap
  symm
  refine (Finset.sum_subset hts fun v hv hvt => ?_).symm.trans ?_
  · rw [weights_eq_zero_of_subset_of_notMem (K.indep hs) hts hxt hv hvt, zero_smul]
  · exact Finset.sum_congr rfl fun v hv => by
      rw [weights_eq_of_subset_of_mem (K.indep hs) hts hxt hv]

theorem simplicialMap_vertex (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {v : E}
    (hv : {v} ∈ K.faces) : simplicialMap K φ v = φ v := by
  have hmem : v ∈ convexHull ℝ (({v} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))
  rw [simplicialMap_eq_of_mem K φ hv hmem]
  have h1 : weights {v} v v = 1 := by
    have := sum_weights hmem
    rwa [Finset.sum_singleton] at this
  rw [Finset.sum_singleton, h1, one_smul]

theorem exists_affineMap_eqOn_simplicialMap [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ A : E →ᵃ[ℝ] F, EqOn (simplicialMap K φ) A (convexHull ℝ (s : Set E)) := by
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn (K.indep hs) φ
  refine ⟨A, fun x hx => ?_⟩
  rw [simplicialMap_eq_of_mem K φ hs hx]
  have hw := sum_weights hx
  have h1 : ∑ v ∈ s, weights s x v • v = s.affineCombination ℝ id (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s id (weights s x) hw).symm
  have h2 : ∑ v ∈ s, weights s x v • A v = s.affineCombination ℝ (A ∘ id) (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s (A ∘ id) (weights s x) hw).symm
  calc ∑ v ∈ s, weights s x v • φ v
      = ∑ v ∈ s, weights s x v • A v := Finset.sum_congr rfl fun v hv => by rw [hA v hv]
    _ = A (∑ v ∈ s, weights s x v • v) := by
        rw [h1, h2, Finset.map_affineCombination s id (weights s x) hw A]
    _ = A x := by rw [sum_weights_smul hx]

theorem isPiecewiseAffineOn_simplicialMap [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (φ : E → F) :
    IsPiecewiseAffineOn (simplicialMap K φ) K.space :=
  isPiecewiseAffineOn_space_of_forall_face K fun _ hs =>
    exists_affineMap_eqOn_simplicialMap K φ hs

theorem simplicialMap_mem_convexHull_image [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (φ : E → F) {s : Finset E} (hs : s ∈ K.faces) {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) :
    simplicialMap K φ x ∈ convexHull ℝ ((s.image φ : Finset F) : Set F) := by
  rw [simplicialMap_eq_of_mem K φ hs hxs]
  exact (convex_convexHull ℝ _).sum_mem (fun v hv => weights_nonneg hxs hv) (sum_weights hxs)
    fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hv))

theorem simplicialMap_mapsTo [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F) (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    MapsTo (simplicialMap K φ) K.space L.space := fun _ hx =>
  L.convexHull_subset_space (hφ _ (carrierFace_mem hx))
    (simplicialMap_mem_convexHull_image K φ (carrierFace_mem hx) (mem_convexHull_carrierFace hx))

theorem simplicialMap_simplicialMap [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F) (ψ : F → E)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) (hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v)
    {x : E} (hx : x ∈ K.space) : simplicialMap L ψ (simplicialMap K φ x) = x := by
  classical
  have hs : carrierFace K x ∈ K.faces := carrierFace_mem hx
  have hxs : x ∈ convexHull ℝ ((carrierFace K x : Finset E) : Set E) :=
    mem_convexHull_carrierFace hx
  set s := carrierFace K x with hsdef
  have hinj : ∀ v ∈ s, ∀ w ∈ s, φ v = φ w → v = w := fun v hv w hw h => by
    rw [← hψφ s hs v hv, ← hψφ s hs w hw, h]
  have ht : s.image φ ∈ L.faces := hφ s hs
  have hfx : simplicialMap K φ x = ∑ v ∈ s, weights s x v • φ v :=
    simplicialMap_eq_of_mem K φ hs hxs
  have hfxt : simplicialMap K φ x ∈ convexHull ℝ ((s.image φ : Finset F) : Set F) :=
    simplicialMap_mem_convexHull_image K φ hs hxs
  have hwt : ∀ u ∈ s.image φ, weights (s.image φ) (simplicialMap K φ x) u = weights s x (ψ u) := by
    refine weights_eq (L.indep ht) hfxt ?_ ?_
    · rw [Finset.sum_image hinj, ← sum_weights hxs]
      exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]
    · rw [Finset.sum_image hinj, hfx]
      exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]
  rw [simplicialMap_eq_of_mem L ψ ht hfxt, Finset.sum_congr rfl fun u hu => by rw [hwt u hu],
    Finset.sum_image hinj]
  conv_rhs => rw [← sum_weights_smul hxs]
  exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]

theorem isPLHomeomorphOn_simplicialMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces] (φ : E → F) (ψ : F → E)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) (hψ : ∀ t ∈ L.faces, t.image ψ ∈ K.faces)
    (hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v) (hφψ : ∀ t ∈ L.faces, ∀ u ∈ t, φ (ψ u) = u) :
    IsPLHomeomorphOn (simplicialMap K φ) K.space L.space := by
  have hinv : InvOn (simplicialMap L ψ) (simplicialMap K φ) K.space L.space :=
    ⟨fun _ hx => simplicialMap_simplicialMap K L φ ψ hφ hψφ hx,
      fun _ hy => simplicialMap_simplicialMap L K ψ φ hψ hφψ hy⟩
  have hbij : BijOn (simplicialMap K φ) K.space L.space :=
    hinv.bijOn (simplicialMap_mapsTo K L φ hφ) (simplicialMap_mapsTo L K ψ hψ)
  refine ⟨hbij, isPiecewiseAffineOn_simplicialMap K φ,
    (isPiecewiseAffineOn_simplicialMap L ψ).congr fun y hy => ?_⟩
  have h1 := hbij.invOn_invFunOn
  exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (simplicialMap_mapsTo L K ψ hψ hy)
    ((h1.2 hy).trans (hinv.2 hy).symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplicialMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Cone.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsRadiallyInjective (p : E) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → y = p + t • (x - p) → y = x

theorem add_smul_sub_eq_combo (p x : E) (s : ℝ) : p + s • (x - p) = (1 - s) • p + s • x := by
  simp only [sub_smul, one_smul, smul_sub]
  abel

theorem IsRadiallyInjective.eq_of_add_smul_eq {p : E} {S : Set E}
    (hS : IsRadiallyInjective p S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hxy : p + s • (x - p) = p + t • (y - p)) : x = y := by
  have heq : s • (x - p) = t • (y - p) := add_left_cancel hxy
  have h := congrArg (fun v : E => t⁻¹ • v) heq
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h
  apply (hS x hx y hy (s / t) (div_pos hs ht) ?_).symm
  rw [div_eq_inv_mul, h, add_sub_cancel]

theorem exists_ray_mem_convexHull_of_mem_convexHull_insert [DecidableEq E] {p : E}
    {τ : Finset E} {w : E} (hw : w ∈ convexHull ℝ ((insert p τ : Finset E) : Set E))
    (hwp : w ≠ p) : ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E) := by
  by_cases hpτ : p ∈ τ
  · rw [Finset.insert_eq_of_mem hpτ] at hw
    exact ⟨1, one_pos, by rwa [one_smul, add_sub_cancel]⟩
  obtain ⟨μ, hμ₀, hμ₁, hμw⟩ := mem_convexHull_iff_exists_weights.mp hw
  rw [Finset.sum_insert hpτ] at hμ₁ hμw
  have hτ₀ : 0 ≤ ∑ v ∈ τ, μ v :=
    Finset.sum_nonneg fun v hv => hμ₀ v (Finset.mem_insert_of_mem hv)
  have hlt : μ p < 1 := by
    refine lt_of_le_of_ne (by linarith) fun h1 => hwp ?_
    have hzero : ∀ v ∈ τ, μ v = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
      linarith
    rw [← hμw, h1, one_smul, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
      add_zero]
  set s : ℝ := (1 - μ p)⁻¹ with hs
  have hs_pos : 0 < s := inv_pos.mpr (by linarith)
  have hs1 : s * (1 - μ p) = 1 := inv_mul_cancel₀ (by linarith)
  refine ⟨s, hs_pos, mem_convexHull_iff_exists_weights.mpr ⟨fun v => s * μ v,
    fun v hv => mul_nonneg hs_pos.le (hμ₀ v (Finset.mem_insert_of_mem hv)), ?_, ?_⟩⟩
  · rw [← Finset.mul_sum]
    have : ∑ v ∈ τ, μ v = 1 - μ p := by linarith
    rw [this, hs1]
  · have h1 : s • (1 - μ p) • p = p := by rw [smul_smul, hs1, one_smul]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← hμw]
    calc s • ∑ v ∈ τ, μ v • v
        = p - s • (1 - μ p) • p + s • ∑ v ∈ τ, μ v • v := by rw [h1, sub_self, zero_add]
      _ = p + s • (μ p • p + ∑ v ∈ τ, μ v • v - p) := by
          simp only [smul_sub, smul_add, sub_smul, one_smul]
          abel

theorem ne_of_mem_of_notMem_of_radial {p x y : E} {S : Set E} (hx : x ∈ S) (hp : p ∉ S)
    {t : ℝ} (ht : 0 < t) (hy : y = p + t • (x - p)) : y ≠ p := by
  intro hyp
  have h0 : t • (x - p) = 0 := by
    have h := congrArg (fun z => z - p) hy
    simp only [hyp, sub_self, add_sub_cancel_left] at h
    exact h.symm
  rcases smul_eq_zero.mp h0 with h | h
  · exact ht.ne' h
  · exact hp (sub_eq_zero.mp h ▸ hx)

open Classical in
noncomputable def radialRatio (p : E) (S : Set E) (w : E) : ℝ :=
  if h : ∃ t : ℝ, 0 < t ∧ p + t • (w - p) ∈ S then Classical.choose h else 1

noncomputable def radialProj (p : E) (S : Set E) (w : E) : E :=
  p + radialRatio p S w • (w - p)

theorem radialRatio_pos (p : E) (S : Set E) (w : E) : 0 < radialRatio p S w := by
  unfold radialRatio
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

theorem radialProj_mem {p : E} {S : Set E} {w : E}
    (h : ∃ t : ℝ, 0 < t ∧ p + t • (w - p) ∈ S) : radialProj p S w ∈ S := by
  unfold radialProj radialRatio
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2

theorem radialProj_sub (p : E) (S : Set E) (w : E) :
    radialProj p S w - p = radialRatio p S w • (w - p) := by
  rw [radialProj, add_sub_cancel_left]

theorem IsRadiallyInjective.eq_radialProj {p : E} {S : Set E} (hS : IsRadiallyInjective p S)
    {w : E} {t : ℝ} (ht : 0 < t) (hmem : p + t • (w - p) ∈ S) :
    p + t • (w - p) = radialProj p S w := by
  have hr := radialProj_mem ⟨t, ht, hmem⟩
  have hpos := radialRatio_pos p S w
  refine hS _ hr _ hmem (t / radialRatio p S w) (div_pos ht hpos) ?_
  rw [radialProj_sub, smul_smul, div_mul_cancel₀ _ hpos.ne']

theorem IsRadiallyInjective.radialRatio_eq {p : E} {S : Set E} (hS : IsRadiallyInjective p S)
    {w : E} (hw : w ≠ p) {t : ℝ} (ht : 0 < t) (hmem : p + t • (w - p) ∈ S) :
    radialRatio p S w = t := by
  have h := hS.eq_radialProj ht hmem
  rw [radialProj, add_right_inj] at h
  have h' : (t - radialRatio p S w) • (w - p) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h' with h0 | h0
  · exact (sub_eq_zero.mp h0).symm
  · exact absurd (sub_eq_zero.mp h0) hw

theorem IsRadiallyInjective.radialProj_eq_self {p : E} {S : Set E}
    (hS : IsRadiallyInjective p S) {w : E} (hw : w ∈ S) : radialProj p S w = w := by
  have h := hS.eq_radialProj one_pos (by rwa [one_smul, add_sub_cancel])
  rw [one_smul, add_sub_cancel] at h
  exact h.symm

structure IsConeBase (p : E) (L : Geometry.SimplicialComplex ℝ E) : Prop where
  notMem_space : p ∉ L.space
  indep : ∀ σ ∈ L.faces, AffineIndependent ℝ ((↑) : (insert p (σ : Set E) : Set E) → E)
  radial : IsRadiallyInjective p L.space

theorem mem_openSimplex_singleton (p : E) : p ∈ openSimplex ({p} : Finset E) :=
  ⟨fun _ => 1, fun _ _ => one_pos, by simp, by simp⟩

theorem mem_of_mem_convexHull_of_singleton_mem (K : Geometry.SimplicialComplex ℝ E) {p : E}
    (hp : {p} ∈ K.faces) {t : Finset E} (ht : t ∈ K.faces)
    (h : p ∈ convexHull ℝ (t : Set E)) : p ∈ t :=
  Finset.singleton_subset_iff.mp
    (face_subset_of_mem_openSimplex_of_mem_convexHull K hp ht (mem_openSimplex_singleton p) h)

theorem notMem_convexHull_of_affineIndependent_insert [DecidableEq E] {p : E} {σ : Finset E}
    (hpσ : p ∉ σ) (h : AffineIndependent ℝ ((↑) : {x // x ∈ (insert p σ : Finset E)} → E)) :
    p ∉ convexHull ℝ (σ : Set E) := fun hmem =>
  hpσ (mem_of_mem_convexHull_of_affineIndependent h (Finset.subset_insert p σ)
    (Finset.mem_insert_self p σ) hmem)

section Link

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}

theorem notMem_geometricLink_space :
    p ∉ (SimplicialComplex.geometricLink K {p}).space := by
  intro h
  obtain ⟨σ, hσ, hpσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp h
  obtain ⟨-, hpσ', hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
  exact notMem_convexHull_of_affineIndependent_insert hpσ' (K.indep hins) hpσ

theorem mem_convexHull_insert_of_mem_geometricLink_space {x : E}
    (hx : x ∈ (SimplicialComplex.geometricLink K {p}).space) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : p + t • (x - p) ∈ K.space := by
  obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨-, -, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
  refine K.convexHull_subset_space hins ?_
  rw [add_smul_sub_eq_combo]
  refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_)
    (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hxσ)
    (by linarith) ht0 (by ring)
  exact Finset.mem_coe.mpr (Finset.mem_insert_self p σ)

theorem not_radial_lt_one_geometricLink {x y : E}
    (hx : x ∈ (SimplicialComplex.geometricLink K {p}).space)
    (hy : y ∈ (SimplicialComplex.geometricLink K {p}).space) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hyx : y = p + t • (x - p)) : False := by
  obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨σ', hσ', hyσ'⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
  obtain ⟨-, hpσ, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
  obtain ⟨-, hpσ', hins'⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ').mp hσ'
  have hpins : p ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))
  have hxins : x ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hxσ
  have hyins : y ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) := by
    rw [hyx, add_smul_sub_eq_combo]
    exact (convex_convexHull ℝ _) hpins hxins (by linarith) ht0.le (by ring)
  have hyK : y ∈ K.space := K.convexHull_subset_space hins hyins
  obtain ⟨u, hu, hyu⟩ := exists_face_mem_openSimplex K hyK
  have hu₁ : u ⊆ insert p σ :=
    face_subset_of_mem_openSimplex_of_mem_convexHull K hu hins hyu hyins
  have hu₂ : u ⊆ σ' := face_subset_of_mem_openSimplex_of_mem_convexHull K hu
    (SimplicialComplex.geometricLink_le K {p} hσ') hyu hyσ'
  have hpu : p ∉ u := fun h => hpσ' (hu₂ h)
  have huσ : u ⊆ σ := fun v hv => by
    rcases Finset.mem_insert.mp (hu₁ hv) with h | h
    · exact absurd (h ▸ hv) hpu
    · exact h
  have hyσ : y ∈ convexHull ℝ (σ : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr huσ) (openSimplex_subset_convexHull u hyu)
  have hzero : weights (insert p σ) y p = 0 :=
    weights_eq_zero_of_subset_of_notMem (K.indep hins) (Finset.subset_insert p σ) hyσ
      (Finset.mem_insert_self p σ) hpσ
  let w : E → ℝ := fun v => if v = p then 1 - t else t * weights σ x v
  have hw : ∀ v ∈ σ, w v = t * weights σ x v := fun v hv => by
    simp only [w, ite_eq_right (ne_of_mem_of_not_mem hv hpσ)]
  have hw₁ : ∑ v ∈ insert p σ, w v = 1 := by
    rw [Finset.sum_insert hpσ, Finset.sum_congr rfl hw, ← Finset.mul_sum, sum_weights hxσ]
    simp [w]
  have hwy : ∑ v ∈ insert p σ, w v • v = y := by
    rw [Finset.sum_insert hpσ, Finset.sum_congr rfl fun v hv => by rw [hw v hv]]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, sum_weights_smul hxσ, hyx, add_smul_sub_eq_combo]
    simp [w]
  have := weights_eq (K.indep hins) hyins hw₁ hwy p (Finset.mem_insert_self p σ)
  rw [hzero] at this
  simp only [w, ite_true] at this
  linarith

theorem isRadiallyInjective_geometricLink :
    IsRadiallyInjective p (SimplicialComplex.geometricLink K {p}).space := by
  intro x hx y hy t ht hyx
  rcases lt_trichotomy t 1 with h | h | h
  · exact (not_radial_lt_one_geometricLink K hx hy ht h hyx).elim
  · rw [hyx, h, one_smul, add_sub_cancel]
  · have hxy : x = p + t⁻¹ • (y - p) := by
      rw [hyx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (not_radial_lt_one_geometricLink K hy hx (inv_pos.mpr ht)
      (inv_lt_one_of_one_lt₀ h) hxy).elim

theorem isConeBase_geometricLink :
    IsConeBase p (SimplicialComplex.geometricLink K {p}) where
  notMem_space := notMem_geometricLink_space K
  indep σ hσ := by
    obtain ⟨-, -, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
    have h : AffineIndependent ℝ ((↑) : ((insert p σ : Finset E) : Set E) → E) := K.indep hins
    rwa [Finset.coe_insert] at h
  radial := isRadiallyInjective_geometricLink K

theorem exists_ray_mem_geometricLink_space_of_mem_closedStar (hp : {p} ∈ K.faces) {y : E}
    (hy : y ∈ closedStar K p) (hyp : y ≠ p) :
    ∃ s : ℝ, 0 < s ∧ p + s • (y - p) ∈ (SimplicialComplex.geometricLink K {p}).space := by
  obtain ⟨t, ⟨ht, hpt⟩, hyt⟩ := mem_iUnion₂.mp hy
  have hpt' : p ∈ t := mem_of_mem_convexHull_of_singleton_mem K hp ht hpt
  rw [← Finset.insert_erase hpt'] at hyt
  obtain ⟨s, hs, hmem⟩ := exists_ray_mem_convexHull_of_mem_convexHull_insert hyt hyp
  refine ⟨s, hs, Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p, ?_, hmem⟩⟩
  refine (SimplicialComplex.mem_geometricLink_singleton K p _).mpr
    ⟨?_, Finset.notMem_erase p t, by rwa [Finset.insert_erase hpt']⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.coe_empty, convexHull_empty] at hmem
  exact hmem

theorem exists_ray_mem_geometricLink_space [Finite K.faces] (hp : {p} ∈ K.faces) {x : E}
    (hxK : ∀ t : ℝ, 0 < t → t ≤ 1 → p + t • (x - p) ∈ K.space) (hxp : x ≠ p) :
    ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ (SimplicialComplex.geometricLink K {p}).space := by
  have hstar := closedStar_mem_nhdsWithin K p
  have htend : Filter.Tendsto (fun t : ℝ => p + t • (x - p)) (𝓝[>] 0) (𝓝[K.space] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ => p + t • (x - p) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact hxK t ht.1 ht.2.le
  obtain ⟨t, ht, hmem⟩ := (htend.eventually_mem hstar).and eventually_mem_nhdsWithin |>.exists
  have hyp : p + t • (x - p) ≠ p := by
    intro h
    have h0 : t • (x - p) = 0 := by
      have h' := congrArg (fun z => z - p) h
      simp only [sub_self, add_sub_cancel_left] at h'
      exact h'
    rcases smul_eq_zero.mp h0 with h | h
    · exact (ne_of_gt hmem) h
    · exact hxp (sub_eq_zero.mp h)
  obtain ⟨s, hs, hmem'⟩ := exists_ray_mem_geometricLink_space_of_mem_closedStar K hp ht hyp
  refine ⟨s * t, mul_pos hs hmem, ?_⟩
  rw [add_sub_cancel_left, smul_smul] at hmem'
  exact hmem'

end Link

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Cone.lean ======
