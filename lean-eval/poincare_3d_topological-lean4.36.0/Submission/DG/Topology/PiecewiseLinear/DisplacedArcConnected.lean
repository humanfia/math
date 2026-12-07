-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PrismArc.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchCollarPrism.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchCollarPrismLevel.lean, DifferentialGeometry/Topology/PiecewiseLinear/DisplacedArcConnected.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PrismHomotopy
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.PiecewiseLinear.PolygonalSchoenflies
import Submission.DG.Topology.PiecewiseLinear.BranchBoundarySweep
import Submission.DG.Topology.PiecewiseLinear.ArcSubset

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismArc.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn {J : Set E} {θ : ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J) {f g : E → F}
    (hf : IsPiecewiseAffineOn f J) (hg : IsPiecewiseAffineOn g J) :
    ∃ Φ : E × ℝ → F, IsPiecewiseAffineOn Φ (J ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ J, Φ (y, 0) = f y) ∧ (∀ y ∈ J, Φ (y, 1) = g y) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (θ 0, t) = f (θ 0) + t • (g (θ 0) - f (θ 0))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (θ 1, t) = f (θ 1) + t • (g (θ 1) - f (θ 1))) ∧
      (∀ (S : Set F), Convex ℝ S → MapsTo f J S → MapsTo g J S →
        MapsTo Φ (J ×ˢ Icc (0 : ℝ) 1) S) := by
  classical
  have hcomp : ∀ h : E → F, IsPiecewiseAffineOn h J → IsPiecewiseAffineOn (h ∘ θ) (Icc (0 : ℝ) 1) :=
      by
    intro h hh
    have hcc := hh.comp hθ.isPiecewiseAffineOn
    have hset : Icc (0 : ℝ) 1 ∩ θ ⁻¹' J = Icc (0 : ℝ) 1 :=
      inter_eq_left.mpr (fun x hx => hθ.bijOn.mapsTo hx)
    rwa [hset] at hcc
  obtain ⟨n, s, Φ₁, hs0, hsn, hmono, hPA₁, hbot₁, htop₁, hl₁, hr₁, himg₁⟩ :=
    exists_isPiecewiseAffineOn_prism (hcomp f hf) (hcomp g hg)
  set ψ : E × ℝ → ℝ × ℝ := Prod.map (Function.invFunOn θ (Icc (0 : ℝ) 1)) id with hψ
  have hψPA : IsPiecewiseAffineOn ψ (J ×ˢ Icc (0 : ℝ) 1) :=
    hθ.isPiecewiseAffineOn_invFunOn.prodMap (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.id ℝ ℝ) isHPolytope_Icc)
  have hψmaps : MapsTo ψ (J ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    fun z hz => ⟨hθ.bijOn.surjOn.mapsTo_invFunOn hz.1, hz.2⟩
  have hinv : ∀ y ∈ J, θ (Function.invFunOn θ (Icc (0 : ℝ) 1) y) = y :=
    fun y hy => hθ.bijOn.invOn_invFunOn.2 hy
  have hinv0 : Function.invFunOn θ (Icc (0 : ℝ) 1) (θ 0) = 0 :=
    hθ.bijOn.invOn_invFunOn.1 ⟨le_rfl, zero_le_one⟩
  have hinv1 : Function.invFunOn θ (Icc (0 : ℝ) 1) (θ 1) = 1 :=
    hθ.bijOn.invOn_invFunOn.1 ⟨zero_le_one, le_rfl⟩
  refine ⟨Φ₁ ∘ ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hPA₁.comp hψPA
    convert h using 1
    exact (Set.inter_eq_self_of_subset_left (fun z hz => hψmaps hz)).symm
  · intro y hy
    have : ψ (y, 0) = (Function.invFunOn θ (Icc (0 : ℝ) 1) y, 0) := rfl
    rw [Function.comp_apply, this,
      hbot₁ _ (hθ.bijOn.surjOn.mapsTo_invFunOn hy), Function.comp_apply, hinv y hy]
  · intro y hy
    have : ψ (y, 1) = (Function.invFunOn θ (Icc (0 : ℝ) 1) y, 1) := rfl
    rw [Function.comp_apply, this,
      htop₁ _ (hθ.bijOn.surjOn.mapsTo_invFunOn hy), Function.comp_apply, hinv y hy]
  · intro t ht
    have hz : ψ (θ 0, t) = ((0 : ℝ), t) := by rw [hψ]; simp [hinv0]
    rw [Function.comp_apply, hz, hl₁ t ht]
    rfl
  · intro t ht
    have hz : ψ (θ 1, t) = ((1 : ℝ), t) := by rw [hψ]; simp [hinv1]
    rw [Function.comp_apply, hz, hr₁ t ht]
    rfl
  · intro S hS hfS hgS z hz
    refine mapsTo_of_forall_mem_convexHull_cell hS himg₁ (fun i hi => ?_) (hψmaps hz)
    have hsm : ∀ j, j ≤ n → s j ∈ Icc (0 : ℝ) 1 :=
      fun j hj => mem_Icc_of_forall_lt_succ hmono hs0 hsn hj
    have hJ : ∀ j, j ≤ n → θ (s j) ∈ J := fun j hj => hθ.bijOn.mapsTo (hsm j hj)
    exact ⟨hfS (hJ i (by omega)), hfS (hJ (i + 1) (by omega)), hgS (hJ i (by omega)),
      hgS (hJ (i + 1) (by omega))⟩

theorem exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn_mapsTo_space
    (L : Geometry.SimplicialComplex ℝ F) {J : Set E} {θ : ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J) {f g : E → F}
    (hf : IsPiecewiseAffineOn f J) (hg : IsPiecewiseAffineOn g J)
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1)
    (hface : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces, ({f (θ a), f (θ b), g (θ a), g (θ b)} : Set F) ⊆ convexHull ℝ (u : Set F)) :
    ∃ Φ : E × ℝ → F, IsPiecewiseAffineOn Φ (J ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo Φ (J ×ˢ Icc (0 : ℝ) 1) L.space ∧
      (∀ y ∈ J, Φ (y, 0) = f y) ∧ (∀ y ∈ J, Φ (y, 1) = g y) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (θ 0, t) = f (θ 0) + t • (g (θ 0) - f (θ 0))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (θ 1, t) = f (θ 1) + t • (g (θ 1) - f (θ 1))) := by
  classical
  have hcomp : ∀ h : E → F, IsPiecewiseAffineOn h J →
      IsPiecewiseAffineOn (h ∘ θ) (Icc (0 : ℝ) 1) := by
    intro h hh
    have hcc := hh.comp hθ.isPiecewiseAffineOn
    have hset : Icc (0 : ℝ) 1 ∩ θ ⁻¹' J = Icc (0 : ℝ) 1 :=
      inter_eq_left.mpr (fun x hx => hθ.bijOn.mapsTo hx)
    rwa [hset] at hcc
  obtain ⟨Φ₁, hPA₁, hmaps₁, hbot₁, htop₁, hl₁, hr₁⟩ :=
    exists_isPiecewiseAffineOn_prism_mapsTo_space L (hcomp f hf) (hcomp g hg) hδ T hT hface
  set ψ : E × ℝ → ℝ × ℝ := Prod.map (Function.invFunOn θ (Icc (0 : ℝ) 1)) id with hψ
  have hψPA : IsPiecewiseAffineOn ψ (J ×ˢ Icc (0 : ℝ) 1) :=
    hθ.isPiecewiseAffineOn_invFunOn.prodMap (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.id ℝ ℝ) isHPolytope_Icc)
  have hψmaps : MapsTo ψ (J ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    fun z hz => ⟨hθ.bijOn.surjOn.mapsTo_invFunOn hz.1, hz.2⟩
  have hinv : ∀ y ∈ J, θ (Function.invFunOn θ (Icc (0 : ℝ) 1) y) = y :=
    fun y hy => hθ.bijOn.invOn_invFunOn.2 hy
  have hinv0 : Function.invFunOn θ (Icc (0 : ℝ) 1) (θ 0) = 0 :=
    hθ.bijOn.invOn_invFunOn.1 ⟨le_rfl, zero_le_one⟩
  have hinv1 : Function.invFunOn θ (Icc (0 : ℝ) 1) (θ 1) = 1 :=
    hθ.bijOn.invOn_invFunOn.1 ⟨zero_le_one, le_rfl⟩
  refine ⟨Φ₁ ∘ ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hPA₁.comp hψPA
    convert h using 1
    exact (Set.inter_eq_self_of_subset_left (fun z hz => hψmaps hz)).symm
  · exact fun z hz => hmaps₁ (hψmaps hz)
  · intro y hy
    have hz : ψ (y, 0) = (Function.invFunOn θ (Icc (0 : ℝ) 1) y, 0) := rfl
    rw [Function.comp_apply, hz,
      hbot₁ _ (hθ.bijOn.surjOn.mapsTo_invFunOn hy), Function.comp_apply, hinv y hy]
  · intro y hy
    have hz : ψ (y, 1) = (Function.invFunOn θ (Icc (0 : ℝ) 1) y, 1) := rfl
    rw [Function.comp_apply, hz,
      htop₁ _ (hθ.bijOn.surjOn.mapsTo_invFunOn hy), Function.comp_apply, hinv y hy]
  · intro t ht
    have hz : ψ (θ 0, t) = ((0 : ℝ), t) := by rw [hψ]; simp [hinv0]
    rw [Function.comp_apply, hz, hl₁ t ht]
    rfl
  · intro t ht
    have hz : ψ (θ 1, t) = ((1 : ℝ), t) := by rw [hψ]; simp [hinv1]
    rw [Function.comp_apply, hz, hr₁ t ht]
    rfl

open Classical in
theorem exists_isPiecewiseAffineOn_prism_of_isPLSphere_one {J : Set E} (hJ : IsPLSphere 1 J)
    {f g : E → F} (hf : IsPiecewiseAffineOn f J) (hg : IsPiecewiseAffineOn g J) :
    ∃ Φ : E × ℝ → F, IsPiecewiseAffineOn Φ (J ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ J, Φ (y, 0) = f y) ∧ (∀ y ∈ J, Φ (y, 1) = g y) ∧
      (∀ (S : Set F), Convex ℝ S → MapsTo f J S → MapsTo g J S →
        MapsTo Φ (J ×ˢ Icc (0 : ℝ) 1) S) := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_ne_mem_of_isPLSphere_one hJ
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hunion, hinter⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hJ hp hq hpq
  have hone : (0 : ℝ) < 1 := by norm_num
  have hApoly : IsPolyhedron A := ((isPLBall_Icc hone).of_isPLHomeomorphOn hγ).isPolyhedron
  have hBpoly : IsPolyhedron B := ((isPLBall_Icc hone).of_isPLHomeomorphOn hδ).isPolyhedron
  have hAJ : A ⊆ J := by rw [← hunion]; exact subset_union_left
  have hBJ : B ⊆ J := by rw [← hunion]; exact subset_union_right
  obtain ⟨ΦA, hPAA, hbotA, htopA, hlA, hrA, hSA⟩ :=
    exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn hγ
      (hf.mono_of_isPolyhedron hApoly hAJ) (hg.mono_of_isPolyhedron hApoly hAJ)
  obtain ⟨ΦB, hPAB, hbotB, htopB, hlB, hrB, hSB⟩ :=
    exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn hδ
      (hf.mono_of_isPolyhedron hBpoly hBJ) (hg.mono_of_isPolyhedron hBpoly hBJ)
  have hsets : A ×ˢ Icc (0 : ℝ) 1 ∪ B ×ˢ Icc (0 : ℝ) 1 = J ×ˢ Icc (0 : ℝ) 1 := by
    rw [← union_prod, hunion]
  have heq : EqOn ΦA ΦB (A ×ˢ Icc (0 : ℝ) 1 ∩ B ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨y, t⟩ ⟨⟨hyA, ht⟩, hyB, -⟩
    have hy : y ∈ A ∩ B := ⟨hyA, hyB⟩
    rw [hinter] at hy
    rcases hy with rfl | rfl
    · have e1 := hlA t ht
      have e2 := hlB t ht
      rw [hγ0] at e1
      rw [hδ0] at e2
      rw [e1, e2]
    · have e1 := hrA t ht
      have e2 := hrB t ht
      rw [hγ1] at e1
      rw [hδ1] at e2
      rw [e1, e2]
  set G : E × ℝ → F := @Set.piecewise (E × ℝ) (fun _ => F) (A ×ˢ Icc (0 : ℝ) 1) ΦA ΦB
    (fun j => Classical.propDecidable _) with hGdef
  have hGmem : ∀ z ∈ A ×ˢ Icc (0 : ℝ) 1, G z = ΦA z := by
    intro z hz
    rw [hGdef]
    exact ite_eq_left hz
  have hGnot : ∀ z ∉ A ×ˢ Icc (0 : ℝ) 1, G z = ΦB z := by
    intro z hz
    rw [hGdef]
    exact ite_eq_right hz
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rw [← hsets]
    exact hPAA.piecewise_of_isClosed hPAB (hApoly.isClosed.prod isClosed_Icc)
      (hBpoly.isClosed.prod isClosed_Icc) heq
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hGmem _ ⟨hyA, le_rfl, zero_le_one⟩]
      exact hbotA y hyA
    · rw [hGnot _ (fun h => hyA h.1)]
      exact hbotB y ((hunion ▸ hy).resolve_left hyA)
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hGmem _ ⟨hyA, zero_le_one, le_rfl⟩]
      exact htopA y hyA
    · rw [hGnot _ (fun h => hyA h.1)]
      exact htopB y ((hunion ▸ hy).resolve_left hyA)
  · intro S hS hfS hgS z hz
    by_cases hzA : z ∈ A ×ˢ Icc (0 : ℝ) 1
    · rw [hGmem _ hzA]
      exact hSA S hS (fun y hy => hfS (hAJ hy)) (fun y hy => hgS (hAJ hy)) hzA
    · rw [hGnot _ hzA]
      refine hSB S hS (fun y hy => hfS (hBJ hy)) (fun y hy => hgS (hBJ hy)) ?_
      rw [← hsets] at hz
      exact hz.resolve_left hzA

open Classical in
theorem exists_isPiecewiseAffineOn_prism_of_arcs_mapsTo_space
    (L : Geometry.SimplicialComplex ℝ F) {J A B : Set E} {γ κ : ℝ → E} {p q : E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) (hκ : IsPLHomeomorphOn κ (Icc (0 : ℝ) 1) B)
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) (hκ0 : κ 0 = p) (hκ1 : κ 1 = q)
    (hunion : A ∪ B = J) (hinter : A ∩ B = {p, q})
    {f g : E → F} (hf : IsPiecewiseAffineOn f J) (hg : IsPiecewiseAffineOn g J)
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1)
    (hfaceγ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces, ({f (γ a), f (γ b), g (γ a), g (γ b)} : Set F) ⊆ convexHull ℝ (u : Set F))
    (hfaceκ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces, ({f (κ a), f (κ b), g (κ a), g (κ b)} : Set F) ⊆ convexHull ℝ (u : Set F)) :
    ∃ Φ : E × ℝ → F, IsPiecewiseAffineOn Φ (J ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo Φ (J ×ˢ Icc (0 : ℝ) 1) L.space ∧
      (∀ y ∈ J, Φ (y, 0) = f y) ∧ (∀ y ∈ J, Φ (y, 1) = g y) := by
  classical
  have hone : (0 : ℝ) < 1 := by norm_num
  have hApoly : IsPolyhedron A := ((isPLBall_Icc hone).of_isPLHomeomorphOn hγ).isPolyhedron
  have hBpoly : IsPolyhedron B := ((isPLBall_Icc hone).of_isPLHomeomorphOn hκ).isPolyhedron
  have hAJ : A ⊆ J := by rw [← hunion]; exact subset_union_left
  have hBJ : B ⊆ J := by rw [← hunion]; exact subset_union_right
  obtain ⟨ΦA, hPAA, hmapA, hbotA, htopA, hlA, hrA⟩ :=
    exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn_mapsTo_space L hγ
      (hf.mono_of_isPolyhedron hApoly hAJ) (hg.mono_of_isPolyhedron hApoly hAJ) hδ T hT hfaceγ
  obtain ⟨ΦB, hPAB, hmapB, hbotB, htopB, hlB, hrB⟩ :=
    exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn_mapsTo_space L hκ
      (hf.mono_of_isPolyhedron hBpoly hBJ) (hg.mono_of_isPolyhedron hBpoly hBJ) hδ T hT hfaceκ
  have hsets : A ×ˢ Icc (0 : ℝ) 1 ∪ B ×ˢ Icc (0 : ℝ) 1 = J ×ˢ Icc (0 : ℝ) 1 := by
    rw [← union_prod, hunion]
  have heq : EqOn ΦA ΦB (A ×ˢ Icc (0 : ℝ) 1 ∩ B ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨y, t⟩ ⟨⟨hyA, ht⟩, hyB, -⟩
    have hy : y ∈ A ∩ B := ⟨hyA, hyB⟩
    rw [hinter] at hy
    rcases hy with rfl | rfl
    · have e1 := hlA t ht
      have e2 := hlB t ht
      rw [hγ0] at e1
      rw [hκ0] at e2
      rw [e1, e2]
    · have e1 := hrA t ht
      have e2 := hrB t ht
      rw [hγ1] at e1
      rw [hκ1] at e2
      rw [e1, e2]
  set G : E × ℝ → F := @Set.piecewise (E × ℝ) (fun _ => F) (A ×ˢ Icc (0 : ℝ) 1) ΦA ΦB
    (fun j => Classical.propDecidable _) with hGdef
  have hGmem : ∀ z ∈ A ×ˢ Icc (0 : ℝ) 1, G z = ΦA z := by
    intro z hz
    rw [hGdef]
    exact ite_eq_left hz
  have hGnot : ∀ z ∉ A ×ˢ Icc (0 : ℝ) 1, G z = ΦB z := by
    intro z hz
    rw [hGdef]
    exact ite_eq_right hz
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rw [← hsets]
    exact hPAA.piecewise_of_isClosed hPAB (hApoly.isClosed.prod isClosed_Icc)
      (hBpoly.isClosed.prod isClosed_Icc) heq
  · intro z hz
    by_cases hzA : z ∈ A ×ˢ Icc (0 : ℝ) 1
    · rw [hGmem _ hzA]
      exact hmapA hzA
    · rw [hGnot _ hzA]
      refine hmapB ?_
      rw [← hsets] at hz
      exact hz.resolve_left hzA
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hGmem _ ⟨hyA, le_rfl, zero_le_one⟩]
      exact hbotA y hyA
    · rw [hGnot _ (fun h => hyA h.1)]
      exact hbotB y ((hunion ▸ hy).resolve_left hyA)
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hGmem _ ⟨hyA, zero_le_one, le_rfl⟩]
      exact htopA y hyA
    · rw [hGnot _ (fun h => hyA h.1)]
      exact htopB y ((hunion ▸ hy).resolve_left hyA)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchCollarPrism.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem isPLBall_one_image_chart_of_isPLOn
    {q : EuclideanSpace ℝ (Fin 2) → M} {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPLBall 1 J) (hq : IsPLOn 2 3 q J) (hinj : InjOn q J)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) (hmap : MapsTo q J ec.source) :
    IsPLBall 1 ((ec ∘ q) '' J) := by
  obtain ⟨θ, hθ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hJ
  have hpa : IsPiecewiseAffineOn (ec ∘ q) J :=
    (isPLOn_iff_isPiecewiseAffineOn_comp_chart ec hec hmap).mp hq
  have hmapθ : MapsTo θ (Icc (0 : ℝ) 1) J := hθ.bijOn.mapsTo
  have hcomp : IsPiecewiseAffineOn ((ec ∘ q) ∘ θ) (Icc (0 : ℝ) 1) := by
    have h := hpa.comp hθ.isPiecewiseAffineOn
    have hset : Icc (0 : ℝ) 1 ∩ θ ⁻¹' J = Icc (0 : ℝ) 1 := inter_eq_left.mpr hmapθ
    rwa [hset] at h
  have hinjc : InjOn ((ec ∘ q) ∘ θ) (Icc (0 : ℝ) 1) :=
    (ec.injOn.comp hinj hmap).comp hθ.bijOn.injOn hmapθ
  have himg : ((ec ∘ q) ∘ θ) '' Icc (0 : ℝ) 1 = (ec ∘ q) '' J := by
    rw [image_comp, hθ.image_eq]
  have h := isPLBall_image_Icc_of_isPiecewiseAffineOn (by norm_num : (0 : ℝ) < 1) hcomp hinjc
  rwa [himg] at h

theorem exists_isPLHomeomorphOn_Icc_image_chart_of_isPLOn
    {q : EuclideanSpace ℝ (Fin 2) → M} {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPLBall 1 J) (hq : IsPLOn 2 3 q J) (hinj : InjOn q J)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) (hmap : MapsTo q J ec.source) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) ((ec ∘ q) '' J) :=
  exists_isPLHomeomorphOn_Icc_of_isPLBall_one
    (isPLBall_one_image_chart_of_isPLOn hJ hq hinj ec hec hmap)

theorem exists_isPiecewiseAffineOn_prism_arc_landing
    {J : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hb : IsPiecewiseAffineOn b J)
    (π : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hfix0 : π (b (θ 0)) = b (θ 0)) (hfix1 : π (b (θ 1)) = b (θ 1)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ J, Ψ (z, 0) = b z) ∧ (∀ z ∈ J, Ψ (z, 1) = π (b z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (θ 0, t) = b (θ 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (θ 1, t) = b (θ 1)) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ S → MapsTo b J S →
        MapsTo (fun z => π (b z)) J S → MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) S) := by
  obtain ⟨Ψ, hPA, hbot, htop, hl, hr, himg⟩ :=
    exists_isPiecewiseAffineOn_prism_of_isPLHomeomorphOn hθ hb (hb.affine_comp π)
  refine ⟨Ψ, hPA, hbot, htop, ?_, ?_, ?_⟩
  · intro t ht
    rw [hl t ht]
    change b (θ 0) + t • (π (b (θ 0)) - b (θ 0)) = b (θ 0)
    rw [hfix0, sub_self, smul_zero, add_zero]
  · intro t ht
    rw [hr t ht]
    change b (θ 1) + t • (π (b (θ 1)) - b (θ 1)) = b (θ 1)
    rw [hfix1, sub_self, smul_zero, add_zero]
  · exact fun S hS hbS hpS => himg S hS hbS hpS

theorem isPLOn_prism_comp_of_mapsTo_chart
    {A J : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (hρ : IsPiecewiseAffineOn ρ A) (hτ : IsPiecewiseAffineOn τ A)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (J ×ˢ Icc (0 : ℝ) 1))
    (hΨ : IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1))
    (hΨmaps : MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) ec.target) :
    IsPLOn 2 3 (fun x => ec.symm (Ψ (ρ x, τ x))) A := by
  have hμ : IsPiecewiseAffineOn (fun x => (ρ x, τ x)) A := hρ.prod_mk hτ
  have hcomp : IsPiecewiseAffineOn (fun x => Ψ (ρ x, τ x)) A := by
    have h := hΨ.comp hμ
    have hset : A ∩ (fun x => (ρ x, τ x)) ⁻¹' (J ×ˢ Icc (0 : ℝ) 1) = A :=
      inter_eq_left.mpr hmapA
    rw [hset] at h
    exact h
  have hsrc : MapsTo (fun x => ec.symm (Ψ (ρ x, τ x))) A ec.source :=
    fun x hx => ec.map_target (hΨmaps (hmapA hx))
  refine (isPLOn_iff_isPiecewiseAffineOn_comp_chart ec hec hsrc).mpr (hcomp.congr ?_)
  intro x hx
  exact ec.right_inv (hΨmaps (hmapA hx))

open Classical in
theorem isPLOn_collarSweep_of_prism_over_arc
    {q : EuclideanSpace ℝ (Fin 2) → M} {F : EuclideanSpace ℝ (Fin 2) → M}
    {Γ A B J : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (hq : IsPLOn 2 3 q Γ)
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (J ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B Γ)
    (hΨ : IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1))
    (hΨmaps : MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) ec.target)
    (hFA : ∀ x ∈ A, F x = ec.symm (Ψ (ρ x, τ x)))
    (hFB : ∀ x ∈ B, F x = q (ρ x)) :
    IsPLOn 2 3 F (A ∪ B) := by
  have hprism : IsPLOn 2 3 (fun x => ec.symm (Ψ (ρ x, τ x))) A :=
    isPLOn_prism_comp_of_mapsTo_chart ec hec hρA hτA hmapA hΨ hΨmaps
  have hconst : IsPLOn 2 3 (fun x => q (ρ x)) B :=
    isPLOn_of_isPiecewiseAffineOn_factorization hq hρB hmapB (fun _ _ => rfl)
  have hagree : EqOn (fun x => ec.symm (Ψ (ρ x, τ x))) (fun x => q (ρ x)) (A ∩ B) := by
    rintro x ⟨hxA, hxB⟩
    exact ((hFA x hxA).symm.trans (hFB x hxB))
  have hpiece :=
    hprism.piecewise_of_isClosed hconst hApoly.isCompact.isClosed hBpoly.isCompact.isClosed hagree
  intro x hx
  refine piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
    (hpiece x hx) (fun y hy => ?_) hx
  by_cases hyA : y ∈ A
  · rw [Set.piecewise_eq_of_mem _ _ _ hyA]
    exact hFA y hyA
  · rw [Set.piecewise_eq_of_notMem _ _ _ hyA]
    exact hFB y (hy.resolve_left hyA)

open Classical in
theorem isPLOn_boundarySweep_annulus_of_prism
    {D : SingularTwoCell M} {BdM : Set M} {hs : M → M}
    {P A B J Δ' : Set (EuclideanSpace ℝ (Fin 2))} {Φ : M → ℝ → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (hgpl : IsPLOn 2 3 (P.piecewise (hs ∘ D) D) (frontier D.domain))
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hunion : A ∪ B = Δ' \ interior D.domain)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (J ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B (frontier D.domain))
    (hΨ : IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1))
    (hΨmaps : MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) ec.target)
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hBbd : ∀ x ∈ B, P.piecewise (hs ∘ D) D (ρ x) ∈ BdM)
    (hΦprism : ∀ x ∈ A,
      Φ (P.piecewise (hs ∘ D) D (ρ x)) (τ x) = ec.symm (Ψ (ρ x, τ x))) :
    IsPLOn 2 3 (fun x => Φ (P.piecewise (hs ∘ D) D (ρ x)) (τ x))
      (Δ' \ interior D.domain) := by
  rw [← hunion]
  refine isPLOn_collarSweep_of_prism_over_arc ec hec hgpl hApoly hBpoly hρA hτA hρB hmapA hmapB
    hΨ hΨmaps hΦprism (fun x hx => ?_)
  exact hΦfix _ (hBbd x hx) (τ x)

open Classical in
noncomputable def prismSweep (q : EuclideanSpace ℝ (Fin 2) → M)
    (J : Set (EuclideanSpace ℝ (Fin 2)))
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) : M → ℝ → M :=
  fun y s => if y ∈ q '' J then ec.symm (Ψ (Function.invFunOn q J y, s)) else y

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem prismSweep_of_mem {q : EuclideanSpace ℝ (Fin 2) → M}
    {J : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hinj : InjOn q J) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ J) (s : ℝ) :
    prismSweep q J ec Ψ (q z) s = ec.symm (Ψ (z, s)) := by
  classical
  have hmem : q z ∈ q '' J := ⟨z, hz, rfl⟩
  have hinv : Function.invFunOn q J (q z) = z := hinj.leftInvOn_invFunOn hz
  simp only [prismSweep, ite_eq_left hmem, hinv]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem prismSweep_of_notMem {q : EuclideanSpace ℝ (Fin 2) → M}
    {J : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {y : M} (hy : y ∉ q '' J) (s : ℝ) : prismSweep q J ec Ψ y s = y := by
  classical
  simp only [prismSweep, ite_eq_right hy]

open Classical in
theorem exists_boundarySweep_of_prism_over_arc
    {D : SingularTwoCell M} {BdM : Set M} {q : EuclideanSpace ℝ (Fin 2) → M}
    {A B J Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (hq : IsPLOn 2 3 q (frontier D.domain))
    (hinj : InjOn q J) (hqsrc : MapsTo q J ec.source)
    (hfixJ : ∀ z ∈ J, q z ∈ BdM → ∀ s : ℝ, ec.symm (Ψ (z, s)) = q z)
    (hfr : ∀ z ∈ frontier D.domain, z ∉ J → q z ∈ BdM)
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hunion : A ∪ B = Δ' \ interior D.domain)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (J ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B (frontier D.domain))
    (hBbd : ∀ x ∈ B, q (ρ x) ∈ BdM)
    (hΨ : IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1))
    (hΨmaps : MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) ec.target)
    (hbot : ∀ z ∈ J, Ψ (z, 0) = ec (q z))
    (htop : ∀ z ∈ J, ec.symm (Ψ (z, 1)) ∈ BdM)
    (hmeet : ∀ z ∈ J, ∀ s : ℝ, ec.symm (Ψ (z, s)) ∈ BdM → q z ∈ BdM ∨ s = 1) :
    ∃ Φ : M → ℝ → M, (∀ y : M, Φ y 0 = y) ∧
      (∀ z ∈ frontier D.domain, Φ (q z) 1 ∈ BdM) ∧
      (∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y) ∧
      (∀ z ∈ frontier D.domain, ∀ s : ℝ, Φ (q z) s ∈ BdM → q z ∈ BdM ∨ s = 1) ∧
      IsPLOn 2 3 (fun x => Φ (q (ρ x)) (τ x)) (Δ' \ interior D.domain) := by
  classical
  have hfixall : ∀ y ∈ BdM, ∀ s : ℝ, prismSweep q J ec Ψ y s = y := by
    intro y hy s
    by_cases hmem : y ∈ q '' J
    · obtain ⟨z, hz, rfl⟩ := hmem
      rw [prismSweep_of_mem hinj hz]
      exact hfixJ z hz hy s
    · exact prismSweep_of_notMem hmem s
  refine ⟨prismSweep q J ec Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ q '' J
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [prismSweep_of_mem hinj hz, hbot z hz, ec.left_inv (hqsrc hz)]
    · exact prismSweep_of_notMem hy 0
  · intro z hz
    by_cases hzJ : z ∈ J
    · rw [prismSweep_of_mem hinj hzJ]
      exact htop z hzJ
    · rw [hfixall _ (hfr z hz hzJ)]
      exact hfr z hz hzJ
  · exact hfixall
  · intro z hz s hmem
    by_cases hzJ : z ∈ J
    · rw [prismSweep_of_mem hinj hzJ] at hmem
      exact hmeet z hzJ s hmem
    · exact Or.inl (hfr z hz hzJ)
  · rw [← hunion]
    refine isPLOn_collarSweep_of_prism_over_arc ec hec hq hApoly hBpoly hρA hτA hρB hmapA
      hmapB hΨ hΨmaps (fun x hx => ?_) (fun x hx => ?_)
    · exact prismSweep_of_mem hinj (hmapA hx).1 (τ x)
    · exact hfixall _ (hBbd x hx) (τ x)

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_prism_over_arc
    {D : SingularTwoCell M} {BdM N : Set M} {hslide : M → M}
    {P A B J Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, hslide x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (hslide ∘ D) D) D.domain)
    (hΔ'ball : IsPLBall 2 Δ') (hsubint : D.domain ⊆ interior Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x)
    (hρfr : MapsTo ρ (Δ' \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier Δ')
    (hτ0 : ∀ x ∈ D.domain, τ x = 0) (hτ1 : ∀ x ∈ frontier Δ', τ x = 1)
    (hinj : InjOn (P.piecewise (hslide ∘ D) D) J)
    (hqsrc : MapsTo (P.piecewise (hslide ∘ D) D) J ec.source)
    (hfixJ : ∀ z ∈ J, P.piecewise (hslide ∘ D) D z ∈ BdM → ∀ s : ℝ,
      ec.symm (Ψ (z, s)) = P.piecewise (hslide ∘ D) D z)
    (hfr : ∀ z ∈ frontier D.domain, z ∉ J → P.piecewise (hslide ∘ D) D z ∈ BdM)
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hunion : A ∪ B = Δ' \ interior D.domain)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (J ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B (frontier D.domain))
    (hBbd : ∀ x ∈ B, P.piecewise (hslide ∘ D) D (ρ x) ∈ BdM)
    (hΨ : IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1))
    (hΨmaps : MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) ec.target)
    (hbot : ∀ z ∈ J, Ψ (z, 0) = ec (P.piecewise (hslide ∘ D) D z))
    (htop : ∀ z ∈ J, ec.symm (Ψ (z, 1)) ∈ BdM)
    (hmeet : ∀ z ∈ J, ∀ s : ℝ, ec.symm (Ψ (z, s)) ∈ BdM →
      P.piecewise (hslide ∘ D) D z ∈ BdM ∨ s = 1) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧
      EqOn G (P.piecewise (hslide ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  have hfrpoly : IsPolyhedron (frontier D.domain) :=
    D.isPLBall_domain.isPLSphere_frontier.isPolyhedron
  have hqfr : IsPLOn 2 3 (P.piecewise (hslide ∘ D) D) (frontier D.domain) :=
    hgpl.mono_of_isPolyhedron hfrpoly D.frontier_subset_domain
  obtain ⟨Φ, hΦ0, hΦ1, hΦfix, hΦmem, hann⟩ :=
    exists_boundarySweep_of_prism_over_arc (D := D) (BdM := BdM) ec hec hqfr hinj hqsrc hfixJ
      hfr hApoly hBpoly hunion hρA hτA hρB hmapA hmapB hBbd hΨ hΨmaps hbot htop hmeet
  exact exists_collarExtension_image_inter_boundary_of_exteriorCollapse hbdpre hDN hrefl hgpl
    hΔ'ball hsubint hρid hρfr hρsurj hτ0 hτ1 hΦ0 hΦ1 hΦfix hΦmem hann

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchCollarPrism.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchCollarPrismLevel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

noncomputable def boundaryDrop (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.id - ℓ.smulRight n).toAffineMap

theorem boundaryDrop_apply (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (n w : EuclideanSpace ℝ (Fin 3)) : boundaryDrop ℓ n w = w - ℓ w • n := rfl

theorem apply_boundaryDrop {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ℓ n = 1) (w : EuclideanSpace ℝ (Fin 3)) :
    ℓ (boundaryDrop ℓ n w) = 0 := by
  rw [boundaryDrop_apply, map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

theorem boundaryDrop_eq_self {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {n w : EuclideanSpace ℝ (Fin 3)} (hw : ℓ w = 0) : boundaryDrop ℓ n w = w := by
  rw [boundaryDrop_apply, hw, zero_smul, sub_zero]

noncomputable def arcLevel (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
  fun z => min (c * |1 - z.2|) (-(ℓ (b z.1)))

noncomputable def levelPrism (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun z => Φ (z.1, planarClamp z.2) +
    (-(ℓ (Φ (z.1, planarClamp z.2)) + arcLevel ℓ c b z)) • n

theorem arcLevel_nonneg {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hb : ℓ (b z.1) ≤ 0) : 0 ≤ arcLevel ℓ c b z :=
  le_min (mul_nonneg hc (abs_nonneg _)) (neg_nonneg.mpr hb)

theorem arcLevel_le {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {c : ℝ}
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hb : -c ≤ ℓ (b z.1)) : arcLevel ℓ c b z ≤ c :=
  (min_le_right _ _).trans (neg_le.mpr hb)

theorem apply_levelPrism {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ℓ n = 1) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℓ (levelPrism ℓ n c b Φ z) = -(arcLevel ℓ c b z) := by
  rw [levelPrism, map_add, map_smul, hn, smul_eq_mul, mul_one]
  ring

theorem levelPrism_eq_of_add_eq_zero {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ℓ (Φ (z.1, planarClamp z.2)) + arcLevel ℓ c b z = 0) :
    levelPrism ℓ n c b Φ z = Φ (z.1, planarClamp z.2) := by
  rw [levelPrism, h, neg_zero, zero_smul, add_zero]

theorem levelPrism_eq_boundaryDrop_sub (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    levelPrism ℓ n c b Φ z =
      boundaryDrop ℓ n (Φ (z.1, planarClamp z.2)) - arcLevel ℓ c b z • n := by
  rw [levelPrism, boundaryDrop_apply]
  module

theorem isPiecewiseAffineOn_fst_prod {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPolyhedron J) :
    IsPiecewiseAffineOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1)
      (J ×ˢ Icc (0 : ℝ) 1) :=
  ((isPiecewiseAffineOn_of_affine
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toAffineMap
    isOpen_univ).congr (fun _ _ => rfl)).mono_of_isPolyhedron
      (hJ.prod isHPolytope_Icc.isPolyhedron) (subset_univ _)

theorem isPiecewiseAffineOn_snd_prod {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPolyhedron J) :
    IsPiecewiseAffineOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.2)
      (J ×ˢ Icc (0 : ℝ) 1) :=
  ((isPiecewiseAffineOn_of_affine
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toAffineMap
    isOpen_univ).congr (fun _ _ => rfl)).mono_of_isPolyhedron
      (hJ.prod isHPolytope_Icc.isPolyhedron) (subset_univ _)

theorem isPiecewiseAffineOn_arcLevel {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPolyhedron J)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hb : IsPiecewiseAffineOn b J)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (c : ℝ) :
    IsPiecewiseAffineOn (arcLevel ℓ c b) (J ×ˢ Icc (0 : ℝ) 1) := by
  have hfst := isPiecewiseAffineOn_fst_prod hJ
  have hsnd := isPiecewiseAffineOn_snd_prod hJ
  have hone : IsPiecewiseAffineOn
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => 1 - z.2) (J ×ˢ Icc (0 : ℝ) 1) :=
    (hsnd.affine_comp (AffineMap.const ℝ ℝ (1 : ℝ) + (-AffineMap.id ℝ ℝ))).congr
      (fun _ _ => by simp [sub_eq_add_neg])
  have hscale : IsPiecewiseAffineOn
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => c * |1 - z.2|) (J ×ˢ Icc (0 : ℝ) 1) :=
    (hone.abs.affine_comp ((c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap)).congr
      (fun _ _ => by simp [smul_eq_mul])
  have hcomp : IsPiecewiseAffineOn
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => b z.1) (J ×ˢ Icc (0 : ℝ) 1) := by
    have h := hb.comp hfst
    have hset : (J ×ˢ Icc (0 : ℝ) 1) ∩ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1) ⁻¹' J
        = J ×ˢ Icc (0 : ℝ) 1 := inter_eq_left.mpr (fun _ hz => hz.1)
    rw [hset] at h
    exact h
  have hdepth : IsPiecewiseAffineOn
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => -(ℓ (b z.1))) (J ×ˢ Icc (0 : ℝ) 1) :=
    ((hcomp.affine_comp ℓ.toAffineMap).affine_comp (-AffineMap.id ℝ ℝ)).congr
      (fun _ _ => rfl)
  exact hscale.min hdepth

theorem isPiecewiseAffineOn_levelPrism {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPolyhedron J)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hb : IsPiecewiseAffineOn b J)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    {Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsPiecewiseAffineOn Φ (J ×ˢ Icc (0 : ℝ) 1)) :
    IsPiecewiseAffineOn (levelPrism ℓ n c b Φ) (J ×ˢ Icc (0 : ℝ) 1) := by
  have harc := isPiecewiseAffineOn_arcLevel hJ hb ℓ c
  have hcoef : IsPiecewiseAffineOn
      (fun z => (-(ℓ (Φ z) + arcLevel ℓ c b z)) • n) (J ×ˢ Icc (0 : ℝ) 1) :=
    ((((hΦ.affine_comp ℓ.toAffineMap).add harc).affine_comp
      (-AffineMap.id ℝ ℝ)).affine_comp
        (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n).toAffineMap)).congr (fun _ _ => rfl)
  refine (hΦ.add hcoef).congr ?_
  rintro ⟨y, t⟩ ⟨-, ht0, ht1⟩
  have hclamp : planarClamp t = t := planarClamp_eq_self ht0 ht1
  simp only [levelPrism, hclamp]

theorem exists_levelPrism_over_arc
    {J : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hb : IsPiecewiseAffineOn b J)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ℓ n = 1)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ z ∈ J, ℓ (b z) ≤ 0) (hge : ∀ z ∈ J, -c ≤ ℓ (b z))
    (hend0 : ℓ (b (θ 0)) = 0) (hend1 : ℓ (b (θ 1)) = 0)
    {S T : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S) (hbS : MapsTo b J S)
    (hdS : MapsTo (fun z => boundaryDrop ℓ n (b z)) J S)
    (hslab : ∀ v ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ c → boundaryDrop ℓ n v - r • n ∈ T) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPiecewiseAffineOn Ψ (J ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ J, ∀ s : ℝ, Ψ (z, s) ∈ T) ∧
      (∀ z ∈ J, Ψ (z, 0) = b z) ∧
      (∀ z ∈ J, Ψ (z, 1) = boundaryDrop ℓ n (b z)) ∧
      (∀ s : ℝ, Ψ (θ 0, s) = b (θ 0)) ∧ (∀ s : ℝ, Ψ (θ 1, s) = b (θ 1)) ∧
      (∀ z ∈ J, ∀ s : ℝ, ℓ (Ψ (z, s)) = 0 → ℓ (b z) = 0 ∨ s = 1) := by
  have hJ : IsPolyhedron J :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hθ).isPolyhedron
  obtain ⟨Φ, hPA, hbot, htop, hl, hr, himg⟩ :=
    exists_isPiecewiseAffineOn_prism_arc_landing hθ hb (boundaryDrop ℓ n)
      (boundaryDrop_eq_self hend0) (boundaryDrop_eq_self hend1)
  have hΦS : MapsTo Φ (J ×ˢ Icc (0 : ℝ) 1) S := himg S hS hbS hdS
  have hmem : ∀ z ∈ J, ∀ s : ℝ,
      ((z, planarClamp s) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ J ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz s => ⟨hz, planarClamp_nonneg s, planarClamp_le_one s⟩
  refine ⟨levelPrism ℓ n c b Φ, isPiecewiseAffineOn_levelPrism hJ hb ℓ n c hPA,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz s
    rw [levelPrism_eq_boundaryDrop_sub]
    exact hslab _ (hΦS (hmem z hz s)) _ (arcLevel_nonneg hc.le (hle z hz))
      (arcLevel_le (hge z hz))
  · intro z hz
    have hcl : planarClamp (0 : ℝ) = 0 := planarClamp_eq_self le_rfl zero_le_one
    refine (levelPrism_eq_of_add_eq_zero ?_).trans ?_
    · have hlv : arcLevel ℓ c b ((z, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ)
          = -(ℓ (b z)) := by
        have : |(1 : ℝ) - 0| = 1 := by norm_num
        simp only [arcLevel, this, mul_one]
        exact min_eq_right (neg_le.mpr (hge z hz))
      simp only [hcl, hlv, hbot z hz]
      ring
    · simp only [hcl]
      exact hbot z hz
  · intro z hz
    have hcl : planarClamp (1 : ℝ) = 1 := planarClamp_eq_self zero_le_one le_rfl
    refine (levelPrism_eq_of_add_eq_zero ?_).trans ?_
    · have hlv : arcLevel ℓ c b ((z, (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 := by
        have : |(1 : ℝ) - 1| = 0 := by norm_num
        simp only [arcLevel, this, mul_zero]
        exact min_eq_left (neg_nonneg.mpr (hle z hz))
      simp only [hcl, hlv, htop z hz, apply_boundaryDrop hn]
      ring
    · simp only [hcl]
      exact htop z hz
  · intro s
    have hΦe := hl (planarClamp s) ⟨planarClamp_nonneg s, planarClamp_le_one s⟩
    refine (levelPrism_eq_of_add_eq_zero ?_).trans ?_
    · have hlv : arcLevel ℓ c b ((θ 0, s) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 := by
        simp only [arcLevel, hend0, neg_zero]
        exact min_eq_right (mul_nonneg hc.le (abs_nonneg _))
      simp only [hlv, hΦe, hend0]
      ring
    · exact hΦe
  · intro s
    have hΦe := hr (planarClamp s) ⟨planarClamp_nonneg s, planarClamp_le_one s⟩
    refine (levelPrism_eq_of_add_eq_zero ?_).trans ?_
    · have hlv : arcLevel ℓ c b ((θ 1, s) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 := by
        simp only [arcLevel, hend1, neg_zero]
        exact min_eq_right (mul_nonneg hc.le (abs_nonneg _))
      simp only [hlv, hΦe, hend1]
      ring
    · exact hΦe
  · intro z hz s hzero
    rw [apply_levelPrism hn, neg_eq_zero] at hzero
    have hnn : (0 : ℝ) ≤ c * |1 - s| := mul_nonneg hc.le (abs_nonneg _)
    have hnd : (0 : ℝ) ≤ -(ℓ (b z)) := neg_nonneg.mpr (hle z hz)
    rcases le_total (c * |1 - s|) (-(ℓ (b z))) with hcase | hcase
    · right
      have h0 : c * |1 - s| = 0 := by
        rw [arcLevel, min_eq_left hcase] at hzero
        exact hzero
      have habs : |1 - s| = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hc.ne'
        · exact h
      have : (1 : ℝ) - s = 0 := abs_eq_zero.mp habs
      linarith
    · left
      have h0 : -(ℓ (b z)) = 0 := by
        rw [arcLevel, min_eq_right hcase] at hzero
        exact hzero
      linarith [neg_eq_zero.mp h0]

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_levelPrism_over_arc
    {D : SingularTwoCell M} {BdM N : Set M} {hslide : M → M}
    {P A B J Δ' : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ℓ n = 1)
    (hBd : ∀ y ∈ ec.target, ec.symm y ∈ BdM ↔ ℓ y = 0)
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, hslide x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (hslide ∘ D) D) D.domain)
    (hΔ'ball : IsPLBall 2 Δ') (hsubint : D.domain ⊆ interior Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x)
    (hρfr : MapsTo ρ (Δ' \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier Δ')
    (hτ0 : ∀ x ∈ D.domain, τ x = 0) (hτ1 : ∀ x ∈ frontier Δ', τ x = 1)
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J)
    (hJfr : J ⊆ frontier D.domain)
    (hinj : InjOn (P.piecewise (hslide ∘ D) D) J)
    (hqsrc : MapsTo (P.piecewise (hslide ∘ D) D) J ec.source)
    (hfr : ∀ z ∈ frontier D.domain, z ∉ J → P.piecewise (hslide ∘ D) D z ∈ BdM)
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hunion : A ∪ B = Δ' \ interior D.domain)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (J ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B (frontier D.domain))
    (hBbd : ∀ x ∈ B, P.piecewise (hslide ∘ D) D (ρ x) ∈ BdM)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ z ∈ J, ℓ (ec (P.piecewise (hslide ∘ D) D z)) ≤ 0)
    (hge : ∀ z ∈ J, -c ≤ ℓ (ec (P.piecewise (hslide ∘ D) D z)))
    (hend0 : ℓ (ec (P.piecewise (hslide ∘ D) D (θ 0))) = 0)
    (hend1 : ℓ (ec (P.piecewise (hslide ∘ D) D (θ 1))) = 0)
    (hends : ∀ z ∈ J, ℓ (ec (P.piecewise (hslide ∘ D) D z)) = 0 → z = θ 0 ∨ z = θ 1)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S)
    (hbS : MapsTo (fun z => ec (P.piecewise (hslide ∘ D) D z)) J S)
    (hdS : MapsTo (fun z => boundaryDrop ℓ n (ec (P.piecewise (hslide ∘ D) D z))) J S)
    (hslab : ∀ v ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ c → boundaryDrop ℓ n v - r • n ∈ ec.target) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧
      EqOn G (P.piecewise (hslide ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  classical
  have hJ : IsPolyhedron J :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hθ).isPolyhedron
  have hqJ : IsPLOn 2 3 (P.piecewise (hslide ∘ D) D) J :=
    hgpl.mono_of_isPolyhedron hJ (hJfr.trans D.frontier_subset_domain)
  have hb : IsPiecewiseAffineOn
      (fun z => ec (P.piecewise (hslide ∘ D) D z)) J :=
    ((isPLOn_iff_isPiecewiseAffineOn_comp_chart ec hec hqsrc).mp hqJ).congr (fun _ _ => rfl)
  obtain ⟨Ψ, hΨ, hΨT, hbot, htop, hl, hr, hzero⟩ :=
    exists_levelPrism_over_arc hθ hb ℓ n hn hc hle hge hend0 hend1 hS hbS hdS hslab
  have hΨmaps : MapsTo Ψ (J ×ˢ Icc (0 : ℝ) 1) ec.target := by
    rintro ⟨y, t⟩ ⟨hy, -⟩
    exact hΨT y hy t
  have hsrcmem : ∀ z ∈ J, ec (P.piecewise (hslide ∘ D) D z) ∈ ec.target :=
    fun z hz => ec.map_source (hqsrc hz)
  have hleft : ∀ z ∈ J, ec.symm (ec (P.piecewise (hslide ∘ D) D z))
      = P.piecewise (hslide ∘ D) D z := fun z hz => ec.left_inv (hqsrc hz)
  have hedge : ∀ z ∈ J, ℓ (ec (P.piecewise (hslide ∘ D) D z)) = 0 → ∀ s : ℝ,
      Ψ (z, s) = ec (P.piecewise (hslide ∘ D) D z) := by
    intro z hz hz0 s
    rcases hends z hz hz0 with rfl | rfl
    · exact hl s
    · exact hr s
  refine exists_collarExtension_image_inter_boundary_of_prism_over_arc ec hec hbdpre hDN hrefl
    hgpl hΔ'ball hsubint hρid hρfr hρsurj hτ0 hτ1 hinj hqsrc ?_ hfr hApoly hBpoly hunion
    hρA hτA hρB hmapA hmapB hBbd hΨ hΨmaps hbot ?_ ?_
  · intro z hz hzbd s
    have hz0 : ℓ (ec (P.piecewise (hslide ∘ D) D z)) = 0 :=
      (hBd _ (hsrcmem z hz)).mp (by rw [hleft z hz]; exact hzbd)
    rw [hedge z hz hz0 s, hleft z hz]
  · intro z hz
    refine (hBd _ (hΨT z hz 1)).mpr ?_
    rw [htop z hz]
    exact apply_boundaryDrop hn _
  · intro z hz s hmem
    have hz0 : ℓ (Ψ (z, s)) = 0 := (hBd _ (hΨT z hz s)).mp hmem
    rcases hzero z hz s hz0 with h | h
    · left
      have := (hBd _ (hsrcmem z hz)).mpr h
      rwa [hleft z hz] at this
    · exact Or.inr h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchCollarPrismLevel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DisplacedArcConnected.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.isPLBall_one_of_isClosed_of_isConnected_of_ssubset {S C : Set E}
    (hS : IsPLSphere 1 S) (hclosed : IsClosed C) (hconn : IsConnected C)
    (hne : C.Nontrivial) (hCS : C ⊂ S) : IsPLBall 1 C := by
  obtain ⟨A, hA, hCA, -⟩ := hS.exists_isPLBall_one_superset_of_ssubset hclosed hCS
  exact hA.isPLBall_one_of_isCompact_of_isConnected
    (hS.isPolyhedron.isCompact.of_isClosed_subset hclosed hCS.1) hconn hne hCA

theorem IsPLSphere.isPLBall_one_closure_of_isConnected_of_ssubset {S W : Set E}
    (hS : IsPLSphere 1 S) (hconn : IsConnected W) (hne : W.Nontrivial)
    (hproper : closure W ⊂ S) : IsPLBall 1 (closure W) :=
  hS.isPLBall_one_of_isClosed_of_isConnected_of_ssubset isClosed_closure hconn.closure
    (hne.mono subset_closure) hproper

theorem IsPLSphere.exists_isPLHomeomorphOn_Icc_closure_of_isConnected_of_ssubset {S W : Set E}
    (hS : IsPLSphere 1 S) (hconn : IsConnected W) (hne : W.Nontrivial)
    (hproper : closure W ⊂ S) :
    ∃ θ : ℝ → E, IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) (closure W) :=
  exists_isPLHomeomorphOn_Icc_of_isPLBall_one
    (hS.isPLBall_one_closure_of_isConnected_of_ssubset hconn hne hproper)

theorem sdiff_subset_endpoints_of_isConnected_of_closure_eq {J W : Set E} {θ : ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) J) (hconn : IsConnected W)
    (hcl : closure W = J) : J \ W ⊆ {θ 0, θ 1} := by
  classical
  have hJball : IsPLBall 1 J :=
    (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hθ
  have hJclosed : IsClosed J := hJball.isPolyhedron.isCompact.isClosed
  have hgcont : ContinuousOn (Function.invFunOn θ (Icc (0 : ℝ) 1)) J :=
    hθ.isPiecewiseAffineOn_invFunOn.continuousOn
  have hginj : InjOn (Function.invFunOn θ (Icc (0 : ℝ) 1)) J := hθ.symm.bijOn.injOn
  have hgmem : ∀ x ∈ J, Function.invFunOn θ (Icc (0 : ℝ) 1) x ∈ Icc (0 : ℝ) 1 :=
    fun x hx => hθ.bijOn.surjOn.mapsTo_invFunOn hx
  have hg0 : Function.invFunOn θ (Icc (0 : ℝ) 1) (θ 0) = 0 :=
    hθ.bijOn.invOn_invFunOn.1 ⟨le_rfl, zero_le_one⟩
  have hg1 : Function.invFunOn θ (Icc (0 : ℝ) 1) (θ 1) = 1 :=
    hθ.bijOn.invOn_invFunOn.1 ⟨zero_le_one, le_rfl⟩
  have hθ0J : θ 0 ∈ J := hθ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hθ1J : θ 1 ∈ J := hθ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hWJ : W ⊆ J := hcl ▸ subset_closure
  rintro z ⟨hzJ, hzW⟩
  by_contra hcon
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcon
  obtain ⟨hz0, hz1⟩ := hcon
  have htmem : Function.invFunOn θ (Icc (0 : ℝ) 1) z ∈ Icc (0 : ℝ) 1 := hgmem z hzJ
  have ht0 : Function.invFunOn θ (Icc (0 : ℝ) 1) z ≠ 0 := by
    intro h
    exact hz0 (hginj hzJ hθ0J (by rw [h, hg0]))
  have ht1 : Function.invFunOn θ (Icc (0 : ℝ) 1) z ≠ 1 := by
    intro h
    exact hz1 (hginj hzJ hθ1J (by rw [h, hg1]))
  have hWne : ∀ x ∈ W, Function.invFunOn θ (Icc (0 : ℝ) 1) x
      ≠ Function.invFunOn θ (Icc (0 : ℝ) 1) z := by
    intro x hx hxt
    exact hzW (hginj (hWJ hx) hzJ hxt ▸ hx)
  have himg : IsConnected (Function.invFunOn θ (Icc (0 : ℝ) 1) '' W) :=
    hconn.image _ (hgcont.mono hWJ)
  have hdisj : Disjoint (Iio (Function.invFunOn θ (Icc (0 : ℝ) 1) z))
      (Ioi (Function.invFunOn θ (Icc (0 : ℝ) 1) z)) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd (lt_trans hx hx') (lt_irrefl x)
  have hcover : Function.invFunOn θ (Icc (0 : ℝ) 1) '' W
      ⊆ Iio (Function.invFunOn θ (Icc (0 : ℝ) 1) z)
        ∪ Ioi (Function.invFunOn θ (Icc (0 : ℝ) 1) z) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_gt_of_ne (hWne x hx) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases himg.isPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hcover with hlt | hgt
  · have hclosedset : IsClosed (J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Iic (Function.invFunOn θ (Icc (0 : ℝ) 1) z)) :=
      hgcont.preimage_isClosed_of_isClosed hJclosed isClosed_Iic
    have hWsub : W ⊆ J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Iic (Function.invFunOn θ (Icc (0 : ℝ) 1) z) :=
      fun x hx => ⟨hWJ hx, mem_preimage.mpr (mem_Iic.mpr (le_of_lt (hlt ⟨x, hx, rfl⟩)))⟩
    have hsub0 : closure W ⊆ J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Iic (Function.invFunOn θ (Icc (0 : ℝ) 1) z) := closure_minimal hWsub hclosedset
    have hsub : J ⊆ J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Iic (Function.invFunOn θ (Icc (0 : ℝ) 1) z) := by rwa [hcl] at hsub0
    have hle := (hsub hθ1J).2
    rw [mem_preimage, hg1, mem_Iic] at hle
    exact ht1 (le_antisymm htmem.2 hle)
  · have hclosedset : IsClosed (J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Ici (Function.invFunOn θ (Icc (0 : ℝ) 1) z)) :=
      hgcont.preimage_isClosed_of_isClosed hJclosed isClosed_Ici
    have hWsub : W ⊆ J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Ici (Function.invFunOn θ (Icc (0 : ℝ) 1) z) :=
      fun x hx => ⟨hWJ hx, mem_preimage.mpr (mem_Ici.mpr (le_of_lt (hgt ⟨x, hx, rfl⟩)))⟩
    have hsub0 : closure W ⊆ J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Ici (Function.invFunOn θ (Icc (0 : ℝ) 1) z) := closure_minimal hWsub hclosedset
    have hsub : J ⊆ J ∩ Function.invFunOn θ (Icc (0 : ℝ) 1) ⁻¹'
        Ici (Function.invFunOn θ (Icc (0 : ℝ) 1) z) := by rwa [hcl] at hsub0
    have hge := (hsub hθ0J).2
    rw [mem_preimage, hg0, mem_Ici] at hge
    exact ht0 (le_antisymm hge htmem.1)

end Circle

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_isPLHomeomorphOn_Icc_displacedArc_of_isConnected (D : SingularTwoCell M)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hconn : IsConnected W) (hne : W.Nontrivial)
    (hproper : closure W ⊂ frontier D.domain) :
    ∃ θ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) (closure W) ∧
      closure W ⊆ frontier D.domain ∧ closure W \ W ⊆ {θ 0, θ 1} := by
  obtain ⟨θ, hθ⟩ :=
D.isPLBall_domain.isPLSphere_frontier.exists_isPLHomeomorphOn_Icc_closure_of_isConnected_of_ssubset
      hconn hne hproper
  exact ⟨θ, hθ, hproper.1,
    sdiff_subset_endpoints_of_isConnected_of_closure_eq hθ hconn rfl⟩

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_displacedArc
    {D : SingularTwoCell M} {BdM N : Set M} {hslide : M → M}
    {P A B W Δ' : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ℓ n = 1)
    (hBd : ∀ y ∈ ec.target, ec.symm y ∈ BdM ↔ ℓ y = 0)
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, hslide x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (hslide ∘ D) D) D.domain)
    (hΔ'ball : IsPLBall 2 Δ') (hsubint : D.domain ⊆ interior Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x)
    (hρfr : MapsTo ρ (Δ' \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier Δ')
    (hτ0 : ∀ x ∈ D.domain, τ x = 0) (hτ1 : ∀ x ∈ frontier Δ', τ x = 1)
    (hconn : IsConnected W)
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1) (closure W))
    (hWfr : closure W ⊆ frontier D.domain)
    (hinj : InjOn (P.piecewise (hslide ∘ D) D) (closure W))
    (hqsrc : MapsTo (P.piecewise (hslide ∘ D) D) (closure W) ec.source)
    (hfr : ∀ z ∈ frontier D.domain, z ∉ closure W → P.piecewise (hslide ∘ D) D z ∈ BdM)
    (hApoly : IsPolyhedron A) (hBpoly : IsPolyhedron B)
    (hunion : A ∪ B = Δ' \ interior D.domain)
    (hρA : IsPiecewiseAffineOn ρ A) (hτA : IsPiecewiseAffineOn τ A)
    (hρB : IsPiecewiseAffineOn ρ B)
    (hmapA : MapsTo (fun x => (ρ x, τ x)) A (closure W ×ˢ Icc (0 : ℝ) 1))
    (hmapB : MapsTo ρ B (frontier D.domain))
    (hBbd : ∀ x ∈ B, P.piecewise (hslide ∘ D) D (ρ x) ∈ BdM)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ z ∈ closure W, ℓ (ec (P.piecewise (hslide ∘ D) D z)) ≤ 0)
    (hge : ∀ z ∈ closure W, -c ≤ ℓ (ec (P.piecewise (hslide ∘ D) D z)))
    (hWdisp : ∀ z ∈ closure W, ℓ (ec (P.piecewise (hslide ∘ D) D z)) = 0 ↔ z ∉ W)
    (hθ0 : θ 0 ∉ W) (hθ1 : θ 1 ∉ W)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S)
    (hbS : MapsTo (fun z => ec (P.piecewise (hslide ∘ D) D z)) (closure W) S)
    (hdS : MapsTo (fun z => boundaryDrop ℓ n (ec (P.piecewise (hslide ∘ D) D z)))
      (closure W) S)
    (hslab : ∀ v ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ c → boundaryDrop ℓ n v - r • n ∈ ec.target) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧
      EqOn G (P.piecewise (hslide ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  have hJW : closure W \ W ⊆ {θ 0, θ 1} :=
    sdiff_subset_endpoints_of_isConnected_of_closure_eq hθ hconn rfl
  have hθ0J : θ 0 ∈ closure W := hθ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hθ1J : θ 1 ∈ closure W := hθ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  refine exists_collarExtension_image_inter_boundary_of_levelPrism_over_arc ec hec ℓ n hn hBd
    hbdpre hDN hrefl hgpl hΔ'ball hsubint hρid hρfr hρsurj hτ0 hτ1 hθ hWfr hinj hqsrc hfr
    hApoly hBpoly hunion hρA hτA hρB hmapA hmapB hBbd hc hle hge
    ((hWdisp _ hθ0J).mpr hθ0) ((hWdisp _ hθ1J).mpr hθ1) ?_ hS hbS hdS hslab
  intro z hz hz0
  exact hJW ⟨hz, (hWdisp z hz).mp hz0⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DisplacedArcConnected.lean ======
