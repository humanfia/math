-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/MarkedCylinderUntwisting.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismChain.lean, DifferentialGeometry/Topology/PiecewiseLinear/CyclicCellMarkedPrism.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedCircleNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylinderSpine.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedCircleTorus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ConeMarkedPrism
import Submission.DG.Topology.PiecewiseLinear.DiskPseudoIsotopy
import Submission.DG.Topology.PiecewiseLinear.CylindricalClassification
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.LateralAnnulusLevels
import Submission.DG.Topology.PiecewiseLinear.ArcCellBoundaryExample
import Submission.DG.Topology.PiecewiseLinear.NeighborhoodCycle
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.CellGluingSphere
import Submission.DG.Topology.PiecewiseLinear.CylindricalProduct
import Submission.DG.Topology.PiecewiseLinear.CylinderEndExtension
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.CircleSolidTorus
import Submission.DG.Topology.PiecewiseLinear.SplittingDiskRim
import Submission.DG.Topology.PiecewiseLinear.RelativeSimplexTriangulation
import Submission.DG.Topology.PiecewiseLinear.Exhaustion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedCylinderUntwisting.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLPseudoIsotopicToId.exists_fixing_axis {u : E → E} {P : Set E}
    (hu : IsPLPseudoIsotopicToId u P) (hP : IsHPolytope P)
    {p : E} (hp : p ∈ interior P) (hup : u p = p) :
    ∃ Φ : E × ℝ → E × ℝ, IsPLHomeomorphOn Φ (P ×ˢ Icc 0 1) (P ×ˢ Icc 0 1) ∧
      (∀ x ∈ P, Φ (x, 0) = (x, 0)) ∧ (∀ x ∈ P, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ id ({p} ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hu
  have hC : IsHPolytope (P ×ˢ Icc (0 : ℝ) 1) := hP.prod isHPolytope_Icc
  have hclosed := hC.isCompact.isClosed
  have hpc : (p, (1 / 2 : ℝ)) ∈ interior (P ×ˢ Icc (0 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hp, by norm_num⟩
  obtain ⟨K, hKfin, hKspace⟩ := hC.isPolyhedron_frontier.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsConeBase (p, (1 / 2 : ℝ)) K :=
    isConeBase_of_space_subset_frontier_convex hC.convex hclosed hpc K hKspace.subset
  have hcone : (coneComplex hK).space = P ×ˢ Icc (0 : ℝ) 1 :=
    coneComplex_space_eq_of_convex hC.convex hC.isCompact (interior_subset hpc) hK hKspace
  have hΨbd : IsPLHomeomorphOn Ψ K.space K.space := by
    have h := hΨ.restrict hC.isPolyhedron_frontier hclosed.frontier_subset
    rw [hΨ.image_frontier rfl hclosed hclosed] at h
    rwa [hKspace]
  have hcap (t : ℝ) (ht : t = 0 ∨ t = 1) : P ×ˢ {t} ⊆ K.space := by
    rw [hKspace, frontier_prod_eq, hP.isCompact.isClosed.closure_eq,
      isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
    intro z hz
    exact Or.inl ⟨hz.1, hz.2.symm ▸ ht⟩
  have hpp : p ∈ P := interior_subset hp
  have hpair : ({(p, (0 : ℝ)), (p, 1)} : Set (E × ℝ)) ⊆ K.space := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hcap 0 (Or.inl rfl) ⟨hpp, rfl⟩
    · exact mem_singleton_iff.mp hz ▸ hcap 1 (Or.inr rfl) ⟨hpp, rfl⟩
  have hfix : EqOn Ψ id ({(p, (0 : ℝ)), (p, 1)} : Set (E × ℝ)) := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact hΨ0 p hpp
    · rw [mem_singleton_iff.mp hz, hΨ1 p hpp, hup]
      rfl
  obtain ⟨Φ, hΦ, hΦΨ, -, hΦfix, -⟩ :=
    exists_isPLHomeomorphOn_coneComplex_fixing hK hK hΨbd hpair hfix
  refine ⟨Φ, hcone ▸ hΦ, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact (hΦΨ (hcap 0 (Or.inl rfl) (show (x, 0) ∈ P ×ˢ {0} from ⟨hx, rfl⟩))).trans
      (hΨ0 x hx)
  · exact (hΦΨ (hcap 1 (Or.inr rfl) (show (x, 1) ∈ P ×ˢ {1} from ⟨hx, rfl⟩))).trans
      (hΨ1 x hx)
  · rwa [coneSet_prism_axis] at hΦfix

theorem IsCylindricalDiagram.exists_endMap_id_preserving_axis
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P : Set E} {S : Set F} (hf : IsCylindricalDiagram f P S)
    (hP : IsHPolytope P) {p : E} (hp : p ∈ interior P) {u : E → E}
    (hu : IsPLHomeomorphOn u P P) (hfu : ∀ x ∈ P, f (x, 0) = f (u x, 1))
    (hiso : IsPLPseudoIsotopicToId u P) (hup : u p = p) :
    ∃ g : E × ℝ → F, IsCylindricalDiagram g P S ∧
      (∀ x ∈ P, g (x, 0) = g (x, 1)) ∧
      g '' ({p} ×ˢ Icc (0 : ℝ) 1) = f '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hfix⟩ := hiso.exists_fixing_axis hP hp hup
  refine ⟨f ∘ Φ, hf.comp_of_ends hP.isPolyhedron.isPLHomeomorphOn_id hu hΦ hΦ0 hΦ1,
    fun x hx => ?_, ?_⟩
  · change f (Φ (x, 0)) = f (Φ (x, 1))
    rw [hΦ0 x hx, hΦ1 x hx, hfu x hx]
  · rw [image_comp, hfix.image_eq, image_id]

theorem IsCylindricalDiagram.exists_endMap_id_preserving_axis_of_isOrientable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} (hP : IsHPolytope P) (hPball : IsPLBall 2 P)
    (M : Geometry.SimplicialComplex ℝ F) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hor : IsOrientable 3 M)
    (hf : IsCylindricalDiagram f P M.space) {p : E} (hp : p ∈ interior P)
    (hclosed : f (p, 0) = f (p, 1)) :
    ∃ g : E × ℝ → F, IsCylindricalDiagram g P M.space ∧
      (∀ x ∈ P, g (x, 0) = g (x, 1)) ∧
      g '' ({p} ×ˢ Icc (0 : ℝ) 1) = f '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap hP.isPolyhedron
  have hpp := interior_subset hp
  have hup : u p = p :=
    hf.eq_of_eq_top (hu.bijOn.mapsTo hpp) hpp ((hfu p hpp).symm.trans hclosed)
  exact hf.exists_endMap_id_preserving_axis hP hp hu hfu
    (hf.isPLPseudoIsotopicToId_endMap hPball M hM hor hu hfu) hup

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedCylinderUntwisting.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismChain.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_prism_stack {P : Set E} (hP : IsPolyhedron P)
    {Φ Ψ : E × ℝ → F} {A B : Set F}
    (hΦ : IsPLHomeomorphOn Φ (P ×ˢ Icc (0 : ℝ) 1) A)
    (hΨ : IsPLHomeomorphOn Ψ (P ×ˢ Icc (0 : ℝ) 1) B)
    (hΦΨ : ∀ x ∈ P, Φ (x, 1) = Ψ (x, 0))
    (hAB : A ∩ B = Φ '' (P ×ˢ ({1} : Set ℝ))) :
    ∃ Θ : E × ℝ → F, IsPLHomeomorphOn Θ (P ×ˢ Icc (0 : ℝ) 1) (A ∪ B) ∧
      (∀ x ∈ P, Θ (x, 0) = Φ (x, 0)) ∧ (∀ x ∈ P, Θ (x, 1) = Ψ (x, 1)) ∧
      ∀ X ⊆ P, Θ '' (X ×ˢ Icc (0 : ℝ) 1) =
        Φ '' (X ×ˢ Icc (0 : ℝ) 1) ∪ Ψ '' (X ×ˢ Icc (0 : ℝ) 1) := by
  have hs₀ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + 0) (Icc 0 (1 / 2)) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hs₁ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + -1) (Icc (1 / 2) 1) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hf := (hP.isPLHomeomorphOn_id.prodMap hs₀).trans hΦ
  have hg := (hP.isPLHomeomorphOn_id.prodMap hs₁).trans hΨ
  obtain ⟨Θ, hΘ, hΘf, hΘg⟩ := exists_isPLHomeomorphOn_union
    (hP.prod isHPolytope_Icc.isPolyhedron) (hP.prod isHPolytope_Icc.isPolyhedron) hf hg
    (by
      rintro ⟨x, t⟩ ⟨⟨hx, -, ht1⟩, -, ht2, -⟩
      obtain rfl : t = 1 / 2 := le_antisymm ht1 ht2
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num,
        show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num]
      exact hΦΨ x hx)
    (by
      rintro y ⟨hyA, hyB⟩
      have hy : y ∈ Φ '' (P ×ˢ ({1} : Set ℝ)) := hAB ▸ ⟨hyA, hyB⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
      obtain rfl : t = 1 := ht
      refine ⟨(x, 1 / 2), ⟨⟨hx, by norm_num, le_rfl⟩, hx, le_rfl, by norm_num⟩, ?_⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num])
  have hPQ : P ×ˢ Icc (0 : ℝ) (1 / 2) ∪ P ×ˢ Icc (1 / 2 : ℝ) 1 =
      P ×ˢ Icc (0 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hPQ] at hΘ
  refine ⟨Θ, hΘ, fun x hx => ?_, fun x hx => ?_, fun X hX => ?_⟩
  · rw [hΘf ⟨hx, le_rfl, by norm_num⟩]
    simp only [Function.comp_apply, Prod.map_apply, id_eq, mul_zero, add_zero]
  · rw [hΘg ⟨hx, by norm_num, le_rfl⟩]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show (2 : ℝ) * 1 + -1 = 1 by norm_num]
  · have hXs : X ×ˢ Icc (0 : ℝ) 1 =
        X ×ˢ Icc (0 : ℝ) (1 / 2) ∪ X ×ˢ Icc (1 / 2 : ℝ) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    conv_lhs => rw [hXs, image_union]
    rw [(hΘf.mono (prod_mono hX subset_rfl)).image_eq,
      (hΘg.mono (prod_mono hX subset_rfl)).image_eq]
    simp only [image_comp, prodMap_image_prod, image_id, hs₀.image_eq, hs₁.image_eq]

theorem exists_isPLHomeomorphOn_prism_chain {P : Set E} (hP : IsPolyhedron P)
    {a : E} (ha : a ∈ P) {C D J : ℕ → Set F} {z : ℕ → F} {g₀ : E → F}
    (hg₀ : IsPLHomeomorphOn g₀ P (D 0)) (hg₀a : g₀ a = z 0) (m : ℕ)
    (hproduce : ∀ k ≤ m, ∀ g : E → F, IsPLHomeomorphOn g P (D k) → g a = z k →
      ∃ G : E × ℝ → F, IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (C k) ∧
        (∀ x ∈ P, G (x, 0) = g x) ∧ G '' (P ×ˢ ({1} : Set ℝ)) = D (k + 1) ∧
        G (a, 1) = z (k + 1) ∧ G '' ({a} ×ˢ Icc (0 : ℝ) 1) = J k)
    (hadj : ∀ k < m, C k ∩ C (k + 1) = D (k + 1))
    (hfar : ∀ i k, i + 1 < k → k ≤ m → Disjoint (C i) (C k)) :
    ∃ Φ : E × ℝ → F, IsPLHomeomorphOn Φ (P ×ˢ Icc (0 : ℝ) 1) (⋃ k ≤ m, C k) ∧
      (∀ x ∈ P, Φ (x, 0) = g₀ x) ∧ Φ '' (P ×ˢ ({1} : Set ℝ)) = D (m + 1) ∧
      Φ (a, 1) = z (m + 1) ∧ Φ '' ({a} ×ˢ Icc (0 : ℝ) 1) = ⋃ k ≤ m, J k := by
  induction m with
  | zero =>
      obtain ⟨G, hG, hG0, hG1, hGa, hGaxis⟩ := hproduce 0 le_rfl g₀ hg₀ hg₀a
      refine ⟨G, ?_, hG0, hG1, hGa, ?_⟩
      · simpa only [Nat.le_zero, iUnion_iUnion_eq_left] using hG
      · simpa only [Nat.le_zero, iUnion_iUnion_eq_left] using hGaxis
  | succ m ih =>
      obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦa, hΦaxis⟩ := ih
        (fun k hk => hproduce k (hk.trans (Nat.le_succ m)))
        (fun k hk => hadj k (hk.trans (Nat.lt_succ_self m)))
        (fun i k hik hk => hfar i k hik (hk.trans (Nat.le_succ m)))
      have htop : IsPLHomeomorphOn Φ (P ×ˢ ({1} : Set ℝ)) (D (m + 1)) := by
        have h := hΦ.restrict (by
            rw [← Icc_self (1 : ℝ)]
            exact hP.prod isHPolytope_Icc.isPolyhedron)
          (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨zero_le_one, le_rfl⟩))
        rwa [hΦ1] at h
      have hcap := (hP.isPLHomeomorphOn_prod_const 1).trans htop
      obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨa, hΨaxis⟩ :=
        hproduce (m + 1) le_rfl (fun x => Φ (x, 1)) hcap hΦa
      have hmeet : (⋃ k ≤ m, C k) ∩ C (m + 1) = Φ '' (P ×ˢ ({1} : Set ℝ)) := by
        rw [hΦ1, ← hadj m (Nat.lt_succ_self m)]
        refine Subset.antisymm ?_ ?_
        · rintro x ⟨hx, hx'⟩
          obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
          rcases hk.lt_or_eq with hk | rfl
          · exact False.elim (disjoint_left.mp (hfar k (m + 1) (by omega) le_rfl) hxk hx')
          · exact ⟨hxk, hx'⟩
        · rintro x ⟨hx, hx'⟩
          exact ⟨mem_iUnion₂.mpr ⟨m, le_rfl, hx⟩, hx'⟩
      obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘaxis⟩ := exists_isPLHomeomorphOn_prism_stack hP hΦ hΨ
        (fun x hx => (hΨ0 x hx).symm) hmeet
      have htopEq : EqOn Θ Ψ (P ×ˢ ({1} : Set ℝ)) := by
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        obtain rfl : t = 1 := ht
        exact hΘ1 x hx
      refine ⟨Θ, ?_, fun x hx => (hΘ0 x hx).trans (hΦ0 x hx),
        htopEq.image_eq.trans hΨ1, (hΘ1 a ha).trans hΨa, ?_⟩
      · rwa [biUnion_le_succ]
      · rw [hΘaxis {a} (singleton_subset_iff.mpr ha), hΦaxis, hΨaxis, biUnion_le_succ]

theorem exists_cylindricalDiagram_of_prism_pair_marked {P : Set E} (hP : IsPolyhedron P)
    {Φ Ψ : E × ℝ → F} {A B : Set F}
    (hΦ : IsPLHomeomorphOn Φ (P ×ˢ Icc (0 : ℝ) 1) A)
    (hΨ : IsPLHomeomorphOn Ψ (P ×ˢ Icc (0 : ℝ) 1) B)
    (hjoin : ∀ x ∈ P, Φ (x, 1) = Ψ (x, 0))
    (hends : Ψ '' (P ×ˢ ({1} : Set ℝ)) = Φ '' (P ×ˢ ({0} : Set ℝ)))
    (hmeet : A ∩ B = Φ '' (P ×ˢ ({0} : Set ℝ)) ∪ Φ '' (P ×ˢ ({1} : Set ℝ))) :
    ∃ φ : E × ℝ → F, IsCylindricalDiagram φ P (A ∪ B) ∧
      (∀ x ∈ P, φ (x, 0) = Φ (x, 0)) ∧ (∀ x ∈ P, φ (x, 1) = Ψ (x, 1)) ∧
      ∀ X ⊆ P, φ '' (X ×ˢ Icc (0 : ℝ) 1) =
        Φ '' (X ×ˢ Icc (0 : ℝ) 1) ∪ Ψ '' (X ×ˢ Icc (0 : ℝ) 1) := by
  classical
  have hs₀ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + 0) (Icc 0 (1 / 2)) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  have hs₁ : IsPLHomeomorphOn (fun t : ℝ => 2 * t + -1) (Icc (1 / 2) 1) (Icc 0 1) :=
    isPLHomeomorphOn_mul_add_Icc two_pos (by norm_num) (by norm_num)
  let f := Φ ∘ Prod.map id (fun t : ℝ => 2 * t + 0)
  let g := Ψ ∘ Prod.map id (fun t : ℝ => 2 * t + -1)
  have hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) (1 / 2)) A :=
    (hP.isPLHomeomorphOn_id.prodMap hs₀).trans hΦ
  have hg : IsPLHomeomorphOn g (P ×ˢ Icc (1 / 2 : ℝ) 1) B :=
    (hP.isPLHomeomorphOn_id.prodMap hs₁).trans hΨ
  have hf0 : f '' (P ×ˢ ({0} : Set ℝ)) = Φ '' (P ×ˢ ({0} : Set ℝ)) := by
    simp only [f, image_comp, prodMap_image_prod, image_id, image_singleton, mul_zero, add_zero]
  have hgm : g '' (P ×ˢ ({1} : Set ℝ)) = Φ '' (P ×ˢ ({0} : Set ℝ)) := by
    simpa only [g, image_comp, prodMap_image_prod, image_id, image_singleton,
      show (2 : ℝ) * 1 + -1 = 1 by norm_num] using hends
  have hfm : f '' (P ×ˢ ({1 / 2} : Set ℝ)) = Φ '' (P ×ˢ ({1} : Set ℝ)) := by
    simp only [f, image_comp, prodMap_image_prod, image_id, image_singleton,
      show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num]
  have hfg : EqOn f g (P ×ˢ ({1 / 2} : Set ℝ)) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 1 / 2 := ht
    simpa only [f, g, Function.comp_apply, Prod.map_apply, id_eq,
      show (2 : ℝ) * (1 / 2) + 0 = 1 by norm_num,
      show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num] using hjoin x hx
  let φ := (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise f g
  have hφf : EqOn φ f (P ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise_eqOn f g
  have hφg : EqOn φ g (P ×ˢ Icc (1 / 2 : ℝ) 1) := by
    intro x hx
    by_cases hx0 : x ∈ P ×ˢ Icc (0 : ℝ) (1 / 2)
    · exact (hφf hx0).trans (hfg ⟨hx.1, le_antisymm hx0.2.2 hx.2.1⟩)
    · exact (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise_eq_of_notMem f g hx0
  refine ⟨φ, isCylindricalDiagram_piecewise hP hf hg hf0 hgm hfm hfg hmeet,
    fun x hx => ?_, fun x hx => ?_, fun X hX => ?_⟩
  · rw [hφf ⟨hx, le_rfl, by norm_num⟩]
    simp only [f, Function.comp_apply, Prod.map_apply, id_eq, mul_zero, add_zero]
  · rw [hφg ⟨hx, by norm_num, le_rfl⟩]
    simp only [g, Function.comp_apply, Prod.map_apply, id_eq,
      show (2 : ℝ) * 1 + -1 = 1 by norm_num]
  · have hXs : X ×ˢ Icc (0 : ℝ) 1 =
        X ×ˢ Icc (0 : ℝ) (1 / 2) ∪ X ×ˢ Icc (1 / 2 : ℝ) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    conv_lhs => rw [hXs, image_union]
    rw [(hφf.mono (prod_mono hX subset_rfl)).image_eq,
      (hφg.mono (prod_mono hX subset_rfl)).image_eq]
    simp only [f, g, image_comp, prodMap_image_prod, image_id, hs₀.image_eq, hs₁.image_eq]

theorem exists_cylindricalDiagram_of_prism_cycle_marked {P : Set E} (hP : IsPolyhedron P)
    {a : E} (ha : a ∈ P) {C D J : ℕ → Set F} {z : ℕ → F} {g₀ : E → F}
    (hg₀ : IsPLHomeomorphOn g₀ P (D 0)) (hg₀a : g₀ a = z 0) (m : ℕ)
    (hproduce : ∀ k ≤ m + 1, ∀ g : E → F, IsPLHomeomorphOn g P (D k) → g a = z k →
      ∃ G : E × ℝ → F, IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (C k) ∧
        (∀ x ∈ P, G (x, 0) = g x) ∧ G '' (P ×ˢ ({1} : Set ℝ)) = D (k + 1) ∧
        G (a, 1) = z (k + 1) ∧ G '' ({a} ×ˢ Icc (0 : ℝ) 1) = J k)
    (hadj : ∀ k < m, C k ∩ C (k + 1) = D (k + 1))
    (hfar : ∀ i k, i + 1 < k → k ≤ m → Disjoint (C i) (C k))
    (hfinal : (⋃ k ≤ m, C k) ∩ C (m + 1) = D 0 ∪ D (m + 1))
    (hDclose : D (m + 2) = D 0) (hzclose : z (m + 2) = z 0) :
    ∃ φ : E × ℝ → F, IsCylindricalDiagram φ P (⋃ k ≤ m + 1, C k) ∧
      φ (a, 0) = φ (a, 1) ∧ φ '' ({a} ×ˢ Icc (0 : ℝ) 1) = ⋃ k ≤ m + 1, J k := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦa, hΦaxis⟩ := exists_isPLHomeomorphOn_prism_chain
    hP ha hg₀ hg₀a m (fun k hk => hproduce k (hk.trans (Nat.le_succ m))) hadj hfar
  have htop : IsPLHomeomorphOn Φ (P ×ˢ ({1} : Set ℝ)) (D (m + 1)) := by
    have h := hΦ.restrict (by
        rw [← Icc_self (1 : ℝ)]
        exact hP.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono subset_rfl (singleton_subset_iff.mpr ⟨zero_le_one, le_rfl⟩))
    rwa [hΦ1] at h
  have hcap := (hP.isPLHomeomorphOn_prod_const 1).trans htop
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨa, hΨaxis⟩ :=
    hproduce (m + 1) le_rfl (fun x => Φ (x, 1)) hcap hΦa
  have hbot : Φ '' (P ×ˢ ({0} : Set ℝ)) = D 0 := by
    rw [← (hP.isPLHomeomorphOn_prod_const 0).image_eq, image_image]
    exact (show EqOn (Φ ∘ fun x => (x, (0 : ℝ))) g₀ P from hΦ0).image_eq.trans hg₀.image_eq
  obtain ⟨φ, hφ, hφ0, hφ1, hφaxis⟩ := exists_cylindricalDiagram_of_prism_pair_marked
    hP hΦ hΨ (fun x hx => (hΨ0 x hx).symm)
    (by rw [hΨ1, hDclose, hbot]) (by rw [hbot, hΦ1]; exact hfinal)
  refine ⟨φ, ?_, ?_, ?_⟩
  · rwa [biUnion_le_succ]
  · rw [hφ0 a ha, hφ1 a ha, hΦ0 a ha, hΨa, hzclose, hg₀a]
  · rw [hφaxis {a} (singleton_subset_iff.mpr ha), hΦaxis, hΨaxis, biUnion_le_succ]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismChain.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CyclicCellMarkedPrism.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def dualFaceCrossing (s t : Finset E) : E :=
  ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id

theorem dualFaceCrossing_comm (s t : Finset E) : dualFaceCrossing s t = dualFaceCrossing t s := by
  classical
  simp only [dualFaceCrossing, Finset.pair_comm]

variable [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_graphCell_prism_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {s t u : Finset E}
    (hs : s ∈ L.faces) (ht : t ∈ L.faces) (hu : u ∈ L.faces)
    (hsB : s ∉ (boundaryComplex 3 K).faces) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hcompT : s ⊆ t ∨ t ⊆ s) (hcompU : s ⊆ u ∨ u ⊆ s)
    (hneighbors : ∀ r ∈ L.faces, r ≠ s → (s ⊆ r ∨ r ⊆ s) → r = t ∨ r = u)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P)
    {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IsPLHomeomorphOn g P
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space))
    (hga : g a = dualFaceCrossing s t) :
    ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (derivedNeighborhoodCell K s).space ∧
      (∀ x ∈ P, G (x, 0) = g x) ∧
      G '' (P ×ˢ ({1} : Set ℝ)) =
        (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K u).space ∧
      G (a, 1) = dualFaceCrossing s u ∧
      G '' ({a} ×ˢ Icc (0 : ℝ) 1) = (derivedNeighborhoodCell K s).space ∩ L.space := by
  classical
  let B := upperLink (barycentricSubdivision K) {s.centroid ℝ id}
  let D := upperLink (barycentricSubdivision K) {s.centroid ℝ id, u.centroid ℝ id}
  let _ : Finite B.faces := (upperLink_faces_finite _ _).to_subtype
  let _ : Finite D.faces := (upperLink_faces_finite _ _).to_subtype
  have hB : IsConeBase (s.centroid ℝ id) B := isConeBase_centroid_upperLink K (hLK hs)
  have hS : IsPLSphere 2 B.space :=
    hK.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hLK hs) hsB
  have hD : IsConeBase (dualFaceCrossing s u) D :=
    isConeBase_upperLink _
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K (hLK hs) (hLK hu) hcompU)
  have hSd : IsPLSphere 1 D.space :=
    hK.isPLSphere_upperLink_pair_centroid_of_interior_face (hLK hs) (hLK hu) hsB hsu hcompU
  have hcapT := derivedNeighborhoodCell_inter_eq_coneSet K (hLK hs) (hLK ht) hcompT
  have hcapU := derivedNeighborhoodCell_inter_eq_coneSet K (hLK hs) (hLK hu) hcompU
  have hTsub : (derivedNeighborhoodCell K s).space ∩
      (derivedNeighborhoodCell K t).space ⊆ B.space := by
    rw [hcapT]
    exact coneSet_pair_centroid_subset_upperLink K (hLK hs) (hLK ht) hst hcompT
  have hUsub : coneSet (dualFaceCrossing s u) D.space ⊆ B.space :=
    coneSet_pair_centroid_subset_upperLink K (hLK hs) (hLK hu) hsu hcompU
  have hdis : Disjoint
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space)
      (coneSet (dualFaceCrossing s u) D.space) := by
    change Disjoint _
      (coneSet (({s.centroid ℝ id, u.centroid ℝ id} : Finset E).centroid ℝ id)
        (upperLink (barycentricSubdivision K) {s.centroid ℝ id, u.centroid ℝ id}).space)
    rw [← hcapU]
    exact (disjoint_derivedNeighborhoodCell_inter_of_card_le_two K L hLK hcard
      hs ht hu hst hsu htu).mono subset_rfl inter_subset_right
  obtain ⟨q, hq, hqa⟩ := hD.exists_stdSimplex_homeomorph_apex hSd
  obtain ⟨G, hG, hG0, -, hG1, hGa, hGaxis⟩ :=
    exists_isPLHomeomorphOn_prism_cone_marked hP ha hB hS hTsub hUsub hdis hg hq
  have hcell : (derivedNeighborhoodCell K s).space = coneSet (s.centroid ℝ id) B.space :=
    derivedNeighborhoodCell_space_eq_coneSet K (hLK hs)
  have htrace : (derivedNeighborhoodCell K s).space ∩ L.space =
      coneSet (s.centroid ℝ id) {dualFaceCrossing s t, dualFaceCrossing s u} := by
    rw [derivedNeighborhoodCell_inter_space_eq_coneSet K L hLK hcard hs]
    congr 1
    ext c
    constructor
    · rintro ⟨r, hr, hrs, hcomp, rfl⟩
      rcases hneighbors r hr hrs hcomp with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton _)
    · intro hc
      rcases mem_insert_iff.mp hc with rfl | hc
      · exact ⟨t, ht, hst.symm, hcompT, rfl⟩
      · exact ⟨u, hu, hsu.symm, hcompU, mem_singleton_iff.mp hc⟩
  refine ⟨G, hcell.symm ▸ hG, hG0, hG1.trans hcapU.symm, hGa.trans hqa, ?_⟩
  rw [hGaxis, hga, hqa, htrace]

open Classical in
theorem exists_isPLHomeomorphOn_circleCell_prism_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) {n : ℕ} (e : Fin (n + 3) ≃ L.faces)
    (hadj : ∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j ↔
      e i ≠ e j ∧ ((e i).val ⊆ (e j).val ∨ (e j).val ⊆ (e i).val))
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) (i : Fin (n + 3))
    {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IsPLHomeomorphOn g P ((derivedNeighborhoodCell K (e i).val).space ∩
      (derivedNeighborhoodCell K (e (i - 1)).val).space))
    (hga : g a = dualFaceCrossing (e i).val (e (i - 1)).val) :
    ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (derivedNeighborhoodCell K (e i).val).space ∧
      (∀ x ∈ P, G (x, 0) = g x) ∧
      G '' (P ×ˢ ({1} : Set ℝ)) = (derivedNeighborhoodCell K (e i).val).space ∩
        (derivedNeighborhoodCell K (e (i + 1)).val).space ∧
      G (a, 1) = dualFaceCrossing (e i).val (e (i + 1)).val ∧
      G '' ({a} ×ˢ Icc (0 : ℝ) 1) =
        (derivedNeighborhoodCell K (e i).val).space ∩ L.space := by
  have hprev : (SimpleGraph.cycleGraph (n + 3)).Adj i (i - 1) := by
    change i - 1 ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet i
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact mem_insert _ _
  have hnext : (SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1) := by
    change i + 1 ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet i
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact mem_insert_of_mem _ (mem_singleton _)
  have hpn : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  refine exists_isPLHomeomorphOn_graphCell_prism_marked K L hK hLK
    (fun s hs => hL.card_le L hs) (e i).property (e (i - 1)).property
    (e (i + 1)).property (hinterior _ (e i).property)
    (fun h => (hadj i (i - 1)).mp hprev |>.1 (Subtype.ext h))
    (fun h => (hadj i (i + 1)).mp hnext |>.1 (Subtype.ext h))
    (fun h => hpn (e.injective (Subtype.ext h)))
    ((hadj i (i - 1)).mp hprev).2 ((hadj i (i + 1)).mp hnext).2 ?_ hP ha hg hga
  intro r hr hrs hcomp
  obtain ⟨j, hj⟩ := e.surjective ⟨r, hr⟩
  have hv : (e j).val = r := congrArg Subtype.val hj
  have hij : (SimpleGraph.cycleGraph (n + 3)).Adj i j :=
    (hadj i j).mpr ⟨fun h => hrs (hv.symm.trans (congrArg Subtype.val h).symm), hv ▸ hcomp⟩
  change j ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet i at hij
  rw [SimpleGraph.cycleGraph_neighborSet] at hij
  rcases mem_insert_iff.mp hij with rfl | hij
  · exact Or.inl hv.symm
  · rw [mem_singleton_iff.mp hij] at hv
    exact Or.inr hv.symm

open Classical in
theorem exists_isPLHomeomorphOn_cellInterface_marked
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hsB : s ∉ (boundaryComplex 3 K).faces)
    (hst : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPLHomeomorphOn g P
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∧
      g a = dualFaceCrossing s t := by
  let D := upperLink (barycentricSubdivision K) {s.centroid ℝ id, t.centroid ℝ id}
  let _ : Finite D.faces := (upperLink_faces_finite _ _).to_subtype
  have hD : IsConeBase (dualFaceCrossing s t) D :=
    isConeBase_upperLink _
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hcomp)
  have hSd : IsPLSphere 1 D.space :=
    hK.isPLSphere_upperLink_pair_centroid_of_interior_face hs ht hsB hst hcomp
  obtain ⟨q, hq, hqa⟩ := hD.exists_stdSimplex_homeomorph_apex hSd
  have hPball : IsPLBall 2 P := by simpa using hP.isPLBall ⟨a, ha⟩
  obtain ⟨r, hr, hra⟩ := hPball.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq ha
  refine ⟨q ∘ Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)), ?_, ?_⟩
  · rw [derivedNeighborhoodCell_inter_eq_coneSet K hs ht hcomp]
    exact hr.symm.trans hq
  · change q (Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) a) = _
    rw [← hra, hr.bijOn.invOn_invFunOn.1
      (openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)), hqa]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CyclicCellMarkedPrism.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedCircleNeighborhood.lean ======
section


open Set Fin.NatCast

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cylindricalDiagram_derivedNeighborhood_circle_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsCylindricalDiagram φ P (derivedNeighborhood K L).space ∧
      φ (a, 0) = φ (a, 1) ∧ φ '' ({a} ×ˢ Icc (0 : ℝ) 1) = L.space := by
  obtain ⟨n, hn, e, he⟩ := exists_cyclic_face_order L hL hconn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n = m + 3 := by omega
  clear hm
  subst n
  let C : ℕ → Set E := fun k => (derivedNeighborhoodCell K (e (↑k : Fin (m + 3))).val).space
  let D : ℕ → Set E := fun k => C k ∩
    (derivedNeighborhoodCell K (e ((↑k : Fin (m + 3)) - 1)).val).space
  let z : ℕ → E := fun k => dualFaceCrossing (e (↑k : Fin (m + 3))).val
    (e ((↑k : Fin (m + 3)) - 1)).val
  have hcast (k : ℕ) (hk : k < m + 3) : (↑k : Fin (m + 3)).val = k :=
    Nat.mod_eq_of_lt hk
  have hprev (i : Fin (m + 3)) : (SimpleGraph.cycleGraph (m + 3)).Adj i (i - 1) := by
    change i - 1 ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet i
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact mem_insert _ _
  obtain ⟨g, hg, hga⟩ := exists_isPLHomeomorphOn_cellInterface_marked K hK
    (hLK (e 0).property) (hLK (e (0 - 1)).property) (hinterior _ (e 0).property)
    (fun h => ((he 0 (0 - 1)).mp (hprev 0)).1 (Subtype.ext h))
    ((he 0 (0 - 1)).mp (hprev 0)).2 hP ha
  have hproduce : ∀ k ≤ m + 2, ∀ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPLHomeomorphOn g P (D k) → g a = z k →
      ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → E,
        IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (C k) ∧
        (∀ x ∈ P, G (x, 0) = g x) ∧ G '' (P ×ˢ ({1} : Set ℝ)) = D (k + 1) ∧
        G (a, 1) = z (k + 1) ∧ G '' ({a} ×ˢ Icc (0 : ℝ) 1) = C k ∩ L.space := by
    intro k hk g hg hga
    obtain ⟨G, hG, hG0, hG1, hGa, hGaxis⟩ :=
      exists_isPLHomeomorphOn_circleCell_prism_marked K L hK hLK hL e he hinterior
        hP ha (↑k : Fin (m + 3)) hg hga
    refine ⟨G, hG, hG0, ?_, ?_, hGaxis⟩
    · simpa only [D, C, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, inter_comm] using hG1
    · simpa only [z, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        dualFaceCrossing_comm] using hGa
  have hfar : ∀ i k, i + 1 < k → k ≤ m + 1 → Disjoint (C i) (C k) := by
    intro i k hik hk
    apply disjoint_left.mpr
    intro x hxi hxk
    have hne : (↑i : Fin (m + 3)) ≠ (↑k : Fin (m + 3)) := by
      intro h
      have hv := congrArg Fin.val h
      rw [hcast i (by omega), hcast k (by omega)] at hv
      omega
    have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
      (hLK (e (↑i : Fin (m + 3))).property) (hLK (e (↑k : Fin (m + 3))).property)
      ⟨x, hxi, hxk⟩
    have hadj := (he (↑i : Fin (m + 3)) (↑k : Fin (m + 3))).mpr ⟨e.injective.ne hne, hcomp⟩
    have hlt : (↑i : Fin (m + 3)) < (↑k : Fin (m + 3)) := by
      change (↑i : Fin (m + 3)).val < (↑k : Fin (m + 3)).val
      rw [hcast i (by omega), hcast k (by omega)]
      omega
    rw [SimpleGraph.cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hlt,
      Fin.sub_val_of_le hlt.le, hcast i (by omega), hcast k (by omega)] at hadj
    omega
  have hfinal : (⋃ k ≤ m + 1, C k) ∩ C (m + 2) = D 0 ∪ D (m + 2) := by
    have hzero : (0 : Fin (m + 3)) - 1 = ↑(m + 2) := by
      apply Fin.ext
      simp only [Fin.val_sub, Fin.val_zero, Fin.val_one, Fin.val_natCast]
      congr 1
    have hlast : (↑(m + 2) : Fin (m + 3)) - 1 = ↑(m + 1) := by
      apply Fin.ext
      rw [Fin.sub_val_of_le]
      · rw [hcast (m + 2) (by omega), hcast (m + 1) (by omega)]
        simp
      · change (1 : Fin (m + 3)).val ≤ _
        rw [Fin.val_one, hcast (m + 2) (by omega)]
        omega
    have hD0 : D 0 = C 0 ∩ C (m + 2) := by simp only [D, C, Nat.cast_zero, hzero]
    have hDlast : D (m + 2) = C (m + 2) ∩ C (m + 1) := by
      change C (m + 2) ∩ (derivedNeighborhoodCell K (e (↑(m + 2) - 1)).val).space = _
      rw [hlast]
    rw [hD0, hDlast]
    apply Subset.antisymm
    · rintro x ⟨hx, hlastx⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      have hlt : (↑i : Fin (m + 3)) < (↑(m + 2) : Fin (m + 3)) := by
        change (↑i : Fin (m + 3)).val < (↑(m + 2) : Fin (m + 3)).val
        rw [hcast i (by omega), hcast (m + 2) (by omega)]
        omega
      have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
        (hLK (e (↑i : Fin (m + 3))).property)
        (hLK (e (↑(m + 2) : Fin (m + 3))).property) ⟨x, hxi, hlastx⟩
      have hadj := (he (↑i : Fin (m + 3)) (↑(m + 2) : Fin (m + 3))).mpr
        ⟨e.injective.ne (ne_of_lt hlt), hcomp⟩
      rw [SimpleGraph.cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hlt,
        Fin.sub_val_of_le hlt.le, hcast i (by omega), hcast (m + 2) (by omega)] at hadj
      have hiend : i = 0 ∨ i = m + 1 := by omega
      rcases hiend with rfl | rfl
      · exact Or.inl ⟨hxi, hlastx⟩
      · exact Or.inr ⟨hlastx, hxi⟩
    · rintro x (hx | hx)
      · exact ⟨mem_iUnion₂.mpr ⟨0, Nat.zero_le _, hx.1⟩, hx.2⟩
      · exact ⟨mem_iUnion₂.mpr ⟨m + 1, le_rfl, hx.2⟩, hx.1⟩
  have hclose : (↑(m + 3) : Fin (m + 3)) = 0 := by ext; simp
  obtain ⟨φ, hφ, hclosed, haxis⟩ := exists_cylindricalDiagram_of_prism_cycle_marked
    hP.isPolyhedron (interior_subset ha) (show IsPLHomeomorphOn g P (D 0) from hg) hga
    (m + 1) hproduce
    (fun k _ => by
      simp only [D, C, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, inter_comm])
    hfar hfinal
    (by simp only [D, C, show m + 1 + 2 = m + 3 by omega, hclose, Nat.cast_zero])
    (by simp only [z, show m + 1 + 2 = m + 3 by omega, hclose, Nat.cast_zero])
  have hcover : (⋃ k ≤ m + 2, C k) = (derivedNeighborhood K L).space := by
    rw [← iUnion_derivedNeighborhoodCell_space K L hLK]
    ext x
    constructor
    · intro hx
      obtain ⟨k, _, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨(e (↑k : Fin (m + 3))).val, (e _).property, hx⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      refine mem_iUnion₂.mpr ⟨i.val, by omega, ?_⟩
      simpa only [C, Fin.cast_val_eq_self, hi] using hxs
  refine ⟨φ, hcover ▸ hφ, hclosed, ?_⟩
  rw [haxis, ← iUnion₂_inter, hcover,
    inter_eq_right.mpr (subcomplex_space_subset_derivedNeighborhood hLK)]

open Classical in
theorem exists_cylindricalDiagram_derivedNeighborhood_circle_eq_ends_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    (hor : IsOrientable 3 K)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsCylindricalDiagram φ P (derivedNeighborhood K L).space ∧
      (∀ x ∈ P, φ (x, 0) = φ (x, 1)) ∧ φ '' ({a} ×ˢ Icc (0 : ℝ) 1) = L.space := by
  let _ : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  obtain ⟨φ, hφ, hclosed, haxis⟩ :=
    exists_cylindricalDiagram_derivedNeighborhood_circle_marked K L hK hLK hL hconn
      hinterior hP ha
  obtain ⟨horN, -⟩ := exists_cylindricalDiagram_isOrientable_derivedNeighborhood_circle
    K L hK hLK hL hconn hor
  have hPball : IsPLBall 2 P := by simpa using hP.isPLBall ⟨a, ha⟩
  obtain ⟨g, hg, hends, hga⟩ := hφ.exists_endMap_id_preserving_axis_of_isOrientable
    hP hPball (derivedNeighborhood K L) (hK.derivedNeighborhood L) horN ha hclosed
  exact ⟨g, hg, hends, hga.trans haxis⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedCircleNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylinderSpine.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.isSpine_of_eq_ends
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    IsSpine S (f '' ({a} ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨r, hr⟩ := hP
  have hcell := hr.isTopologicalCellWithInterior
  rw [hr.image_stdSimplexBoundary_eq_frontier, self_sdiff_frontier] at hcell
  obtain ⟨d, hd⟩ := hcell
  rw [hd] at ha
  obtain ⟨b, ⟨u, hu, hdu⟩, hba⟩ := ha
  have hdua : (d u : EuclideanSpace ℝ (Fin 2)) = a :=
    (congrArg Subtype.val hdu).trans hba
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends
    (show IsPLBall 2 P from ⟨r, hr⟩).isPolyhedron.isCompact hends
  let T := (d.prodCongr planarCircleParam.symm).trans e.symm
  have huinterior : (u : EuclideanSpace ℝ (Fin 2)) ∈
      interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_zero_iff.mpr hu
  refine ⟨T, u, huinterior, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hxa : x = a := hx
    subst x
    let q := (u, planarCircleParam (t : loopCircle))
    refine ⟨T q, ⟨q, rfl, rfl⟩, ?_⟩
    change (e.symm (d u, planarCircleParam.symm (planarCircleParam (t : loopCircle))) :
      EuclideanSpace ℝ (Fin 3)) = f (a, t)
    rw [Homeomorph.symm_apply_apply, he (d u) ⟨t, ht⟩, hdua]
  · rintro ⟨b, ⟨q, hq, rfl⟩, rfl⟩
    have hqu : q.1 = u := Subtype.ext hq
    obtain ⟨t, ht, htc⟩ := exists_lift_mem_Ico (planarCircleParam.symm q.2)
    refine ⟨(a, t), ⟨rfl, ht.1, ht.2.le⟩, ?_⟩
    change f (a, t) = (e.symm (d q.1, planarCircleParam.symm q.2) :
      EuclideanSpace ℝ (Fin 3))
    rw [hqu, ← htc, he (d u) ⟨t, ht.1, ht.2.le⟩, hdua]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylinderSpine.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedCircleTorus.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable local instance markedCircleTorusDecidableEq :
    DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _

open Classical in
theorem isSpine_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    (hor : IsOrientable 3 K) : IsSpine (derivedNeighborhood K L).space L.space := by
  obtain ⟨T, hT, hTcard, h0T⟩ := exists_affineIndependent_openSimplex_superset 2
    (by simp) (isCompact_singleton.isBounded :
      Bornology.IsBounded ({0} : Set (EuclideanSpace ℝ (Fin 2))))
  have hP := isHPolytope_convexHull_of_affineIndependent T hT
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (T : Set _)) := by
    rw [interior_convexHull_eq_openSimplex hT (by simpa using hTcard)]
    exact h0T (mem_singleton _)
  obtain ⟨φ, hφ, hends, haxis⟩ :=
    exists_cylindricalDiagram_derivedNeighborhood_circle_eq_ends_marked K L hK hLK hL
      hconn hinterior hor hP h0
  rw [← haxis]
  exact hφ.isSpine_of_eq_ends (by simpa using hP.isPLBall ⟨0, h0⟩) hends h0

open Classical in
theorem IsPLSphere.exists_solid_torus_neighborhood_with_spine_subset_of_isOpen
    {J O : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsPLSphere 1 J)
    (hO : IsOpen O) (hJO : J ⊆ O) :
    ∃ N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      N.space ⊆ O ∧ J ⊆ interior N.space ∧ IsSpine N.space J := by
  obtain ⟨L, hLfin, hLsp⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hT, hTcard, hJT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp) hJ.isPolyhedron.isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKsp : K.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKsp.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hJK : J ⊆ interior K.space := by
    rw [hKsp, interior_convexHull_eq_openSimplex hT (by simpa using hTcard)]
    exact hJT
  have hLK : L.space ⊆ K.space := hLsp.subset.trans (hJK.trans interior_subset)
  obtain ⟨R, hRfin, hRsp, -, hRL⟩ := exists_simplicialComplex_space_union K L
  let _ : Finite R.faces := hRfin.to_subtype
  have hRspace : R.space = K.space := hRsp.trans (union_eq_self_of_subset_right hLK)
  have hRball : IsPLBall 3 R.space := hRspace.symm ▸ hKball
  let C := restrict R L.space
  let _ : Finite C.faces := (restrict_faces_finite R L.space).to_subtype
  have hCsp : C.space = J := hRL.space_eq.trans hLsp
  have hC : IsPLSphere 1 C.space := hCsp.symm ▸ hJ
  have hCR := restrict_faces_subset R L.space
  obtain ⟨R', hR', hR'fin, hCR', hsmall⟩ :=
    exists_isSubdivision_regularNeighborhoodIn_subset_of_isOpen R C hCR hO
      (hCsp.subset.trans hJO)
  let _ : Finite R'.faces := hR'fin.to_subtype
  have hR'ball : IsPLBall 3 R'.space := hR'.space_eq.symm ▸ hRball
  have hman := hR'ball.isCombinatorialManifoldWithBoundary
  have hCint : C.space ⊆ interior R'.space := by
    rw [hCsp, hR'.space_eq, hRspace]
    exact hJK
  have hinterior : ∀ s ∈ C.faces, s ∉ (boundaryComplex 3 R').faces := by
    intro s hs
    apply hman.notMem_boundaryComplex_faces_of_forall_mem_interior (by simp) (hCR' hs)
    intro v hv
    exact hCint (C.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
  refine ⟨derivedNeighborhood R' C, derivedNeighborhood_faces_finite R' C,
    hman.derivedNeighborhood C, ?_, ?_, ?_⟩
  · apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst x hx
    exact hsmall ((regularNeighborhoodIn R' C.space).convexHull_subset_space
      ⟨ht, t, ht, Finset.Subset.refl t, s.centroid ℝ id, hst,
        C.convexHull_subset_space hs (s.centroid_mem_convexHull
          (C.nonempty_of_mem_faces hs))⟩ hx)
  · intro x hx
    have hRx : R'.space ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hCint (hCsp.symm ▸ hx))
    have hNx := derivedNeighborhood_mem_nhdsWithin hCR' (hCsp.symm ▸ hx)
    rw [nhdsWithin_eq_nhds.mpr hRx] at hNx
    exact mem_interior_iff_mem_nhds.mpr hNx
  · rw [← hCsp]
    exact isSpine_derivedNeighborhood_circle R' C hman hCR' hC.isCombinatorialManifold
      hC.isConnected hinterior (isOrientable_of_isPLBall hR'ball)

theorem IsPLSphere.exists_solid_torus_neighborhood_with_spine
    {J : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsPLSphere 1 J) :
    ∃ N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      J ⊆ interior N.space ∧ IsSpine N.space J := by
  obtain ⟨N, hfin, hN, -, hJint, hspine⟩ :=
    hJ.exists_solid_torus_neighborhood_with_spine_subset_of_isOpen isOpen_univ (subset_univ _)
  exact ⟨N, hfin, hN, hJint, hspine⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedCircleTorus.lean ======
