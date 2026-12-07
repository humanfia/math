-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SeparatingSurfacePairSplit.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceWindow.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceTraceLocality.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceNullRank.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceReplacement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceSplit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceSplit
import Submission.DG.Topology.PiecewiseLinear.SurfacePairCapping
import Submission.DG.Topology.PiecewiseLinear.SurfaceTraceMonotonicity
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceState
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceLocality
import Submission.DG.Topology.PiecewiseLinear.TubePairInterior

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SeparatingSurfacePairSplit.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_separating_surface_pair_split [d : DecidableEq E3]
    (X₀ X₁ : Geometry.SimplicialComplex ℝ E3) [Finite X₀.faces] [Finite X₁.faces]
    (hX₀ : IsCombinatorialManifoldWithBoundary 2 X₀) (hX₀o : IsOrientable 2 X₀)
    (hX₁ : IsCombinatorialManifoldWithBoundary 2 X₁) (hX₁o : IsOrientable 2 X₁)
    {I H K R T O F : Set E3} (htrace₀ : HasFiniteCollaredTrace X₀.space T)
    (htrace₁ : HasFiniteCollaredTrace X₁.space T) (hdis : Disjoint X₀.space X₁.space)
    (hT : IsPLTorus T) (h303 : Moise303) (hI : IsOpen I) (hIc : IsConnected I)
    (hHI : H ⊆ I) (hKI : K ⊆ I) (hHK : Disjoint H K)
    (hH : IsClosed (((↑) : I → E3) ⁻¹' H)) (hK : IsClosed (((↑) : I → E3) ⁻¹' K))
    (hCI : R ∪ (T ∪ (X₀.space ∪ X₁.space)) ⊆ I)
    (hC : IsSeparatorIn I (R ∪ (T ∪ (X₀.space ∪ X₁.space))) H K)
    (hO : IsOpen O) (hTO : T ⊆ O) (hOI : O ⊆ I) (hOHK : Disjoint O (H ∪ K))
    (hRO : Disjoint R O) (hFO : Disjoint F O)
    (hboundary₀ : (boundaryComplex 2 X₀).space ∩ O ⊆ T)
    (hboundary₁ : (boundaryComplex 2 X₁).space ∩ O ⊆ T)
    (hnull : ∃ G ∈ traceCircles (X₀.space ∪ X₁.space) T, boundsDiskIn G T) :
    ∃ (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3)
      (hQ₀fin : Q₀.faces.Finite) (hQ₁fin : Q₁.faces.Finite) (G : Set E3),
      letI := hQ₀fin.to_subtype
      letI := hQ₁fin.to_subtype
      G ∈ traceCircles (X₀.space ∪ X₁.space) T ∧
      IsCombinatorialManifoldWithBoundary 2 Q₀ ∧ IsOrientable 2 Q₀ ∧
      IsCombinatorialManifoldWithBoundary 2 Q₁ ∧ IsOrientable 2 Q₁ ∧
      HasFiniteCollaredTrace Q₀.space T ∧ HasFiniteCollaredTrace Q₁.space T ∧
      Disjoint Q₀.space Q₁.space ∧ IsSeparatorIn I (R ∪ (T ∪ (Q₀.space ∪ Q₁.space))) H K ∧
      R ∪ (T ∪ (Q₀.space ∪ Q₁.space)) ⊆ I ∧
      IsProtectedReplacement (R ∪ (T ∪ (X₀.space ∪ X₁.space)))
        (R ∪ (T ∪ (Q₀.space ∪ Q₁.space))) F O ∧
      Q₀.space \ O = X₀.space \ O ∧ Q₁.space \ O = X₁.space \ O ∧
      traceCircles Q₀.space T ⊆ traceCircles X₀.space T ∧
      traceCircles Q₁.space T ⊆ traceCircles X₁.space T ∧
      Q₀.space ∩ T = (X₀.space ∩ T) \ G ∧ Q₁.space ∩ T = (X₁.space ∩ T) \ G ∧
      (boundaryComplex 2 Q₀).space = (boundaryComplex 2 X₀).space \ G ∧
      (boundaryComplex 2 Q₁).space = (boundaryComplex 2 X₁).space \ G ∧
      nullTraceCount (Q₀.space ∪ Q₁.space) T < nullTraceCount (X₀.space ∪ X₁.space) T ∧
      eulerChar Q₀ + eulerChar Q₁ = eulerChar X₀ + eulerChar X₁ + 1 ∧
      ∃ (Δ : Set E3) (r : (Fin 3 → ℝ) → E3) (f : E3 → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ r '' stdSimplexBoundary 2 = G ∧ Δ ⊆ T ∧
        (X₀.space ∪ X₁.space) ∩ Δ = G ∧
        EqOn f id ((boundaryComplex 2 X₀).space \ G) ∧
        EqOn f id ((boundaryComplex 2 X₁).space \ G) ∧
        ((G ∈ traceCircles X₀.space T ∧ IsPLHomeomorphOn f (X₀.space ∪ Δ) Q₀.space ∧
          IsPLHomeomorphOn f X₁.space Q₁.space ∧
          eulerChar Q₀ = eulerChar X₀ + 1 ∧ eulerChar Q₁ = eulerChar X₁) ∨
          (G ∈ traceCircles X₁.space T ∧ IsPLHomeomorphOn f X₀.space Q₀.space ∧
            IsPLHomeomorphOn f (X₁.space ∪ Δ) Q₁.space ∧
            eulerChar Q₀ = eulerChar X₀ ∧ eulerChar Q₁ = eulerChar X₁ + 1)) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hwhole := htrace₀.union_of_disjoint htrace₁ hdis
  obtain ⟨L', hstate, hsep, hsubI, hprot, hout, -, hcount,
      Δ, r, f, hr, hΔT, hmeet, hG, hf, hfix, hnewTrace⟩ :=
    hwhole.exists_split_reducing_nullTraceCount_with_cap hT h303 hI hIc hHI hKI hHK hH hK
      hCI hC hO hTO hOI hOHK hRO hFO hnull
  obtain ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, hQ₀, hQ₀o, hQ₁, hQ₁o, hstate₀, hstate₁,
      hQdis, hcover, hout₀, hout₁, hmeet₀, hmeet₁, hQ₀b, hQ₁b, hcaps⟩ :=
    exists_orientable_surface_pair_of_trace_cap X₀ X₁ hX₀ hX₀o hX₁ hX₁o htrace₀ htrace₁ hdis
      hr hG hmeet (hΔT.trans hTO) hf hout hfix hstate hnewTrace hboundary₀ hboundary₁
  let _ : Finite Q₀.faces := hQ₀fin.to_subtype
  let _ : Finite Q₁.faces := hQ₁fin.to_subtype
  have hfixed (V : Set E3) (hVL : V ⊆ X₀.space ∪ X₁.space) (hVT : V ∩ O ⊆ T) :
      EqOn f id (V \ r '' stdSimplexBoundary 2) := by
    apply hfix.mono
    intro x hx
    by_cases hxO : x ∈ O
    · exact Or.inr ⟨⟨hVL hx.1, hVT ⟨hx.1, hxO⟩⟩, hx.2⟩
    · exact Or.inl ⟨hVL hx.1, hxO⟩
  have hχ : eulerChar Q₀ + eulerChar Q₁ = eulerChar X₀ + eulerChar X₁ + 1 := by
    rcases hcaps with ⟨-, -, -, hχ₀, hχ₁⟩ | ⟨-, -, -, hχ₀, hχ₁⟩ <;> omega
  exact ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, r '' stdSimplexBoundary 2, hG,
    hQ₀, hQ₀o, hQ₁, hQ₁o, hstate₀, hstate₁, hQdis, hcover ▸ hsep, hcover ▸ hsubI,
    hcover ▸ hprot, hout₀, hout₁,
    traceCircles_subset_of_inter_subset htrace₀.traceCover (hmeet₀.subset.trans sdiff_subset),
    traceCircles_subset_of_inter_subset htrace₁.traceCover (hmeet₁.subset.trans sdiff_subset),
    hmeet₀, hmeet₁, hQ₀b, hQ₁b, hcover ▸ hcount, hχ, Δ, r, f, hr, rfl, hΔT, hmeet,
    hfixed _ ((boundaryComplex_space_subset 2 X₀).trans subset_union_left) hboundary₀,
    hfixed _ ((boundaryComplex_space_subset 2 X₁).trans subset_union_right) hboundary₁, hcaps⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SeparatingSurfacePairSplit.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceWindow.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def towerRemainder (T L : ℤ → Set E3) (P' : E3) (i : ℤ) : Set E3 :=
  {P'} ∪ ((⋃ j, ⋃ (_ : j ≠ i), T (2 * j)) ∪ (⋃ j, ⋃ (_ : j ≠ i - 1 ∧ j ≠ i), L j))

def replaceAdjacentSurfaces (X : ℤ → Geometry.SimplicialComplex ℝ E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) : ℤ → Geometry.SimplicialComplex ℝ E3 :=
  Function.update (Function.update X (i - 1) Q₀) i Q₁

@[simp]
theorem replaceAdjacentSurfaces_left (X : ℤ → Geometry.SimplicialComplex ℝ E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) :
    replaceAdjacentSurfaces X i Q₀ Q₁ (i - 1) = Q₀ := by
  simp [replaceAdjacentSurfaces, show i - 1 ≠ i by omega]

@[simp]
theorem replaceAdjacentSurfaces_right (X : ℤ → Geometry.SimplicialComplex ℝ E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) : replaceAdjacentSurfaces X i Q₀ Q₁ i = Q₁ := by
  simp [replaceAdjacentSurfaces]

theorem replaceAdjacentSurfaces_of_ne (X : ℤ → Geometry.SimplicialComplex ℝ E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) {j : ℤ} (hj₀ : j ≠ i - 1) (hj₁ : j ≠ i) :
    replaceAdjacentSurfaces X i Q₀ Q₁ j = X j := by
  simp [replaceAdjacentSurfaces, hj₀, hj₁]

theorem towerSurface_eq_remainder (T L : ℤ → Set E3) (P' : E3) (i : ℤ) :
    towerSurface T L P' = towerRemainder T L P' i ∪ (T (2 * i) ∪ (L (i - 1) ∪ L i)) := by
  ext x
  constructor
  · rintro (hx | hxP)
    · obtain ⟨j, hxT | hxL⟩ := mem_iUnion.mp hx
      · by_cases hji : j = i
        · exact Or.inr (Or.inl (hji ▸ hxT))
        · exact Or.inl (Or.inr (Or.inl (mem_iUnion₂.mpr ⟨j, hji, hxT⟩)))
      · by_cases hj₀ : j = i - 1
        · exact Or.inr (Or.inr (Or.inl (hj₀ ▸ hxL)))
        · by_cases hj₁ : j = i
          · exact Or.inr (Or.inr (Or.inr (hj₁ ▸ hxL)))
          · exact Or.inl (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j, ⟨hj₀, hj₁⟩, hxL⟩)))
    · exact Or.inl (Or.inl hxP)
  · rintro ((hxP | hxT | hxL) | hxT | hxL₀ | hxL₁)
    · exact Or.inr hxP
    · obtain ⟨j, -, hxT⟩ := mem_iUnion₂.mp hxT
      exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl hxT⟩)
    · obtain ⟨j, -, hxL⟩ := mem_iUnion₂.mp hxL
      exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr hxL⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inl hxT⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i - 1, Or.inr hxL₀⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr hxL₁⟩)

theorem towerRemainder_replaceAdjacentSurfaces
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (T : ℤ → Set E3) (P' : E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) :
    towerRemainder T (fun j => (replaceAdjacentSurfaces X i Q₀ Q₁ j).space) P' i =
      towerRemainder T (fun j => (X j).space) P' i := by
  have hodd : (⋃ j, ⋃ (_ : j ≠ i - 1 ∧ j ≠ i),
      (replaceAdjacentSurfaces X i Q₀ Q₁ j).space) =
      ⋃ j, ⋃ (_ : j ≠ i - 1 ∧ j ≠ i), (X j).space := by
    apply iUnion_congr
    intro j
    apply iUnion_congr
    intro hj
    rw [replaceAdjacentSurfaces_of_ne X i Q₀ Q₁ hj.1 hj.2]
  simp only [towerRemainder, hodd]

theorem towerSurface_replaceAdjacentSurfaces
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (T : ℤ → Set E3) (P' : E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) :
    towerSurface T (fun j => (replaceAdjacentSurfaces X i Q₀ Q₁ j).space) P' =
      towerRemainder T (fun j => (X j).space) P' i ∪ (T (2 * i) ∪ (Q₀.space ∪ Q₁.space)) := by
  rw [towerSurface_eq_remainder T _ P' i, towerRemainder_replaceAdjacentSurfaces,
    replaceAdjacentSurfaces_left, replaceAdjacentSurfaces_right]

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.remainder_disjoint_interior_outer [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (h : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    Disjoint (towerRemainder T'' (fun j => (X j).space) P' i) (interior (φ '' S (2 * i))) := by
  apply disjoint_left.mpr
  rintro x (hxP | hxEven | hxOdd) hxO
  · exact htw.center_notMem_interior_outer _ (hxP ▸ hxO)
  · obtain ⟨j, hji, hxT⟩ := mem_iUnion₂.mp hxEven
    exact disjoint_left.mp (htw.apart (2 * j) (2 * i) (by rw [le_abs]; omega))
      (htw.boundary_subset_outer _ hxT) (interior_subset hxO)
  · obtain ⟨j, ⟨hj₀, hj₁⟩, hxj⟩ := mem_iUnion₂.mp hxOdd
    rcases h.carrier j hxj with (hxLo | hxMid) | hxHi
    · exact disjoint_left.mp (htw.apart (2 * j) (2 * i) (by rw [le_abs]; omega))
        hxLo (interior_subset hxO)
    · exact disjoint_left.mp (htw.apart (2 * j + 1) (2 * i) (by rw [le_abs]; omega))
        hxMid (interior_subset hxO)
    · exact disjoint_left.mp (htw.apart (2 * (j + 1)) (2 * i) (by rw [le_abs]; omega))
        hxHi (interior_subset hxO)

theorem IsCanonicalSurface.boundary_inter_interior_outer_subset [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (h : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (j i : ℤ) :
    (boundaryComplex 2 (X j)).space ∩ interior (φ '' S (2 * i)) ⊆ T'' (2 * i) := by
  have heven (k : ℤ) {x : E3} (hxT : x ∈ T'' (2 * k))
      (hxO : x ∈ interior (φ '' S (2 * i))) : x ∈ T'' (2 * i) := by
    by_cases hki : k = i
    · exact hki ▸ hxT
    · exact (disjoint_left.mp (htw.apart (2 * k) (2 * i) (by rw [le_abs]; omega))
        (htw.boundary_subset_outer _ hxT) (interior_subset hxO)).elim
  rintro x ⟨hxB, hxO⟩
  rw [h.boundary j] at hxB
  rcases hxB.2 with hxT | hxT
  · exact heven j hxT hxO
  · exact heven (j + 1) hxT hxO

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceWindow.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceTraceLocality.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.boundary_subset_interior_outer
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    T'' i ⊆ interior (φ '' S i) := by
  have hinner : S'' i ⊆ interior (φ '' S i) := by
    simpa using (htw.config i).innerSubset 0
  exact (htw.boundary_subset_solid i).trans hinner

theorem IsCanonicalTower.inter_even_of_sdiff_eq
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {L L' : Set E3} {i k : ℤ} (hki : k ≠ i)
    (heq : L' \ interior (φ '' S (2 * i)) = L \ interior (φ '' S (2 * i))) :
    L' ∩ T'' (2 * k) = L ∩ T'' (2 * k) := by
  have hdis : Disjoint (T'' (2 * k)) (interior (φ '' S (2 * i))) :=
    (htw.apart (2 * k) (2 * i) (by rw [le_abs]; omega)).mono
      (htw.boundary_subset_outer _) interior_subset
  ext x
  exact ⟨fun hx => ⟨(heq.subset ⟨hx.1, disjoint_left.mp hdis hx.2⟩).1, hx.2⟩,
    fun hx => ⟨(heq.symm.subset ⟨hx.1, disjoint_left.mp hdis hx.2⟩).1, hx.2⟩⟩

theorem IsCanonicalTower.hasFiniteCollaredTrace_of_sdiff_eq
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {L L' : Set E3} {i k : ℤ} (hki : k ≠ i) (htrace : HasFiniteCollaredTrace L (T'' (2 * k)))
    (hL' : IsPolyhedron L')
    (heq : L' \ interior (φ '' S (2 * i)) = L \ interior (φ '' S (2 * i))) :
    HasFiniteCollaredTrace L' (T'' (2 * k)) := by
  have hdis : Disjoint (interior (φ '' S (2 * k))) (interior (φ '' S (2 * i))) :=
    (htw.apart (2 * k) (2 * i) (by rw [le_abs]; omega)).mono
      interior_subset interior_subset
  apply htrace.of_locally_eq hL' isOpen_interior (htw.boundary_subset_interior_outer _)
  ext x
  exact ⟨fun hx => ⟨(heq.subset ⟨hx.1, disjoint_left.mp hdis hx.2⟩).1, hx.2⟩,
    fun hx => ⟨(heq.symm.subset ⟨hx.1, disjoint_left.mp hdis hx.2⟩).1, hx.2⟩⟩

theorem IsCanonicalTower.inter_even_eq_sdiff_of_local_replacement
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {L L' G : Set E3} {i : ℤ} (hG : G ⊆ T'' (2 * i))
    (hout : L' \ interior (φ '' S (2 * i)) = L \ interior (φ '' S (2 * i)))
    (hcur : L' ∩ T'' (2 * i) = (L ∩ T'' (2 * i)) \ G) (k : ℤ) :
    L' ∩ T'' (2 * k) = (L ∩ T'' (2 * k)) \ G := by
  by_cases hki : k = i
  · exact hki ▸ hcur
  · rw [htw.inter_even_of_sdiff_eq hki hout]
    have hdis : Disjoint (T'' (2 * k)) G :=
      (htw.apart (2 * k) (2 * i) (by rw [le_abs]; omega)).mono
        (htw.boundary_subset_outer _) (hG.trans (htw.boundary_subset_outer _))
    exact Set.ext fun x => ⟨fun hx => ⟨hx, disjoint_left.mp hdis hx.2⟩, fun hx => hx.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceTraceLocality.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceNullRank.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCanonicalSurface.windowNullRank_pos_iff [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3} (h : IsCanonicalSurface X S' T I P' a b) (window : Finset ℤ) :
    0 < windowNullRank X T window ↔
      ∃ i ∈ window, ∃ G ∈ traceCircles ((X (i - 1)).space ∪ (X i).space) (T (2 * i)),
        boundsDiskIn G (T (2 * i)) := by
  classical
  simp only [Nat.pos_iff_ne_zero, ne_eq, h.windowNullRank_eq_zero_iff window,
    not_forall, not_not, exists_prop]

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.windowNullRank_lt_of_local_replacement
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ} {window : Finset ℤ}
    (hi : i ∈ window)
    (hout : ∀ j, (Y j).space \ interior (φ '' S (2 * i)) =
      (X j).space \ interior (φ '' S (2 * i)))
    (hlt : nullTraceCount ((Y (i - 1)).space ∪ (Y i).space) (T'' (2 * i)) <
      nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i))) :
    windowNullRank Y T'' window < windowNullRank X T'' window := by
  have hother (k : ℤ) (hki : k ≠ i) :
      nullTraceCount ((Y (k - 1)).space ∪ (Y k).space) (T'' (2 * k)) =
        nullTraceCount ((X (k - 1)).space ∪ (X k).space) (T'' (2 * k)) := by
    apply nullTraceCount_eq_of_inter_eq
    apply htw.inter_even_of_sdiff_eq hki
    rw [union_sdiff_distrib, union_sdiff_distrib, hout (k - 1), hout k]
  unfold windowNullRank
  apply Finset.sum_lt_sum ?_ ⟨i, hi, hlt⟩
  intro k _
  by_cases hki : k = i
  · exact hki ▸ hlt.le
  · exact (hother k hki).le

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceNullRank.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceReplacement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem forall_replaceAdjacentSurfaces
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3)
    {p : ℤ → Geometry.SimplicialComplex ℝ E3 → Prop}
    (h₀ : p (i - 1) Q₀) (h₁ : p i Q₁)
    (hrest : ∀ j, j ≠ i - 1 → j ≠ i → p j (X j)) :
    ∀ j, p j (replaceAdjacentSurfaces X i Q₀ Q₁ j) := by
  intro j
  by_cases hj₀ : j = i - 1
  · subst j
    simpa only [replaceAdjacentSurfaces_left] using h₀
  · by_cases hj₁ : j = i
    · subst j
      simpa only [replaceAdjacentSurfaces_right] using h₁
    · simpa only [replaceAdjacentSurfaces_of_ne X i Q₀ Q₁ hj₀ hj₁] using hrest j hj₀ hj₁

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.of_adjacent_replacement [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (h : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ)
    (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3) [Finite Q₀.faces] [Finite Q₁.faces]
    (hQ₀ : IsCombinatorialManifoldWithBoundary 2 Q₀) (hQ₀o : IsOrientable 2 Q₀)
    (hQ₁ : IsCombinatorialManifoldWithBoundary 2 Q₁) (hQ₁o : IsOrientable 2 Q₁)
    (htrace₀ : HasFiniteCollaredTrace Q₀.space (T'' (2 * i)))
    (htrace₁ : HasFiniteCollaredTrace Q₁.space (T'' (2 * i)))
    (hdis : Disjoint Q₀.space Q₁.space) {G : Set E3} (hG : G ⊆ T'' (2 * i))
    (hout₀ : Q₀.space \ interior (φ '' S (2 * i)) =
      (X (i - 1)).space \ interior (φ '' S (2 * i)))
    (hout₁ : Q₁.space \ interior (φ '' S (2 * i)) =
      (X i).space \ interior (φ '' S (2 * i)))
    (hmeet₀ : Q₀.space ∩ T'' (2 * i) = ((X (i - 1)).space ∩ T'' (2 * i)) \ G)
    (hmeet₁ : Q₁.space ∩ T'' (2 * i) = ((X i).space ∩ T'' (2 * i)) \ G)
    (hb₀ : (boundaryComplex 2 Q₀).space = (boundaryComplex 2 (X (i - 1))).space \ G)
    (hb₁ : (boundaryComplex 2 Q₁).space = (boundaryComplex 2 (X i)).space \ G)
    (hCI : towerRemainder T'' (fun j => (X j).space) P' i ∪
      (T'' (2 * i) ∪ (Q₀.space ∪ Q₁.space)) ⊆ I)
    (hsep : IsSeparatorIn I (towerRemainder T'' (fun j => (X j).space) P' i ∪
      (T'' (2 * i) ∪ (Q₀.space ∪ Q₁.space))) {a} {b}) :
    IsCanonicalSurface (replaceAdjacentSurfaces X i Q₀ Q₁)
      (fun j => φ '' S j) T'' I P' a b := by
  classical
  let Y := replaceAdjacentSurfaces X i Q₀ Q₁
  have hbasic : ∀ j, ∃ hf : (Y j).faces.Finite,
      IsCombinatorialManifoldWithBoundary 2 (Y j) ∧
        letI := hf.to_subtype; IsOrientable 2 (Y j) :=
    forall_replaceAdjacentSurfaces X i Q₀ Q₁
      (p := fun _ Q => ∃ hf : Q.faces.Finite,
        IsCombinatorialManifoldWithBoundary 2 Q ∧ letI := hf.to_subtype; IsOrientable 2 Q)
      ⟨Set.toFinite _, hQ₀, hQ₀o⟩
      ⟨Set.toFinite _, hQ₁, hQ₁o⟩
      (fun j _ _ => ⟨h.finiteFaces j, h.manifold j, h.orientable j⟩)
  have hpoly (j : ℤ) : IsPolyhedron (Y j).space := by
    let _ : Finite (Y j).faces := (hbasic j).choose.to_subtype
    exact isPolyhedron_space (Y j)
  have hout : ∀ j, (Y j).space \ interior (φ '' S (2 * i)) =
      (X j).space \ interior (φ '' S (2 * i)) :=
    forall_replaceAdjacentSurfaces X i Q₀ Q₁
      (p := fun j Q => Q.space \ interior (φ '' S (2 * i)) =
        (X j).space \ interior (φ '' S (2 * i))) hout₀ hout₁ (fun _ _ _ => rfl)
  have hactive {j : ℤ} {x : E3} (hx : x ∈ (Y j).space)
      (hxO : x ∈ interior (φ '' S (2 * i))) : j = i - 1 ∨ j = i := by
    by_contra! hj
    have hxX : x ∈ (X j).space := by
      simpa only [Y, replaceAdjacentSurfaces_of_ne X i Q₀ Q₁ hj.1 hj.2] using hx
    exact disjoint_left.mp (h.remainder_disjoint_interior_outer htw i)
      (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hxX⟩))) hxO
  have htraces (j k : ℤ) (hk : HasFiniteCollaredTrace (X j).space (T'' (2 * k))) :
      HasFiniteCollaredTrace (Y j).space (T'' (2 * k)) := by
    by_cases hki : k = i
    · subst k
      by_cases hj₀ : j = i - 1
      · subst j
        simpa only [Y, replaceAdjacentSurfaces_left] using htrace₀
      · by_cases hj₁ : j = i
        · subst j
          simpa only [Y, replaceAdjacentSurfaces_right] using htrace₁
        · simpa only [Y, replaceAdjacentSurfaces_of_ne X i Q₀ Q₁ hj₀ hj₁] using hk
    · exact htw.hasFiniteCollaredTrace_of_sdiff_eq hki hk (hpoly j) (hout j)
  have hmeets : ∀ j k, (Y j).space ∩ T'' (2 * k) ⊆ (X j).space ∩ T'' (2 * k) :=
    forall_replaceAdjacentSurfaces X i Q₀ Q₁
      (p := fun j Q => ∀ k, Q.space ∩ T'' (2 * k) ⊆ (X j).space ∩ T'' (2 * k))
      (fun k => (htw.inter_even_eq_sdiff_of_local_replacement hG hout₀ hmeet₀ k).subset.trans
        sdiff_subset)
      (fun k => (htw.inter_even_eq_sdiff_of_local_replacement hG hout₁ hmeet₁ k).subset.trans
        sdiff_subset) (fun _ _ _ _ => Subset.rfl)
  have hboundary (j : ℤ) (Q : Geometry.SimplicialComplex ℝ E3)
      (hQo : Q.space \ interior (φ '' S (2 * i)) =
        (X j).space \ interior (φ '' S (2 * i)))
      (hQm : Q.space ∩ T'' (2 * i) = ((X j).space ∩ T'' (2 * i)) \ G)
      (hQb : (boundaryComplex 2 Q).space = (boundaryComplex 2 (X j)).space \ G) :
      (boundaryComplex 2 Q).space = Q.space ∩ (T'' (2 * j) ∪ T'' (2 * (j + 1))) := by
    rw [hQb, h.boundary j, inter_union_distrib_left, union_sdiff_distrib,
      inter_union_distrib_left,
      htw.inter_even_eq_sdiff_of_local_replacement hG hQo hQm j,
      htw.inter_even_eq_sdiff_of_local_replacement hG hQo hQm (j + 1)]
  refine
    { finiteFaces := fun j => (hbasic j).choose
      manifold := fun j => (hbasic j).choose_spec.1
      orientable := fun j => (hbasic j).choose_spec.2
      interiorCarrier := ?_
      piecesDisjoint := ?_
      boundary := forall_replaceAdjacentSurfaces X i Q₀ Q₁
        (p := fun j Q => (boundaryComplex 2 Q).space =
          Q.space ∩ (T'' (2 * j) ∪ T'' (2 * (j + 1))))
        (hboundary (i - 1) Q₀ hout₀ hmeet₀ hb₀) (hboundary i Q₁ hout₁ hmeet₁ hb₁)
        (fun j _ _ => h.boundary j)
      lowerTrace := fun j => htraces j j (h.lowerTrace j)
      upperTrace := fun j => htraces j (j + 1) (h.upperTrace j)
      lowerOrigin := fun j =>
        (traceCircles_subset_of_inter_subset (h.lowerTrace j).traceCover (hmeets j j)).trans
          (h.lowerOrigin j)
      upperOrigin := fun j =>
        (traceCircles_subset_of_inter_subset (h.upperTrace j).traceCover (hmeets j (j + 1))).trans
          (h.upperOrigin j)
      centerNotMem := ?_
      subsetInterior := ?_
      separator := ?_ }
  · intro j x hx
    by_cases hxO : x ∈ interior (φ '' S (2 * i))
    · rcases hactive hx hxO with rfl | rfl
      · apply interior_mono (fun _ hx => Or.inr hx)
        simpa only [sub_add_cancel] using hxO
      · exact interior_mono (fun _ hx => Or.inl (Or.inl hx)) hxO
    · exact h.interiorCarrier j ((hout j).subset ⟨hx, hxO⟩).1
  · intro j k hjk
    apply disjoint_left.mpr
    intro x hxj hxk
    by_cases hxO : x ∈ interior (φ '' S (2 * i))
    · rcases hactive hxj hxO with rfl | rfl <;> rcases hactive hxk hxO with rfl | rfl
      · exact hjk rfl
      · exact disjoint_left.mp hdis (by simpa only [Y, replaceAdjacentSurfaces_left] using hxj)
          (by simpa only [Y, replaceAdjacentSurfaces_right] using hxk)
      · exact disjoint_left.mp hdis (by simpa only [Y, replaceAdjacentSurfaces_left] using hxk)
          (by simpa only [Y, replaceAdjacentSurfaces_right] using hxj)
      · exact hjk rfl
    · exact disjoint_left.mp (h.piecesDisjoint hjk) ((hout j).subset ⟨hxj, hxO⟩).1
        ((hout k).subset ⟨hxk, hxO⟩).1
  · intro j hx
    exact h.centerNotMem j ((hout j).subset ⟨hx, htw.center_notMem_interior_outer _⟩).1
  · simpa only [towerSurface_replaceAdjacentSurfaces] using hCI
  · simpa only [towerSurface_replaceAdjacentSurfaces] using hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceSplit.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsCircleCapping (L L' T B : Set E3) : Prop :=
  ∃ (Δ : Set E3) (r : (Fin 3 → ℝ) → E3) (f : E3 → E3),
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T ∧
    L ∩ Δ = r '' stdSimplexBoundary 2 ∧ r '' stdSimplexBoundary 2 ∈ traceCircles L T ∧
    HasPLCircleCollar L (r '' stdSimplexBoundary 2) ∧ IsPLHomeomorphOn f (L ∪ Δ) L' ∧
    EqOn f id (B \ r '' stdSimplexBoundary 2)

structure IsCanonicalNullSplit (S' T : ℤ → Set E3) (i : ℤ)
    (X Y : ℤ → Geometry.SimplicialComplex ℝ E3) : Prop where
  unchanged : ∀ j, j ≠ i - 1 → j ≠ i → Y j = X j
  outside : ∀ j, (Y j).space \ interior (S' (2 * i)) =
    (X j).space \ interior (S' (2 * i))
  countLt : nullTraceCount ((Y (i - 1)).space ∪ (Y i).space) (T (2 * i)) <
    nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T (2 * i))
  capping :
    (IsCircleCapping (X (i - 1)).space (Y (i - 1)).space (T (2 * i))
        ((X (i - 1)).space ∩ (T (2 * (i - 1)) ∪ T (2 * i))) ∧
      ∃ f : E3 → E3, IsPLHomeomorphOn f (X i).space (Y i).space ∧
        EqOn f id ((X i).space ∩ (T (2 * i) ∪ T (2 * (i + 1))))) ∨
    ((∃ f : E3 → E3, IsPLHomeomorphOn f (X (i - 1)).space (Y (i - 1)).space ∧
        EqOn f id ((X (i - 1)).space ∩ (T (2 * (i - 1)) ∪ T (2 * i)))) ∧
      IsCircleCapping (X i).space (Y i).space (T (2 * i))
        ((X i).space ∩ (T (2 * i) ∪ T (2 * (i + 1)))))

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

theorem IsCanonicalNullSplit.windowNullRank_lt
    {Dimg Dbdimg W I : Set E3} {P' : E3}
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {X Y : ℤ → Geometry.SimplicialComplex ℝ E3} {i : ℤ}
    (hstep : IsCanonicalNullSplit (fun j => φ '' S j) T'' i X Y)
    {window : Finset ℤ} (hi : i ∈ window) :
    windowNullRank Y T'' window < windowNullRank X T'' window :=
  htw.windowNullRank_lt_of_local_replacement hi hstep.outside hstep.countLt

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}

open Classical in
theorem IsCanonicalSurface.exists_null_seam_split [d : DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ k : ℤ, Disjoint (φ '' S k) ({h u, h v} : Set E3)) (h303 : Moise303)
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (i : ℤ) {F : Set E3} (hFO : Disjoint F (interior (φ '' S (2 * i))))
    (hnull : ∃ G ∈ traceCircles ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)),
      boundsDiskIn G (T'' (2 * i))) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalSurface Y (fun j => φ '' S j) T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) ∧
      IsCanonicalNullSplit (fun j => φ '' S j) T'' i X Y ∧
      IsProtectedReplacement (towerSurface T'' (fun j => (X j).space) P')
        (towerSurface T'' (fun j => (Y j).space) P') F (interior (φ '' S (2 * i))) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ : Finite (X (i - 1)).faces := (hX.finiteFaces (i - 1)).to_subtype
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  have hleft : HasFiniteCollaredTrace (X (i - 1)).space (T'' (2 * i)) := by
    simpa only [sub_add_cancel] using hX.upperTrace (i - 1)
  have hOHK : Disjoint (interior (φ '' S (2 * i))) (({h u} : Set E3) ∪ {h v}) := by
    apply disjoint_left.mpr
    intro x hxO hxV
    exact disjoint_left.mp (havoid (2 * i)) (interior_subset hxO)
      (by simpa only [mem_union, mem_insert_iff, mem_singleton_iff] using hxV)
  have huI : h u ∈ interior (h '' C u ∪ h '' C v) :=
    interior_mono subset_union_left (ht.mem_interior_image_dualCell hu)
  have hvI : h v ∈ interior (h '' C u ∪ h '' C v) :=
    interior_mono subset_union_right (ht.mem_interior_image_dualCell hv)
  have huv' : h u ≠ h v := fun heq => huv (ht.injOn
    (ht.dualCell_subset hu (interior_subset (ht.mem_interior_dualCell hu)))
    (ht.dualCell_subset hv (interior_subset (ht.mem_interior_dualCell hv))) heq)
  obtain ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, G, hG, hQ₀, hQ₀o, hQ₁, hQ₁o,
      htrace₀, htrace₁, hdis, hsep, hCI, hprot, hout₀, hout₁, -, -, hmeet₀, hmeet₁,
      hb₀, hb₁, hcount, -, Δ, r, f, hr, hrG, hΔT, hmeet, hfix₀, hfix₁, hcaps⟩ :=
    exists_separating_surface_pair_split (X (i - 1)) (X i)
      (hX.manifold _) (hX.orientable _) (hX.manifold _) (hX.orientable _)
      hleft (hX.lowerTrace i) (hX.piecesDisjoint (by omega))
      (htw.boundary_isPLTorus (2 * i)) h303 isOpen_interior
      (ht.isConnected_interior_image_pair hu hv huv (by
        exact (congrArg (fun d : DecidableEq E3 =>
          @insert E3 (Finset E3) (@Finset.instInsert E3 d) u {v} ∈ K.faces)
            (Subsingleton.elim _ _)).mp he))
      (singleton_subset_iff.mpr huI) (singleton_subset_iff.mpr hvI)
      (by simpa only [disjoint_singleton_left, mem_singleton_iff] using huv')
      (isClosed_singleton.preimage continuous_subtype_val)
      (isClosed_singleton.preimage continuous_subtype_val)
      (by rw [← towerSurface_eq_remainder]; exact hX.subsetInterior)
      (by rw [← towerSurface_eq_remainder]; exact hX.separator)
      isOpen_interior (htw.boundary_subset_interior_outer _)
      (interior_subset.trans (htw.subsetInterior _)) hOHK
      (hX.remainder_disjoint_interior_outer htw i) hFO
      (hX.boundary_inter_interior_outer_subset htw (i - 1) i)
      (hX.boundary_inter_interior_outer_subset htw i i) hnull
  let _ : Finite Q₀.faces := hQ₀fin.to_subtype
  let _ : Finite Q₁.faces := hQ₁fin.to_subtype
  have hboundary₀ : (boundaryComplex 2 (X (i - 1))).space =
      (X (i - 1)).space ∩ (T'' (2 * (i - 1)) ∪ T'' (2 * i)) := by
    simpa only [sub_add_cancel] using hX.boundary (i - 1)
  rw [hboundary₀] at hfix₀
  rw [hX.boundary i] at hfix₁
  let Y := replaceAdjacentSurfaces X i Q₀ Q₁
  refine ⟨Y, hX.of_adjacent_replacement htw i Q₀ Q₁ hQ₀ hQ₀o hQ₁ hQ₁o htrace₀ htrace₁
    hdis ((traceCircles_subset hG).trans inter_subset_right) hout₀ hout₁
    hmeet₀ hmeet₁ hb₀ hb₁ hCI hsep, ?_, ?_⟩
  · refine
      { unchanged := fun j hj₀ hj₁ => replaceAdjacentSurfaces_of_ne X i Q₀ Q₁ hj₀ hj₁
        outside := ?_
        countLt := by simpa only [Y, replaceAdjacentSurfaces_left,
          replaceAdjacentSurfaces_right] using hcount
        capping := ?_ }
    · intro j
      by_cases hj₀ : j = i - 1
      · subst j
        simpa only [Y, replaceAdjacentSurfaces_left] using hout₀
      · by_cases hj₁ : j = i
        · subst j
          simpa only [Y, replaceAdjacentSurfaces_right] using hout₁
        · simp only [Y, replaceAdjacentSurfaces_of_ne X i Q₀ Q₁ hj₀ hj₁]
    · rcases hcaps with ⟨hG₀, hf₀, hf₁, -, -⟩ | ⟨hG₁, hf₀, hf₁, -, -⟩
      · refine Or.inl ⟨?_, ⟨f, ?_, ?_⟩⟩
        · refine ⟨Δ, r, f, hr, hΔT, ?_, hrG.symm ▸ hG₀,
            hrG.symm ▸ hleft.circleCollar G hG₀, ?_, ?_⟩
          · rw [hrG]
            exact Subset.antisymm (fun x hx => hmeet.subset ⟨Or.inl hx.1, hx.2⟩)
              (fun x hx => ⟨(traceCircles_subset hG₀ hx).1, (hmeet.symm.subset hx).2⟩)
          · simpa only [Y, replaceAdjacentSurfaces_left] using hf₀
          · simpa only [hrG] using hfix₀
        · simpa only [Y, replaceAdjacentSurfaces_right] using hf₁
        · apply hfix₁.mono
          intro x hx
          exact ⟨hx, fun hxG => disjoint_left.mp (hX.piecesDisjoint (by omega))
            (traceCircles_subset hG₀ hxG).1 hx.1⟩
      · refine Or.inr ⟨⟨f, ?_, ?_⟩, ?_⟩
        · simpa only [Y, replaceAdjacentSurfaces_left] using hf₀
        · apply hfix₀.mono
          intro x hx
          exact ⟨hx, fun hxG => disjoint_left.mp (hX.piecesDisjoint (by omega))
            hx.1 (traceCircles_subset hG₁ hxG).1⟩
        · refine ⟨Δ, r, f, hr, hΔT, ?_, hrG.symm ▸ hG₁,
            hrG.symm ▸ (hX.lowerTrace i).circleCollar G hG₁, ?_, ?_⟩
          · rw [hrG]
            exact Subset.antisymm (fun x hx => hmeet.subset ⟨Or.inr hx.1, hx.2⟩)
              (fun x hx => ⟨(traceCircles_subset hG₁ hx).1, (hmeet.symm.subset hx).2⟩)
          · simpa only [Y, replaceAdjacentSurfaces_right] using hf₁
          · simpa only [hrG] using hfix₁
  · dsimp only [Y]
    rw [towerSurface_replaceAdjacentSurfaces,
      towerSurface_eq_remainder T'' (fun j => (X j).space) P' i]
    exact hprot

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceSplit.lean ======
