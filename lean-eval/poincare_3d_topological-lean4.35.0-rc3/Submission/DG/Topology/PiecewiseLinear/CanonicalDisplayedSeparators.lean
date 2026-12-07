-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Combinatorics/StableUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerStabilization.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerPatchedSurfaceClosed.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalEvenAnnulusReplacement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalFiniteEvenAnnuli.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalDisplayedSeparators.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceState
import Submission.DG.Topology.PiecewiseLinear.CanonicalReturningAnnulusDeletion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Combinatorics/StableUnion.lean ======
section


namespace Set

theorem exists_iUnion_inter_eq_of_eventually_eq {α ι : Type*}
    {S B : ι → Set α} {Q : ℕ → ι → Set α} {U : Set α}
    (hQ : ∀ n i, Q n i ⊆ S i)
    (hevent : ∀ i, ∃ N : ℕ, ∀ n ≥ N, Q n i = B i)
    (hfinite : {i | (S i ∩ U).Nonempty}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, (⋃ i, Q n i) ∩ U = (⋃ i, B i) ∩ U := by
  classical
  choose cutoff hcutoff using hevent
  have hB (i : ι) : B i ⊆ S i :=
    fun _ hx => hQ (cutoff i) i ((hcutoff i (cutoff i) le_rfl).symm ▸ hx)
  refine ⟨hfinite.toFinset.sup cutoff, ?_⟩
  intro n hn
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    obtain ⟨i, hix⟩ := mem_iUnion.mp hx
    have hi : i ∈ hfinite.toFinset := hfinite.mem_toFinset.mpr ⟨x, hQ n i hix, hxU⟩
    have heq := hcutoff i n ((Finset.le_sup hi).trans hn)
    exact ⟨mem_iUnion.mpr ⟨i, heq ▸ hix⟩, hxU⟩
  · rintro ⟨hx, hxU⟩
    obtain ⟨i, hix⟩ := mem_iUnion.mp hx
    have hi : i ∈ hfinite.toFinset := hfinite.mem_toFinset.mpr ⟨x, hB i hix, hxU⟩
    have heq := hcutoff i n ((Finset.le_sup hi).trans hn)
    exact ⟨mem_iUnion.mpr ⟨i, heq.symm ▸ hix⟩, hxU⟩

end Set
end
-- ====== end DifferentialGeometry/Topology/Combinatorics/StableUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerStabilization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.locally_eventually_eq_annularChain
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {E L : ℕ → ℤ → Set E3} {H B : ℤ → Set E3}
    (hE : ∀ n i, E n (2 * i) ⊆ T'' (2 * i))
    (hL : ∀ n i, L n i ⊆ (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪
      φ '' S (2 * (i + 1)))
    (hEstable : ∀ i, ∃ N : ℕ, ∀ n ≥ N, E n (2 * i) = H i)
    (hLstable : ∀ i, ∃ N : ℕ, ∀ n ≥ N, L n i = B i) :
    ∀ x ∈ I, x ≠ P' → ∃ U ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N,
      towerSurface (E n) (L n) P' ∩ U = annularChain H B P' ∩ U := by
  let R : ℤ → Set E3 := fun i =>
    (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪ φ '' S (2 * (i + 1))
  have hsupport (n : ℕ) (i : ℤ) : E n (2 * i) ∪ L n i ⊆ R i :=
    union_subset ((hE n i).trans ((htw.boundary_subset_outer _).trans
      (subset_union_left.trans subset_union_left))) (hL n i)
  have hstable (i : ℤ) : ∃ N : ℕ, ∀ n ≥ N, E n (2 * i) ∪ L n i = H i ∪ B i := by
    obtain ⟨N₀, h₀⟩ := hEstable i
    obtain ⟨N₁, h₁⟩ := hLstable i
    exact ⟨max N₀ N₁, fun n hn => by
      rw [h₀ n ((le_max_left _ _).trans hn), h₁ n ((le_max_right _ _).trans hn)]⟩
  intro x hx hxP
  obtain ⟨U, hU, hfinite⟩ := htw.locallyFinite x hx hxP
  have hfinite₀ : {i : ℤ | (φ '' S (2 * i) ∩ U).Nonempty}.Finite :=
    hfinite.preimage (f := fun i : ℤ => 2 * i) (by
      intro a _ b _ hab
      change 2 * a = 2 * b at hab
      omega)
  have hfinite₁ : {i : ℤ | (φ '' S (2 * i + 1) ∩ U).Nonempty}.Finite :=
    hfinite.preimage (f := fun i : ℤ => 2 * i + 1) (by
      intro a _ b _ hab
      change 2 * a + 1 = 2 * b + 1 at hab
      omega)
  have hfinite₂ : {i : ℤ | (φ '' S (2 * (i + 1)) ∩ U).Nonempty}.Finite :=
    hfinite.preimage (f := fun i : ℤ => 2 * (i + 1)) (by
      intro a _ b _ hab
      change 2 * (a + 1) = 2 * (b + 1) at hab
      omega)
  have hrowfinite : {i | (R i ∩ U).Nonempty}.Finite := by
    apply ((hfinite₀.union hfinite₁).union hfinite₂).subset
    rintro i ⟨y, hy, hyU⟩
    rcases hy with (hy₀ | hy₁) | hy₂
    · exact Or.inl (Or.inl ⟨y, hy₀, hyU⟩)
    · exact Or.inl (Or.inr ⟨y, hy₁, hyU⟩)
    · exact Or.inr ⟨y, hy₂, hyU⟩
  obtain ⟨N, hN⟩ := Set.exists_iUnion_inter_eq_of_eventually_eq hsupport hstable hrowfinite
  refine ⟨U, hU, N, ?_⟩
  intro n hn
  simpa only [towerSurface, annularChain, union_inter_distrib_right] using
    congrArg (fun Q : Set E3 => Q ∪ ({P'} ∩ U)) (hN n hn)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerStabilization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerPatchedSurfaceClosed.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.isClosed_towerSurface_of_even_subset
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (E L : ℤ → Set E3) (hE : ∀ i, IsClosed (E (2 * i)))
    (hET : ∀ i, E (2 * i) ⊆ T'' (2 * i)) (hL : ∀ i, IsClosed (L i))
    (hcarrier : ∀ i, L i ⊆ (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪
      φ '' S (2 * (i + 1))) :
    IsClosed (((↑) : I → E3) ⁻¹' towerSurface E L P') := by
  have hfinite {U : Set E3} (hU : {k | (φ '' S k ∩ U).Nonempty}.Finite) :
      {i | ((E (2 * i) ∪ L i) ∩ U).Nonempty}.Finite := by
    have h₀ : {i : ℤ | (φ '' S (2 * i) ∩ U).Nonempty}.Finite :=
      hU.preimage (f := fun i : ℤ => 2 * i) (by
        intro a _ b _ hab
        change 2 * a = 2 * b at hab
        omega)
    have h₁ : {i : ℤ | (φ '' S (2 * i + 1) ∩ U).Nonempty}.Finite :=
      hU.preimage (f := fun i : ℤ => 2 * i + 1) (by
        intro a _ b _ hab
        change 2 * a + 1 = 2 * b + 1 at hab
        omega)
    have h₂ : {i : ℤ | (φ '' S (2 * (i + 1)) ∩ U).Nonempty}.Finite :=
      hU.preimage (f := fun i : ℤ => 2 * (i + 1)) (by
        intro a _ b _ hab
        change 2 * (a + 1) = 2 * (b + 1) at hab
        omega)
    apply ((h₀.union h₁).union h₂).subset
    rintro i ⟨x, hx, hxU⟩
    rcases hx with hxT | hxL
    · exact Or.inl (Or.inl ⟨x, htw.boundary_subset_outer _ (hET i hxT), hxU⟩)
    · rcases hcarrier i hxL with (hxLo | hxMid) | hxHi
      · exact Or.inl (Or.inl ⟨x, hxLo, hxU⟩)
      · exact Or.inl (Or.inr ⟨x, hxMid, hxU⟩)
      · exact Or.inr ⟨x, hxHi, hxU⟩
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxP : (x : E3) ≠ P' := fun heq => hx (Or.inr heq)
  obtain ⟨U, hU, hfin⟩ := htw.locallyFinite x x.property hxP
  let F := ⋃ i ∈ {i | ((E (2 * i) ∪ L i) ∩ U).Nonempty}, E (2 * i) ∪ L i
  have hFc : IsClosed F := (hfinite hfin).isClosed_biUnion fun i _ =>
    (hE i).union (hL i)
  have hxF : (x : E3) ∉ F := by
    intro hxF
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp hxF
    exact hx (Or.inl (mem_iUnion.mpr ⟨i, hi⟩))
  have hnear : U ∩ Fᶜ ∩ ({P'} : Set E3)ᶜ ∈ 𝓝 (x : E3) :=
    Filter.inter_mem (Filter.inter_mem hU (hFc.isOpen_compl.mem_nhds hxF))
      (isClosed_singleton.isOpen_compl.mem_nhds hxP)
  have hpre : ((↑) : I → E3) ⁻¹' (U ∩ Fᶜ ∩ ({P'} : Set E3)ᶜ) ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hnear
  apply Filter.mem_of_superset hpre
  intro y hy hyM
  rcases hyM with hyM | hyP
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hyM
    exact hy.1.2 (mem_iUnion₂.mpr ⟨i, ⟨(y : E3), hi, hy.1.1⟩, hi⟩)
  · exact hy.2 hyP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerPatchedSurfaceClosed.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalEvenAnnulusReplacement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.towerSurface_update_even_eq_sdiff
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (E : ℤ → Set E3) (hET : ∀ i, E (2 * i) ⊆ T'' (2 * i))
    (k : ℤ) (hfull : E (2 * k) = T'' (2 * k)) {B₀ B₁ J₀ J₁ : Set E3}
    (hcover : B₀ ∪ B₁ = T'' (2 * k)) (hmeet : B₀ ∩ B₁ = J₀ ∪ J₁)
    (hleft : (X (k - 1)).space ∩ T'' (2 * k) = J₀)
    (hright : (X k).space ∩ T'' (2 * k) = J₁) :
    towerSurface (Function.update E (2 * k) B₀) (fun j => (X j).space) P' =
      towerSurface E (fun j => (X j).space) P' \ (B₁ \ (J₀ ∪ J₁)) := by
  classical
  have hB₀T : B₀ ⊆ T'' (2 * k) := subset_union_left.trans hcover.subset
  have hB₁T : B₁ ⊆ T'' (2 * k) := subset_union_right.trans hcover.subset
  have hother (j : ℤ) (hjk : j ≠ k) : Disjoint (E (2 * j)) (B₁ \ (J₀ ∪ J₁)) :=
    (htw.apart (2 * j) (2 * k) (by rw [le_abs]; omega)).mono
      ((hET j).trans (htw.boundary_subset_outer _))
      (sdiff_subset.trans (hB₁T.trans (htw.boundary_subset_outer _)))
  have hrow (j : ℤ) : Disjoint (X j).space (B₁ \ (J₀ ∪ J₁)) := by
    apply disjoint_left.mpr
    rintro x hx ⟨hxB, hxJ⟩
    have hxT := hB₁T hxB
    by_cases hjlo : j = k - 1
    · subst j
      exact hxJ (Or.inl (hleft.subset ⟨hx, hxT⟩))
    · by_cases hjhi : j = k
      · subst j
        exact hxJ (Or.inr (hright.subset ⟨hx, hxT⟩))
      · rcases hX.carrier j hx with (hxlo | hxmid) | hxhi
        · exact disjoint_left.mp (htw.apart (2 * j) (2 * k) (by rw [le_abs]; omega))
            hxlo (htw.boundary_subset_outer _ hxT)
        · exact disjoint_left.mp (htw.apart (2 * j + 1) (2 * k) (by rw [le_abs]; omega))
            hxmid (htw.boundary_subset_outer _ hxT)
        · exact disjoint_left.mp (htw.apart (2 * (j + 1)) (2 * k) (by rw [le_abs]; omega))
            hxhi (htw.boundary_subset_outer _ hxT)
  have hcenter : P' ∉ B₁ \ (J₀ ∪ J₁) := by
    intro hx
    have hinner : S'' (2 * k) ⊆ interior (φ '' S (2 * k)) := by
      simpa using (htw.config (2 * k)).innerSubset 0
    exact htw.center_notMem_interior_outer _ (hinner (htw.boundary_subset_solid _ (hB₁T hx.1)))
  have hB₀D : Disjoint B₀ (B₁ \ (J₀ ∪ J₁)) := by
    apply disjoint_left.mpr
    rintro x hx ⟨hxB, hxJ⟩
    exact hxJ (hmeet.subset ⟨hx, hxB⟩)
  ext x
  constructor
  · rintro (hx | hxP)
    · obtain ⟨j, hxE | hxX⟩ := mem_iUnion.mp hx
      · by_cases hjk : j = k
        · subst j
          rw [Function.update_self] at hxE
          exact ⟨Or.inl (mem_iUnion.mpr ⟨k, Or.inl (hfull.symm ▸ hB₀T hxE)⟩),
            disjoint_left.mp hB₀D hxE⟩
        · rw [Function.update_of_ne (by omega : 2 * j ≠ 2 * k)] at hxE
          exact ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inl hxE⟩),
            disjoint_left.mp (hother j hjk) hxE⟩
      · exact ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inr hxX⟩), disjoint_left.mp (hrow j) hxX⟩
    · exact ⟨Or.inr hxP, hxP ▸ hcenter⟩
  · rintro ⟨hx | hxP, hxD⟩
    · obtain ⟨j, hxE | hxX⟩ := mem_iUnion.mp hx
      · by_cases hjk : j = k
        · subst j
          have hxB₀ : x ∈ B₀ := by
            rcases hcover.symm.subset (hfull ▸ hxE) with hxB₀ | hxB₁
            · exact hxB₀
            · by_contra hnot
              exact hxD ⟨hxB₁, fun hxJ => hnot (hmeet.symm.subset hxJ).1⟩
          exact Or.inl (mem_iUnion.mpr ⟨k, Or.inl (by simpa using hxB₀)⟩)
        · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (by
            simpa only [Function.update_of_ne (by omega : 2 * j ≠ 2 * k)] using hxE)⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr hxX⟩)
    · exact Or.inr hxP

theorem IsCanonicalSurface.isSeparatorIn_after_replace_even_annulus
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hI : IsOpen I) (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (E : ℤ → Set E3) (hE : ∀ i, IsClosed (E (2 * i)))
    (hET : ∀ i, E (2 * i) ⊆ T'' (2 * i))
    (hM : IsSeparatorIn I (towerSurface E (fun j => (X j).space) P') {a} {b})
    (k : ℤ) (hfull : E (2 * k) = T'' (2 * k)) {B₀ B₁ J₀ J₁ : Set E3}
    (hB₀ : IsPLAnnulusWithEnds B₀ J₀ J₁) (hB₁ : IsPLAnnulusWithEnds B₁ J₀ J₁)
    (hcover : B₀ ∪ B₁ = T'' (2 * k)) (hmeet : B₀ ∩ B₁ = J₀ ∪ J₁)
    (hleft : (X (k - 1)).space ∩ T'' (2 * k) = J₀)
    (hright : (X k).space ∩ T'' (2 * k) = J₁) :
    IsSeparatorIn I
      (towerSurface (Function.update E (2 * k) B₀) (fun j => (X j).space) P') {a} {b} := by
  classical
  have hB₀T : B₀ ⊆ T'' (2 * k) := subset_union_left.trans hcover.subset
  have hB₁T : B₁ ⊆ T'' (2 * k) := subset_union_right.trans hcover.subset
  have hB₀closed : IsClosed B₀ := by
    obtain ⟨L, hLfin, -, -, hLs, -⟩ := hB₀.exists_complex
    let _ : Finite L.faces := hLfin.to_subtype
    exact hLs ▸ (isPolyhedron_space L).isClosed
  have hclosed : IsClosed (((↑) : I → E3) ⁻¹'
      towerSurface (Function.update E (2 * k) B₀) (fun j => (X j).space) P') := by
    apply htw.isClosed_towerSurface_of_even_subset
    · intro i
      by_cases hik : 2 * i = 2 * k
      · simpa only [hik, Function.update_self] using hB₀closed
      · simpa only [Function.update_of_ne hik] using hE i
    · intro i
      by_cases hik : 2 * i = 2 * k
      · simpa only [hik, Function.update_self] using hB₀T
      · simpa only [Function.update_of_ne hik] using hET i
    · intro i
      let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
      exact (isPolyhedron_space (X i)).isClosed
    · exact hX.carrier
  have hsurface := hX.towerSurface_update_even_eq_sdiff htw E hET k hfull
    hcover hmeet hleft hright
  have htorusM : T'' (2 * k) ⊆ towerSurface E (fun j => (X j).space) P' :=
    fun _ hx => Or.inl (mem_iUnion.mpr ⟨k, Or.inl (hfull.symm ▸ hx)⟩)
  let V := (φ '' S (2 * k) ∪ φ '' S (2 * k + 1)) ∪ φ '' S (2 * k + 2)
  have hV : IsTopologicalSolidTorus V := htw.outer_triple_isTopologicalSolidTorus (2 * k)
  have hVI : V ⊆ I :=
    union_subset (union_subset (htw.subsetInterior _) (htw.subsetInterior _))
      (htw.subsetInterior _)
  have hTV : T'' (2 * k) ⊆ interior V := by
    have hinner : S'' (2 * k) ⊆ interior (φ '' S (2 * k)) := by
      simpa using (htw.config (2 * k)).innerSubset 0
    exact (htw.boundary_subset_solid _).trans
      (hinner.trans (interior_mono (subset_union_left.trans subset_union_left)))
  have hVavoid : Disjoint V ({a, b} : Set E3) :=
    ((havoid (2 * k)).union_left (havoid (2 * k + 1))).union_left (havoid (2 * k + 2))
  refine ⟨hclosed, ?_⟩
  rw [hsurface]
  exact hB₁.separates_after_delete_interior hB₀ (by rw [inter_comm, hmeet]) hI hV hVI
    (union_subset (hB₁T.trans hTV) (hB₀T.trans hTV)) (hB₁T.trans htorusM)
    (hB₀T.trans htorusM) (hsurface ▸ hclosed)
    (fun hx => disjoint_left.mp hVavoid hx (Or.inl rfl))
    (fun hx => disjoint_left.mp hVavoid hx (Or.inr rfl)) hM.2

theorem IsCanonicalSurface.exists_even_annulus_replacement
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hI : IsOpen I) (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (E : ℤ → Set E3) (hE : ∀ i, IsClosed (E (2 * i)))
    (hET : ∀ i, E (2 * i) ⊆ T'' (2 * i))
    (hM : IsSeparatorIn I (towerSurface E (fun j => (X j).space) P') {a} {b})
    (k : ℤ) (hfull : E (2 * k) = T'' (2 * k)) {J₀ J₁ : Set E3}
    (h₀ : IsPLSphere 1 J₀) (h₁ : IsPLSphere 1 J₁)
    (hess₀ : ¬ boundsDiskIn J₀ (T'' (2 * k)))
    (hess₁ : ¬ boundsDiskIn J₁ (T'' (2 * k)))
    (hleft : (X (k - 1)).space ∩ T'' (2 * k) = J₀)
    (hright : (X k).space ∩ T'' (2 * k) = J₁) :
    ∃ B₀ B₁ : Set E3, IsPLAnnulusWithEnds B₀ J₀ J₁ ∧ IsPLAnnulusWithEnds B₁ J₀ J₁ ∧
      B₀ ∪ B₁ = T'' (2 * k) ∧ B₀ ∩ B₁ = J₀ ∪ J₁ ∧
      IsSeparatorIn I
        (towerSurface (Function.update E (2 * k) B₀) (fun j => (X j).space) P') {a} {b} ∧
      towerSurface (Function.update E (2 * k) B₀) (fun j => (X j).space) P' =
        towerSurface E (fun j => (X j).space) P' \ (B₁ \ (J₀ ∪ J₁)) := by
  have hsolid : IsCombinatorialSolidTorus (S'' (2 * k)) := by
    simpa using (htw.config (2 * k)).isPolyhedralSolidTorus 0
  have h₀T : J₀ ⊆ frontier (S'' (2 * k)) :=
    fun _ hx => (htw.boundary_eq _).subset (hleft.symm.subset hx).2
  have h₁T : J₁ ⊆ frontier (S'' (2 * k)) :=
    fun _ hx => (htw.boundary_eq _).subset (hright.symm.subset hx).2
  have hdis : Disjoint J₀ J₁ := (hX.piecesDisjoint (by omega : k - 1 ≠ k)).mono
    (hleft.symm.subset.trans inter_subset_left) (hright.symm.subset.trans inter_subset_left)
  obtain ⟨B₀, B₁, hB₀, hB₁, hcover, hmeet⟩ :=
    hsolid.exists_annulus_pair_of_essential_circles h₀ h₁ h₀T h₁T hdis
      (by simpa only [← htw.boundary_eq] using hess₀)
      (by simpa only [← htw.boundary_eq] using hess₁)
  have hcover' : B₀ ∪ B₁ = T'' (2 * k) := hcover.trans (htw.boundary_eq _).symm
  exact ⟨B₀, B₁, hB₀, hB₁, hcover', hmeet,
    hX.isSeparatorIn_after_replace_even_annulus htw hI havoid E hE hET hM
      k hfull hB₀ hB₁ hcover' hmeet hleft hright,
    hX.towerSurface_update_even_eq_sdiff htw E hET k hfull hcover' hmeet hleft hright⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalEvenAnnulusReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalFiniteEvenAnnuli.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.isSeparatorIn_of_finite_even_annuli
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hI : IsOpen I) (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (E : ℤ → Set E3) (selected : Finset ℤ)
    (houtside : ∀ k, k ∉ selected → E (2 * k) = T'' (2 * k))
    (hann : ∀ k ∈ selected, ∃ B J₀ J₁ : Set E3,
      IsPLAnnulusWithEnds (E (2 * k)) J₀ J₁ ∧ IsPLAnnulusWithEnds B J₀ J₁ ∧
      E (2 * k) ∪ B = T'' (2 * k) ∧ E (2 * k) ∩ B = J₀ ∪ J₁ ∧
      (X (k - 1)).space ∩ T'' (2 * k) = J₀ ∧ (X k).space ∩ T'' (2 * k) = J₁) :
    IsSeparatorIn I (towerSurface E (fun j => (X j).space) P') {a} {b} := by
  classical
  induction selected using Finset.induction_on generalizing E with
  | empty =>
    have hsurface : towerSurface E (fun j => (X j).space) P' =
        towerSurface T'' (fun j => (X j).space) P' := by
      unfold towerSurface
      congr 1
      apply iUnion_congr
      intro j
      rw [houtside j (by simp)]
    exact hsurface.symm ▸ hX.separator
  | @insert k s hks ih =>
    obtain ⟨B, J₀, J₁, hA, hB, hcover, hmeet, hleft, hright⟩ := hann k (by simp)
    let E₀ := Function.update E (2 * k) (T'' (2 * k))
    have hother (j : ℤ) (hjk : j ≠ k) : E₀ (2 * j) = E (2 * j) :=
      Function.update_of_ne (by omega : 2 * j ≠ 2 * k) _ _
    have houtside₀ : ∀ j, j ∉ s → E₀ (2 * j) = T'' (2 * j) := by
      intro j hj
      by_cases hjk : j = k
      · subst j
        exact Function.update_self _ _ _
      · rw [hother j hjk]
        exact houtside j (by simp only [Finset.mem_insert]; tauto)
    have hann₀ : ∀ j ∈ s, ∃ B J₀ J₁ : Set E3,
        IsPLAnnulusWithEnds (E₀ (2 * j)) J₀ J₁ ∧ IsPLAnnulusWithEnds B J₀ J₁ ∧
        E₀ (2 * j) ∪ B = T'' (2 * j) ∧ E₀ (2 * j) ∩ B = J₀ ∪ J₁ ∧
        (X (j - 1)).space ∩ T'' (2 * j) = J₀ ∧ (X j).space ∩ T'' (2 * j) = J₁ := by
      intro j hj
      rw [hother j (fun hjk => hks (hjk ▸ hj))]
      exact hann j (Finset.mem_insert_of_mem hj)
    have hE₀ : ∀ j, IsClosed (E₀ (2 * j)) := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨B, J₀, J₁, hAj, -⟩ := hann₀ j hj
        obtain ⟨L, hLfin, -, -, hLs, -⟩ := hAj.exists_complex
        let _ : Finite L.faces := hLfin.to_subtype
        exact hLs ▸ (isPolyhedron_space L).isClosed
      · rw [houtside₀ j hj]
        exact (htw.boundary_isPolyhedron _).isClosed
    have hE₀T : ∀ j, E₀ (2 * j) ⊆ T'' (2 * j) := by
      intro j
      by_cases hj : j ∈ s
      · obtain ⟨B, J₀, J₁, -, -, hcov, -⟩ := hann₀ j hj
        exact subset_union_left.trans hcov.subset
      · rw [houtside₀ j hj]
    have hM₀ := ih E₀ houtside₀ hann₀
    have hM := hX.isSeparatorIn_after_replace_even_annulus htw hI havoid E₀ hE₀ hE₀T hM₀
      k (Function.update_self _ _ _) hA hB hcover hmeet hleft hright
    have hrestore : Function.update E₀ (2 * k) (E (2 * k)) = E := by
      funext j
      by_cases hj : j = 2 * k
      · subst j
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, E₀]
    exact hrestore ▸ hM

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalFiniteEvenAnnuli.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalDisplayedSeparators.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℕ → ℤ → Geometry.SimplicialComplex ℝ E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalTower.exists_displayed_separators_of_stable_rows
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hI : IsOpen I) (havoid : ∀ j : ℤ, Disjoint (φ '' S j) ({a, b} : Set E3))
    (hX : ∀ n, IsCanonicalSurface (X n) (fun j => φ '' S j) T'' I P' a b)
    (H H' B Jlo Jhi : ℤ → Set E3)
    (hstable : ∀ i n, i.natAbs + 1 ≤ n → (X n i).space = B i)
    (hhalf : ∀ i, IsPLAnnulusWithEnds (H i) (Jhi (i - 1)) (Jlo i) ∧
      IsPLAnnulusWithEnds (H' i) (Jhi (i - 1)) (Jlo i) ∧
      H i ∪ H' i = T'' (2 * i) ∧ H i ∩ H' i = Jhi (i - 1) ∪ Jlo i)
    (hlo : ∀ i, B i ∩ T'' (2 * i) = Jlo i)
    (hhi : ∀ i, B i ∩ T'' (2 * (i + 1)) = Jhi i) :
    ∃ M : ℕ → Set E3,
      M 0 = towerSurface T'' (fun i => (X 0 i).space) P' ∧
      (∀ n, IsSeparatorIn I (M n) {a} {b}) ∧ (∀ n, P' ∈ M n) ∧
      ∀ x ∈ I, x ≠ P' → ∃ U ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N,
        M n ∩ U = annularChain H B P' ∩ U := by
  classical
  let selected (n : ℕ) : Finset ℤ := Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 1)
  let E (n : ℕ) (j : ℤ) : Set E3 :=
    if j / 2 ∈ selected n then H (j / 2) else T'' j
  have hE (n : ℕ) (i : ℤ) : E n (2 * i) =
      if i ∈ selected n then H i else T'' (2 * i) := by
    simp only [E, show (2 * i) / 2 = i by omega]
  have hHT (i : ℤ) : H i ⊆ T'' (2 * i) :=
    subset_union_left.trans (hhalf i).2.2.1.subset
  have hET (n : ℕ) (i : ℤ) : E n (2 * i) ⊆ T'' (2 * i) := by
    rw [hE]
    split_ifs
    · exact hHT i
    · exact Subset.rfl
  have hmem (n : ℕ) (i : ℤ) (hi : i ∈ selected n) :
      i.natAbs + 1 ≤ n ∧ (i - 1).natAbs + 1 ≤ n := by
    simp only [selected, Finset.mem_Icc] at hi
    rcases Int.natAbs_eq i with habs | habs <;>
      rcases Int.natAbs_eq (i - 1) with hprev | hprev <;> omega
  have hsep (n : ℕ) :
      IsSeparatorIn I (towerSurface (E n) (fun i => (X n i).space) P') {a} {b} := by
    apply (hX n).isSeparatorIn_of_finite_even_annuli htw hI havoid (E n) (selected n)
    · intro i hi
      rw [hE, ite_eq_right hi]
    · intro i hi
      obtain ⟨h₀, h₁⟩ := hmem n i hi
      refine ⟨H' i, Jhi (i - 1), Jlo i, ?_, (hhalf i).2.1, ?_, ?_, ?_, ?_⟩
      · rw [hE, ite_eq_left hi]
        exact (hhalf i).1
      · rw [hE, ite_eq_left hi]
        exact (hhalf i).2.2.1
      · rw [hE, ite_eq_left hi]
        exact (hhalf i).2.2.2
      · rw [hstable (i - 1) n h₁]
        simpa only [sub_add_cancel] using hhi (i - 1)
      · rw [hstable i n h₀]
        exact hlo i
  refine ⟨fun n => towerSurface (E n) (fun i => (X n i).space) P', ?_, hsep,
    fun _ => Or.inr rfl, ?_⟩
  · rfl
  · apply htw.locally_eventually_eq_annularChain hET (fun n i => (hX n).carrier i)
    · intro i
      refine ⟨i.natAbs + (i - 1).natAbs + 2, fun n hn => ?_⟩
      rw [hE, ite_eq_left]
      simp only [selected, Finset.mem_Icc]
      rcases Int.natAbs_eq i with habs | habs <;>
        rcases Int.natAbs_eq (i - 1) with hprev | hprev <;> omega
    · exact fun i => ⟨i.natAbs + 1, hstable i⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalDisplayedSeparators.lean ======
