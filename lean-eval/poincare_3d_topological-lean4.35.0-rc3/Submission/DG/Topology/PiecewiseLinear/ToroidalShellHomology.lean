-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SurfaceIncompressibility.lean, DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellCompression.lean, DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellHomology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SurfaceEssentialDisk
import Submission.DG.Topology.PiecewiseLinear.SpanningDiskCompression
import Submission.DG.Topology.PiecewiseLinear.ToroidalShellSphere
import Submission.DG.Topology.Homology.FundamentalGroupRank
import Submission.DG.Topology.PiecewiseLinear.SurfaceEulerParity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceIncompressibility.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_separating_surface_bettiOne_lt_of_fundamentalGroup_map_eq_one
    (h252 : Moise252) (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hSc : IsConnected S.space) {U H T : Set E} (hU : IsOpen U) (hSU : S.space ⊆ U)
    (hH : IsPreconnected H) (hT : IsPreconnected T) (hHU : H ⊆ Uᶜ) (hTU : T ⊆ Uᶜ)
    (hsep : Separates S.space H T) (x : S.space) (g : FundamentalGroup S.space x)
    (hg : g ≠ 1) (hmap : FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S.space, U)) x g = 1) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ U ∧ Separates P.space H T ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space := by
  obtain ⟨D, r, hr, hDU, hmeet, _, hnon⟩ :=
    hS.exists_essential_disk_in_neighborhood_of_fundamentalGroup_map_eq_one
      h252 S hdim hSc hU hSU x g hg hmap
  obtain ⟨N, W, D₀, D₁, _, ρ, r₀, r₁, hN, hNU, _, _, _, _, _, _, hwall, _, _, _,
    hρ, hzero, _, hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁⟩ :=
    hS.exists_compression_neighborhood_of_spanning_disk S hSc hdim hr hmeet hU hDU
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ, _⟩ :=
    hS.exists_separating_component_bettiOne_lt_of_spanning_disk S hSc hdim
      hr hmeet hnon hρ hzero hN hwall hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁
      hH hT hsep (fun y hy hyN => hHU hy (hNU hyN))
      (fun y hy hyN => hTU hy (hNU hyN))
  have hremain : closure (S.space \ W) ⊆ U :=
    (closure_minimal sdiff_subset (isPolyhedron_space S).isClosed).trans hSU
  have hcaps : D₀ ∪ D₁ ⊆ U := by
    intro y hy
    apply hNU
    apply hN.isPolyhedron.isClosed.frontier_subset
    rw [hfront]
    exact hy.elim (fun h => Or.inl (Or.inr h)) Or.inr
  exact ⟨P, hPfin, hP, hPc, hPo, hPt,
    hPsub.trans (union_subset (union_subset hremain (subset_union_left.trans hcaps))
      (subset_union_right.trans hcaps)), hPsep, hβ⟩

theorem IsCombinatorialManifold.fundamentalGroup_map_injective_of_bettiOne_min
    (h252 : Moise252) (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hSc : IsConnected S.space) {U H T : Set E} (hU : IsOpen U) (hSU : S.space ⊆ U)
    (hH : IsPreconnected H) (hT : IsPreconnected T) (hHU : H ⊆ Uᶜ) (hTU : T ⊆ Uᶜ)
    (hsep : Separates S.space H T)
    (hmin : ∀ (P : Geometry.SimplicialComplex ℝ E), P.faces.Finite →
      IsCombinatorialManifold 2 P → IsConnected P.space → P.space ⊆ U →
      Separates P.space H T → Homology.bettiOne S.space ≤ Homology.bettiOne P.space)
    (x : S.space) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S.space, U)) x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  by_contra hne
  obtain ⟨P, hPfin, hP, hPc, _, _, hPU, hPsep, hβ⟩ :=
    hS.exists_separating_surface_bettiOne_lt_of_fundamentalGroup_map_eq_one
      h252 S hdim hSc hU hSU hH hT hHU hTU hsep x g hne hg
  exact (not_lt_of_ge (hmin P hPfin hP hPc hPU hPsep)) hβ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceIncompressibility.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellCompression.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsToroidalShell.exists_connected_separating_surface_fundamentalGroup_map_injective
    (h252 : Moise252) {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : IsToroidalShell Y T₀ T₁) :
    ∃ (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧ IsOrientable 2 S ∧
      IsTwoSided S.space ∧ Separates S.space T₀ T₁ ∧
      ∃ hSY : S.space ⊆ interior Y, ∀ x : S.space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x) := by
  obtain ⟨S, hSfin, hS, hSc, hSo, hSt, hSY, hsep, hmin⟩ :=
    hY.exists_connected_separating_surface_bettiOne_min
  let _ : Finite S.faces := hSfin.to_subtype
  have havoid : T₀ ∪ T₁ ⊆ (interior Y)ᶜ := fun _ hx => (hY.frontier_eq.symm.subset hx).2
  refine ⟨S, hSfin, hS, hSc, hSo, hSt, hsep, hSY, ?_⟩
  intro x
  exact hS.fundamentalGroup_map_injective_of_bettiOne_min h252 S (by simp) hSc
    isOpen_interior hSY hY.isConnected_left.isPreconnected hY.isConnected_right.isPreconnected
    (subset_union_left.trans havoid) (subset_union_right.trans havoid) hsep
    (fun P hPfin hP hPc _ hPsep => hmin P hPfin hP hPc hPsep) x

theorem
    IsToroidalShell.exists_non_simply_connected_separating_surface_fundamentalGroup_map_injective
    (h252 : Moise252) {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : IsToroidalShell Y T₀ T₁) :
    ∃ (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧ IsOrientable 2 S ∧
      IsTwoSided S.space ∧ Separates S.space T₀ T₁ ∧ ¬ SimplyConnectedSpace S.space ∧
      ∃ hSY : S.space ⊆ interior Y, ∀ x : S.space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x) := by
  obtain ⟨S, hSfin, hS, hSc, hSo, hSt, hsep, hSY, hi⟩ :=
    hY.exists_connected_separating_surface_fundamentalGroup_map_injective h252
  let _ : Finite S.faces := hSfin.to_subtype
  exact ⟨S, hSfin, hS, hSc, hSo, hSt, hsep,
    hY.not_simplyConnectedSpace_of_separates S hS hSY hsep, hSY, hi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellCompression.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellHomology.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))}

theorem IsToroidalShell.bettiOne_eq_two_of_separates_of_fundamentalGroup_map_injective
    (hY : IsToroidalShell Y T₀ T₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hSc : IsConnected S.space)
    (hSY : S.space ⊆ interior Y) (hsep : Separates S.space T₀ T₁) (x : S.space)
    (hi : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x)) :
    Homology.bettiOne S.space = 2 := by
  let _ : PathConnectedSpace S.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace S hSc)
  obtain ⟨e⟩ := hY.nonempty_fundamentalGroup_interior_mulEquiv_intProd (Set.inclusion hSY x)
  let e' := e.trans (MulEquiv.prodMultiplicative ℤ ℤ).symm
  let f := e'.toMonoidHom.comp (FundamentalGroup.map
    (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x)
  have hle := fieldSingularHomology_one_finrank_le_of_fundamentalGroup_injective
    (k := ℚ) x f (e'.injective.comp hi)
  change Homology.bettiOne S.space ≤ Module.finrank ℤ (ℤ × ℤ) at hle
  have hle₂ : Homology.bettiOne S.space ≤ 2 := by simpa using hle
  have ho := hS.isOrientable_of_finrank_eq_three S (by simp) hSc
  have hpos := hS.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two S hSc ho
    (fun hχ => hY.not_separates_of_isPLSphere
      (hS.isPLSphere_two_of_faceEulerChar_eq_two S hSc hχ) hSY hsep)
  obtain ⟨m, hm⟩ := hS.even_bettiOne_of_finrank_eq_three S (by simp) hSc
  omega

theorem IsToroidalShell.eulerChar_eq_zero_of_separates_of_fundamentalGroup_map_injective
    (hY : IsToroidalShell Y T₀ T₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hSc : IsConnected S.space)
    (hSY : S.space ⊆ interior Y) (hsep : Separates S.space T₀ T₁) (x : S.space)
    (hi : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x)) :
    eulerChar S = 0 := by
  rw [hS.eulerChar_eq_two_sub_bettiOne_of_isOrientable S hSc
    (hS.isOrientable_of_finrank_eq_three S (by simp) hSc),
    hY.bettiOne_eq_two_of_separates_of_fundamentalGroup_map_injective S hS hSc hSY hsep x hi]
  norm_num

theorem IsToroidalShell.exists_separating_surface_bettiOne_eq_two
    (h252 : Moise252) (hY : IsToroidalShell Y T₀ T₁) :
    ∃ (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧ IsOrientable 2 S ∧
      IsTwoSided S.space ∧ Separates S.space T₀ T₁ ∧ ¬ SimplyConnectedSpace S.space ∧
      Homology.bettiOne S.space = 2 ∧ eulerChar S = 0 ∧
      ∃ hSY : S.space ⊆ interior Y, ∀ x : S.space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSY, continuous_inclusion hSY⟩ : C(S.space, interior Y)) x) := by
  obtain ⟨S, hSfin, hS, hSc, ho, ht, hsep, hn, hSY, hi⟩ :=
    hY.exists_non_simply_connected_separating_surface_fundamentalGroup_map_injective h252
  let _ : Finite S.faces := hSfin.to_subtype
  obtain ⟨x, hx⟩ := hSc.nonempty
  have hb := hY.bettiOne_eq_two_of_separates_of_fundamentalGroup_map_injective
    S hS hSc hSY hsep ⟨x, hx⟩ (hi ⟨x, hx⟩)
  have hχ := hY.eulerChar_eq_zero_of_separates_of_fundamentalGroup_map_injective
    S hS hSc hSY hsep ⟨x, hx⟩ (hi ⟨x, hx⟩)
  exact ⟨S, hSfin, hS, hSc, ho, ht, hsep, hn, hb, hχ, hSY, hi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ToroidalShellHomology.lean ======
