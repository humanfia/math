-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BranchSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchSeparationBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchBoundaryCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarBallExterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchBoundarySweep.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BranchSlideConjugation
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier
import Submission.DG.Topology.PiecewiseLinear.BranchSlideEndpoint
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.PlanarSchoenflies

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchSeparation.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_separated_along_branch (hD : NormalSingularCellData D BdM B)
    (cb : hD.singularSet.Branch) {W : Set M} {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hca : c - d < a)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hAB : D '' P ∩ D '' Q ⊆ E.symm '' (e.symm '' slideSupportLong R)) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ hD.singularSet.branchCarrier cb ⊆ U ∧
      closure U ⊆ W ∧ IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧ MapsTo h U U ∧
      (∀ (Bd₁ : Set (EuclideanSpace ℝ (Fin 3))) (T : Set (ℝ × ℝ)),
        (∀ x ∈ E.source, x ∈ BdM ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).2 ∈ T) → ∀ x, h x ∈ BdM ↔ x ∈ BdM) ∧
      Disjoint (h '' (D '' P)) (D '' Q) :=
  exists_separated_slide E hE e he hei hesrc hd hcR hca hsupp hAt hBt hSK hW hA hB hAB

omit [T2Space M] in
theorem isLocallyInjective_domRestrict (hD : NormalSingularCellData D BdM B) :
    IsLocallyInjective (D.domain.domRestrict D) := by
  rw [isLocallyInjective_iff_nhds]
  intro x
  obtain ⟨V, hV, hinj⟩ := hD.locallyInjective x x.2
  refine ⟨((↑) : D.domain → EuclideanSpace ℝ (Fin 2)) ⁻¹' V,
    preimage_coe_mem_nhds_subtype.mpr hV, ?_⟩
  intro a ha b hb hab
  exact Subtype.ext (hinj ha hb hab)

open Classical in
theorem exists_separated_cell_along_branch (hD : NormalSingularCellData D BdM B)
    (cb : hD.singularSet.Branch) {W : Set M} {P Pc Q : Set (EuclideanSpace ℝ (Fin 2))}
    {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hca : c - d < a)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hAB : D '' P ∩ D '' Q ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hdom : P ∪ Pc = D.domain) (hPpoly : IsPolyhedron P) (hPcpoly : IsPolyhedron Pc)
    (hinjP : InjOn D P) (hinjQ : InjOn D (Q ∩ D ⁻¹' W)) (hPcQ : Pc ∩ D ⁻¹' W ⊆ Q)
    (hseam : ∀ x ∈ P ∩ Pc, D x ∉ W)
    (hclean : doublePointSet D D.domain ∩ W ⊆ hD.singularSet.branchCarrier cb) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ hD.singularSet.branchCarrier cb ⊆ U ∧
      closure U ⊆ W ∧ IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧
      (∀ (Bd₁ : Set (EuclideanSpace ℝ (Fin 3))) (T : Set (ℝ × ℝ)),
        (∀ x ∈ E.source, x ∈ BdM ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).2 ∈ T) → ∀ x, h x ∈ BdM ↔ x ∈ BdM) ∧
      Disjoint (h '' (D '' P)) (D '' Q) ∧
      IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain ∧
      IsLocallyInjective (D.domain.domRestrict (P.piecewise (h ∘ D) D)) ∧
      (∀ y, (D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' {y}).encard ≤ 2) ∧
      (∀ y ∉ U, P.piecewise (h ∘ D) D ⁻¹' {y} = D ⁻¹' {y}) ∧
      doublePointSet (P.piecewise (h ∘ D) D) D.domain =
        doublePointSet D D.domain \ hD.singularSet.branchCarrier cb := by
  obtain ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hhbd, hdisj⟩ :=
    hD.exists_separated_along_branch cb E hE e he hei hesrc hd hcR hca hsupp hAt hBt hSK hW
      hA hB hAB
  have hUsub : U ⊆ W := subset_closure.trans hUW
  have hinjQU : InjOn D (Q ∩ D ⁻¹' U) :=
    hinjQ.mono (inter_subset_inter_right _ (preimage_mono hUsub))
  have hPcQU : Pc ∩ D ⁻¹' U ⊆ Q := fun x hx => hPcQ ⟨hx.1, hUsub hx.2⟩
  have hinjPcU : InjOn D (Pc ∩ D ⁻¹' U) := fun x hx z hz hxz =>
    hinjQU ⟨hPcQU hx, hx.2⟩ ⟨hPcQU hz, hz.2⟩ hxz
  have hseamU : ∀ x ∈ P ∩ Pc, D x ∉ closure U := fun x hx hmem => hseam x hx (hUW hmem)
  have hF : IsPLOn 2 3 D (P ∪ Pc) := by rw [hdom]; exact D.isPLOn
  have hloc : IsLocallyInjective ((P ∪ Pc).domRestrict D) := by
    rw [hdom]; exact hD.isLocallyInjective_domRestrict
  have hcard : ∀ y, ((P ∪ Pc) ∩ D ⁻¹' {y}).encard ≤ 2 := by
    rw [hdom]; exact hD.fiber_le_two
  obtain ⟨hgpl, hgloc, hgcard, hgfib⟩ :=
    isPLOn_piecewise_postcomp_of_separated hF hPpoly hPcpoly hloc hcard hinjP hhpl hhinj
      hhfix hseamU hinjPcU
  rw [hdom] at hgpl hgloc hgcard
  refine ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhbd, hdisj, hgpl, hgloc, hgcard, hgfib, ?_⟩
  refine doublePointSet_piecewise_postcomp hdom hhinj hhfix hhmap hinjP hinjQU hPcQU hdisj
    hSU ?_
  intro y hy
  exact hclean ⟨hy.1, hUsub hy.2⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchSeparationBoundary.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem mem_boundaryPlane_of_chartSlideFwd {X : Type*} [TopologicalSpace X] {d R : ℝ}
    (hd : 0 ≤ d) (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ))
    (hsub : slideSupportLong R ⊆ e.target)
    {N Bd : Set X} (hN : ∀ x ∈ e.source, x ∈ N ↔ 0 ≤ (e x).1)
    (hBd : ∀ x ∈ e.source, x ∈ Bd ↔ (e x).1 = 0)
    {x : X} (hx : x ∈ N) (hmem : e.conjugateMap (slideMapFwd d R) x ∈ Bd) : x ∈ Bd := by
  by_cases hxs : x ∈ e.source
  · have hq : slideMapFwd d R (e x) ∈ e.target :=
      mapsTo_slideMapFwd_of_subset hd hsub (e.map_source hxs)
    rw [e.conjugateMap_of_mem _ hxs] at hmem
    have hzero := (hBd _ (e.map_target hq)).mp hmem
    rw [e.right_inv hq, slideMapFwd_fst] at hzero
    have hnn : 0 ≤ (e x).1 := (hN x hxs).mp hx
    have hamt : 0 ≤ slideAmountLong d R (e x) := slideAmountLong_nonneg d R (e x)
    exact (hBd x hxs).mpr (by linarith)
  · rw [e.conjugateMap_of_notMem _ hxs] at hmem
    exact hmem

theorem exists_separated_slide_fwd {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S W A B : Set M} {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hbd : b < d)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : S ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : A ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆ E.symm '' (e.symm '' slideBandA c))
    (hB : B ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆ E.symm '' (e.symm '' slideBandQ a b))
    (hAB : A ∩ B ⊆ E.symm '' (e.symm '' slideSupportLong R)) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ S ⊆ U ∧ closure U ⊆ W ∧
      IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧ MapsTo h U U ∧
      (∀ (N : Set M) (N₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁) →
        (∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1) → MapsTo h N N) ∧
      (∀ (N Bd : Set M) (N₁ Bd₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁) →
        (∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1) →
        (∀ x ∈ E.source, x ∈ Bd ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) →
        ∀ x ∈ N, h x ∈ Bd → x ∈ Bd) ∧
      Disjoint (h '' A) B ∧
      (∀ (Bd : Set M) (Bd₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ Bd ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) →
        0 < d → 0 < R → ∀ x ∈ Bd,
          (h x ∉ Bd ↔ x ∈ E.source ∧ E x ∈ e.source ∧
            |(e (E x)).2.1| + |(e (E x)).2.2| < 1)) := by
  have hslidemap : MapsTo (slideMapFwd d R) e.target e.target :=
    mapsTo_slideMapFwd_of_subset hd hsupp
  have hCsub : e.symm '' slideSupportLong R ⊆ e.source := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_target (hsupp hp)
  have hCcompact : IsCompact (e.symm '' slideSupportLong R) :=
    (isCompact_slideSupportLong R).image_of_continuousOn (e.continuousOn_symm.mono hsupp)
  have hCE : e.symm '' slideSupportLong R ⊆ E.target := hCsub.trans hesrc
  have hkfix : EqOn (e.conjugateMap (slideMapFwd d R)) id (e.symm '' slideSupportLong R)ᶜ :=
    eqOn_chartSlideFwd_id_compl hd e
  have hkmap : MapsTo (e.conjugateMap (slideMapFwd d R)) E.target E.target := by
    intro y hy
    by_cases hys : y ∈ e.source
    · rw [e.conjugateMap_of_mem _ hys]
      exact hesrc (e.map_target (hslidemap (e.map_source hys)))
    · rw [e.conjugateMap_of_notMem _ hys]
      exact hy
  have hkpl : IsPiecewiseAffineOn (e.conjugateMap (slideMapFwd d R)) univ :=
    isPiecewiseAffineOn_chartSlideFwd hd e he hei hsupp
  have hkinj : Function.Injective (e.conjugateMap (slideMapFwd d R)) :=
    injective_chartSlideFwd hd e hsupp
  have hKcompact : IsCompact (E.symm '' (e.symm '' slideSupportLong R)) :=
    hCcompact.image_of_continuousOn (E.continuousOn_symm.mono hCE)
  have hkC : MapsTo (e.conjugateMap (slideMapFwd d R)) (e.symm '' slideSupportLong R)
      (e.symm '' slideSupportLong R) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [e.conjugateMap_of_mem _ (e.map_target (hsupp hp)), e.right_inv (hsupp hp)]
    exact ⟨slideMapFwd d R p, mapsTo_slideMapFwd_slideSupportLong hp, rfl⟩
  have hhK : MapsTo (E.conjugateMap (e.conjugateMap (slideMapFwd d R)))
      (E.symm '' (e.symm '' slideSupportLong R))
      (E.symm '' (e.symm '' slideSupportLong R)) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [E.conjugateMap_of_mem _ (E.map_target (hCE hy)), E.right_inv (hCE hy)]
    exact ⟨_, hkC hy, rfl⟩
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨U, hUopen, hKU, hUW⟩ := hKcompact.exists_isOpen_closure_subset hW
  refine ⟨U, E.conjugateMap (e.conjugateMap (slideMapFwd d R)), hUopen, hSK.trans hKU, hUW,
    isPL_conjugateMap E hE hkpl hkmap hCcompact hCE hkfix,
    E.injective_conjugateMap hkinj hkmap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact E.conjugateMap_eqOn_compl hkfix fun hxK => hx (hKU hxK)
  · intro x hx
    by_cases hxK : x ∈ E.symm '' (e.symm '' slideSupportLong R)
    · exact hKU (hhK hxK)
    · rw [E.conjugateMap_eqOn_compl hkfix hxK]
      exact hx
  · intro N N₁ hNE hN₁
    refine E.mapsTo_conjugateMap hkmap hNE ?_
    have hinner : MapsTo (e.conjugateMap (slideMapFwd d R)) N₁ N₁ :=
      mapsTo_chartSlideFwd_halfSpace hd e hsupp hN₁
    exact fun y hy => hinner hy.2
  · intro N Bd N₁ Bd₁ hNE hN₁ hBdE hBd₁ x hx hhx
    by_cases hxs : x ∈ E.source
    · have hq : e.conjugateMap (slideMapFwd d R) (E x) ∈ E.target :=
        hkmap (E.map_source hxs)
      rw [E.conjugateMap_of_mem _ hxs] at hhx
      have h1 := (hBdE _ (E.map_target hq)).mp hhx
      rw [E.right_inv hq] at h1
      exact (hBdE x hxs).mpr
        (mem_boundaryPlane_of_chartSlideFwd hd e hsupp hN₁ hBd₁ ((hNE x hxs).mp hx) h1)
    · rw [E.conjugateMap_of_notMem _ hxs] at hhx
      exact hhx
  · have hAE : e.symm '' slideBandA c ⊆ E.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact hesrc (e.map_target (hAt hp))
    have hBE : e.symm '' slideBandQ a b ⊆ E.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact hesrc (e.map_target (hBt hp))
    have hdisj₀ := E.disjoint_conjugateMap_image hkmap hAE hBE
      (disjoint_chartSlideFwd_image hd hcR hbd e hsupp hAt hBt)
    rw [Set.disjoint_left]
    rintro y ⟨p, hpA, rfl⟩ hyB
    by_cases hpK : p ∈ E.symm '' (e.symm '' slideSupportLong R)
    · exact Set.disjoint_left.mp hdisj₀ ⟨p, hA ⟨hpA, hpK⟩, rfl⟩ (hB ⟨hyB, hhK hpK⟩)
    · have hp : E.conjugateMap (e.conjugateMap (slideMapFwd d R)) p = p :=
        E.conjugateMap_eqOn_compl hkfix hpK
      exact hpK (hAB ⟨hpA, hp ▸ hyB⟩)
  · intro Bd Bd₁ hBdE hBd₁ hdpos hRpos x hx
    by_cases hxs : x ∈ E.source
    · by_cases hxe : E x ∈ e.source
      · have hp1 : (e (E x)).1 = 0 := (hBd₁ _ hxe).mp ((hBdE x hxs).mp hx)
        have hqt : slideMapFwd d R (e (E x)) ∈ e.target := hslidemap (e.map_source hxe)
        have hqs : e.symm (slideMapFwd d R (e (E x))) ∈ e.source := e.map_target hqt
        have hqE : e.symm (slideMapFwd d R (e (E x))) ∈ E.target := hesrc hqs
        have hval : E.conjugateMap (e.conjugateMap (slideMapFwd d R)) x
            = E.symm (e.symm (slideMapFwd d R (e (E x)))) := by
          rw [E.conjugateMap_of_mem _ hxs, e.conjugateMap_of_mem _ hxe]
        have hiff : E.conjugateMap (e.conjugateMap (slideMapFwd d R)) x ∈ Bd ↔
            slideAmountLong d R (e (E x)) = 0 := by
          rw [hval, hBdE _ (E.map_target hqE), E.right_inv hqE, hBd₁ _ hqs, e.right_inv hqt,
            slideMapFwd_fst, hp1, zero_add]
        rw [hiff]
        have hamt : ¬ slideAmountLong d R (e (E x)) = 0 ↔
            |(e (E x)).2.1| + |(e (E x)).2.2| < 1 := by
          have habs : |(e (E x)).1| = 0 := by rw [hp1, abs_zero]
          constructor
          · intro hne
            by_contra hge
            rw [not_lt] at hge
            refine hne ?_
            have hw : d * (1 - |(e (E x)).2.1| - |(e (E x)).2.2|) ≤ 0 := by
              have := mul_le_mul_of_nonneg_left
                (show (1 : ℝ) - |(e (E x)).2.1| - |(e (E x)).2.2| ≤ 0 by linarith) hdpos.le
              simpa using this
            have hmin : min (slideWidthScaled d (e (E x))) (slideTaperRad R (e (E x))) ≤ 0 :=
              (min_le_left _ _).trans (by simpa [slideWidthScaled] using hw)
            simpa [slideAmountLong] using max_eq_left hmin
          · intro hlt hzero
            have hw : 0 < d * (1 - |(e (E x)).2.1| - |(e (E x)).2.2|) :=
              mul_pos hdpos (by linarith)
            have ht : 0 < (R - |(e (E x)).1|) / 2 := by rw [habs]; linarith
            have hmin : 0 < min (slideWidthScaled d (e (E x))) (slideTaperRad R (e (E x))) :=
              lt_min (by simpa [slideWidthScaled] using hw) (by simpa [slideTaperRad] using ht)
            rw [slideAmountLong, max_eq_right hmin.le] at hzero
            exact absurd hzero hmin.ne'
        rw [hamt]
        simp only [hxs, hxe, true_and]
      · have hval : E.conjugateMap (e.conjugateMap (slideMapFwd d R)) x = x := by
          rw [E.conjugateMap_of_mem _ hxs, e.conjugateMap_of_notMem _ hxe, E.left_inv hxs]
        rw [hval]
        simp only [hx, not_true_eq_false, hxe, false_and, and_false]
    · have hval : E.conjugateMap (e.conjugateMap (slideMapFwd d R)) x = x :=
        E.conjugateMap_of_notMem _ hxs
      rw [hval]
      simp only [hx, not_true_eq_false, hxs, false_and]

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_separated_along_boundary_branch (hD : NormalSingularCellData D BdM B)
    (cb : hD.singularSet.Branch) {W : Set M} {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hbd : b < d)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hAB : D '' P ∩ D '' Q ⊆ E.symm '' (e.symm '' slideSupportLong R)) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ hD.singularSet.branchCarrier cb ⊆ U ∧
      closure U ⊆ W ∧ IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧ MapsTo h U U ∧
      (∀ (N : Set M) (N₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁) →
        (∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1) → MapsTo h N N) ∧
      (∀ (N Bd : Set M) (N₁ Bd₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁) →
        (∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1) →
        (∀ x ∈ E.source, x ∈ Bd ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) →
        ∀ x ∈ N, h x ∈ Bd → x ∈ Bd) ∧
      Disjoint (h '' (D '' P)) (D '' Q) ∧
      (∀ (Bd : Set M) (Bd₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ Bd ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) →
        0 < d → 0 < R → ∀ x ∈ Bd,
          (h x ∉ Bd ↔ x ∈ E.source ∧ E x ∈ e.source ∧
            |(e (E x)).2.1| + |(e (E x)).2.2| < 1)) :=
  exists_separated_slide_fwd E hE e he hei hesrc hd hcR hbd hsupp hAt hBt hSK hW hA hB hAB

open Classical in
theorem exists_separated_cell_along_boundary_branch (hD : NormalSingularCellData D BdM B)
    (cb : hD.singularSet.Branch) {W : Set M} {P Pc Q : Set (EuclideanSpace ℝ (Fin 2))}
    {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hbd : b < d)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hAB : D '' P ∩ D '' Q ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hdom : P ∪ Pc = D.domain) (hPpoly : IsPolyhedron P) (hPcpoly : IsPolyhedron Pc)
    (hinjP : InjOn D P) (hinjQ : InjOn D (Q ∩ D ⁻¹' W)) (hPcQ : Pc ∩ D ⁻¹' W ⊆ Q)
    (hseam : ∀ x ∈ P ∩ Pc, D x ∉ W)
    (hclean : doublePointSet D D.domain ∩ W ⊆ hD.singularSet.branchCarrier cb) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ hD.singularSet.branchCarrier cb ⊆ U ∧
      closure U ⊆ W ∧ IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧ MapsTo h U U ∧
      (∀ (N : Set M) (N₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁) →
        (∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1) → MapsTo h N N) ∧
      (∀ (N Bd : Set M) (N₁ Bd₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁) →
        (∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1) →
        (∀ x ∈ E.source, x ∈ Bd ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) →
        ∀ x ∈ N, h x ∈ Bd → x ∈ Bd) ∧
      Disjoint (h '' (D '' P)) (D '' Q) ∧
      IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain ∧
      IsLocallyInjective (D.domain.domRestrict (P.piecewise (h ∘ D) D)) ∧
      (∀ y, (D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' {y}).encard ≤ 2) ∧
      (∀ y ∉ U, P.piecewise (h ∘ D) D ⁻¹' {y} = D ⁻¹' {y}) ∧
      doublePointSet (P.piecewise (h ∘ D) D) D.domain =
        doublePointSet D D.domain \ hD.singularSet.branchCarrier cb ∧
      (∀ (Bd : Set M) (Bd₁ : Set (EuclideanSpace ℝ (Fin 3))),
        (∀ x ∈ E.source, x ∈ Bd ↔ E x ∈ Bd₁) →
        (∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0) →
        0 < d → 0 < R → ∀ x ∈ Bd,
          (h x ∉ Bd ↔ x ∈ E.source ∧ E x ∈ e.source ∧
            |(e (E x)).2.1| + |(e (E x)).2.2| < 1)) := by
  obtain ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hhN, hhrefl, hdisj, hhdisp⟩ :=
    hD.exists_separated_along_boundary_branch cb E hE e he hei hesrc hd hcR hbd hsupp hAt hBt
      hSK hW hA hB hAB
  have hUsub : U ⊆ W := subset_closure.trans hUW
  have hinjQU : InjOn D (Q ∩ D ⁻¹' U) :=
    hinjQ.mono (inter_subset_inter_right _ (preimage_mono hUsub))
  have hPcQU : Pc ∩ D ⁻¹' U ⊆ Q := fun x hx => hPcQ ⟨hx.1, hUsub hx.2⟩
  have hinjPcU : InjOn D (Pc ∩ D ⁻¹' U) := fun x hx z hz hxz =>
    hinjQU ⟨hPcQU hx, hx.2⟩ ⟨hPcQU hz, hz.2⟩ hxz
  have hseamU : ∀ x ∈ P ∩ Pc, D x ∉ closure U := fun x hx hmem => hseam x hx (hUW hmem)
  have hF : IsPLOn 2 3 D (P ∪ Pc) := by rw [hdom]; exact D.isPLOn
  have hloc : IsLocallyInjective ((P ∪ Pc).domRestrict D) := by
    rw [hdom]; exact hD.isLocallyInjective_domRestrict
  have hcard : ∀ y, ((P ∪ Pc) ∩ D ⁻¹' {y}).encard ≤ 2 := by
    rw [hdom]; exact hD.fiber_le_two
  obtain ⟨hgpl, hgloc, hgcard, hgfib⟩ :=
    isPLOn_piecewise_postcomp_of_separated hF hPpoly hPcpoly hloc hcard hinjP hhpl hhinj
      hhfix hseamU hinjPcU
  rw [hdom] at hgpl hgloc hgcard
  refine ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hhN, hhrefl, hdisj, hgpl, hgloc,
    hgcard, hgfib, ?_, hhdisp⟩
  refine doublePointSet_piecewise_postcomp hdom hhinj hhfix hhmap hinjP hinjQU hPcQU hdisj
    hSU ?_
  intro y hy
  exact hclean ⟨hy.1, hUsub hy.2⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchSeparationBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchBoundaryCollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

open Classical in
theorem preimage_boundary_subset_frontier_piecewise_postcomp
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM) :
    D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' BdM ⊆ frontier D.domain := by
  rintro x ⟨hx, hmem⟩
  by_cases hxP : x ∈ P
  · rw [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ hxP] at hmem
    exact hbdpre ⟨hx, hrefl (D x) (hDN hx) hmem⟩
  · rw [Set.mem_preimage, Set.piecewise_eq_of_notMem _ _ _ hxP] at hmem
    exact hbdpre ⟨hx, hmem⟩

open Classical in
theorem image_inter_boundary_subset_image_frontier_piecewise_postcomp
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM) :
    P.piecewise (h ∘ D) D '' D.domain ∩ BdM ⊆
      P.piecewise (h ∘ D) D '' frontier D.domain := by
  rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
  exact ⟨x, preimage_boundary_subset_frontier_piecewise_postcomp hbdpre hDN hrefl ⟨hx, hmem⟩,
    rfl⟩

open Classical in
theorem image_inter_boundary_of_collarExtension
    {D G : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM)
    (hext : EqOn G (P.piecewise (h ∘ D) D) D.domain)
    (houter : Set.range G.boundary ⊆ BdM)
    (hannulus : G '' (G.domain \ D.domain) ∩ BdM ⊆ Set.range G.boundary)
    (hseam : P.piecewise (h ∘ D) D '' frontier D.domain ∩ BdM ⊆ Set.range G.boundary) :
    G '' G.domain ∩ BdM = Set.range G.boundary := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
    by_cases hxD : x ∈ D.domain
    · rw [hext hxD] at hmem ⊢
      refine hseam ⟨⟨x, ?_, rfl⟩, hmem⟩
      exact preimage_boundary_subset_frontier_piecewise_postcomp hbdpre hDN hrefl ⟨hxD, hmem⟩
    · exact hannulus ⟨⟨x, ⟨hx, hxD⟩, rfl⟩, hmem⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨(z : EuclideanSpace ℝ (Fin 2)), G.frontier_subset_domain z.2, rfl⟩,
      houter ⟨z, rfl⟩⟩

theorem range_boundary_subset_of_collarExtension {G : SingularTwoCell M} {BdM B : Set M}
    (houter : Set.range G.boundary ⊆ BdM) (hBdB : BdM ⊆ B) :
    Set.range G.boundary ⊆ B :=
  houter.trans hBdB

namespace NormalSingularCellData

variable [T2Space M] {D : SingularTwoCell M} {BdM B : Set M}

open Classical in
theorem exists_separated_cell_boundary_preimage_along_boundary_branch
    (hD : NormalSingularCellData D BdM B)
    (cb : hD.singularSet.Branch) {W : Set M} {P Pc Q : Set (EuclideanSpace ℝ (Fin 2))}
    {d R a b c : ℝ}
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target)
    (hd : 0 ≤ d) (hcR : c + 2 * d ≤ R) (hbd : b < d)
    (hsupp : slideSupportLong R ⊆ e.target)
    (hAt : slideBandA c ⊆ e.target) (hBt : slideBandQ a b ⊆ e.target)
    (hSK : hD.singularSet.branchCarrier cb ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hW : W ∈ 𝓝ˢ (E.symm '' (e.symm '' slideSupportLong R)))
    (hA : D '' P ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandA c))
    (hB : D '' Q ∩ E.symm '' (e.symm '' slideSupportLong R) ⊆
      E.symm '' (e.symm '' slideBandQ a b))
    (hAB : D '' P ∩ D '' Q ⊆ E.symm '' (e.symm '' slideSupportLong R))
    (hdom : P ∪ Pc = D.domain) (hPpoly : IsPolyhedron P) (hPcpoly : IsPolyhedron Pc)
    (hinjP : InjOn D P) (hinjQ : InjOn D (Q ∩ D ⁻¹' W)) (hPcQ : Pc ∩ D ⁻¹' W ⊆ Q)
    (hseam : ∀ x ∈ P ∩ Pc, D x ∉ W)
    (hclean : doublePointSet D D.domain ∩ W ⊆ hD.singularSet.branchCarrier cb)
    {N : Set M} {N₁ Bd₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hNE : ∀ x ∈ E.source, x ∈ N ↔ E x ∈ N₁)
    (hN₁ : ∀ y ∈ e.source, y ∈ N₁ ↔ 0 ≤ (e y).1)
    (hBdE : ∀ x ∈ E.source, x ∈ BdM ↔ E x ∈ Bd₁)
    (hBd₁ : ∀ y ∈ e.source, y ∈ Bd₁ ↔ (e y).1 = 0)
    (hDN : MapsTo D D.domain N)
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hdpos : 0 < d) (hRpos : 0 < R)
    (hconnA : IsConnected (frontier D.domain ∩ P ∩
      {z | D z ∈ E.source ∧ E (D z) ∈ e.source ∧
        |(e (E (D z))).2.1| + |(e (E (D z))).2.2| < 1})) :
    ∃ (U : Set M) (h : M → M), IsOpen U ∧ hD.singularSet.branchCarrier cb ⊆ U ∧
      closure U ⊆ W ∧ IsPL 3 3 h ∧ Function.Injective h ∧ EqOn h id Uᶜ ∧ MapsTo h U U ∧
      Disjoint (h '' (D '' P)) (D '' Q) ∧
      IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain ∧
      IsLocallyInjective (D.domain.domRestrict (P.piecewise (h ∘ D) D)) ∧
      (∀ y, (D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' {y}).encard ≤ 2) ∧
      (∀ y ∉ U, P.piecewise (h ∘ D) D ⁻¹' {y} = D ⁻¹' {y}) ∧
      doublePointSet (P.piecewise (h ∘ D) D) D.domain =
        doublePointSet D D.domain \ hD.singularSet.branchCarrier cb ∧
      D.domain ∩ P.piecewise (h ∘ D) D ⁻¹' BdM ⊆ frontier D.domain ∧
      P.piecewise (h ∘ D) D '' D.domain ∩ BdM ⊆
        P.piecewise (h ∘ D) D '' frontier D.domain ∧
      IsConnected {z | z ∈ frontier D.domain ∧ P.piecewise (h ∘ D) D z ∉ BdM} := by
  obtain ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hhN, hhrefl, hdisj, hgpl, hgloc,
    hgcard, hgfib, hgdouble, hhdisp⟩ :=
    hD.exists_separated_cell_along_boundary_branch cb E hE e he hei hesrc hd hcR hbd hsupp
      hAt hBt hSK hW hA hB hAB hdom hPpoly hPcpoly hinjP hinjQ hPcQ hseam hclean
  have hreflM : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM := hhrefl N BdM N₁ Bd₁ hNE hN₁ hBdE hBd₁
  have hbdfr : ∀ z ∈ frontier D.domain, D z ∈ BdM := by
    intro z hz
    have hmem : D z ∈ Set.range D.boundary := ⟨⟨z, hz⟩, D.boundary_apply ⟨z, hz⟩⟩
    rw [← hD.image_inter_boundary] at hmem
    exact hmem.2
  have hsets : {z | z ∈ frontier D.domain ∧ P.piecewise (h ∘ D) D z ∉ BdM}
      = frontier D.domain ∩ P ∩
        {z | D z ∈ E.source ∧ E (D z) ∈ e.source ∧
          |(e (E (D z))).2.1| + |(e (E (D z))).2.2| < 1} := by
    ext z
    constructor
    · rintro ⟨hzfr, hznot⟩
      by_cases hzP : z ∈ P
      · rw [Set.piecewise_eq_of_mem _ _ _ hzP] at hznot
        exact ⟨⟨hzfr, hzP⟩,
          (hhdisp BdM Bd₁ hBdE hBd₁ hdpos hRpos (D z) (hbdfr z hzfr)).mp hznot⟩
      · rw [Set.piecewise_eq_of_notMem _ _ _ hzP] at hznot
        exact absurd (hbdfr z hzfr) hznot
    · rintro ⟨⟨hzfr, hzP⟩, hzc⟩
      refine ⟨hzfr, ?_⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hzP]
      exact (hhdisp BdM Bd₁ hBdE hBd₁ hdpos hRpos (D z) (hbdfr z hzfr)).mpr hzc
  exact ⟨U, h, hUopen, hSU, hUW, hhpl, hhinj, hhfix, hhmap, hdisj, hgpl, hgloc, hgcard,
    hgfib, hgdouble,
    preimage_boundary_subset_frontier_piecewise_postcomp hbdpre hDN hreflM,
    image_inter_boundary_subset_image_frontier_piecewise_postcomp hbdpre hDN hreflM,
    hsets ▸ hconnA⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchBoundaryCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarBallExterior.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace DifferentialGeometry.Topology.PiecewiseLinear

def planarClamp (x : ℝ) : ℝ := min (max x 0) 1

def planarSweepParam (x y z : ℝ) : ℝ := planarClamp (-(min x (min y z)))

theorem planarClamp_nonneg (x : ℝ) : 0 ≤ planarClamp x :=
  le_min (le_max_right _ _) zero_le_one

theorem planarClamp_le_one (x : ℝ) : planarClamp x ≤ 1 :=
  min_le_right _ _

theorem planarClamp_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : planarClamp x = x := by
  rw [planarClamp, max_eq_left h0, min_eq_left h1]

theorem planarClamp_eq_zero {x : ℝ} (h : x ≤ 0) : planarClamp x = 0 := by
  rw [planarClamp, max_eq_right h]
  exact min_eq_left zero_le_one

theorem planarClamp_eq_one {x : ℝ} (h : 1 ≤ x) : planarClamp x = 1 := by
  rw [planarClamp, max_eq_left (le_trans zero_le_one h), min_eq_right h]

theorem one_sub_planarClamp_le_planarClamp {x y : ℝ} (h : 1 ≤ x + y) :
    1 - planarClamp x ≤ planarClamp y := by
  simp only [planarClamp, min_def, max_def]
  split_ifs <;> linarith

theorem planarSweepParam_nonneg (x y z : ℝ) : 0 ≤ planarSweepParam x y z :=
  planarClamp_nonneg _

theorem planarSweepParam_le_one (x y z : ℝ) : planarSweepParam x y z ≤ 1 :=
  planarClamp_le_one _

theorem planarSweepParam_eq_zero {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    planarSweepParam x y z = 0 := by
  have h : 0 ≤ min x (min y z) := le_min hx (le_min hy hz)
  exact planarClamp_eq_zero (by linarith)

theorem planarSweepParam_eq_one {x y z : ℝ} (h : x = -1 ∨ y = -1 ∨ z = -1) :
    planarSweepParam x y z = 1 := by
  have hle : min x (min y z) ≤ -1 := by
    rcases h with h | h | h
    · exact h ▸ min_le_left _ _
    · exact le_trans (le_trans (min_le_right x _) (min_le_left y z)) h.le
    · exact le_trans (le_trans (min_le_right x _) (min_le_right y z)) h.le
  exact planarClamp_eq_one (by linarith)

theorem coord_add_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) (x y : Plane) :
    b.coord i (x + y) = (b.coord i).linear x + b.coord i y := by
  simpa using (b.coord i).map_vadd' y x

theorem coord_linear_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) (x : Plane) :
    (b.coord i).linear x = b.coord i x - b.coord i 0 := by
  have h := coord_add_of_affineBasis b i x 0
  rw [add_zero] at h
  linarith

theorem coord_sub_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) (x y : Plane) :
    (b.coord i).linear (x - y) = b.coord i x - b.coord i y := by
  rw [map_sub, coord_linear_of_affineBasis, coord_linear_of_affineBasis]
  ring

theorem coord_shift_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (i j k : Fin 3) (w : Plane) :
    b.coord i (w + (b j - b k)) = b.coord i w + (b.coord i (b j) - b.coord i (b k)) := by
  have he : w + (b j - b k) = (b j - b k) + w := by abel
  rw [he, coord_add_of_affineBasis, coord_sub_of_affineBasis]
  ring

theorem coord_combo_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) (a a' : ℝ) :
    b.coord i (b 0 + a • (b 1 - b 0) + a' • (b 2 - b 0))
      = b.coord i (b 0) + a * (b.coord i (b 1) - b.coord i (b 0))
        + a' * (b.coord i (b 2) - b.coord i (b 0)) := by
  have he : b 0 + a • (b 1 - b 0) + a' • (b 2 - b 0)
      = (a • (b 1 - b 0) + a' • (b 2 - b 0)) + b 0 := by abel
  rw [he, coord_add_of_affineBasis, map_add, map_smul, map_smul, coord_sub_of_affineBasis,
    coord_sub_of_affineBasis]
  simp only [smul_eq_mul]
  ring

theorem forall_three_of_zero_one_two {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) :
    ∀ i, Q i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem or_three_of_exists_fin_three {Q : Fin 3 → Prop} (h : ∃ i, Q i) : Q 0 ∨ Q 1 ∨ Q 2 := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem eq_of_coord_eq_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) {x y : Plane}
    (h0 : b.coord 0 x = b.coord 0 y) (h1 : b.coord 1 x = b.coord 1 y)
    (h2 : b.coord 2 x = b.coord 2 y) : x = y :=
  b.ext_elem (forall_three_of_zero_one_two h0 h1 h2)

theorem coord_sum_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (z : Plane) :
    b.coord 0 z + b.coord 1 z + b.coord 2 z = 1 := by
  have h := b.sum_coord_apply_eq_one z
  rw [Fin.sum_univ_three] at h
  exact h

noncomputable def planarRetract (b : AffineBasis (Fin 3) ℝ Plane) (z : Plane) : Plane :=
  b 0 + planarClamp (b.coord 1 z) • (b 1 - b 0)
    + min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z)) • (b 2 - b 0)

theorem coord_one_planarRetract (b : AffineBasis (Fin 3) ℝ Plane) (z : Plane) :
    b.coord 1 (planarRetract b z) = planarClamp (b.coord 1 z) := by
  have k0 : b.coord 1 (b 0) = 0 := b.coord_apply_ne (by decide)
  have k1 : b.coord 1 (b 1) = 1 := b.coord_apply_eq 1
  have k2 : b.coord 1 (b 2) = 0 := b.coord_apply_ne (by decide)
  rw [planarRetract, coord_combo_of_affineBasis, k0, k1, k2]
  ring

theorem coord_two_planarRetract (b : AffineBasis (Fin 3) ℝ Plane) (z : Plane) :
    b.coord 2 (planarRetract b z)
      = min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z)) := by
  have k0 : b.coord 2 (b 0) = 0 := b.coord_apply_ne (by decide)
  have k1 : b.coord 2 (b 1) = 0 := b.coord_apply_ne (by decide)
  have k2 : b.coord 2 (b 2) = 1 := b.coord_apply_eq 2
  rw [planarRetract, coord_combo_of_affineBasis, k0, k1, k2]
  ring

theorem coord_zero_planarRetract (b : AffineBasis (Fin 3) ℝ Plane) (z : Plane) :
    b.coord 0 (planarRetract b z)
      = 1 - planarClamp (b.coord 1 z)
        - min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z)) := by
  have k0 : b.coord 0 (b 0) = 1 := b.coord_apply_eq 0
  have k1 : b.coord 0 (b 1) = 0 := b.coord_apply_ne (by decide)
  have k2 : b.coord 0 (b 2) = 0 := b.coord_apply_ne (by decide)
  rw [planarRetract, coord_combo_of_affineBasis, k0, k1, k2]
  ring

theorem coord_nonneg_planarRetract (b : AffineBasis (Fin 3) ℝ Plane) (z : Plane) (i : Fin 3) :
    0 ≤ b.coord i (planarRetract b z) := by
  have hmin : min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z))
      ≤ 1 - planarClamp (b.coord 1 z) := min_le_right _ _
  have hmin0 : 0 ≤ min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z)) :=
    le_min (planarClamp_nonneg _) (by linarith [planarClamp_le_one (b.coord 1 z)])
  refine forall_three_of_zero_one_two (Q := fun i => 0 ≤ b.coord i (planarRetract b z)) ?_ ?_ ?_ i
  · rw [coord_zero_planarRetract]; linarith
  · rw [coord_one_planarRetract]; exact planarClamp_nonneg _
  · rw [coord_two_planarRetract]; exact hmin0

theorem planarRetract_eq_self (b : AffineBasis (Fin 3) ℝ Plane) {z : Plane}
    (hz : ∀ i, 0 ≤ b.coord i z) : planarRetract b z = z := by
  have hs := coord_sum_of_affineBasis b z
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have hc1 : planarClamp (b.coord 1 z) = b.coord 1 z := planarClamp_eq_self h1 (by linarith)
  have hc2 : planarClamp (b.coord 2 z) = b.coord 2 z := planarClamp_eq_self h2 (by linarith)
  have hm : min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z)) = b.coord 2 z := by
    rw [hc1, hc2]
    exact min_eq_left (by linarith)
  refine eq_of_coord_eq_of_affineBasis b ?_ ?_ ?_
  · rw [coord_zero_planarRetract, hm, hc1]; linarith
  · rw [coord_one_planarRetract, hc1]
  · rw [coord_two_planarRetract, hm]

theorem exists_coord_eq_zero_planarRetract (b : AffineBasis (Fin 3) ℝ Plane) {z : Plane}
    (hz : ∃ i, b.coord i z < 0) : ∃ i, b.coord i (planarRetract b z) = 0 := by
  have hs := coord_sum_of_affineBasis b z
  rcases or_three_of_exists_fin_three hz with h | h | h
  · refine ⟨0, ?_⟩
    have hle : 1 - planarClamp (b.coord 1 z) ≤ planarClamp (b.coord 2 z) :=
      one_sub_planarClamp_le_planarClamp (by linarith)
    rw [coord_zero_planarRetract, min_eq_right hle]
    ring
  · refine ⟨1, ?_⟩
    rw [coord_one_planarRetract, planarClamp_eq_zero h.le]
  · refine ⟨2, ?_⟩
    rw [coord_two_planarRetract, planarClamp_eq_zero h.le]
    exact min_eq_left (by linarith [planarClamp_le_one (b.coord 1 z)])

theorem exists_frontier_preimage_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) {w : Plane}
    (hw0 : ∀ i, 0 ≤ b.coord i w) (hwex : ∃ i, b.coord i w = 0) :
    ∃ z : Plane, (∀ i, -1 ≤ b.coord i z) ∧ (∃ i, b.coord i z = -1) ∧ planarRetract b z = w := by
  have hs := coord_sum_of_affineBasis b w
  have h0 := hw0 0
  have h1 := hw0 1
  have h2 := hw0 2
  have e00 : b.coord 0 (b 0) = 1 := b.coord_apply_eq 0
  have e01 : b.coord 0 (b 1) = 0 := b.coord_apply_ne (by decide)
  have e02 : b.coord 0 (b 2) = 0 := b.coord_apply_ne (by decide)
  have e10 : b.coord 1 (b 0) = 0 := b.coord_apply_ne (by decide)
  have e11 : b.coord 1 (b 1) = 1 := b.coord_apply_eq 1
  have e12 : b.coord 1 (b 2) = 0 := b.coord_apply_ne (by decide)
  have e20 : b.coord 2 (b 0) = 0 := b.coord_apply_ne (by decide)
  have e21 : b.coord 2 (b 1) = 0 := b.coord_apply_ne (by decide)
  have e22 : b.coord 2 (b 2) = 1 := b.coord_apply_eq 2
  rcases or_three_of_exists_fin_three hwex with h | h | h
  · refine ⟨w + (b 2 - b 0), ?_, ?_, ?_⟩
    · refine forall_three_of_zero_one_two ?_ ?_ ?_
      · rw [coord_shift_of_affineBasis, e02, e00]; linarith
      · rw [coord_shift_of_affineBasis, e12, e10]; linarith
      · rw [coord_shift_of_affineBasis, e22, e20]; linarith
    · exact ⟨0, by rw [coord_shift_of_affineBasis, e02, e00]; linarith⟩
    · have c1 : b.coord 1 (w + (b 2 - b 0)) = b.coord 1 w := by
        rw [coord_shift_of_affineBasis, e12, e10]; ring
      have c2 : b.coord 2 (w + (b 2 - b 0)) = b.coord 2 w + 1 := by
        rw [coord_shift_of_affineBasis, e22, e20]; ring
      have hc1 : planarClamp (b.coord 1 (w + (b 2 - b 0))) = b.coord 1 w := by
        rw [c1]; exact planarClamp_eq_self h1 (by linarith)
      have hc2 : planarClamp (b.coord 2 (w + (b 2 - b 0))) = 1 := by
        rw [c2]; exact planarClamp_eq_one (by linarith)
      have hm : min (planarClamp (b.coord 2 (w + (b 2 - b 0))))
          (1 - planarClamp (b.coord 1 (w + (b 2 - b 0)))) = 1 - b.coord 1 w := by
        rw [hc1, hc2]
        exact min_eq_right (by linarith)
      refine eq_of_coord_eq_of_affineBasis b ?_ ?_ ?_
      · rw [coord_zero_planarRetract, hm, hc1]; linarith
      · rw [coord_one_planarRetract, hc1]
      · rw [coord_two_planarRetract, hm]; linarith
  · refine ⟨w + (b 0 - b 1), ?_, ?_, ?_⟩
    · refine forall_three_of_zero_one_two ?_ ?_ ?_
      · rw [coord_shift_of_affineBasis, e00, e01]; linarith
      · rw [coord_shift_of_affineBasis, e10, e11]; linarith
      · rw [coord_shift_of_affineBasis, e20, e21]; linarith
    · exact ⟨1, by rw [coord_shift_of_affineBasis, e10, e11]; linarith⟩
    · have c1 : b.coord 1 (w + (b 0 - b 1)) = b.coord 1 w - 1 := by
        rw [coord_shift_of_affineBasis, e10, e11]; ring
      have c2 : b.coord 2 (w + (b 0 - b 1)) = b.coord 2 w := by
        rw [coord_shift_of_affineBasis, e20, e21]; ring
      have hc1 : planarClamp (b.coord 1 (w + (b 0 - b 1))) = 0 := by
        rw [c1]; exact planarClamp_eq_zero (by linarith)
      have hc2 : planarClamp (b.coord 2 (w + (b 0 - b 1))) = b.coord 2 w := by
        rw [c2]; exact planarClamp_eq_self h2 (by linarith)
      have hm : min (planarClamp (b.coord 2 (w + (b 0 - b 1))))
          (1 - planarClamp (b.coord 1 (w + (b 0 - b 1)))) = b.coord 2 w := by
        rw [hc1, hc2]
        exact min_eq_left (by linarith)
      refine eq_of_coord_eq_of_affineBasis b ?_ ?_ ?_
      · rw [coord_zero_planarRetract, hm, hc1]; linarith
      · rw [coord_one_planarRetract, hc1]; linarith
      · rw [coord_two_planarRetract, hm]
  · refine ⟨w + (b 0 - b 2), ?_, ?_, ?_⟩
    · refine forall_three_of_zero_one_two ?_ ?_ ?_
      · rw [coord_shift_of_affineBasis, e00, e02]; linarith
      · rw [coord_shift_of_affineBasis, e10, e12]; linarith
      · rw [coord_shift_of_affineBasis, e20, e22]; linarith
    · exact ⟨2, by rw [coord_shift_of_affineBasis, e20, e22]; linarith⟩
    · have c1 : b.coord 1 (w + (b 0 - b 2)) = b.coord 1 w := by
        rw [coord_shift_of_affineBasis, e10, e12]; ring
      have c2 : b.coord 2 (w + (b 0 - b 2)) = b.coord 2 w - 1 := by
        rw [coord_shift_of_affineBasis, e20, e22]; ring
      have hc1 : planarClamp (b.coord 1 (w + (b 0 - b 2))) = b.coord 1 w := by
        rw [c1]; exact planarClamp_eq_self h1 (by linarith)
      have hc2 : planarClamp (b.coord 2 (w + (b 0 - b 2))) = 0 := by
        rw [c2]; exact planarClamp_eq_zero (by linarith)
      have hm : min (planarClamp (b.coord 2 (w + (b 0 - b 2))))
          (1 - planarClamp (b.coord 1 (w + (b 0 - b 2)))) = 0 := by
        rw [hc1, hc2]
        exact min_eq_left (by linarith)
      refine eq_of_coord_eq_of_affineBasis b ?_ ?_ ?_
      · rw [coord_zero_planarRetract, hm, hc1]; linarith
      · rw [coord_one_planarRetract, hc1]
      · rw [coord_two_planarRetract, hm]; linarith

theorem coord_sum_vertices_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) :
    b.coord i (b 0) + b.coord i (b 1) + b.coord i (b 2) = 1 := by
  refine forall_three_of_zero_one_two
    (Q := fun i => b.coord i (b 0) + b.coord i (b 1) + b.coord i (b 2) = 1) ?_ ?_ ?_ i
  · rw [b.coord_apply_eq 0, b.coord_apply_ne (show (0 : Fin 3) ≠ 1 by decide),
      b.coord_apply_ne (show (0 : Fin 3) ≠ 2 by decide)]
    norm_num
  · rw [b.coord_apply_ne (show (1 : Fin 3) ≠ 0 by decide), b.coord_apply_eq 1,
      b.coord_apply_ne (show (1 : Fin 3) ≠ 2 by decide)]
    norm_num
  · rw [b.coord_apply_ne (show (2 : Fin 3) ≠ 0 by decide),
      b.coord_apply_ne (show (2 : Fin 3) ≠ 1 by decide), b.coord_apply_eq 2]
    norm_num

theorem isPiecewiseAffineOn_planarRetract (b : AffineBasis (Fin 3) ℝ Plane) {S : Set Plane}
    (hS : IsPolyhedron S) : IsPiecewiseAffineOn (planarRetract b) S := by
  have hbase : ∀ i : Fin 3, IsPiecewiseAffineOn (fun z => b.coord i z) S :=
    fun i => (isPiecewiseAffineOn_of_affine (b.coord i) isOpen_univ).mono_of_isPolyhedron
      hS (subset_univ _)
  have hconst : ∀ a : ℝ, IsPiecewiseAffineOn (fun _ : Plane => a) S :=
    fun a => (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Plane a)
      isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  have hu : IsPiecewiseAffineOn (fun z => planarClamp (b.coord 1 z)) S :=
    (((hbase 1).max (hconst 0)).min (hconst 1)).congr fun z _ => rfl
  have hw : IsPiecewiseAffineOn (fun z => planarClamp (b.coord 2 z)) S :=
    (((hbase 2).max (hconst 0)).min (hconst 1)).congr fun z _ => rfl
  have honeu : IsPiecewiseAffineOn (fun z => 1 - planarClamp (b.coord 1 z)) S := by
    refine ((hconst 1).add (hu.affine_comp (-AffineMap.id ℝ ℝ))).congr fun z _ => ?_
    simp [sub_eq_add_neg]
  have hv : IsPiecewiseAffineOn
      (fun z => min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z))) S := hw.min honeu
  have h1 : IsPiecewiseAffineOn (fun z => planarClamp (b.coord 1 z) • (b 1 - b 0)) S :=
    (hu.affine_comp (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b 1 - b 0)).toAffineMap)).congr
      fun z _ => rfl
  have h2 : IsPiecewiseAffineOn
      (fun z => min (planarClamp (b.coord 2 z)) (1 - planarClamp (b.coord 1 z)) • (b 2 - b 0)) S :=
    (hv.affine_comp (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b 2 - b 0)).toAffineMap)).congr
      fun z _ => rfl
  have h0 : IsPiecewiseAffineOn (fun _ : Plane => b 0) S :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Plane (b 0))
      isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  exact ((h0.add h1).add h2).congr fun z _ => rfl

theorem isPiecewiseAffineOn_planarSweepParam (b : AffineBasis (Fin 3) ℝ Plane) {S : Set Plane}
    (hS : IsPolyhedron S) :
    IsPiecewiseAffineOn
      (fun z => planarSweepParam (b.coord 0 z) (b.coord 1 z) (b.coord 2 z)) S := by
  have hbase : ∀ i : Fin 3, IsPiecewiseAffineOn (fun z => b.coord i z) S :=
    fun i => (isPiecewiseAffineOn_of_affine (b.coord i) isOpen_univ).mono_of_isPolyhedron
      hS (subset_univ _)
  have hconst : ∀ a : ℝ, IsPiecewiseAffineOn (fun _ : Plane => a) S :=
    fun a => (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Plane a)
      isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  have hmin3 : IsPiecewiseAffineOn
      (fun z => min (b.coord 0 z) (min (b.coord 1 z) (b.coord 2 z))) S :=
    (hbase 0).min ((hbase 1).min (hbase 2))
  exact (((hmin3.affine_comp (-AffineMap.id ℝ ℝ)).max (hconst 0)).min (hconst 1)).congr
    fun z _ => rfl

theorem exists_isPLBall_two_exteriorBall_of_affineBasis (b : AffineBasis (Fin 3) ℝ Plane) :
    ∃ C' : Set Plane, IsPLBall 2 C' ∧ IsPolyhedron C' ∧
      (∀ z, z ∈ C' ↔ ∀ i, -1 ≤ b.coord i z) ∧
      (∀ z, z ∈ interior C' ↔ ∀ i, -1 < b.coord i z) ∧
      (∀ z, z ∈ frontier C' ↔ (∀ i, -1 ≤ b.coord i z) ∧ ∃ i, b.coord i z = -1) := by
  have hCball : IsPLBall 2 (convexHull ℝ (Set.range b)) :=
    isPLBall_two_of_isTriangle ⟨b, b.ind, rfl⟩
  have hCpoly : IsPolyhedron (convexHull ℝ (Set.range b)) := hCball.isPolyhedron
  have hCclosed : IsClosed (convexHull ℝ (Set.range b)) := hCpoly.isCompact.isClosed
  have hCset : convexHull ℝ (Set.range b) = {z : Plane | ∀ i, 0 ≤ b.coord i z} :=
    b.convexHull_eq_nonneg_coord
  have hCint : interior (convexHull ℝ (Set.range b)) = {z : Plane | ∀ i, 0 < b.coord i z} :=
    b.interior_convexHull
  have hcc : ∀ i : Fin 3, b.coord i ((3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) = (3 : ℝ)⁻¹ := by
    intro i
    have h0 := coord_add_of_affineBasis b i ((3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) 0
    rw [add_zero] at h0
    have h1 : (b.coord i).linear ((3 : ℝ)⁻¹ • (b 0 + b 1 + b 2))
        = (3 : ℝ)⁻¹ * ((b.coord i).linear (b 0) + (b.coord i).linear (b 1)
          + (b.coord i).linear (b 2)) := by
      rw [map_smul, map_add, map_add]
      simp only [smul_eq_mul]
    have e0 := coord_linear_of_affineBasis b i (b 0)
    have e1 := coord_linear_of_affineBasis b i (b 1)
    have e2 := coord_linear_of_affineBasis b i (b 2)
    have hs := coord_sum_vertices_of_affineBasis b i
    rw [h0, h1, e0, e1, e2]
    linarith
  set dil : Plane →ᵃ[ℝ] Plane :=
    AffineMap.homothety ((3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) (4 : ℝ) with hdildef
  set shr : Plane →ᵃ[ℝ] Plane :=
    AffineMap.homothety ((3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) (4 : ℝ)⁻¹ with hshrdef
  have hdilapp : ∀ z : Plane,
      dil z = (4 : ℝ) • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) + (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2) := by
    intro z; rw [hdildef]; simp [AffineMap.homothety_apply]
  have hshrapp : ∀ z : Plane,
      shr z = (4 : ℝ)⁻¹ • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2))
        + (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2) := by
    intro z; rw [hshrdef]; simp [AffineMap.homothety_apply]
  have hleft : ∀ z : Plane, shr (dil z) = z := by
    intro z
    rw [hshrapp, hdilapp]
    have hz : (4 : ℝ) • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) + (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)
        - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2) = (4 : ℝ) • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) := by
      abel
    rw [hz, smul_smul]
    norm_num
  have hright : ∀ z : Plane, dil (shr z) = z := by
    intro z
    rw [hdilapp, hshrapp]
    have hz : (4 : ℝ)⁻¹ • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) + (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)
        - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2) = (4 : ℝ)⁻¹ • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2)) := by
      abel
    rw [hz, smul_smul]
    norm_num
  have hdilcoord : ∀ (i : Fin 3) (z : Plane), b.coord i (dil z) = 4 * b.coord i z - 1 := by
    intro i z
    rw [hdilapp]
    have h0 := coord_add_of_affineBasis b i
      ((4 : ℝ) • (z - (3 : ℝ)⁻¹ • (b 0 + b 1 + b 2))) ((3 : ℝ)⁻¹ • (b 0 + b 1 + b 2))
    rw [h0, map_smul, coord_sub_of_affineBasis, hcc i]
    simp only [smul_eq_mul]
    ring
  set dilHomeo : Plane ≃ₜ Plane :=
    { toFun := dil
      invFun := shr
      left_inv := hleft
      right_inv := hright
      continuous_toFun := dil.continuous_of_finiteDimensional
      continuous_invFun := shr.continuous_of_finiteDimensional } with hdilHdef
  have hdilH : ∀ z : Plane, dilHomeo z = dil z := fun _ => rfl
  refine ⟨dilHomeo '' convexHull ℝ (Set.range b), ?_, ?_, ?_, ?_, ?_⟩
  · refine hCball.of_isPLHomeomorphOn (f := dil) ⟨?_, ?_, ?_⟩
    · refine ⟨fun x hx => ⟨x, hx, rfl⟩, ?_, ?_⟩
      · intro x _ y _ hxy
        have hc2 := congrArg shr hxy
        rwa [hleft, hleft] at hc2
      · rintro y ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
    · exact (isPiecewiseAffineOn_of_affine dil isOpen_univ).mono_of_isPolyhedron
        hCpoly (subset_univ _)
    · have hbij : BijOn dil (convexHull ℝ (Set.range b)) (dilHomeo '' convexHull ℝ (Set.range b)) :=
        by
        refine ⟨fun x hx => ⟨x, hx, rfl⟩, ?_, ?_⟩
        · intro x _ y _ hxy
          have hc2 := congrArg shr hxy
          rwa [hleft, hleft] at hc2
        · rintro y ⟨w, hw, rfl⟩
          exact ⟨w, hw, rfl⟩
      have hpoly : IsPolyhedron (dilHomeo '' convexHull ℝ (Set.range b)) := by
        have himg := hCpoly.image_of_isPiecewiseAffineOn
          ((isPiecewiseAffineOn_of_affine dil isOpen_univ).mono_of_isPolyhedron
            hCpoly (subset_univ _)) hbij.injOn
        rwa [hbij.image_eq] at himg
      refine ((isPiecewiseAffineOn_of_affine shr isOpen_univ).mono_of_isPolyhedron
        hpoly (subset_univ _)).congr fun y hy => ?_
      obtain ⟨w, hw, hwy⟩ := hy
      have h2 : Function.invFunOn dil (convexHull ℝ (Set.range b)) y = w := by
        rw [← hwy]
        exact hbij.injOn.leftInvOn_invFunOn hw
      rw [h2, ← hwy, hdilH, hleft]
  · have hbij : BijOn dil (convexHull ℝ (Set.range b)) (dilHomeo '' convexHull ℝ (Set.range b)) :=
      by
      refine ⟨fun x hx => ⟨x, hx, rfl⟩, ?_, ?_⟩
      · intro x _ y _ hxy
        have hc2 := congrArg shr hxy
        rwa [hleft, hleft] at hc2
      · rintro y ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
    have himg := hCpoly.image_of_isPiecewiseAffineOn
      ((isPiecewiseAffineOn_of_affine dil isOpen_univ).mono_of_isPolyhedron
        hCpoly (subset_univ _)) hbij.injOn
    rwa [hbij.image_eq] at himg
  · intro z
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      rw [hCset] at hw
      rw [hdilH, hdilcoord]
      have hwi := hw i
      linarith
    · intro hz
      refine ⟨shr z, ?_, ?_⟩
      · rw [hCset]
        intro i
        have hd := hdilcoord i (shr z)
        rw [hright] at hd
        have hi := hz i
        linarith
      · rw [hdilH]; exact hright z
  · intro z
    rw [← dilHomeo.image_interior, hCint]
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      rw [hdilH, hdilcoord]
      have hwi := hw i
      linarith
    · intro hz
      refine ⟨shr z, ?_, ?_⟩
      · intro i
        have hd := hdilcoord i (shr z)
        rw [hright] at hd
        have hi := hz i
        linarith
      · rw [hdilH]; exact hright z
  · intro z
    have hC'closed : IsClosed (dilHomeo '' convexHull ℝ (Set.range b)) :=
      dilHomeo.isClosedMap _ hCclosed
    have hmem : ∀ y : Plane, y ∈ dilHomeo '' convexHull ℝ (Set.range b) ↔ ∀ i, -1 ≤ b.coord i y :=
        by
      intro y
      constructor
      · rintro ⟨w, hw, rfl⟩ i
        rw [hCset] at hw
        rw [hdilH, hdilcoord]
        have hwi := hw i
        linarith
      · intro hy
        refine ⟨shr y, ?_, ?_⟩
        · rw [hCset]
          intro i
          have hd := hdilcoord i (shr y)
          rw [hright] at hd
          have hi := hy i
          linarith
        · rw [hdilH]; exact hright y
    have hmemint : ∀ y : Plane,
        y ∈ interior (dilHomeo '' convexHull ℝ (Set.range b)) ↔ ∀ i, -1 < b.coord i y := by
      intro y
      rw [← dilHomeo.image_interior, hCint]
      constructor
      · rintro ⟨w, hw, rfl⟩ i
        rw [hdilH, hdilcoord]
        have hwi := hw i
        linarith
      · intro hy
        refine ⟨shr y, ?_, ?_⟩
        · intro i
          have hd := hdilcoord i (shr y)
          rw [hright] at hd
          have hi := hy i
          linarith
        · rw [hdilH]; exact hright y
    rw [hC'closed.frontier_eq, Set.mem_sdiff, hmem z, hmemint z]
    constructor
    · rintro ⟨hone, htwo⟩
      refine ⟨hone, ?_⟩
      by_contra hcon
      push Not at hcon
      exact htwo fun i => lt_of_le_of_ne (hone i) (Ne.symm (hcon i))
    · rintro ⟨hone, i, hi⟩
      exact ⟨hone, fun htwo => absurd (htwo i) (by rw [hi]; exact lt_irrefl _)⟩

theorem exists_exteriorCollapse_of_isTriangle {C : Set Plane} (hC : IsTriangle C) :
    ∃ (C' : Set Plane) (r : Plane → Plane) (t : Plane → ℝ),
      IsPLBall 2 C' ∧ C ⊆ interior C' ∧
      IsPiecewiseAffineOn r C' ∧ IsPiecewiseAffineOn t C' ∧
      MapsTo r C' C ∧ EqOn r id C ∧ MapsTo r (C' \ C) (frontier C) ∧
      frontier C ⊆ r '' frontier C' ∧
      EqOn t 0 C ∧ EqOn t 1 (frontier C') ∧ ∀ z ∈ C', t z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨p, hp, rfl⟩ := hC
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Plane + 1 := by simp
  have hspan : affineSpan ℝ (Set.range p) = ⊤ :=
    hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard
  set b : AffineBasis (Fin 3) ℝ Plane := ⟨p, hp, hspan⟩ with hbdef
  have hbp : Set.range p = Set.range b := rfl
  obtain ⟨C', hC'ball, hC'poly, hmemC', hmemC'int, hmemC'fr⟩ :=
    exists_isPLBall_two_exteriorBall_of_affineBasis b
  have hCset : convexHull ℝ (Set.range p) = {z : Plane | ∀ i, 0 ≤ b.coord i z} := by
    rw [hbp]
    exact b.convexHull_eq_nonneg_coord
  have hCint : interior (convexHull ℝ (Set.range p)) = {z : Plane | ∀ i, 0 < b.coord i z} := by
    rw [hbp]
    exact b.interior_convexHull
  have hCclosed : IsClosed (convexHull ℝ (Set.range p)) :=
    (isPLBall_two_of_isTriangle ⟨p, hp, rfl⟩).isPolyhedron.isCompact.isClosed
  have hfrC : ∀ z : Plane, z ∈ frontier (convexHull ℝ (Set.range p)) ↔
      (∀ i, 0 ≤ b.coord i z) ∧ ∃ i, b.coord i z = 0 := by
    intro z
    rw [hCclosed.frontier_eq, Set.mem_sdiff, hCint, hCset]
    constructor
    · rintro ⟨hone, htwo⟩
      refine ⟨hone, ?_⟩
      by_contra hcon
      push Not at hcon
      exact htwo fun i => lt_of_le_of_ne (hone i) (Ne.symm (hcon i))
    · rintro ⟨hone, i, hi⟩
      exact ⟨hone, fun htwo => absurd (htwo i) (by rw [hi]; exact lt_irrefl _)⟩
  refine ⟨C', planarRetract b,
    fun z => planarSweepParam (b.coord 0 z) (b.coord 1 z) (b.coord 2 z),
    hC'ball, ?_, isPiecewiseAffineOn_planarRetract b hC'poly,
    isPiecewiseAffineOn_planarSweepParam b hC'poly, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hCset] at hz
    exact (hmemC'int z).mpr fun i => by linarith [hz i]
  · intro z _
    rw [hCset]
    exact fun i => coord_nonneg_planarRetract b z i
  · intro z hz
    rw [hCset] at hz
    exact planarRetract_eq_self b hz
  · rintro z ⟨-, hznot⟩
    rw [hCset] at hznot
    have hneg : ∃ i, b.coord i z < 0 := by
      by_contra hcon
      push Not at hcon
      exact hznot fun i => hcon i
    rw [hfrC]
    exact ⟨fun i => coord_nonneg_planarRetract b z i, exists_coord_eq_zero_planarRetract b hneg⟩
  · intro w hw
    rw [hfrC] at hw
    obtain ⟨z, hz1, hz2, hz3⟩ := exists_frontier_preimage_of_affineBasis b hw.1 hw.2
    exact ⟨z, (hmemC'fr z).mpr ⟨hz1, hz2⟩, hz3⟩
  · intro z hz
    rw [hCset] at hz
    simp only [Pi.zero_apply]
    exact planarSweepParam_eq_zero (hz 0) (hz 1) (hz 2)
  · intro z hz
    rw [hmemC'fr] at hz
    simp only [Pi.one_apply]
    exact planarSweepParam_eq_one (or_three_of_exists_fin_three hz.2)
  · intro z _
    exact ⟨planarSweepParam_nonneg _ _ _, planarSweepParam_le_one _ _ _⟩

theorem exists_exteriorCollapse_of_isPLBall_two {D : Set Plane} (hD : IsPLBall 2 D) :
    ∃ (D' : Set Plane) (r : Plane → Plane) (t : Plane → ℝ),
      IsPLBall 2 D' ∧ D ⊆ interior D' ∧
      IsPiecewiseAffineOn r D' ∧ IsPiecewiseAffineOn t D' ∧
      MapsTo r D' D ∧ EqOn r id D ∧ MapsTo r (D' \ D) (frontier D) ∧
      frontier D ⊆ r '' frontier D' ∧
      EqOn t 0 D ∧ EqOn t 1 (frontier D') ∧ ∀ z ∈ D', t z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h, C, hCtri, hhpl, hhD, -, -⟩ :=
    exists_isPLHomeomorphOn_straighten_of_isPLBall_two hD isOpen_univ (subset_univ _)
  obtain ⟨C', r, t, hC'ball, hCsub, hrpl, htpl, hrmaps, hrid, hrfr, hfrsub, ht0, ht1, hticc⟩ :=
    exists_exteriorCollapse_of_isTriangle hCtri
  have hinvEq : Function.invFunOn (⇑h) univ = fun y => h.symm y := by
    funext y
    have hmem : ∃ a ∈ (univ : Set Plane), h a = y := ⟨h.symm y, mem_univ _, h.apply_symm_apply y⟩
    have hval := Function.invFunOn_eq hmem
    exact h.injective (by rw [hval, h.apply_symm_apply])
  have hsymmpl : IsPiecewiseAffineOn (fun y => h.symm y) univ :=
    hhpl.2.2.congr fun y _ => (congrFun hinvEq y).symm
  have hDpre : D = ⇑h ⁻¹' C := by
    rw [← hhD]
    ext x
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => (h.injective hyx) ▸ hy⟩
  have hpreimage : ⇑h ⁻¹' C' = (fun y => h.symm y) '' C' := by
    ext x
    constructor
    · intro hx
      exact ⟨h x, hx, h.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [mem_preimage, h.apply_symm_apply]
  have hD'ball : IsPLBall 2 (⇑h ⁻¹' C') := by
    rw [hpreimage]
    refine hC'ball.of_isPLHomeomorphOn (f := fun y => h.symm y) ⟨?_, ?_, ?_⟩
    · exact (h.symm.injective.injOn.mono (subset_univ C')).bijOn_image
    · exact hsymmpl.mono_of_isPolyhedron hC'ball.isPolyhedron (subset_univ _)
    · have hinj : InjOn (fun y => h.symm y) C' := h.symm.injective.injOn.mono (subset_univ C')
      have hpoly : IsPolyhedron ((fun y => h.symm y) '' C') :=
        hC'ball.isPolyhedron.image_of_isPiecewiseAffineOn
          (hsymmpl.mono_of_isPolyhedron hC'ball.isPolyhedron (subset_univ _)) hinj
      refine ((hhpl.2.1.mono_of_isPolyhedron hpoly (subset_univ _))).congr fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := hy
      have hb : BijOn (fun y => h.symm y) C' ((fun y => h.symm y) '' C') := hinj.bijOn_image
      rw [hb.injOn.leftInvOn_invFunOn hw, h.apply_symm_apply]
  have hD'poly : IsPolyhedron (⇑h ⁻¹' C') := hD'ball.isPolyhedron
  have hhD' : IsPiecewiseAffineOn (⇑h) (⇑h ⁻¹' C') :=
    hhpl.2.1.mono_of_isPolyhedron hD'poly (subset_univ _)
  have hfrD : frontier D = ⇑h ⁻¹' frontier C := by
    rw [hDpre, h.preimage_frontier]
  have hfrD' : frontier (⇑h ⁻¹' C') = ⇑h ⁻¹' frontier C' := (h.preimage_frontier C').symm
  refine ⟨⇑h ⁻¹' C', fun z => h.symm (r (h z)), fun z => t (h z), hD'ball, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← h.preimage_interior]
    rw [hDpre] at hx
    exact hCsub hx
  · have h1 : IsPiecewiseAffineOn (r ∘ ⇑h) (⇑h ⁻¹' C' ∩ ⇑h ⁻¹' C') := hrpl.comp hhD'
    rw [inter_self] at h1
    have h2 : IsPiecewiseAffineOn ((fun y => h.symm y) ∘ (r ∘ ⇑h))
        (⇑h ⁻¹' C' ∩ (r ∘ ⇑h) ⁻¹' univ) := hsymmpl.comp h1
    rw [preimage_univ, inter_univ] at h2
    exact h2.congr fun z _ => rfl
  · have h1 : IsPiecewiseAffineOn (t ∘ ⇑h) (⇑h ⁻¹' C' ∩ ⇑h ⁻¹' C') := htpl.comp hhD'
    rw [inter_self] at h1
    exact h1.congr fun z _ => rfl
  · intro z hz
    rw [hDpre, mem_preimage, h.apply_symm_apply]
    exact hrmaps hz
  · intro z hz
    rw [hDpre, mem_preimage] at hz
    change h.symm (r (h z)) = z
    rw [hrid hz]
    exact h.symm_apply_apply z
  · rintro z ⟨hz1, hz2⟩
    rw [hDpre, mem_preimage] at hz2
    rw [hfrD, mem_preimage, h.apply_symm_apply]
    exact hrfr ⟨hz1, hz2⟩
  · intro w hw
    rw [hfrD, mem_preimage] at hw
    obtain ⟨y, hy, hyw⟩ := hfrsub hw
    refine ⟨h.symm y, ?_, ?_⟩
    · rw [hfrD', mem_preimage, h.apply_symm_apply]
      exact hy
    · change h.symm (r (h (h.symm y))) = w
      rw [h.apply_symm_apply, hyw, h.symm_apply_apply]
  · intro z hz
    rw [hDpre, mem_preimage] at hz
    exact ht0 hz
  · intro z hz
    rw [hfrD', mem_preimage] at hz
    exact ht1 hz
  · intro z hz
    exact hticc (h z) hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarBallExterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchBoundarySweep.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem notMem_of_mem_frontier_of_subset_interior {D G : SingularTwoCell M}
    (hGdom : D.domain ⊆ interior G.domain) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier G.domain) : x ∉ D.domain := by
  intro hxD
  have hmem : x ∈ closure G.domain \ interior G.domain := hx
  exact hmem.2 (hGdom hxD)

theorem range_boundary_subset_boundary_of_boundarySweep {D G : SingularTwoCell M}
    {BdM : Set M} {g : EuclideanSpace ℝ (Fin 2) → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hGdom : D.domain ⊆ interior G.domain)
    (hρfr : MapsTo ρ (G.domain \ D.domain) (frontier D.domain))
    (hτ1 : ∀ x ∈ frontier G.domain, τ x = 1)
    (hGann : ∀ x ∈ G.domain \ D.domain, G x = Φ (g (ρ x)) (τ x))
    (hΦ1 : ∀ z ∈ frontier D.domain, Φ (g z) 1 ∈ BdM) :
    Set.range G.boundary ⊆ BdM := by
  rintro _ ⟨z, rfl⟩
  have hzfr : (z : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain := z.2
  have hzd : (z : EuclideanSpace ℝ (Fin 2)) ∈ G.domain \ D.domain :=
    ⟨G.frontier_subset_domain hzfr, notMem_of_mem_frontier_of_subset_interior hGdom hzfr⟩
  rw [SingularTwoCell.boundary_apply, hGann _ hzd, hτ1 _ hzfr]
  exact hΦ1 _ (hρfr hzd)

theorem image_sdiff_inter_boundary_subset_of_boundarySweep {D G : SingularTwoCell M}
    {BdM : Set M} {g : EuclideanSpace ℝ (Fin 2) → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hGdom : D.domain ⊆ interior G.domain)
    (hρfr : MapsTo ρ (G.domain \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier G.domain)
    (hτ1 : ∀ x ∈ frontier G.domain, τ x = 1)
    (hGann : ∀ x ∈ G.domain \ D.domain, G x = Φ (g (ρ x)) (τ x))
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hΦmem : ∀ z ∈ frontier D.domain, ∀ s : ℝ, Φ (g z) s ∈ BdM → g z ∈ BdM ∨ s = 1) :
    G '' (G.domain \ D.domain) ∩ BdM ⊆ Set.range G.boundary := by
  rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
  have hzfr : ρ x ∈ frontier D.domain := hρfr hx
  obtain ⟨x', hx'fr, hx'eq⟩ := hρsurj hzfr
  have hx'd : x' ∈ G.domain \ D.domain :=
    ⟨G.frontier_subset_domain hx'fr, notMem_of_mem_frontier_of_subset_interior hGdom hx'fr⟩
  rw [hGann x hx] at hmem
  have hkey : G x = G x' := by
    rw [hGann x hx, hGann x' hx'd, hx'eq, hτ1 x' hx'fr]
    rcases hΦmem (ρ x) hzfr (τ x) hmem with hbd | hs
    · rw [hΦfix _ hbd, hΦfix _ hbd]
    · rw [hs]
  exact ⟨⟨x', hx'fr⟩, hkey.symm⟩

theorem image_frontier_inter_boundary_subset_of_boundarySweep {D G : SingularTwoCell M}
    {BdM : Set M} {g : EuclideanSpace ℝ (Fin 2) → M}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hGdom : D.domain ⊆ interior G.domain)
    (hρsurj : frontier D.domain ⊆ ρ '' frontier G.domain)
    (hτ1 : ∀ x ∈ frontier G.domain, τ x = 1)
    (hGann : ∀ x ∈ G.domain \ D.domain, G x = Φ (g (ρ x)) (τ x))
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y) :
    g '' frontier D.domain ∩ BdM ⊆ Set.range G.boundary := by
  rintro _ ⟨⟨z, hz, rfl⟩, hmem⟩
  obtain ⟨x', hx'fr, hx'eq⟩ := hρsurj hz
  have hx'd : x' ∈ G.domain \ D.domain :=
    ⟨G.frontier_subset_domain hx'fr, notMem_of_mem_frontier_of_subset_interior hGdom hx'fr⟩
  refine ⟨⟨x', hx'fr⟩, ?_⟩
  change G x' = g z
  rw [hGann x' hx'd, hx'eq, hτ1 x' hx'fr, hΦfix _ hmem]

open Classical in
theorem exists_singularTwoCell_of_boundarySweep {D : SingularTwoCell M}
    {g : EuclideanSpace ℝ (Fin 2) → M} {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : M → ℝ → M}
    (hgpl : IsPLOn 2 3 g D.domain) (hΔ' : IsPLBall 2 Δ') (hsub : D.domain ⊆ Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x) (hτ0 : ∀ x ∈ D.domain, τ x = 0)
    (hΦ0 : ∀ y : M, Φ y 0 = y)
    (hann : IsPLOn 2 3 (fun x => Φ (g (ρ x)) (τ x)) (Δ' \ interior D.domain)) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧ (∀ x ∈ D.domain, G x = g x) ∧
      ∀ x ∈ Δ' \ D.domain, G x = Φ (g (ρ x)) (τ x) := by
  have hDclosed : IsClosed D.domain := D.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hΔclosed : IsClosed Δ' := hΔ'.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed (Δ' \ interior D.domain) := hΔclosed.sdiff isOpen_interior
  have hunion : D.domain ∪ (Δ' \ interior D.domain) = Δ' := by
    apply Subset.antisymm
    · exact union_subset hsub Set.sdiff_subset
    · intro x hx
      by_cases hxi : x ∈ interior D.domain
      · exact Or.inl (interior_subset hxi)
      · exact Or.inr ⟨hx, hxi⟩
  have hagree : EqOn g (fun x => Φ (g (ρ x)) (τ x))
      (D.domain ∩ (Δ' \ interior D.domain)) := by
    rintro x ⟨hxD, -⟩
    change g x = Φ (g (ρ x)) (τ x)
    rw [hρid x hxD, hτ0 x hxD, hΦ0]
  have hpl : IsPLOn 2 3 (D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x))) Δ' := by
    have hpiece := hgpl.piecewise_of_isClosed hann hDclosed hQclosed hagree
    rwa [hunion] at hpiece
  refine ⟨⟨Δ', hΔ', D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x)), hpl⟩, rfl, ?_, ?_⟩
  · intro x hx
    change D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x)) x = g x
    exact Set.piecewise_eq_of_mem _ _ _ hx
  · rintro x ⟨-, hx⟩
    change D.domain.piecewise g (fun x => Φ (g (ρ x)) (τ x)) x = Φ (g (ρ x)) (τ x)
    exact Set.piecewise_eq_of_notMem _ _ _ hx

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_exteriorCollapse
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {Φ : M → ℝ → M}
    {Δ' : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain)
    (hΔ'ball : IsPLBall 2 Δ') (hsubint : D.domain ⊆ interior Δ')
    (hρid : ∀ x ∈ D.domain, ρ x = x)
    (hρfr : MapsTo ρ (Δ' \ D.domain) (frontier D.domain))
    (hρsurj : frontier D.domain ⊆ ρ '' frontier Δ')
    (hτ0 : ∀ x ∈ D.domain, τ x = 0) (hτ1 : ∀ x ∈ frontier Δ', τ x = 1)
    (hΦ0 : ∀ y : M, Φ y 0 = y)
    (hΦ1 : ∀ z ∈ frontier D.domain, Φ (P.piecewise (h ∘ D) D z) 1 ∈ BdM)
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hΦmem : ∀ z ∈ frontier D.domain, ∀ s : ℝ,
      Φ (P.piecewise (h ∘ D) D z) s ∈ BdM → P.piecewise (h ∘ D) D z ∈ BdM ∨ s = 1)
    (hann : IsPLOn 2 3 (fun x => Φ (P.piecewise (h ∘ D) D (ρ x)) (τ x))
      (Δ' \ interior D.domain)) :
    ∃ G : SingularTwoCell M, G.domain = Δ' ∧
      EqOn G (P.piecewise (h ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  obtain ⟨G, hGdomeq, hGdisk, hGann⟩ :=
    exists_singularTwoCell_of_boundarySweep hgpl hΔ'ball (hsubint.trans interior_subset)
      hρid hτ0 hΦ0 hann
  have hGsub : D.domain ⊆ interior G.domain := by rw [hGdomeq]; exact hsubint
  have hGannG : ∀ x ∈ G.domain \ D.domain, G x = Φ (P.piecewise (h ∘ D) D (ρ x)) (τ x) := by
    rw [hGdomeq]
    exact hGann
  have hρfrG : MapsTo ρ (G.domain \ D.domain) (frontier D.domain) := by
    rw [hGdomeq]; exact hρfr
  have hρsurjG : frontier D.domain ⊆ ρ '' frontier G.domain := by
    rw [hGdomeq]; exact hρsurj
  have hτ1G : ∀ x ∈ frontier G.domain, τ x = 1 := by rw [hGdomeq]; exact hτ1
  have houter : Set.range G.boundary ⊆ BdM :=
    range_boundary_subset_boundary_of_boundarySweep hGsub hρfrG hτ1G hGannG hΦ1
  have hannulus : G '' (G.domain \ D.domain) ∩ BdM ⊆ Set.range G.boundary :=
    image_sdiff_inter_boundary_subset_of_boundarySweep hGsub hρfrG hρsurjG hτ1G hGannG hΦfix hΦmem
  have hseam : P.piecewise (h ∘ D) D '' frontier D.domain ∩ BdM ⊆ Set.range G.boundary :=
    image_frontier_inter_boundary_subset_of_boundarySweep hGsub hρsurjG hτ1G hGannG hΦfix
  exact ⟨G, hGdomeq, fun x hx => hGdisk x hx, houter,
    image_inter_boundary_of_collarExtension hbdpre hDN hrefl (fun x hx => hGdisk x hx)
      houter hannulus hseam⟩

open Classical in
theorem exists_collarExtension_image_inter_boundary_of_boundarySweep
    {D : SingularTwoCell M} {BdM N : Set M} {h : M → M}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {Φ : M → ℝ → M}
    (hbdpre : D.domain ∩ D ⁻¹' BdM ⊆ frontier D.domain)
    (hDN : MapsTo D D.domain N)
    (hrefl : ∀ x ∈ N, h x ∈ BdM → x ∈ BdM)
    (hgpl : IsPLOn 2 3 (P.piecewise (h ∘ D) D) D.domain)
    (hΦ0 : ∀ y : M, Φ y 0 = y)
    (hΦ1 : ∀ z ∈ frontier D.domain, Φ (P.piecewise (h ∘ D) D z) 1 ∈ BdM)
    (hΦfix : ∀ y ∈ BdM, ∀ s : ℝ, Φ y s = y)
    (hΦmem : ∀ z ∈ frontier D.domain, ∀ s : ℝ,
      Φ (P.piecewise (h ∘ D) D z) s ∈ BdM → P.piecewise (h ∘ D) D z ∈ BdM ∨ s = 1)
    (hann : ∀ (Δ' : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (τ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsPLBall 2 Δ' → D.domain ⊆ interior Δ' →
      IsPiecewiseAffineOn ρ Δ' → IsPiecewiseAffineOn τ Δ' →
      MapsTo ρ Δ' D.domain → (∀ x ∈ D.domain, ρ x = x) →
      MapsTo ρ (Δ' \ D.domain) (frontier D.domain) →
      frontier D.domain ⊆ ρ '' frontier Δ' →
      (∀ x ∈ D.domain, τ x = 0) → (∀ x ∈ frontier Δ', τ x = 1) →
      IsPLOn 2 3 (fun x => Φ (P.piecewise (h ∘ D) D (ρ x)) (τ x)) (Δ' \ interior D.domain)) :
    ∃ G : SingularTwoCell M, D.domain ⊆ G.domain ∧
      EqOn G (P.piecewise (h ∘ D) D) D.domain ∧
      Set.range G.boundary ⊆ BdM ∧
      G '' G.domain ∩ BdM = Set.range G.boundary := by
  obtain ⟨Δ', ρ, τ, hΔ'ball, hsubint, hρpl, hτpl, hρmaps, hρid, hρfr, hρsurj, hτ0, hτ1, -⟩ :=
    exists_exteriorCollapse_of_isPLBall_two D.isPLBall_domain
  have hρid' : ∀ x ∈ D.domain, ρ x = x := fun x hx => hρid hx
  have hτ0' : ∀ x ∈ D.domain, τ x = 0 := fun x hx => by simpa using hτ0 hx
  have hτ1' : ∀ x ∈ frontier Δ', τ x = 1 := fun x hx => by simpa using hτ1 hx
  obtain ⟨G, hGdomeq, hGdisk, houter, himage⟩ :=
    exists_collarExtension_image_inter_boundary_of_exteriorCollapse hbdpre hDN hrefl hgpl
      hΔ'ball hsubint hρid' hρfr hρsurj hτ0' hτ1' hΦ0 hΦ1 hΦfix hΦmem
      (hann Δ' ρ τ hΔ'ball hsubint hρpl hτpl hρmaps hρid' hρfr hρsurj hτ0' hτ1')
  exact ⟨G, by rw [hGdomeq]; exact hsubint.trans interior_subset, hGdisk, houter, himage⟩

theorem isPLOn_comp_isPiecewiseAffineOn_of_mapsTo {n m p : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    {f : EuclideanSpace ℝ (Fin n) → N}
    {μ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {R : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin p))}
    (hf : IsPLOn n m f R) (hμ : IsPiecewiseAffineOn μ S) (hmap : MapsTo μ S R) :
    IsPLOn p m (f ∘ μ) S := by
  intro x hx
  have hfx :=
    (StructureGroupoid.liftPropWithinAt_self_source).mp (hf (μ x) (hmap hx))
  apply (StructureGroupoid.liftPropWithinAt_self_source).mpr
  refine ⟨hfx.1.comp (hμ x hx).continuousWithinAt hmap, ?_⟩
  have hcomp := hfx.2.comp (hμ x hx)
  have hSR : S ∩ μ ⁻¹' R = S := inter_eq_left.mpr hmap
  rw [hSR] at hcomp
  exact IsPiecewiseAffineWithinAt.congr hcomp fun _ _ => rfl

theorem isPLOn_of_isPiecewiseAffineOn_factorization {n m p : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    {f : EuclideanSpace ℝ (Fin n) → N}
    {μ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin p) → N}
    {R : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin p))}
    (hf : IsPLOn n m f R) (hμ : IsPiecewiseAffineOn μ S) (hmap : MapsTo μ S R)
    (hF : ∀ x ∈ S, F x = f (μ x)) : IsPLOn p m F S := by
  intro x hx
  exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
    (isPLOn_comp_isPiecewiseAffineOn_of_mapsTo hf hμ hmap x hx) (fun y hy => hF y hy) hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchBoundarySweep.lean ======
