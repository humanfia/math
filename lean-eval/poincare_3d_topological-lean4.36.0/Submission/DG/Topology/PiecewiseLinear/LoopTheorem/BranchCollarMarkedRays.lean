-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarRayOwnership.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarMarkedRays.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DerivedIntervalLink
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarFibers
import Submission.DG.Topology.Covering.SheetTrace
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSides
import Submission.DG.Topology.PiecewiseLinear.FourSpokeLabels

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_derived_collar_arm_parameters (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι) (hPL : IsPiecewiseAffineOn (ι ∘ D) D.domain)
    {c : hD.singularSet.Branch} {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (haR : {ι (D a)} ∈ R.faces)
    (hpos : (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (ρ (a, t)))) '' Icc 0 1)).space =
        (fun t : ℝ => ι (D (ρ (a, t)))) '' Icc 0 1)
    (hneg : (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (ρ (a, t)))) '' Icc (-1) 0)).space =
        (fun t : ℝ => ι (D (ρ (a, t)))) '' Icc (-1) 0) :
    ∃ vP ∈ Ioc (0 : ℝ) 1, ∃ vM ∈ Ico (-1 : ℝ) 0,
      (derivedNeighborhoodCellBase R {ι (D a)}).space ∩
        ((fun t : ℝ => ι (D (ρ (a, t)))) '' Icc 0 1) = {ι (D (ρ (a, vP)))} ∧
      (derivedNeighborhoodCellBase R {ι (D a)}).space ∩
        ((fun t : ℝ => ι (D (ρ (a, t)))) '' Icc (-1) 0) = {ι (D (ρ (a, vM)))} := by
  let F : ℝ → E := fun t => ι (D (ρ (a, t)))
  have hF := hD.isPLHomeomorphOn_collarFiber hι hPL hρ ha
  have hF0 : F 0 = ι (D a) := congrArg (ι ∘ D) (hρ.2.2.2.2.2.2.1 a ha)
  let AP := PiecewiseLinear.restrict R (F '' Icc 0 1)
  let AM := PiecewiseLinear.restrict R (F '' Icc (-1) 0)
  let _ : Finite AP.faces := (restrict_faces_finite R _).to_subtype
  let _ : Finite AM.faces := (restrict_faces_finite R _).to_subtype
  have hFP : IsPLHomeomorphOn F (Icc 0 1) AP.space := by
    rw [show AP.space = F '' Icc 0 1 from hpos]
    exact hF.restrict isHPolytope_Icc.isPolyhedron
      (Icc_subset_Icc (by norm_num) le_rfl)
  have hFM : IsPLHomeomorphOn F (Icc (-1) 0) AM.space := by
    rw [show AM.space = F '' Icc (-1) 0 from hneg]
    exact hF.restrict isHPolytope_Icc.isPolyhedron
      (Icc_subset_Icc le_rfl (by norm_num))
  obtain ⟨vP, hvP, hneP, hlinkP⟩ := exists_derived_interval_link_parameter R AP
    (restrict_faces_subset R _) (by norm_num : (0 : ℝ) < 1) hFP haR (Or.inl hF0.symm)
  obtain ⟨vM, hvM, hneM, hlinkM⟩ := exists_derived_interval_link_parameter R AM
    (restrict_faces_subset R _) (by norm_num : (-1 : ℝ) < 0) hFM haR (Or.inr hF0.symm)
  have hP : 0 < vP := lt_of_le_of_ne hvP.1 fun h => hneP ((congrArg F h.symm).trans hF0)
  have hM : vM < 0 := lt_of_le_of_ne hvM.2 fun h => hneM ((congrArg F h).trans hF0)
  exact ⟨vP, ⟨hP, hvP.2⟩, vM, ⟨hvM.1, hM⟩, by rwa [hpos] at hlinkP, by rwa [hneg] at hlinkM⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem collar_arm_inter_branchCarrier (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι)
    {c : hD.singularSet.Branch} {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) {I : Set ℝ}
    (hI : I ⊆ Icc (-1 : ℝ) 1) (h0 : (0 : ℝ) ∈ I) :
    ((fun t : ℝ => ι (D (ρ (a, t)))) '' I) ∩ ι '' hD.singularSet.branchCarrier c =
      {ι (D a)} := by
  have hρ0 : ρ (a, 0) = a := hρ.2.2.2.2.2.2.1 a ha
  ext y
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, z, hz, hzy⟩
    have heq : z = D (ρ (a, t)) := hι hzy
    have ht0 : t = 0 := (hD.mem_branchCarrier_collarFiber_iff hρ ha (hI ht)).mp (heq ▸ hz)
    change ι (D (ρ (a, t))) = ι (D a)
    rw [ht0, hρ0]
  · rintro rfl
    refine ⟨⟨0, h0, congrArg (ι ∘ D) hρ0⟩, D a, ?_, rfl⟩
    exact (show a ∈ hD.branchPreimage c from hρ.1.symm ▸ ha).2

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarRayOwnership.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_derived_collar_ray_in_source_sheet (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι) (hPL : IsPiecewiseAffineOn (ι ∘ D) D.domain)
    {c : hD.singularSet.Branch} {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (haR : {ι (D a)} ∈ R.faces) (positive : Bool)
    (harm : (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (ρ (a, t)))) ''
        (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))).space =
      (fun t : ℝ => ι (D (ρ (a, t)))) ''
        (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (haA : a ∈ A)
    (hpre : ∀ x ∈ D.domain, ι (D x) ∈ (derivedNeighborhoodCell R {ι (D a)}).space → x ∈ A ∪ B) :
    ∃ v ∈ Icc (-1 : ℝ) 1, (if positive then 0 < v else v < 0) ∧
      ρ (a, v) ∈ A ∩ collarHalf J ρ positive ∧
      (derivedNeighborhoodCellBase R {ι (D a)}).space ∩
        ((fun t : ℝ => ι (D (ρ (a, t)))) ''
          (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0)) = {ι (D (ρ (a, v)))} := by
  let F : ℝ → E := fun t => ι (D (ρ (a, t)))
  let l : ℝ := if positive then 0 else -1
  let u : ℝ := if positive then 1 else 0
  have hlu : l < u := by cases positive <;> norm_num [l, u]
  have hI : Icc l u = (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) := by
    cases positive <;> rfl
  have hIsub : Icc l u ⊆ Icc (-1 : ℝ) 1 := by
    cases positive <;> intro t ht <;> constructor <;> dsimp [l, u] at ht ⊢ <;>
      linarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc l u := by cases positive <;> constructor <;> norm_num [l, u]
  have hFfull := hD.isPLHomeomorphOn_collarFiber hι hPL hρ ha
  have hF := hFfull.restrict (isHPolytope_Icc (a := l) (b := u)).isPolyhedron hIsub
  have hF0 : F 0 = ι (D a) := congrArg (ι ∘ D) (hρ.2.2.2.2.2.2.1 a ha)
  let K := PiecewiseLinear.restrict R (F '' Icc l u)
  let _ : Finite K.faces := (restrict_faces_finite R _).to_subtype
  have hKspace : K.space = F '' Icc l u := by simpa only [K, hI, F] using harm
  have hFK : IsPLHomeomorphOn F (Icc l u) K.space := hKspace.symm ▸ hF
  have hpEnd : ι (D a) = F l ∨ ι (D a) = F u := by
    cases positive
    · exact Or.inr hF0.symm
    · exact Or.inl hF0.symm
  obtain ⟨v, hv, hne, hbase⟩ := exists_derived_interval_link_parameter R K
    (restrict_faces_subset R _) hlu hFK haR hpEnd
  have hcenterK : ι (D a) ∈ K.space := hF0 ▸ hFK.bijOn.mapsTo h0
  have hpK : {ι (D a)} ∈ K.faces := mem_faces_of_mem_openSimplex_of_mem_space
    (restrict_faces_subset R _) haR
    (by simpa only [Finset.centroid_singleton, id_eq] using
      centroid_mem_openSimplex (Finset.singleton_nonempty (ι (D a))))
    hcenterK
  have hsegment : (derivedNeighborhoodCell R {ι (D a)}).space ∩ K.space =
      segment ℝ (ι (D a)) (F v) := by
    simpa only [Finset.centroid_singleton, id_eq] using
      derivedNeighborhoodCell_inter_eq_segment_of_base_inter_singleton R K
        (restrict_faces_subset R _) hpK hbase
  have hρc : ContinuousOn (fun t : ℝ => ρ (a, t)) (Icc l u) :=
    hρ.2.2.2.2.2.1.isPiecewiseAffineOn.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨ha, hIsub ht⟩)
  have hTsub : segment ℝ (ι (D a)) (F v) ⊆ F '' Icc l u := by
    rw [← hKspace, ← hsegment]
    exact inter_subset_right
  have hTcell : segment ℝ (ι (D a)) (F v) ⊆
      (derivedNeighborhoodCell R {ι (D a)}).space := by
    rw [← hsegment]
    exact inter_subset_left
  have hvA : ρ (a, v) ∈ A := Covering.source_label_of_preconnected_image isCompact_Icc
    hF.isPiecewiseAffineOn.continuousOn hF.bijOn.injOn hρc hA hB hAB
    (convex_segment _ _).isPreconnected hTsub
    (fun t ht hFt => hpre _ (interior_subset (hρ.2.2.1
      (hρ.2.2.2.2.2.1.bijOn.mapsTo ⟨ha, hIsub ht⟩))) (hTcell hFt)) h0
    (by rwa [hρ.2.2.2.2.2.2.1 a ha])
    (hF0.symm ▸ left_mem_segment ℝ (ι (D a)) (F v)) v hv (right_mem_segment ℝ _ _)
  have hv0 : v ≠ 0 := fun h => hne ((congrArg F h).trans hF0)
  have hvsign : if positive then 0 < v else v < 0 := by
    cases positive
    · exact lt_of_le_of_ne hv.2 hv0
    · exact lt_of_le_of_ne hv.1 hv0.symm
  refine ⟨v, hIsub hv, hvsign, ⟨hvA, ?_⟩, ?_⟩
  · exact (hD.mem_collarHalf_iff hρ ha (hIsub hv) positive).mpr
      (by cases positive <;> exact hvsign.le)
  · rwa [hKspace, hI] at hbase

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarRayOwnership.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarMarkedRays.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_four_derived_collar_marks_outside_caps
    (hD : NormalSingularCellData D BdM B)
    {ι : M → E} (hι : Function.Injective ι) (hPL : IsPiecewiseAffineOn (ι ∘ D) D.domain)
    {c : hD.singularSet.Branch} {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hρ : hD.IsTwoSidedBranchCollar c J Q C ρ)
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hΓR : Γ.faces ⊆ R.faces) (hΓ : Γ.space = ι '' hD.singularSet.branchCarrier c)
    {a : Bool → EuclideanSpace ℝ (Fin 2)} (ha : ∀ b, a b ∈ J)
    (hp : {ι (D (a false))} ∈ R.faces) (hDa : ∀ b, D (a b) = D (a false))
    (harm : ∀ b positive : Bool, (PiecewiseLinear.restrict R
      ((fun t : ℝ => ι (D (ρ (a b, t)))) ''
        (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))).space =
      (fun t : ℝ => ι (D (ρ (a b, t)))) ''
        (if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))
    {A : Bool → Set (EuclideanSpace ℝ (Fin 2))} (hAc : ∀ b, IsClosed (A b))
    (hAA : Disjoint (A false) (A true)) (haA : ∀ b, a b ∈ A b)
    (hpre : ∀ x ∈ D.domain,
      ι (D x) ∈ (derivedNeighborhoodCell R {ι (D (a false))}).space → x ∈ A false ∪ A true)
    {t₀ t₁ : Finset E} (ht₀ : t₀ ∈ Γ.faces) (ht₁ : t₁ ∈ Γ.faces)
    (hne₀ : t₀ ≠ {ι (D (a false))}) (hne₁ : t₁ ≠ {ι (D (a false))})
    {D₀ D₁ : Set E} (hcap₀ : D₀ ⊆ (derivedNeighborhoodCell R t₀).space)
    (hcap₁ : D₁ ⊆ (derivedNeighborhoodCell R t₁).space) :
    ∃ v : Fin 4 → ℝ,
      (∀ i, v i ∈ Icc (-1 : ℝ) 1) ∧ 0 < v 0 ∧ 0 < v 1 ∧ v 2 < 0 ∧ v 3 < 0 ∧
      ∀ i, ι (D (ρ (a (fourSpokeLabel i).1, v i))) ∈
        ((derivedNeighborhoodCellBase R {ι (D (a false))}).space ∩
          (ι ∘ D) '' (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2)) \
            (D₀ ∪ D₁) := by
  have hex : ∀ i : Fin 4, ∃ v ∈ Icc (-1 : ℝ) 1,
      (if (fourSpokeLabel i).2 then 0 < v else v < 0) ∧
      ι (D (ρ (a (fourSpokeLabel i).1, v))) ∈
        ((derivedNeighborhoodCellBase R {ι (D (a false))}).space ∩
          (ι ∘ D) '' (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2)) \
            (D₀ ∪ D₁) := by
    intro i
    let b := (fourSpokeLabel i).1
    let positive := (fourSpokeLabel i).2
    have hbR : {ι (D (a b))} ∈ R.faces := by rw [hDa b]; exact hp
    have hdis : Disjoint (A b) (A (!b)) := by
      cases b
      · exact hAA
      · exact hAA.symm
    have hpreb : ∀ x ∈ D.domain,
        ι (D x) ∈ (derivedNeighborhoodCell R {ι (D (a b))}).space → x ∈ A b ∪ A (!b) := by
      intro x hx hxc
      rw [hDa b] at hxc
      have h := hpre x hx hxc
      cases b
      · exact h
      · exact h.symm
    obtain ⟨v, hv, hsign, hvA, hbase⟩ := hD.exists_derived_collar_ray_in_source_sheet hι hPL hρ
      (ha b) R hbR positive (harm b positive) (hAc b) (hAc (!b)) hdis (haA b) hpreb
    let F : ℝ → E := fun t => ι (D (ρ (a b, t)))
    let I : Set ℝ := if positive then Icc 0 1 else Icc (-1) 0
    let K := PiecewiseLinear.restrict R (F '' I)
    have hKsp : K.space = F '' I := harm b positive
    have hKI : K.space ∩ Γ.space = {ι (D (a false))} := by
      rw [hKsp, hΓ]
      have hIsub : I ⊆ Icc (-1 : ℝ) 1 := by
        dsimp only [I]
        split_ifs
        · exact Icc_subset_Icc (by norm_num) le_rfl
        · exact Icc_subset_Icc le_rfl (by norm_num)
      have h0 : (0 : ℝ) ∈ I := by dsimp only [I]; split_ifs <;> norm_num
      rw [hD.collar_arm_inter_branchCarrier hι hρ (ha b) hIsub h0, hDa b]
    have hdis₀ := derivedNeighborhoodCell_disjoint_of_subcomplex_inter_singleton R Γ K
      hΓR (restrict_faces_subset R _) hp hKI ht₀ hne₀
    have hdis₁ := derivedNeighborhoodCell_disjoint_of_subcomplex_inter_singleton R Γ K
      hΓR (restrict_faces_subset R _) hp hKI ht₁ hne₁
    have hx : F v ∈ (derivedNeighborhoodCellBase R {ι (D (a b))}).space ∩ F '' I :=
      hbase.symm ▸ mem_singleton (F v)
    refine ⟨v, hv, hsign, ⟨?_, ⟨ρ (a b, v), hvA, rfl⟩⟩, ?_⟩
    · have hxs := hx.1
      rwa [hDa b] at hxs
    · have hxK : F v ∈ K.space := hKsp.symm ▸ hx.2
      rintro (h₀ | h₁)
      · exact disjoint_left.mp hdis₀ (hcap₀ h₀) hxK
      · exact disjoint_left.mp hdis₁ (hcap₁ h₁) hxK
  choose v hv hsign hmem using hex
  exact ⟨v, hv, hsign 0, hsign 1, hsign 2, hsign 3, hmem⟩

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BranchCollarMarkedRays.lean ======
