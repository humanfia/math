-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/ComponentCount.lean, DifferentialGeometry/Topology/SphereSeparation/StandardSphere.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Submission.DG.Topology.SphereSeparation.ComplementPair
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.SphereSeparation.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/ComponentCount.lean ======
section


set_option autoImplicit false

open Function Set

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem finTwo_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) i
  exact Fin.cases (Or.inr rfl) (fun k => Fin.elim0 k) j

noncomputable def complementPairOfComponentCount
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {S : Set X} (hopen : IsOpen Sᶜ)
    (hcount : Nonempty (ConnectedComponents (Sᶜ : Set X) ≃ Fin 2)) :
    ComplementPair S := by
  let e : ConnectedComponents (Sᶜ : Set X) ≃ Fin 2 := Classical.choice hcount
  let c0 : ConnectedComponents (Sᶜ : Set X) := e.symm 0
  let c1 : ConnectedComponents (Sᶜ : Set X) := e.symm 1
  let x0 : (Sᶜ : Set X) := Classical.choose (ConnectedComponents.surjective_coe c0)
  let x1 : (Sᶜ : Set X) := Classical.choose (ConnectedComponents.surjective_coe c1)
  have hx0 : (x0 : ConnectedComponents (Sᶜ : Set X)) = c0 :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c0)
  have hx1 : (x1 : ConnectedComponents (Sᶜ : Set X)) = c1 :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c1)
  have he0 : e (x0 : ConnectedComponents (Sᶜ : Set X)) = 0 := by
    rw [hx0]
    simp [c0]
  have he1 : e (x1 : ConnectedComponents (Sᶜ : Set X)) = 1 := by
    rw [hx1]
    simp [c1]
  have hcomponents_ne : connectedComponent x0 ≠ connectedComponent x1 := by
    rw [← ConnectedComponents.coe_ne_coe]
    intro hEq
    have := congrArg e hEq
    simp [he0, he1] at this
  exact
    { left := connectedComponentIn Sᶜ x0
      right := connectedComponentIn Sᶜ x1
      isOpen_left := hopen.connectedComponentIn
      isOpen_right := hopen.connectedComponentIn
      isConnected_left := isConnected_connectedComponentIn_iff.mpr x0.2
      isConnected_right := isConnected_connectedComponentIn_iff.mpr x1.2
      disjoint := by
        rw [connectedComponentIn_eq_image x0.2, connectedComponentIn_eq_image x1.2]
        exact (connectedComponent_disjoint hcomponents_ne).image
          (f := (Subtype.val : (Sᶜ : Set X) → X)) (u := Set.univ)
          Subtype.coe_injective.injOn (subset_univ _) (subset_univ _)
      union_eq_compl := by
        apply Set.Subset.antisymm
        · exact union_subset (connectedComponentIn_subset _ _)
            (connectedComponentIn_subset _ _)
        · intro x hx
          let y : (Sᶜ : Set X) := ⟨x, hx⟩
          have hy0 : e (y : ConnectedComponents (Sᶜ : Set X)) = 0 →
              x ∈ connectedComponentIn Sᶜ x0 := by
            intro hlabel
            have hquot : (y : ConnectedComponents (Sᶜ : Set X)) = x0 :=
              e.injective (hlabel.trans he0.symm)
            rw [connectedComponentIn_eq_image x0.2]
            exact ⟨y, ConnectedComponents.coe_eq_coe'.mp hquot, rfl⟩
          have hy1 : e (y : ConnectedComponents (Sᶜ : Set X)) = 1 →
              x ∈ connectedComponentIn Sᶜ x1 := by
            intro hlabel
            have hquot : (y : ConnectedComponents (Sᶜ : Set X)) = x1 :=
              e.injective (hlabel.trans he1.symm)
            rw [connectedComponentIn_eq_image x1.2]
            exact ⟨y, ConnectedComponents.coe_eq_coe'.mp hquot, rfl⟩
          have hlabel : e (y : ConnectedComponents (Sᶜ : Set X)) = 0 ∨
              e (y : ConnectedComponents (Sᶜ : Set X)) = 1 := by
            generalize hz : e (y : ConnectedComponents (Sᶜ : Set X)) = z
            have hzcase : z = 0 ∨ z = 1 := by
              refine Fin.cases (Or.inl rfl) (fun i => ?_) z
              exact Fin.cases (Or.inr rfl) (fun j => Fin.elim0 j) i
            exact hzcase
          rcases hlabel with hlabel | hlabel
          · exact Or.inl (hy0 hlabel)
          · exact Or.inr (hy1 hlabel) }

noncomputable def connectedComponentsComplEquivFinTwo
    {X : Type*} [TopologicalSpace X] {S : Set X} (d : SphereSides S) :
    ConnectedComponents (Sᶜ : Set X) ≃ Fin 2 := by
  let B : Set (Sᶜ : Set X) := Subtype.val ⁻¹' d.compactSide
  let E : Set (Sᶜ : Set X) := Subtype.val ⁻¹' d.endSide
  have hBopen : IsOpen B := d.isOpen_compactSide.preimage continuous_subtype_val
  have hEopen : IsOpen E := d.isOpen_endSide.preimage continuous_subtype_val
  have hBcompl : Bᶜ = E := by
    ext x
    have hxSides : x.1 ∈ d.compactSide ∪ d.endSide := by
      rw [d.union_eq_compl]
      exact x.2
    constructor
    · intro hx
      rcases hxSides with hxB | hxE
      · exact False.elim (hx hxB)
      · exact hxE
    · intro hxE hxB
      exact Set.disjoint_left.1 d.disjoint hxB hxE
  have hEcompl : Eᶜ = B := by
    rw [← hBcompl, compl_compl]
  have hBclopen : IsClopen B :=
    ⟨isOpen_compl_iff.mp (hBcompl ▸ hEopen), hBopen⟩
  have hEclopen : IsClopen E :=
    ⟨isOpen_compl_iff.mp (hEcompl ▸ hBopen), hEopen⟩
  have hBimage : Subtype.val '' B = d.compactSide := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, d.compactSide_subset_compl hx⟩, hx, rfl⟩
  have hEimage : Subtype.val '' E = d.endSide := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, d.endSide_subset_compl hx⟩, hx, rfl⟩
  have hBconnected : IsConnected B := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := d.compactSide_nonempty
      exact ⟨⟨x, d.compactSide_subset_compl hx⟩, hx⟩
    · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [hBimage]
      exact d.isConnected_compactSide.isPreconnected
  have hEconnected : IsConnected E := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := d.endSide_nonempty
      exact ⟨⟨x, d.endSide_subset_compl hx⟩, hx⟩
    · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [hEimage]
      exact d.isConnected_endSide.isPreconnected
  let U : Fin 2 → Set (Sᶜ : Set X) := Fin.cases B (fun _ => E)
  apply ConnectedComponents.equivOfIsClopenOfIsConnected
    (U := U)
  · intro i
    rcases finTwo_eq_zero_or_one i with rfl | rfl
    · exact hBclopen
    · exact hEclopen
  · intro i j hij
    rcases finTwo_eq_zero_or_one i with rfl | rfl <;>
      rcases finTwo_eq_zero_or_one j with rfl | rfl
    · exact False.elim (hij rfl)
    · exact d.disjoint.preimage Subtype.val
    · exact (d.disjoint.preimage Subtype.val).symm
    · exact False.elim (hij rfl)
  · ext x
    constructor
    · rintro ⟨i, hi⟩
      trivial
    · intro _
      have hxSides : x.1 ∈ d.compactSide ∪ d.endSide := by
        rw [d.union_eq_compl]
        exact x.2
      rcases hxSides with hxB | hxE
      · exact Set.mem_iUnion.2 ⟨0, hxB⟩
      · exact Set.mem_iUnion.2 ⟨1, hxE⟩
  · intro i
    rcases finTwo_eq_zero_or_one i with rfl | rfl
    · exact hBconnected
    · exact hEconnected

theorem not_isPreconnected_of_connectedComponents_equiv_nontrivial
    {Y : Type*} [TopologicalSpace Y] {S : Set Y} {β : Type*} [Nontrivial β]
    (h : Nonempty (ConnectedComponents (S : Set Y) ≃ β)) : ¬ IsPreconnected S := by
  obtain ⟨e⟩ := h
  intro hpre
  have hpre' : PreconnectedSpace (S : Set Y) := isPreconnected_iff_preconnectedSpace.mp hpre
  obtain ⟨a, b, hab⟩ := exists_pair_ne β
  have hsymm : (e.symm a : ConnectedComponents (S : Set Y)) = e.symm b := Subsingleton.elim _ _
  exact hab (by simpa using congrArg e hsymm)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/ComponentCount.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/StandardSphere.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Topology.SphereSeparation

open Set
open Metric

abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

private theorem unitSphere_connected :
    IsConnected (sphere (0 : EuclideanThree) 1) := by
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank']
    norm_num [EuclideanThree, Module.finrank_fin_fun]
  · positivity

theorem isConnected_sphereTwo : IsConnected (Set.univ : Set SphereTwo) := by
  let _ : ConnectedSpace SphereTwo := Subtype.connectedSpace unitSphere_connected
  exact isConnected_univ

private theorem exterior_connected :
    IsConnected ((closedBall (0 : EuclideanThree) 1)ᶜ) := by
  let f : EuclideanThree × ℝ → EuclideanThree := fun p => p.2 • p.1
  have hsource :
      IsConnected (sphere (0 : EuclideanThree) 1 ×ˢ Ioi (1 : ℝ)) :=
    unitSphere_connected.prod isConnected_Ioi
  have himage :
      f '' (sphere (0 : EuclideanThree) 1 ×ˢ Ioi (1 : ℝ)) =
        (closedBall (0 : EuclideanThree) 1)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr)]
      rw [mem_sphere_zero_iff_norm] at hu
      rw [hu, mul_one]
      exact hr
    · intro hx
      have hxnorm : 1 < ‖x‖ := by
        simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hx
      have hxne : ‖x‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hxnorm)
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ?_, ?_⟩
      · constructor
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
          exact inv_mul_cancel₀ hxne
        · exact hxnorm
      · dsimp [f]
        rw [smul_smul, mul_inv_cancel₀ hxne, one_smul]
  rw [← himage]
  exact hsource.image f (by fun_prop)

private theorem exterior_noncompact :
    ¬ IsCompact (closure ((closedBall (0 : EuclideanThree) 1)ᶜ)) := by
  intro hcompact
  have hbounded := hcompact.isBounded
  rw [Metric.isBounded_iff_subset_closedBall 0] at hbounded
  obtain ⟨r, hr⟩ := hbounded
  let e : EuclideanThree := EuclideanSpace.single 0 (max 2 (r + 1))
  have heNorm : ‖e‖ = max 2 (r + 1) := by
    simp [e, Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) (le_max_left _ _))]
  have heExterior : e ∈ (closedBall (0 : EuclideanThree) 1)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, heNorm]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have heClosure : e ∈ closure ((closedBall (0 : EuclideanThree) 1)ᶜ) :=
    subset_closure heExterior
  have heBounded : e ∈ closedBall (0 : EuclideanThree) r := hr heClosure
  rw [mem_closedBall_zero_iff, heNorm] at heBounded
  have : r < max 2 (r + 1) := lt_of_lt_of_le (lt_add_one r) (le_max_right _ _)
  exact (not_lt_of_ge heBounded) this

noncomputable def standardUnitSphereSides :
    SphereSides (sphere (0 : EuclideanThree) 1) where
  compactSide := ball 0 1
  endSide := (closedBall 0 1)ᶜ
  isOpen_compactSide := isOpen_ball
  isOpen_endSide := isClosed_closedBall.isOpen_compl
  isConnected_compactSide := isConnected_ball (by positivity)
  isConnected_endSide := exterior_connected
  disjoint := by
    rw [Set.disjoint_left]
    intro x hxBall hxExterior
    exact hxExterior (ball_subset_closedBall hxBall)
  union_eq_compl := by
    ext x
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff,
      mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
    rw [not_le]
    constructor
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
    · exact lt_or_gt_of_ne
  isCompact_closure_compactSide := by
    rw [closure_ball 0 one_ne_zero]
    exact isCompact_closedBall 0 1
  not_isCompact_closure_endSide := exterior_noncompact
  frontier_compactSide := frontier_ball 0 one_ne_zero
  frontier_endSide := by
    rw [frontier_compl, frontier_closedBall 0 one_ne_zero]
  closure_compactSide := by
    rw [closure_ball 0 one_ne_zero]
    ext x
    simp only [mem_closedBall_zero_iff, mem_union, mem_ball_zero_iff,
      mem_sphere_zero_iff_norm]
    exact le_iff_lt_or_eq
  closure_endSide := by
    rw [closure_compl, interior_closedBall 0 one_ne_zero]
    ext x
    simp only [mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      mem_union, mem_sphere_zero_iff_norm]
    rw [not_lt, not_le]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.symm.le
  interior_closure_compactSide := by
    rw [closure_ball 0 one_ne_zero, interior_closedBall 0 one_ne_zero]

noncomputable def standardUnitSphereComplementComponents :
    ConnectedComponents
      ((Metric.sphere (0 : EuclideanThree) 1)ᶜ : Set EuclideanThree) ≃ Fin 2 :=
  connectedComponentsComplEquivFinTwo standardUnitSphereSides

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/StandardSphere.lean ======
