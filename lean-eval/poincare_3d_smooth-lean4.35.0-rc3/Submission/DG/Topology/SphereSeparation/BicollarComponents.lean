-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/ComplementSides.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarHomotopy.lean, DifferentialGeometry/Topology/SphereSeparation/BicollarComponents.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Group.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/ComplementSides.lean ======
section


set_option autoImplicit false
open Set

namespace DifferentialGeometry.Topology

theorem exists_mem_connectedComponentIn_inter_of_open_neighborhood
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {S O : Set X} (hS : IsClosed S) (hSne : S.Nonempty) (hO : IsOpen O) (hSO : S ⊆ O)
    (x : X) (hx : x ∈ Sᶜ) :
    ∃ y, y ∈ connectedComponentIn Sᶜ x ∧ y ∈ O := by
  by_contra h
  have havoid : connectedComponentIn Sᶜ x ⊆ Oᶜ := by
    intro y hy hyo
    exact h ⟨y, hy, hyo⟩
  have hclosure : closure (connectedComponentIn Sᶜ x) ⊆ Sᶜ := by
    intro y hy hys
    exact closure_minimal havoid hO.isClosed_compl hy (hSO hys)
  have hclosed : IsClosed (connectedComponentIn Sᶜ x) :=
    closure_subset_iff_isClosed.mp
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) hclosure)
  have huniv : connectedComponentIn Sᶜ x = univ :=
    (IsClopen.eq_univ ⟨hclosed, hS.isOpen_compl.connectedComponentIn⟩
      ⟨x, mem_connectedComponentIn hx⟩)
  obtain ⟨s, hs⟩ := hSne
  have hsmem : s ∈ connectedComponentIn Sᶜ x := by rw [huniv]; exact mem_univ s
  exact connectedComponentIn_subset Sᶜ x hsmem hs

theorem complement_eq_union_components_of_two_local_sides
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {S O L U : Set X} (hS : IsClosed S) (hSne : S.Nonempty) (hO : IsOpen O)
    (hSO : S ⊆ O) (hlocal : O \ S = L ∪ U)
    (hL : IsPreconnected L) (hU : IsPreconnected U)
    {a b : X} (ha : a ∈ L) (hb : b ∈ U) :
    connectedComponentIn Sᶜ a ∪ connectedComponentIn Sᶜ b = Sᶜ ∧
      (connectedComponentIn Sᶜ a = connectedComponentIn Sᶜ b ∨
        Disjoint (connectedComponentIn Sᶜ a) (connectedComponentIn Sᶜ b)) ∧
      L ⊆ connectedComponentIn Sᶜ a ∧ U ⊆ connectedComponentIn Sᶜ b := by
  have hLsub : L ⊆ Sᶜ := by
    intro x hx
    exact (hlocal.symm ▸ Or.inl hx : x ∈ O \ S).2
  have hUsub : U ⊆ Sᶜ := by
    intro x hx
    exact (hlocal.symm ▸ Or.inr hx : x ∈ O \ S).2
  have hLA := hL.subset_connectedComponentIn ha hLsub
  have hUB := hU.subset_connectedComponentIn hb hUsub
  refine ⟨?_, ?_, hLA, hUB⟩
  · apply Subset.antisymm
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
    intro x hx
    obtain ⟨y, hyC, hyO⟩ :=
      exists_mem_connectedComponentIn_inter_of_open_neighborhood hS hSne hO hSO x hx
    have hyS := connectedComponentIn_subset Sᶜ x hyC
    rcases (hlocal ▸ (show y ∈ O \ S from ⟨hyO, hyS⟩)) with hyL | hyU
    · have heq := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq (hLA hyL)).symm
      exact Or.inl (heq ▸ mem_connectedComponentIn hx)
    · have heq := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq (hUB hyU)).symm
      exact Or.inr (heq ▸ mem_connectedComponentIn hx)
  · by_cases heq : connectedComponentIn Sᶜ a = connectedComponentIn Sᶜ b
    · exact Or.inl heq
    · right
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact heq ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

theorem joinedIn_or_disjoint_components_of_two_local_sides
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {S O L U : Set X} (hS : IsClosed S) (hSne : S.Nonempty) (hO : IsOpen O)
    (hSO : S ⊆ O) (hlocal : O \ S = L ∪ U)
    (hL : IsPreconnected L) (hU : IsPreconnected U)
    {a b : X} (ha : a ∈ L) (hb : b ∈ U) :
    (IsConnected Sᶜ ∧ JoinedIn Sᶜ a b) ∨
      (Disjoint (connectedComponentIn Sᶜ a) (connectedComponentIn Sᶜ b) ∧
        connectedComponentIn Sᶜ a ∪ connectedComponentIn Sᶜ b = Sᶜ) := by
  obtain ⟨hunion, heq | hdisj, hLA, hUB⟩ :=
    complement_eq_union_components_of_two_local_sides hS hSne hO hSO hlocal hL hU ha hb
  · left
    rw [heq, union_self] at hunion
    have hbS : b ∈ Sᶜ := connectedComponentIn_subset Sᶜ b (hUB hb)
    have hconn : IsConnected Sᶜ := hunion ▸ isConnected_connectedComponentIn_iff.mpr hbS
    refine ⟨hconn, ?_⟩
    exact (hS.isOpen_compl.isConnected_iff_isPathConnected.mp hconn).joinedIn a
      (connectedComponentIn_subset Sᶜ a (hLA ha)) b hbS
  · exact Or.inr ⟨hdisj, hunion⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/ComplementSides.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarHomotopy.lean ======
section


noncomputable section

open Set Topology Function

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private def bicollarPhase (z : ℝ) : ℝ := min 1 (max 0 ((z + 1) / 2))

private theorem bicollarPhase_continuous : Continuous bicollarPhase :=
  continuous_const.min (continuous_const.max ((continuous_id.add continuous_const).div_const 2))

private theorem bicollarPhase_zero (z : ℝ) (hz : z ≤ -1) : bicollarPhase z = 0 := by
  have h : (z + 1) / 2 ≤ 0 := by linarith
  simp [bicollarPhase, max_eq_left h]

private theorem bicollarPhase_one (z : ℝ) (hz : 1 ≤ z) : bicollarPhase z = 1 := by
  have h : 1 ≤ (z + 1) / 2 := by linarith
  exact min_eq_left (h.trans (le_max_right _ _))

private theorem bicollarPhase_lt_half_iff (z : ℝ) : bicollarPhase z < 1 / 2 ↔ z < 0 := by
  constructor
  · intro h
    rcases min_lt_iff.mp h with h | h
    · norm_num at h
    · have h' := (max_lt_iff.mp h).2
      linarith
  · intro h
    exact min_lt_iff.mpr (Or.inr (max_lt_iff.mpr ⟨by norm_num, by linarith⟩))

private theorem half_lt_bicollarPhase_iff (z : ℝ) : 1 / 2 < bicollarPhase z ↔ 0 < z := by
  constructor
  · intro h
    rcases lt_max_iff.mp (lt_min_iff.mp h).2 with h | h
    · norm_num at h
    · linarith
  · intro h
    exact lt_min_iff.mpr ⟨by norm_num, lt_max_iff.mpr (Or.inr (by linarith))⟩

private theorem bicollarPhase_eq_half_iff (z : ℝ) : bicollarPhase z = 1 / 2 ↔ z = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy z 0 with hz | hz | hz
    · have := (bicollarPhase_lt_half_iff z).mpr hz
      linarith
    · exact hz
    · have := (half_lt_bicollarPhase_iff z).mpr hz
      linarith
  · rintro rfl
    norm_num [bicollarPhase]

private theorem bicollar_circle_hasCompactSupport
    {A : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] :
    HasCompactSupport (fun p : A × ℝ => (bicollarPhase p.2 : AddCircle (1 : ℝ))) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_univ : IsCompact (univ : Set A)).prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)))
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  by_contra h
  have hne : (bicollarPhase p.2 : AddCircle (1 : ℝ)) ≠ 0 := hp
  rcases not_and_or.mp h with h | h
  · rw [bicollarPhase_zero p.2 (le_of_lt (lt_of_not_ge h)), AddCircle.coe_zero] at hne
    exact hne rfl
  · rw [bicollarPhase_one p.2 (le_of_lt (lt_of_not_ge h)), AddCircle.coe_period] at hne
    exact hne rfl

private theorem exists_bicollar_circle_map
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [TopologicalSpace M] [T2Space M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) :
    ∃ q : C(M, AddCircle (1 : ℝ)),
      (∀ p, q (φ p) = (bicollarPhase p.2 : AddCircle (1 : ℝ))) ∧
      ∀ x, x ∉ range φ → q x = 0 := by
  classical
  let e := hφ.isEmbedding.toHomeomorph
  let f : range φ → AddCircle (1 : ℝ) :=
    fun x => (bicollarPhase (e.symm x).2 : AddCircle (1 : ℝ))
  have hf : Continuous f := (AddCircle.continuous_mk' (1 : ℝ)).comp
    (bicollarPhase_continuous.comp (continuous_snd.comp e.symm.continuous))
  have hs : HasCompactSupport f := bicollar_circle_hasCompactSupport.comp_homeomorph e.symm
  let q : C(M, AddCircle (1 : ℝ)) :=
    ⟨Subtype.val.extend f 0, HasCompactSupport.continuous_extend_zero hφ.isOpen_range hf hs⟩
  refine ⟨q, ?_, ?_⟩
  · intro p
    change Subtype.val.extend f 0 ((⟨φ p, ⟨p, rfl⟩⟩ : range φ) : M) = _
    rw [Subtype.val_injective.extend_apply]
    simp [f, e]
  · intro x hx
    change Subtype.val.extend f 0 x = 0
    exact Function.extend_apply' (f := (Subtype.val : range φ → M)) f (fun _ : M => 0) x (by
      rintro ⟨y, rfl⟩
      exact hx y.property)

private theorem bicollar_half_ne_zero :
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  intro h
  have hz := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (p := (1 : ℝ)) (a := 0)
    (x := (1 / 2 : ℝ)) (y := (0 : ℝ)) (by norm_num) (by norm_num)).mp h
  norm_num at hz

private theorem bicollarPhase_coe_eq_half_iff (z : ℝ) :
    (bicollarPhase z : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ↔
      z = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  constructor
  · intro h
    have hnonneg : 0 ≤ bicollarPhase z :=
      le_min (by norm_num) (le_max_left _ _)
    have hle : bicollarPhase z ≤ 1 := min_le_left _ _
    have hlt : bicollarPhase z < 1 := by
      by_contra hnot
      have heq : bicollarPhase z = 1 := le_antisymm hle (le_of_not_gt hnot)
      rw [heq, AddCircle.coe_period] at h
      exact bicollar_half_ne_zero h.symm
    apply (bicollarPhase_eq_half_iff z).mp
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := (1 : ℝ)) (a := 0)
      (x := bicollarPhase z) (y := (1 / 2 : ℝ))
      ⟨hnonneg, by simpa only [zero_add] using hlt⟩ (by norm_num)).mp h
  · rintro rfl
    norm_num [bicollarPhase]

private theorem bicollar_circle_eq_half_iff
    {A M : Type*} [TopologicalSpace M]
    (φ : A × ℝ → M) (q : C(M, AddCircle (1 : ℝ)))
    (hq : ∀ p, q (φ p) = (bicollarPhase p.2 : AddCircle (1 : ℝ)))
    (hq_out : ∀ x, x ∉ range φ → q x = 0) (x : M) :
    q x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ↔
      x ∈ range (fun y => φ (y, 0)) := by
  classical
  constructor
  · intro hx
    by_cases hxr : x ∈ range φ
    · obtain ⟨⟨y, z⟩, rfl⟩ := hxr
      rw [hq] at hx
      have hz : z = 0 := (bicollarPhase_coe_eq_half_iff z).mp hx
      exact ⟨y, by rw [hz]⟩
    · exact False.elim (bicollar_half_ne_zero (hx.symm.trans (hq_out x hxr)))
  · rintro ⟨y, rfl⟩
    rw [hq]
    norm_num [bicollarPhase]

private theorem exists_bicollar_separating_function_of_lift
    {A M : Type*} [TopologicalSpace A] [ConnectedSpace A] [TopologicalSpace M]
    (φ : A × ℝ → M) (hφ : Continuous φ)
    (q : C(M, AddCircle (1 : ℝ)))
    (hq : ∀ p, q (φ p) = (bicollarPhase p.2 : AddCircle (1 : ℝ)))
    (hq_out : ∀ x, x ∉ range φ → q x = 0)
    (a₀ : A) (θ : C(M, ℝ)) (hθ_base : θ (φ (a₀, 0)) = 1 / 2)
    (hθq : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ θ = q) :
    ∃ f : C(M, ℝ),
      (∀ y z, f (φ (y, z)) = min 1 (max 0 ((z + 1) / 2)) - 1 / 2) ∧
      ∀ x, f x = 0 ↔ x ∈ range (fun y => φ (y, 0)) := by
  classical
  have hθφ : (fun p : A × ℝ => θ (φ p)) = fun p => bicollarPhase p.2 := by
    refine (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (θ.continuous.comp hφ) (bicollarPhase_continuous.comp continuous_snd)
      ?_ (a₀, 0) ?_
    · funext p
      exact (congr_fun hθq (φ p)).trans (hq p)
    · have hphase : bicollarPhase 0 = 1 / 2 := by norm_num [bicollarPhase]
      simpa only [hphase] using hθ_base
  let f : C(M, ℝ) := ⟨fun x => θ x - 1 / 2, θ.continuous.sub continuous_const⟩
  refine ⟨f, ?_, ?_⟩
  · intro y z
    change θ (φ (y, z)) - 1 / 2 = _
    rw [congr_fun hθφ (y, z)]
    rfl
  · intro x
    constructor
    · intro hx
      have hθx : θ x = 1 / 2 := sub_eq_zero.mp hx
      by_cases hxr : x ∈ range φ
      · obtain ⟨⟨y, z⟩, rfl⟩ := hxr
        have hz : z = 0 := (bicollarPhase_eq_half_iff z).mp
          ((congr_fun hθφ (y, z)).symm.trans hθx)
        exact ⟨y, by rw [hz]⟩
      · have h := congr_fun hθq x
        change ((θ x : ℝ) : AddCircle (1 : ℝ)) = q x at h
        rw [hθx, hq_out x hxr] at h
        exact False.elim (bicollar_half_ne_zero h)
    · rintro ⟨y, rfl⟩
      change θ (φ (y, 0)) - 1 / 2 = 0
      rw [congr_fun hθφ (y, 0)]
      norm_num [bicollarPhase]

theorem exists_bicollar_separating_function
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) :
    ∃ f : C(M, ℝ),
      (∀ y z, f (φ (y, z)) = min 1 (max 0 ((z + 1) / 2)) - 1 / 2) ∧
      ∀ x, f x = 0 ↔ x ∈ range (fun y => φ (y, 0)) := by
  classical
  obtain ⟨q, hq, hq_out⟩ := exists_bicollar_circle_map φ hφ
  let a₀ : A := Classical.arbitrary A
  have hbase : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = q (φ (a₀, 0)) := by
    rw [hq]
    norm_num [bicollarPhase]
  obtain ⟨θ, ⟨hθ_base, hθq⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      q (φ (a₀, 0)) (1 / 2) hbase
  exact exists_bicollar_separating_function_of_lift φ hφ.continuous q hq hq_out
    a₀ θ hθ_base hθq

theorem exists_bicollar_separating_function_of_homotopic_disjoint
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
    (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0)))) :
    ∃ f : C(M, ℝ),
      (∀ y z, f (φ (y, z)) = min 1 (max 0 ((z + 1) / 2)) - 1 / 2) ∧
      ∀ x, f x = 0 ↔ x ∈ range (fun y => φ (y, 0)) := by
  classical
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨q, hq, hq_out⟩ := exists_bicollar_circle_map φ hφ
  have havoid (x : M) : q (r x) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro hx
    exact Set.disjoint_left.mp hdisjoint ⟨x, rfl⟩
      ((bicollar_circle_eq_half_iff φ q hq hq_out (r x)).mp hx)
  let θ₀ : C(M, ℝ) :=
    ⟨fun x => (AddCircle.equivIco (1 : ℝ) (1 / 2) (q (r x)) : ℝ), by
      rw [continuous_iff_continuousAt]
      intro x
      exact continuousAt_subtype_val.comp
        ((AddCircle.continuousAt_equivIco (1 : ℝ) (1 / 2) (havoid x)).comp
          (f := fun y : M => q (r y)) (x := x)
          (q.continuous.comp r.continuous).continuousAt)⟩
  have hθ₀ (x : M) : ((θ₀ x : ℝ) : AddCircle (1 : ℝ)) = q (r x) :=
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (y := q (r x))
  obtain ⟨H⟩ := hr
  let Hq : C(unitInterval × M, AddCircle (1 : ℝ)) := q.comp H.toContinuousMap
  have hHq₀ (x : M) : Hq (0, x) = ((θ₀ x : ℝ) : AddCircle (1 : ℝ)) := by
    change q (H (0, x)) = ((θ₀ x : ℝ) : AddCircle (1 : ℝ))
    rw [H.apply_zero]
    exact (hθ₀ x).symm
  let Θ : C(unitInterval × M, ℝ) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy Hq θ₀ hHq₀
  let θ : C(M, ℝ) :=
    ⟨fun x => Θ (1, x), Θ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hθq : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ θ = q := by
    funext x
    have hx := congr_fun
      ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts Hq θ₀ hHq₀) (1, x)
    change ((θ x : ℝ) : AddCircle (1 : ℝ)) = q (H (1, x)) at hx
    simpa only [Function.comp_apply, H.apply_one, ContinuousMap.id_apply] using hx
  let a₀ : A := Classical.arbitrary A
  let θ' : C(M, ℝ) :=
    ⟨fun x => θ x - (θ (φ (a₀, 0)) - 1 / 2), θ.continuous.sub continuous_const⟩
  have hθ'_base : θ' (φ (a₀, 0)) = 1 / 2 := by
    change θ (φ (a₀, 0)) - (θ (φ (a₀, 0)) - 1 / 2) = 1 / 2
    linarith
  have hshift : ((θ (φ (a₀, 0)) - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have hbase : ((θ (φ (a₀, 0)) : ℝ) : AddCircle (1 : ℝ)) = q (φ (a₀, 0)) :=
      congr_fun hθq (φ (a₀, 0))
    rw [AddCircle.coe_sub, hbase, hq]
    norm_num [bicollarPhase]
  have hθ'q : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ θ' = q := by
    funext x
    change ((θ x - (θ (φ (a₀, 0)) - 1 / 2) : ℝ) : AddCircle (1 : ℝ)) = q x
    rw [AddCircle.coe_sub, hshift, sub_zero]
    exact congr_fun hθq x
  exact exists_bicollar_separating_function_of_lift φ hφ.continuous q hq hq_out
    a₀ θ' hθ'_base hθ'q

private theorem bicollar_phase_difference_hasCompactSupport
    {A : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] (c : ℝ) :
    HasCompactSupport (fun p : A × ℝ => bicollarPhase (p.2 - c) - bicollarPhase p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_univ : IsCompact (univ : Set A)).prod
      (isCompact_Icc : IsCompact (Icc (min 0 c - 1) (max 0 c + 1))))
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  by_contra h
  have hne : bicollarPhase (p.2 - c) - bicollarPhase p.2 ≠ 0 := hp
  rcases not_and_or.mp h with h | h
  · have hz : p.2 < min 0 c - 1 := lt_of_not_ge h
    rw [bicollarPhase_zero (p.2 - c) (by linarith [min_le_right (0 : ℝ) c]),
      bicollarPhase_zero p.2 (by linarith [min_le_left (0 : ℝ) c]), sub_self] at hne
    exact hne rfl
  · have hz : max 0 c + 1 < p.2 := lt_of_not_ge h
    rw [bicollarPhase_one (p.2 - c) (by linarith [le_max_right (0 : ℝ) c]),
      bicollarPhase_one p.2 (by linarith [le_max_left (0 : ℝ) c]), sub_self] at hne
    exact hne rfl

private theorem exists_bicollar_phase_difference
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [TopologicalSpace M] [T2Space M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) (c : ℝ) :
    ∃ d : C(M, ℝ),
      (∀ p, d (φ p) = bicollarPhase (p.2 - c) - bicollarPhase p.2) ∧
      ∀ x, x ∉ range φ → d x = 0 := by
  classical
  let e := hφ.isEmbedding.toHomeomorph
  let f : range φ → ℝ :=
    fun x => bicollarPhase ((e.symm x).2 - c) - bicollarPhase (e.symm x).2
  have hf : Continuous f :=
    (bicollarPhase_continuous.comp
      ((continuous_snd.comp e.symm.continuous).sub continuous_const)).sub
      (bicollarPhase_continuous.comp (continuous_snd.comp e.symm.continuous))
  have hs : HasCompactSupport f :=
    (bicollar_phase_difference_hasCompactSupport c).comp_homeomorph e.symm
  let d : C(M, ℝ) :=
    ⟨Subtype.val.extend f 0, HasCompactSupport.continuous_extend_zero hφ.isOpen_range hf hs⟩
  refine ⟨d, ?_, ?_⟩
  · intro p
    change Subtype.val.extend f 0 ((⟨φ p, ⟨p, rfl⟩⟩ : range φ) : M) = _
    rw [Subtype.val_injective.extend_apply]
    simp [f, e]
  · intro x hx
    change Subtype.val.extend f 0 x = 0
    exact Function.extend_apply' (f := (Subtype.val : range φ → M)) f (fun _ : M => 0) x (by
      rintro ⟨y, rfl⟩
      exact hx y.property)

theorem exists_bicollar_slice_separating_function_of_homotopic_disjoint
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
    (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0)))) (c : ℝ) :
    ∃ f : C(M, ℝ),
      (∀ y z, f (φ (y, z)) = min 1 (max 0 ((z - c + 1) / 2)) - 1 / 2) ∧
      ∀ x, f x = 0 ↔ x ∈ range (fun y => φ (y, c)) := by
  classical
  obtain ⟨f₀, hf₀, hz₀⟩ :=
    exists_bicollar_separating_function_of_homotopic_disjoint φ hφ r hr hdisjoint
  obtain ⟨d, hd, hdout⟩ := exists_bicollar_phase_difference φ hφ c
  let f : C(M, ℝ) := ⟨fun x => f₀ x + d x, f₀.continuous.add d.continuous⟩
  have hvalue (y : A) (z : ℝ) : f (φ (y, z)) = bicollarPhase (z - c) - 1 / 2 := by
    change f₀ (φ (y, z)) + d (φ (y, z)) = _
    rw [hf₀, hd]
    dsimp only [bicollarPhase]
    ring
  refine ⟨f, hvalue, ?_⟩
  intro x
  constructor
  · intro hx
    by_cases hxr : x ∈ range φ
    · obtain ⟨⟨y, z⟩, rfl⟩ := hxr
      have hphase : bicollarPhase (z - c) = 1 / 2 := by
        rw [hvalue] at hx
        exact sub_eq_zero.mp hx
      have hzc : z = c := sub_eq_zero.mp ((bicollarPhase_eq_half_iff (z - c)).mp hphase)
      exact ⟨y, by rw [hzc]⟩
    · have hx₀ : f₀ x = 0 := by
        change f₀ x + d x = 0 at hx
        rwa [hdout x hxr, add_zero] at hx
      obtain ⟨y, hy⟩ := (hz₀ x).mp hx₀
      exact False.elim (hxr ⟨(y, 0), hy⟩)
  · rintro ⟨y, rfl⟩
    rw [hvalue]
    norm_num [bicollarPhase]

theorem path_meets_bicollar_center
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (yNeg yPos : A) (zNeg zPos : ℝ) (hzNeg : zNeg < 0) (hzPos : 0 < zPos)
    (γ : Path (φ (yNeg, zNeg)) (φ (yPos, zPos))) :
    ∃ t, γ t ∈ range (fun y => φ (y, 0)) := by
  obtain ⟨f, hfφ, hfzero⟩ := exists_bicollar_separating_function φ hφ
  have hneg : f (γ 0) < 0 := by
    rw [γ.source, hfφ]
    exact sub_neg.mpr ((bicollarPhase_lt_half_iff zNeg).mpr hzNeg)
  have hpos : 0 < f (γ 1) := by
    rw [γ.target, hfφ]
    exact sub_pos.mpr ((half_lt_bicollarPhase_iff zPos).mpr hzPos)
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1
    (f.continuous.comp γ.continuous) ⟨le_of_lt hneg, le_of_lt hpos⟩
  exact ⟨t, (hfzero (γ t)).mp ht⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BicollarComponents.lean ======
section


noncomputable section

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private theorem bicollar_noncentral_mem_compl
    {A M : Type*} (φ : A × ℝ → M) (hφ : Function.Injective φ)
    (y : A) (z : ℝ) (hz : z ≠ 0) :
    φ (y, z) ∈ (range (fun y => φ (y, 0)))ᶜ := by
  rintro ⟨y', hy'⟩
  exact hz (congrArg Prod.snd (hφ hy')).symm

private theorem bicollar_complement_components_of_separating_function
    {A M : Type*} [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (f : C(M, ℝ))
    (hfφ : ∀ y z, f (φ (y, z)) = min 1 (max 0 ((z + 1) / 2)) - 1 / 2)
    (hfzero : ∀ x, f x = 0 ↔ x ∈ range (fun y => φ (y, 0))) :
    ∃ B E : Set M,
      IsConnected B ∧ IsConnected E ∧ IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧
      B ∪ E = (range (fun y => φ (y, 0)))ᶜ ∧
      frontier B = range (fun y => φ (y, 0)) ∧
      frontier E = range (fun y => φ (y, 0)) ∧
      closure B = B ∪ range (fun y => φ (y, 0)) ∧
      closure E = E ∪ range (fun y => φ (y, 0)) ∧
      (∀ x ∈ (range (fun y => φ (y, 0)))ᶜ,
        connectedComponentIn (range (fun y => φ (y, 0)))ᶜ x = B ∨
        connectedComponentIn (range (fun y => φ (y, 0)))ᶜ x = E) ∧
      (∀ y z, z < 0 → φ (y, z) ∈ B) ∧
      (∀ y z, 0 < z → φ (y, z) ∈ E) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let S : Set M := range (fun y => φ (y, 0))
  let N : Set M := φ '' ((univ : Set A) ×ˢ Iio (0 : ℝ))
  let P : Set M := φ '' ((univ : Set A) ×ˢ Ioi (0 : ℝ))
  let B := connectedComponentIn Sᶜ (φ (a₀, -1))
  let E := connectedComponentIn Sᶜ (φ (a₀, 1))
  have hSclosed : IsClosed S := (isCompact_range
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hSnonempty : S.Nonempty := ⟨φ (a₀, 0), a₀, rfl⟩
  have hNpre : IsPreconnected N :=
    (isPreconnected_univ.prod isPreconnected_Iio).image φ hφ.continuous.continuousOn
  have hPpre : IsPreconnected P :=
    (isPreconnected_univ.prod isPreconnected_Ioi).image φ hφ.continuous.continuousOn
  have hNsub : N ⊆ Sᶜ := by
    rintro _ ⟨⟨y, z⟩, ⟨_, hz⟩, rfl⟩
    exact bicollar_noncentral_mem_compl φ hφ.injective y z (ne_of_lt hz)
  have hPsub : P ⊆ Sᶜ := by
    rintro _ ⟨⟨y, z⟩, ⟨_, hz⟩, rfl⟩
    exact bicollar_noncentral_mem_compl φ hφ.injective y z (ne_of_gt hz)
  have hNbase : φ (a₀, -1) ∈ N := ⟨(a₀, -1), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hPbase : φ (a₀, 1) ∈ P := ⟨(a₀, 1), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hNB : N ⊆ B := hNpre.subset_connectedComponentIn hNbase hNsub
  have hPE : P ⊆ E := hPpre.subset_connectedComponentIn hPbase hPsub
  have hBsub : B ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hEsub : E ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hBopen : IsOpen B := hSclosed.isOpen_compl.connectedComponentIn
  have hEopen : IsOpen E := hSclosed.isOpen_compl.connectedComponentIn
  have hBconn : IsConnected B := isConnected_connectedComponentIn_iff.mpr (hNsub hNbase)
  have hEconn : IsConnected E := isConnected_connectedComponentIn_iff.mpr (hPsub hPbase)
  have hdisjoint : Disjoint B E := by
    rw [Set.disjoint_left]
    intro x hxB hxE
    have heq : B = E := (connectedComponentIn_eq hxB).trans
      (connectedComponentIn_eq hxE).symm
    have hpos : φ (a₀, 1) ∈ B := by rw [heq]; exact hPE hPbase
    obtain ⟨y, hyB, hyzero⟩ := hBconn.isPreconnected.intermediate_value
      (hNB hNbase) hpos f.continuous.continuousOn
      (by constructor <;> rw [hfφ] <;> norm_num : (0 : ℝ) ∈ Icc (f (φ (a₀, -1))) (f (φ (a₀, 1))))
    exact hBsub hyB ((hfzero y).mp hyzero)
  have hunion : B ∪ E = Sᶜ := by
    apply Subset.antisymm (union_subset hBsub hEsub)
    intro x hx
    obtain ⟨y, hyC, hyO⟩ :=
      DifferentialGeometry.Topology.exists_mem_connectedComponentIn_inter_of_open_neighborhood
      hSclosed hSnonempty hφ.isOpen_range
      (by rintro _ ⟨a, rfl⟩; exact ⟨(a, 0), rfl⟩) x hx
    obtain ⟨⟨a, z⟩, rfl⟩ := hyO
    have hz : z ≠ 0 := by
      intro hz
      exact connectedComponentIn_subset Sᶜ x hyC ⟨a, by rw [hz]⟩
    rcases lt_or_gt_of_ne hz with hz | hz
    · have hyB : φ (a, z) ∈ B := hNB ⟨(a, z), ⟨mem_univ _, hz⟩, rfl⟩
      have heq : connectedComponentIn Sᶜ x = B :=
        (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyB).symm
      exact Or.inl (heq ▸ mem_connectedComponentIn hx)
    · have hyE : φ (a, z) ∈ E := hPE ⟨(a, z), ⟨mem_univ _, hz⟩, rfl⟩
      have heq : connectedComponentIn Sᶜ x = E :=
        (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyE).symm
      exact Or.inr (heq ▸ mem_connectedComponentIn hx)
  have hnegative : ∀ y z, z < 0 → φ (y, z) ∈ B := by
    intro y z hz
    exact hNB ⟨(y, z), ⟨mem_univ _, hz⟩, rfl⟩
  have hpositive : ∀ y z, 0 < z → φ (y, z) ∈ E := by
    intro y z hz
    exact hPE ⟨(y, z), ⟨mem_univ _, hz⟩, rfl⟩
  have hSclB : S ⊆ closure B := by
    rintro _ ⟨y, rfl⟩
    have hmap : MapsTo (fun z : ℝ => φ (y, z)) (Iio 0) B := hnegative y
    exact hmap.closure (hφ.continuous.comp (continuous_const.prodMk continuous_id))
      (by simp [closure_Iio])
  have hSclE : S ⊆ closure E := by
    rintro _ ⟨y, rfl⟩
    have hmap : MapsTo (fun z : ℝ => φ (y, z)) (Ioi 0) E := hpositive y
    exact hmap.closure (hφ.continuous.comp (continuous_const.prodMk continuous_id))
      (by simp [closure_Ioi])
  have hclBavoid : closure B ⊆ Eᶜ :=
    closure_minimal hdisjoint.subset_compl_right hEopen.isClosed_compl
  have hclEavoid : closure E ⊆ Bᶜ :=
    closure_minimal hdisjoint.symm.subset_compl_right hBopen.isClosed_compl
  have hclB : closure B = B ∪ S := by
    apply Subset.antisymm ?_ (union_subset subset_closure hSclB)
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · have hxBE : x ∈ B ∪ E := by rw [hunion]; exact hxS
      rcases hxBE with hxB | hxE
      · exact Or.inl hxB
      · exact False.elim (hclBavoid hx hxE)
  have hclE : closure E = E ∪ S := by
    apply Subset.antisymm ?_ (union_subset subset_closure hSclE)
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · have hxBE : x ∈ B ∪ E := by rw [hunion]; exact hxS
      rcases hxBE with hxB | hxE
      · exact False.elim (hclEavoid hx hxB)
      · exact Or.inl hxE
  have hfrontB : frontier B = S := by
    rw [frontier, hclB, hBopen.interior_eq]
    ext x
    constructor
    · rintro ⟨hxB | hxS, hxnot⟩
      · exact False.elim (hxnot hxB)
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, fun hxB => hBsub hxB hxS⟩
  have hfrontE : frontier E = S := by
    rw [frontier, hclE, hEopen.interior_eq]
    ext x
    constructor
    · rintro ⟨hxE | hxS, hxnot⟩
      · exact False.elim (hxnot hxE)
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, fun hxE => hEsub hxE hxS⟩
  refine ⟨B, E, hBconn, hEconn, hBopen, hEopen, hdisjoint, hunion,
    hfrontB, hfrontE, hclB, hclE, ?_, hnegative, hpositive⟩
  intro x hx
  have hxBE : x ∈ B ∪ E := by rw [hunion]; exact hx
  rcases hxBE with hxB | hxE
  · exact Or.inl (connectedComponentIn_eq hxB).symm
  · exact Or.inr (connectedComponentIn_eq hxE).symm

theorem bicollar_complement_components
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ) :
    ∃ B E : Set M,
      IsConnected B ∧ IsConnected E ∧ IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧
      B ∪ E = (range (fun y => φ (y, 0)))ᶜ ∧
      frontier B = range (fun y => φ (y, 0)) ∧
      frontier E = range (fun y => φ (y, 0)) ∧
      closure B = B ∪ range (fun y => φ (y, 0)) ∧
      closure E = E ∪ range (fun y => φ (y, 0)) ∧
      (∀ x ∈ (range (fun y => φ (y, 0)))ᶜ,
        connectedComponentIn (range (fun y => φ (y, 0)))ᶜ x = B ∨
        connectedComponentIn (range (fun y => φ (y, 0)))ᶜ x = E) ∧
      (∀ y z, z < 0 → φ (y, z) ∈ B) ∧
      (∀ y z, 0 < z → φ (y, z) ∈ E) := by
  obtain ⟨f, hfφ, hfzero⟩ := exists_bicollar_separating_function φ hφ
  exact bicollar_complement_components_of_separating_function φ hφ f hfφ hfzero

theorem bicollar_complement_components_of_homotopic_disjoint
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
    (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0)))) :
    ∃ B E : Set M,
      IsConnected B ∧ IsConnected E ∧ IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧
      B ∪ E = (range (fun y => φ (y, 0)))ᶜ ∧
      frontier B = range (fun y => φ (y, 0)) ∧
      frontier E = range (fun y => φ (y, 0)) ∧
      closure B = B ∪ range (fun y => φ (y, 0)) ∧
      closure E = E ∪ range (fun y => φ (y, 0)) ∧
      (∀ x ∈ (range (fun y => φ (y, 0)))ᶜ,
        connectedComponentIn (range (fun y => φ (y, 0)))ᶜ x = B ∨
        connectedComponentIn (range (fun y => φ (y, 0)))ᶜ x = E) ∧
      (∀ y z, z < 0 → φ (y, z) ∈ B) ∧
      (∀ y z, 0 < z → φ (y, z) ∈ E) := by
  obtain ⟨f, hfφ, hfzero⟩ :=
    exists_bicollar_separating_function_of_homotopic_disjoint φ hφ r hr hdisjoint
  exact bicollar_complement_components_of_separating_function φ hφ f hfφ hfzero

theorem bicollar_slice_complement_components_of_homotopic_disjoint
    {A M : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [LocallyConnectedSpace M]
    (φ : A × ℝ → M) (hφ : IsOpenEmbedding φ)
    (r : C(M, M)) (hr : ContinuousMap.Homotopic r (ContinuousMap.id M))
    (hdisjoint : Disjoint (range r) (range (fun y => φ (y, 0)))) (c : ℝ) :
    ∃ B E : Set M,
      IsConnected B ∧ IsConnected E ∧ IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧
      B ∪ E = (range (fun y => φ (y, c)))ᶜ ∧
      frontier B = range (fun y => φ (y, c)) ∧
      frontier E = range (fun y => φ (y, c)) ∧
      closure B = B ∪ range (fun y => φ (y, c)) ∧
      closure E = E ∪ range (fun y => φ (y, c)) ∧
      (∀ x ∈ (range (fun y => φ (y, c)))ᶜ,
        connectedComponentIn (range (fun y => φ (y, c)))ᶜ x = B ∨
        connectedComponentIn (range (fun y => φ (y, c)))ᶜ x = E) ∧
      (∀ y z, z < c → φ (y, z) ∈ B) ∧
      (∀ y z, c < z → φ (y, z) ∈ E) := by
  let τ : A × ℝ ≃ₜ A × ℝ := (Homeomorph.refl A).prodCongr (Homeomorph.addRight c)
  let ψ : A × ℝ → M := fun p => φ (p.1, p.2 + c)
  have hψ : IsOpenEmbedding ψ := hφ.comp τ.isOpenEmbedding
  obtain ⟨f, hf, hfzero⟩ :=
    exists_bicollar_slice_separating_function_of_homotopic_disjoint φ hφ r hr hdisjoint c
  have hfψ (y : A) (z : ℝ) :
      f (ψ (y, z)) = min 1 (max 0 ((z + 1) / 2)) - 1 / 2 := by
    simpa only [ψ, add_sub_cancel_right] using hf y (z + c)
  have hzψ (x : M) : f x = 0 ↔ x ∈ range (fun y => ψ (y, 0)) := by
    simpa only [ψ, zero_add] using hfzero x
  obtain ⟨B, E, hB, hE, hBop, hEop, hBE, hcover, hBfr, hEfr, hBcl, hEcl,
    hcomponents, hneg, hpos⟩ :=
      bicollar_complement_components_of_separating_function ψ hψ f hfψ hzψ
  have hcenter : range (fun y => ψ (y, 0)) = range (fun y => φ (y, c)) := by
    simp only [ψ, zero_add]
  rw [hcenter] at hcover hBfr hEfr hBcl hEcl hcomponents
  refine ⟨B, E, hB, hE, hBop, hEop, hBE, hcover, hBfr, hEfr, hBcl, hEcl,
    hcomponents, ?_, ?_⟩
  · intro y z hz
    simpa only [ψ, sub_add_cancel] using hneg y (z - c) (sub_neg.mpr hz)
  · intro y z hz
    simpa only [ψ, sub_add_cancel] using hpos y (z - c) (sub_pos.mpr hz)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BicollarComponents.lean ======
