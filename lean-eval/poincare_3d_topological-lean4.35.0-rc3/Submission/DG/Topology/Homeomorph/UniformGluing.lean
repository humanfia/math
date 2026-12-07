-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/DisjointGluing.lean, DifferentialGeometry/Topology/Homeomorph/UniformGluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Bounded

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/DisjointGluing.lean ======
section


open Set

namespace Homeomorph

variable {X ι : Type*} [TopologicalSpace X] [Finite ι]

theorem exists_gluing_of_pairwise_disjoint (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hdis : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ g : X ≃ₜ X, (∀ i, EqOn g (f i) (U i)) ∧ EqOn g id (⋃ i, U i)ᶜ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmaps (i : ι) : MapsTo (f i) (U i) (U i) := by
    intro x hx
    by_contra hnot
    have heq : f i x = x := (f i).injective (hfix i hnot)
    exact hnot (heq.symm ▸ hx)
  have hfinite (d : Finset ι) : ∃ g : X ≃ₜ X,
      (∀ i ∈ d, EqOn g (f i) (U i)) ∧ EqOn g id (⋃ i ∈ d, U i)ᶜ := by
    induction d using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
    | @insert i d hid ih =>
      obtain ⟨g, hg, hgfix⟩ := ih
      refine ⟨g.trans (f i), ?_, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          have hxout : x ∉ ⋃ j ∈ d, U j := by
            intro hxunion
            obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxunion
            have hij : i ≠ j := fun heq => hid (heq.symm ▸ hj)
            exact disjoint_left.mp (hdis hij) hx hxj
          change f i (g x) = f i x
          rw [hgfix hxout]
          rfl
        · have hji : j ≠ i := fun heq => hid (heq ▸ hj)
          have hfx : f j x ∉ U i :=
            fun hi => disjoint_left.mp (hdis hji) (hmaps j hx) hi
          change f i (g x) = f j x
          rw [hg j hj hx, hfix i hfx]
          rfl
      · intro x hx
        have hxold : x ∉ ⋃ j ∈ d, U j := by
          intro hxold
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxold
          exact hx (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
        have hxnew : x ∉ U i := fun hi => hx (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hi⟩)
        change f i (g x) = x
        rw [hgfix hxold, id_eq, hfix i hxnew]
        rfl
  obtain ⟨g, hg, hgfix⟩ := hfinite Finset.univ
  exact ⟨g, fun i => hg i (Finset.mem_univ i), by simpa using hgfix⟩

end Homeomorph

namespace Homeomorph

variable {X ι : Type*} [PseudoMetricSpace X] [Finite ι]

theorem exists_gluing_dist_lt (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    {ε : X → ℝ} (hε : ∀ x, 0 < ε x) (hdist : ∀ i, ∀ x ∈ U i, dist (f i x) x < ε x) :
    ∃ g : X ≃ₜ X, (∀ i, EqOn g (f i) (U i)) ∧ EqOn g id (⋃ i, U i)ᶜ ∧
      ∀ x, dist (g x) x < ε x := by
  obtain ⟨g, hg, hgfix⟩ := exists_gluing_of_pairwise_disjoint f U hfix hdis
  refine ⟨g, hg, hgfix, ?_⟩
  intro x
  by_cases hx : x ∈ ⋃ i, U i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hg i hi]
    exact hdist i x hi
  · rw [hgfix hx, id_eq, dist_self]
    exact hε x

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/DisjointGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/UniformGluing.lean ======
section


open Set Filter Topology Uniformity

namespace Homeomorph

variable {X ι : Type*} [UniformSpace X]

private theorem continuous_gluing (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hsmall : TendstoUniformly (fun i => (f i : X → X)) id cofinite)
    {g : X → X} (hg : ∀ i, EqOn g (f i) (U i)) (hgfix : EqOn g id (⋃ i, U i)ᶜ) :
    Continuous g := by
  classical
  have hfinite (s : Finset ι) := exists_gluing_of_pairwise_disjoint
    (fun i : s => f i) (fun i : s => U i) (fun i => hfix i)
    (fun i j hij => hdis (fun heq => hij (Subtype.ext heq)))
  choose G hG hGfix using hfinite
  have hlim : TendstoUniformly (fun s : Finset ι => (G s : X → X)) g atTop := by
    intro V hV
    have hbad := eventually_cofinite.mp (hsmall (Prod.swap ⁻¹' V) (symm_le_uniformity hV))
    filter_upwards [eventually_ge_atTop hbad.toFinset] with s hs x
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [hg i hxi]
      by_cases hi : i ∈ s
      · rw [hG s ⟨i, hi⟩ hxi]
        exact refl_mem_uniformity hV
      · have hxout : x ∉ ⋃ j : s, U j := by
          intro hxu
          obtain ⟨j, hxj⟩ := mem_iUnion.mp hxu
          have hij : i ≠ j.1 := fun heq => hi (heq.symm ▸ j.2)
          exact disjoint_left.mp (hdis hij) hxi hxj
        rw [hGfix s hxout]
        have hgood : ∀ y, (y, f i y) ∈ Prod.swap ⁻¹' V := by
          by_contra hnot
          exact hi (hs (hbad.mem_toFinset.mpr hnot))
        exact hgood x
    · rw [hgfix hx, hGfix s (fun hxu => hx (by
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxu
        exact mem_iUnion.mpr ⟨i.1, hxi⟩))]
      exact refl_mem_uniformity hV
  exact hlim.continuous (Eventually.of_forall fun s => (G s).continuous).frequently

theorem exists_gluing_of_pairwise_disjoint_of_tendstoUniformly
    (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hsmall : TendstoUniformly (fun i => (f i : X → X)) id cofinite) :
    ∃ g : X ≃ₜ X, (∀ i, EqOn g (f i) (U i)) ∧ EqOn g id (⋃ i, U i)ᶜ := by
  classical
  let F (a : ι → X → X) (x : X) := if hx : ∃ i, x ∈ U i then a hx.choose x else x
  have hF (a : ι → X → X) (i : ι) : EqOn (F a) (a i) (U i) := by
    intro x hx
    have hex : ∃ j, x ∈ U j := ⟨i, hx⟩
    dsimp only [F]
    rw [dite_eq_left hex]
    have heq : hex.choose = i := by
      by_contra hne
      exact disjoint_left.mp (hdis hne) hex.choose_spec hx
    rw [heq]
  have hFfix (a : ι → X → X) : EqOn (F a) id (⋃ i, U i)ᶜ := by
    intro x hx
    dsimp only [F]
    rw [dite_eq_right (fun hex => hx (mem_iUnion.mpr hex))]
    rfl
  have hfixsymm (i : ι) : EqOn (f i).symm id (U i)ᶜ := by
    intro x hx
    apply (f i).injective
    simpa only [apply_symm_apply, id_eq] using (hfix i hx).symm
  have hmaps (a : X ≃ₜ X) (i : ι) (ha : EqOn a id (U i)ᶜ) : MapsTo a (U i) (U i) := by
    intro x hx
    by_contra hnot
    have heq : a x = x := a.injective (ha hnot)
    exact hnot (heq.symm ▸ hx)
  have hsmallinv : TendstoUniformly (fun i => ((f i).symm : X → X)) id cofinite := by
    intro V hV
    filter_upwards [hsmall (Prod.swap ⁻¹' V) (symm_le_uniformity hV)] with i hi x
    simpa only [mem_preimage, id_eq, Prod.swap_prod_mk, apply_symm_apply]
      using hi ((f i).symm x)
  let g := F (fun i => (f i : X → X))
  let k := F (fun i => ((f i).symm : X → X))
  have hg : ∀ i, EqOn g (f i) (U i) := hF (fun i => (f i : X → X))
  have hk : ∀ i, EqOn k (f i).symm (U i) := hF (fun i => ((f i).symm : X → X))
  have hgfix : EqOn g id (⋃ i, U i)ᶜ := hFfix (fun i => (f i : X → X))
  have hkfix : EqOn k id (⋃ i, U i)ᶜ := hFfix (fun i => ((f i).symm : X → X))
  have hleft : Function.LeftInverse k g := by
    intro x
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [hg i hxi, hk i (hmaps (f i) i (hfix i) hxi), symm_apply_apply]
    · rw [hgfix hx, id_eq, hkfix hx]
      rfl
  have hright : Function.RightInverse k g := by
    intro x
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [hk i hxi, hg i (hmaps (f i).symm i (hfixsymm i) hxi), apply_symm_apply]
    · rw [hkfix hx, id_eq, hgfix hx]
      rfl
  let e : X ≃ₜ X :=
    { toFun := g
      invFun := k
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_gluing f U hfix hdis hsmall hg hgfix
      continuous_invFun := continuous_gluing (fun i => (f i).symm) U hfixsymm hdis
        hsmallinv hk hkfix }
  exact ⟨e, hg, hgfix⟩

end Homeomorph

namespace Homeomorph

variable {X ι : Type*} [PseudoMetricSpace X]

theorem exists_gluing_dist_lt_of_tendstoUniformly (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hsmall : TendstoUniformly (fun i => (f i : X → X)) id cofinite)
    {ε : X → ℝ} (hε : ∀ x, 0 < ε x) (hdist : ∀ i, ∀ x ∈ U i, dist (f i x) x < ε x) :
    ∃ g : X ≃ₜ X, (∀ i, EqOn g (f i) (U i)) ∧ EqOn g id (⋃ i, U i)ᶜ ∧
      ∀ x, dist (g x) x < ε x := by
  obtain ⟨g, hg, hgfix⟩ :=
    exists_gluing_of_pairwise_disjoint_of_tendstoUniformly f U hfix hdis hsmall
  refine ⟨g, hg, hgfix, ?_⟩
  intro x
  by_cases hx : x ∈ ⋃ i, U i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hg i hi]
    exact hdist i x hi
  · rw [hgfix hx, id_eq, dist_self]
    exact hε x

theorem tendstoUniformly_id_of_tendsto_diam (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hbounded : ∀ i, Bornology.IsBounded (U i))
    (hdiam : Tendsto (fun i => Metric.diam (U i)) cofinite (𝓝 0)) :
    TendstoUniformly (fun i => (f i : X → X)) id cofinite := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hdiam.eventually (gt_mem_nhds hε)] with i hi x
  by_cases hx : x ∈ U i
  · have hfx : f i x ∈ U i := by
      by_contra hnot
      have heq : f i x = x := (f i).injective (hfix i hnot)
      exact hnot (heq.symm ▸ hx)
    exact (Metric.dist_le_diam_of_mem (hbounded i) hx hfx).trans_lt hi
  · simpa only [hfix i hx, id_eq, dist_self] using hε

theorem exists_gluing_of_pairwise_disjoint_of_tendsto_diam
    (f : ι → X ≃ₜ X) (U : ι → Set X)
    (hfix : ∀ i, EqOn (f i) id (U i)ᶜ) (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hbounded : ∀ i, Bornology.IsBounded (U i))
    (hdiam : Tendsto (fun i => Metric.diam (U i)) cofinite (𝓝 0)) :
    ∃ g : X ≃ₜ X, (∀ i, EqOn g (f i) (U i)) ∧ EqOn g id (⋃ i, U i)ᶜ :=
  exists_gluing_of_pairwise_disjoint_of_tendstoUniformly f U hfix hdis
    (tendstoUniformly_id_of_tendsto_diam f U hfix hbounded hdiam)

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/UniformGluing.lean ======
