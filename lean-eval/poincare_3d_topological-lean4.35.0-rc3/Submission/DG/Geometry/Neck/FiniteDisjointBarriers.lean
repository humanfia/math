-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/OpenPartialHomeomorph/HalfCollarRetraction.lean, DifferentialGeometry/Geometry/Neck/DisjointSphereAnnulus.lean, DifferentialGeometry/Geometry/Neck/SpatialHalfCollarSeparation.lean, DifferentialGeometry/Geometry/Neck/FiniteDisjointBarriers.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Submission.DG.Geometry.Neck.SpatialLevelGraph
import Submission.DG.Topology.Manifold.GraphBand
import Submission.DG.Topology.Connected.CoverBySides
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
import Submission.DG.Geometry.Neck.SpatialBarrierCollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/OpenPartialHomeomorph/HalfCollarRetraction.lean ======
section


open Set Topology

namespace OpenPartialHomeomorph

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  [CompactSpace N] [T2Space M]

theorem exists_half_collar_retraction
    (T : OpenPartialHomeomorph (N × ℝ) M) {r d : ℝ}
    (hd : 0 < d) (hdr : d < r)
    (hsource : (univ : Set N) ×ˢ Icc 0 r ⊆ T.source)
    {V : Set M} (hzero : Disjoint (range fun q : N => T (q, 0)) V)
    (hpos : T '' ((univ : Set N) ×ˢ Ioo 0 r) ⊆ V) :
    ∃ f : M → M, ContinuousOn f V ∧
      MapsTo f V (V \ T '' ((univ : Set N) ×ˢ Ioo 0 d)) ∧
      (∀ q t, t ∈ Ioo 0 r → f (T (q, t)) = T (q, max d t)) ∧
      EqOn f id (T '' ((univ : Set N) ×ˢ Ioo 0 d))ᶜ ∧
      f '' V = V \ T '' ((univ : Set N) ×ˢ Ioo 0 d) ∧
      MapsTo f (T '' ((univ : Set N) ×ˢ Icc 0 d))
        (T '' ((univ : Set N) ×ˢ Icc 0 d)) := by
  classical
  let H : Set M := T '' ((univ : Set N) ×ˢ Ioo 0 r)
  let K : Set M := T '' ((univ : Set N) ×ˢ Icc 0 d)
  have hsH : (univ : Set N) ×ˢ Ioo 0 r ⊆ T.source := by
    intro z hz
    exact hsource ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hsK : (univ : Set N) ×ˢ Icc 0 d ⊆ T.source := by
    intro z hz
    exact hsource ⟨hz.1, hz.2.1, hz.2.2.trans hdr.le⟩
  have hH : IsOpen H := T.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hsH
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (T.continuousOn.mono hsK)).isClosed
  have hHt : H ⊆ T.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.map_source (hsH hz)
  have hHinv : ∀ x ∈ H, (T.symm x).2 ∈ Ioo 0 r := by
    rintro _ ⟨z, hz, rfl⟩
    rw [T.left_inv (hsH hz)]
    exact hz.2
  let F : M → M := fun x => T ((T.symm x).1, max d (T.symm x).2)
  let f : M → M := fun x => if x ∈ H then F x else x
  have hF : ContinuousOn F H := by
    apply T.continuousOn.comp
      ((T.continuousOn_symm.mono hHt).fst.prodMk
        (continuousOn_const.sup (T.continuousOn_symm.mono hHt).snd))
    intro x hx
    exact hsource ⟨mem_univ _, hd.le.trans (le_max_left _ _),
      (max_lt hdr (hHinv x hx).2).le⟩
  have hfeq : ∀ x ∈ H, f x = F x := by
    intro x hx
    exact ite_eq_left hx
  have hfix : EqOn f id Kᶜ := by
    intro x hx
    change f x = x
    by_cases hxH : x ∈ H
    · have hxd : d ≤ (T.symm x).2 := by
        by_contra h
        apply hx
        refine ⟨T.symm x, ⟨mem_univ _, (hHinv x hxH).1.le, (lt_of_not_ge h).le⟩, ?_⟩
        exact T.right_inv (hHt hxH)
      rw [hfeq x hxH]
      dsimp [F]
      rw [max_eq_right hxd]
      exact T.right_inv (hHt hxH)
    · exact ite_eq_right hxH
  have hfc : ContinuousOn f V := by
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨z, hz, rfl⟩ := hxK
      have hzt : 0 < z.2 := by
        have hn : z.2 ≠ 0 := by
          intro he
          exact Set.disjoint_left.1 hzero ⟨z.1, by rw [← he]⟩ hx
        exact lt_of_le_of_ne hz.2.1 (Ne.symm hn)
      have hxH : T z ∈ H := ⟨z, ⟨hz.1, hzt, hz.2.2.trans_lt hdr⟩, rfl⟩
      have hcont : ContinuousAt F (T z) := (hF (T z) hxH).continuousAt (hH.mem_nhds hxH)
      apply (hcont.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [hH.mem_nhds hxH] with y hy
      exact hfeq y hy
    · have hcont : ContinuousAt (id : M → M) x := continuousAt_id
      apply (hcont.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact hfix hy
  have hformula : ∀ q t, t ∈ Ioo 0 r → f (T (q, t)) = T (q, max d t) := by
    intro q t ht
    rw [hfeq _ ⟨(q, t), ⟨mem_univ _, ht⟩, rfl⟩]
    dsimp [F]
    rw [T.left_inv (hsH ⟨mem_univ _, ht⟩)]
  have hfixSmall : EqOn f id (T '' ((univ : Set N) ×ˢ Ioo 0 d))ᶜ := by
    intro x hx
    by_cases hxH : x ∈ H
    · obtain ⟨z, hz, rfl⟩ := hxH
      have hdz : d ≤ z.2 := by
        by_contra hn
        exact hx ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge hn⟩, rfl⟩
      rw [hformula z.1 z.2 hz.2, max_eq_right hdz]
      rfl
    · exact ite_eq_right hxH
  have hmaps : MapsTo f V (V \ T '' ((univ : Set N) ×ˢ Ioo 0 d)) := by
    intro x hx
    by_cases hxH : x ∈ H
    · obtain ⟨z, hz, rfl⟩ := hxH
      rw [hformula z.1 z.2 hz.2]
      refine ⟨hpos ⟨(z.1, max d z.2), ⟨mem_univ _,
        hd.trans_le (le_max_left _ _), max_lt hdr hz.2.2⟩, rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      have hwsrc : w ∈ T.source := hsource ⟨hw.1, hw.2.1.le, hw.2.2.le.trans hdr.le⟩
      have hzsrc : (z.1, max d z.2) ∈ T.source := hsource ⟨mem_univ _,
        hd.le.trans (le_max_left _ _), (max_lt hdr hz.2.2).le⟩
      have hcoord := congrArg Prod.snd (T.injOn hwsrc hzsrc he)
      have hlt : max d z.2 < d := by
        simpa only [hcoord] using hw.2.2
      exact (not_lt_of_ge (le_max_left d z.2)) hlt
    · have hfx : f x = x := ite_eq_right hxH
      rw [hfx]
      refine ⟨hx, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hxH ⟨z, ⟨hz.1, hz.2.1, hz.2.2.trans hdr⟩, he⟩
  refine ⟨f, hfc, hmaps, hformula, hfixSmall, ?_, ?_⟩
  · apply subset_antisymm hmaps.image_subset
    intro x hx
    exact ⟨x, hx.1, hfixSmall hx.2⟩
  · intro x hx
    by_cases hxH : x ∈ H
    · obtain ⟨z, hz, rfl⟩ := hx
      have hzt : 0 < z.2 := by
        have he := hHinv _ hxH
        rw [T.left_inv (hsK hz)] at he
        exact he.1
      rw [hformula z.1 z.2 ⟨hzt, hz.2.2.trans_lt hdr⟩, max_eq_left hz.2.2]
      exact ⟨(z.1, d), ⟨mem_univ _, hd.le, le_rfl⟩, rfl⟩
    · change f x ∈ K
      simpa only [f, ite_eq_right hxH] using hx


private theorem exists_finite_retraction
    {ι M : Type*} [TopologicalSpace M] (s : Finset ι)
    (V : Set M) (U K : ι → Set M) (f : ι → M → M)
    (hUK : ∀ i ∈ s, U i ⊆ K i)
    (hdis : (s : Set ι).Pairwise fun i j => Disjoint (V ∩ K i) (V ∩ K j))
    (hc : ∀ i ∈ s, ContinuousOn (f i) V)
    (hm : ∀ i ∈ s, MapsTo (f i) V (V \ U i))
    (hfix : ∀ i ∈ s, EqOn (f i) id (U i)ᶜ)
    (hK : ∀ i ∈ s, MapsTo (f i) (K i) (K i)) :
    ∃ F : M → M, ContinuousOn F V ∧
      MapsTo F V (V \ ⋃ i ∈ s, U i) ∧
      EqOn F id (⋃ i ∈ s, U i)ᶜ ∧ F '' V = V \ ⋃ i ∈ s, U i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨id, continuousOn_id, ?_, ?_, ?_⟩
      · simpa using (mapsTo_id V)
      · simp
      · simp
  | @insert i s his ih =>
      have hsub : (s : Set ι) ⊆ (↑(insert i s) : Set ι) := by
        intro j hj
        exact Finset.mem_insert_of_mem hj
      obtain ⟨F, hFc, hFm, hFfix, hFimage⟩ := ih
        (fun j hj => hUK j (hsub hj))
        (hdis.mono hsub)
        (fun j hj => hc j (hsub hj))
        (fun j hj => hm j (hsub hj))
        (fun j hj => hfix j (hsub hj))
        (fun j hj => hK j (hsub hj))
      have hi : i ∈ insert i s := Finset.mem_insert_self i s
      have hFmV : MapsTo F V V := fun x hx => (hFm hx).1
      have hcomp : ContinuousOn (f i ∘ F) V := (hc i hi).comp hFc hFmV
      have hmcomp : MapsTo (f i ∘ F) V (V \ ⋃ j ∈ insert i s, U j) := by
        intro x hx
        obtain ⟨hxV, hxU⟩ := hFm hx
        obtain ⟨hyV, hyUi⟩ := hm i hi hxV
        refine ⟨hyV, ?_⟩
        simp only [mem_iUnion, Finset.mem_insert, exists_prop, not_exists, not_and]
        intro j hj hyj
        rcases hj with rfl | hj
        · exact hyUi hyj
        · by_cases hxKi : F x ∈ K i
          · exact Set.disjoint_left.1 (hdis hi (hsub hj) (by
              intro he
              exact his (he ▸ hj))) ⟨hyV, hK i hi hxKi⟩ ⟨hyV, hUK j (hsub hj) hyj⟩
          · have hfeq : f i (F x) = F x := hfix i hi (fun h => hxKi (hUK i hi h))
            exact hxU (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hfeq ▸ hyj⟩⟩)
      have hfixcomp : EqOn (f i ∘ F) id (⋃ j ∈ insert i s, U j)ᶜ := by
        intro x hx
        have hxs : x ∉ ⋃ j ∈ s, U j := by
          intro h
          obtain ⟨j, hxj⟩ := mem_iUnion.1 h
          obtain ⟨hj, hxj⟩ := mem_iUnion.1 hxj
          exact hx (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hsub hj, hxj⟩⟩)
        have hxi : x ∉ U i := by
          intro h
          exact hx (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, h⟩⟩)
        change f i (F x) = x
        rw [hFfix hxs]
        exact hfix i hi hxi
      refine ⟨f i ∘ F, hcomp, hmcomp, hfixcomp, ?_⟩
      apply subset_antisymm hmcomp.image_subset
      intro x hx
      exact ⟨x, hx.1, hfixcomp hx.2⟩

variable {ι N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  [CompactSpace N] [T2Space M]

theorem exists_finite_half_collar_retraction
    (s : Finset ι) (T : ι → OpenPartialHomeomorph (N × ℝ) M) (r d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (hdr : ∀ i ∈ s, d i < r i)
    (hsource : ∀ i ∈ s, (univ : Set N) ×ˢ Icc 0 (r i) ⊆ (T i).source)
    {V : Set M} (hzero : ∀ i ∈ s, Disjoint (range fun q : N => T i (q, 0)) V)
    (hpos : ∀ i ∈ s, T i '' ((univ : Set N) ×ˢ Ioo 0 (r i)) ⊆ V)
    (hdis : (s : Set ι).Pairwise fun i j =>
      Disjoint (V ∩ T i '' ((univ : Set N) ×ˢ Icc 0 (d i)))
        (V ∩ T j '' ((univ : Set N) ×ˢ Icc 0 (d j)))) :
    ∃ f : M → M, ContinuousOn f V ∧
      MapsTo f V (V \ ⋃ i ∈ s, T i '' ((univ : Set N) ×ˢ Ioo 0 (d i))) ∧
      EqOn f id (⋃ i ∈ s, T i '' ((univ : Set N) ×ˢ Ioo 0 (d i)))ᶜ ∧
      f '' V = V \ ⋃ i ∈ s, T i '' ((univ : Set N) ×ˢ Ioo 0 (d i)) := by
  classical
  have hpush := fun i hi => (T i).exists_half_collar_retraction
    (hd i hi) (hdr i hi) (hsource i hi) (hzero i hi) (hpos i hi)
  choose f hc hm hf hfix him hK using hpush
  let F : ι → M → M := fun i => if hi : i ∈ s then f i hi else id
  apply exists_finite_retraction s V
    (fun i => T i '' ((univ : Set N) ×ˢ Ioo 0 (d i)))
    (fun i => T i '' ((univ : Set N) ×ˢ Icc 0 (d i))) F
  · intro i hi
    exact image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  · exact hdis
  · intro i hi
    simpa only [F, dite_eq_left hi] using hc i hi
  · intro i hi
    simpa only [F, dite_eq_left hi] using hm i hi
  · intro i hi
    simpa only [F, dite_eq_left hi] using hfix i hi
  · intro i hi
    simpa only [F, dite_eq_left hi] using hK i hi

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/OpenPartialHomeomorph/HalfCollarRetraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/DisjointSphereAnnulus.lean ======
section


open private exists_compactDomain_of_cylinder_slab from
  Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology

universe u v

private theorem exists_maximal_disjoint_subfamily
    {X ι : Type*} (S : ι → Set X) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ (t : Set ι).PairwiseDisjoint S ∧
      (∀ u : Finset ι, u ⊆ s → (u : Set ι).PairwiseDisjoint S → u.card ≤ t.card) ∧
      ∀ i ∈ s, i ∉ t → ∃ j ∈ t, (S i ∩ S j).Nonempty := by
  classical
  let candidates : Finset (Finset ι) :=
    s.powerset.filter (fun (t : Finset ι) => (t : Set ι).PairwiseDisjoint S)
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨t, ht, hmax⟩ := candidates.exists_max_image Finset.card hne
  have hts : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have htd : (t : Set ι).PairwiseDisjoint S := (Finset.mem_filter.mp ht).2
  refine ⟨t, hts, htd, ?_, ?_⟩
  · intro u hus hud
    exact hmax u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hus, hud⟩)
  · intro i his hit
    by_contra h
    have hdis (j : ι) (hj : j ∈ t) : Disjoint (S i) (S j) := by
      rw [disjoint_iff_inter_eq_empty]
      exact not_nonempty_iff_eq_empty.mp (fun hij => h ⟨j, hj, hij⟩)
    have hnew : ((insert i t : Finset ι) : Set ι).PairwiseDisjoint S := by
      rw [Finset.coe_insert]
      exact htd.insert_of_notMem hit hdis
    have hbound := hmax (insert i t)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset his hts), hnew⟩)
    rw [Finset.card_insert_of_notMem hit] at hbound
    exact Nat.not_succ_le_self _ hbound


theorem exists_spatial_neck_disjoint_sphere_annulus_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (a b c : ℝ), |a| ≤ 3 → |b| ≤ 3 → |c - a| < 1 / 2 →
          Disjoint (range (fun q : Sphere 2 => nk₀.map (q, a)))
            (range (fun q : Sphere 2 => nk₁.map (q, b))) →
          ∀ (u₀ u₁ : Sphere 2), nk₀.map (u₀, c) = nk₁.map (u₁, b) →
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ)
            (K : CompactDomain M) (F : PartialDiffeomorph IC I3 Cylinder M ∞),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧ (∀ q, |h q - a| < 3 / 5) ∧
            ((∀ q, a < h q) ∨ (∀ q, h q < a)) ∧ h u₀ = c ∧
            (∀ q, nk₀.map (q, h q) = nk₁.map (η q, b)) ∧
            K.carrier = nk₀.map '' {z : Cylinder | z.2 ∈ uIcc a (h z.1)} ∧
            interior K.carrier = nk₀.map '' {z : Cylinder | z.2 ∈ uIoo a (h z.1)} ∧
            frontier K.carrier = range (fun q : Sphere 2 => nk₀.map (q, a)) ∪
              range (fun q : Sphere 2 => nk₁.map (q, b)) ∧
            (univ ×ˢ Icc (0 : ℝ) 1 ⊆ F.source) ∧
            (∀ q t, F (q, t) = nk₀.map (q, a + (h q - a) * t)) ∧
            K.carrier = F '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
            K.carrier ⊆ nk₀.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ∧
            (∀ x ∈ K.carrier,
              (1 - 4323 * eps) * metricScalarAt g p₀ ≤ metricScalarAt g x ∧
              metricScalarAt g x ≤ (1 + 4323 * eps) * metricScalarAt g p₀) ∧
            ∀ A : ℝ, A < (1 - 4323 * eps) * metricScalarAt g p₀ →
              ∀ V : Set M, IsPreconnected V →
                (V ∩ {x | metricScalarAt g x ≤ A}).Nonempty →
                Disjoint V (range (fun q : Sphere 2 => nk₀.map (q, a)) ∪
                  range (fun q : Sphere 2 => nk₁.map (q, b))) →
                Disjoint V K.carrier ∧ Disjoint (closure V) (interior K.carrier) := by
  obtain ⟨eta, heta, hgraph⟩ := exists_spatial_neck_level_graph_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ a b c ha hb hc hdisj u₀ u₁ hmeet
  have hc4 : |c| ≤ 4 := by
    rw [abs_le] at ha ⊢
    have h := abs_lt.mp hc
    constructor <;> linarith
  obtain ⟨η, h, hh, hbound, hcpoint, hmem, heq⟩ :=
    hgraph eps heps M g p₁ p₀ nk₁ nk₀ u₁ u₀ b c
      (hb.trans (by norm_num)) hc4 hmeet.symm
  have hsmall : ∀ q, |h q - a| < 3 / 5 := by
    intro q
    have h := abs_lt.mp (hbound q)
    have hc' := abs_lt.mp hc
    rw [abs_lt]
    constructor <;> linarith
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk₀.eps_pos).mpr (by linarith [nk₀.eps_small])
  have hne : ∀ q, a ≠ h q := by
    intro q hqa
    apply disjoint_left.mp hdisj ⟨q, rfl⟩
    refine ⟨η q, ?_⟩
    change nk₁.map (η q, b) = nk₀.map (q, a)
    rw [← heq, hqa]
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have horder : (∀ q, a < h q) ∨ (∀ q, h q < a) := by
    by_cases hhigher : ∀ q, a < h q
    · exact Or.inl hhigher
    · right
      obtain ⟨q, hq⟩ := not_forall.mp hhigher
      intro r
      by_contra hr
      obtain ⟨w, hw⟩ := intermediate_value_univ₂ hh.continuous continuous_const
        (le_of_not_gt hq) (le_of_not_gt hr)
      exact hne w hw.symm
  have hband4 : {z : Cylinder | z.2 ∈ uIcc a (h z.1)} ⊆
      univ ×ˢ Icc (-4 : ℝ) 4 := by
    intro z hz
    have hz' := mem_uIcc.mp hz
    have h := abs_lt.mp (hsmall z.1)
    have ha' := abs_le.mp ha
    refine ⟨mem_univ _, ?_, ?_⟩
    · rcases hz' with hz' | hz' <;> linarith [hz'.1, hz'.2]
    · rcases hz' with hz' | hz' <;> linarith [hz'.1, hz'.2]
  have hsource : {z : Cylinder | z.2 ∈ uIcc a (h z.1)} ⊆ nk₀.map.source := by
    intro z hz
    have hz' := hband4 hz
    exact nk₀.domain ⟨hz'.1, by linarith [hz'.2.1], by linarith [hz'.2.2]⟩
  obtain ⟨F, hF, hformula, hFimage, hcompact, hfront⟩ := exists_graphBand_partialDiffeomorph
    nk₀.map (fun _ => a) h contMDiff_const hh hne hsource
  obtain ⟨K, hK⟩ := exists_compactDomain_of_cylinder_slab F zero_lt_one hF
  have hkrange : K.carrier = nk₀.map '' {z : Cylinder | z.2 ∈ uIcc a (h z.1)} :=
    hK.trans hFimage
  have hKinterior : interior K.carrier = nk₀.map '' {z : Cylinder | z.2 ∈ uIoo a (h z.1)} := by
    rw [hkrange]
    have himage := nk₀.map.toOpenPartialHomeomorph.image_interior_of_subset_source hsource
    change nk₀.map '' interior {z : Cylinder | z.2 ∈ uIcc a (h z.1)} =
      interior (nk₀.map '' {z : Cylinder | z.2 ∈ uIcc a (h z.1)}) at himage
    rw [← himage]
    congr 1
    rcases horder with horder | horder
    · simp_rw [uIcc_of_le (horder _).le, uIoo_of_le (horder _).le, mem_Icc, mem_Ioo]
      exact interior_graphBand (fun _ => a) h continuous_const hh.continuous horder
    · simp_rw [uIcc_of_ge (horder _).le, uIoo_of_ge (horder _).le, mem_Icc, mem_Ioo]
      exact interior_graphBand h (fun _ => a) hh.continuous continuous_const horder
  have hgrange : range (fun q : Sphere 2 => nk₀.map (q, h q)) =
      range (fun q : Sphere 2 => nk₁.map (q, b)) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨η q, (heq q).symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨η.symm q, ?_⟩
      change nk₀.map (η.symm q, h (η.symm q)) = nk₁.map (q, b)
      rw [heq, η.apply_symm_apply]
  have hKfront : frontier K.carrier = range (fun q : Sphere 2 => nk₀.map (q, a)) ∪
      range (fun q : Sphere 2 => nk₁.map (q, b)) := by
    rw [hK, hfront, hgrange]
  have hscalar : ∀ x ∈ K.carrier,
      (1 - 4323 * eps) * metricScalarAt g p₀ ≤ metricScalarAt g x ∧
      metricScalarAt g x ≤ (1 + 4323 * eps) * metricScalarAt g p₀ := by
    rw [hkrange]
    rintro x ⟨z, hz, rfl⟩
    have hz' := hband4 hz
    exact nk₀.scalar_bounds_on_image_window
      ⟨z, ⟨hz'.1, by linarith [hz'.2.1], by linarith [hz'.2.2]⟩, rfl⟩
  refine ⟨η, h, K, F, hh, hsmall, horder, hcpoint, heq, hkrange, hKinterior, hKfront, hF,
    fun q t => hformula (q, t), hK, ?_, hscalar, ?_⟩
  · rw [hkrange]
    exact image_mono hband4
  · intro A hA V hV hlow havoid
    have hdisjoint : Disjoint V K.carrier := by
      rw [disjoint_left]
      intro z hzV hzK
      have hsub := isPreconnected_subset_interior_of_meets_of_disjoint_frontier hV
        ⟨z, hzV, hzK⟩ (hKfront.symm ▸ havoid)
      obtain ⟨x, hxV, hxA⟩ := hlow
      have hxlow : metricScalarAt g x ≤ A := hxA
      exact (not_lt_of_ge hxlow) (hA.trans_le (hscalar x (interior_subset (hsub hxV))).1)
    exact ⟨hdisjoint, (hdisjoint.mono_right interior_subset).closure_left isOpen_interior⟩


theorem exists_spatial_neck_half_collar_avoids_sphere_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (a b ν A : ℝ), |a| ≤ 3 → |b| ≤ 3 → (ν = 1 ∨ ν = -1) →
          A < (1 - 4323 * eps) * metricScalarAt g p₀ →
          Disjoint (range (fun q : Sphere 2 => nk₀.map (q, a)))
            (range (fun q : Sphere 2 => nk₁.map (q, b))) →
          ∀ V : Set M, IsPreconnected V →
            (V ∩ {x | metricScalarAt g x ≤ A}).Nonempty →
            Disjoint V (range (fun q : Sphere 2 => nk₀.map (q, a)) ∪
              range (fun q : Sphere 2 => nk₁.map (q, b))) →
            (∀ r : ℝ, 0 < r → ∃ q : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
              nk₀.map (q, a + ν * t) ∈ V) →
            Disjoint (nk₀.map '' {z : Cylinder | 0 < ν * (z.2 - a) ∧ ν * (z.2 - a) < 1 / 2})
              (range (fun q : Sphere 2 => nk₁.map (q, b))) := by
  obtain ⟨eta, heta, hannulus⟩ := exists_spatial_neck_disjoint_sphere_annulus_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ a b ν A ha hb hν hA hdisj V hV hlow havoid hgerm
  rw [disjoint_left]
  rintro x ⟨⟨q, c⟩, hc, rfl⟩ ⟨q', hqq'⟩
  have hcabs : |c - a| < 1 / 2 := by
    rcases hν with rfl | rfl <;> rw [abs_lt] <;>
      constructor <;> nlinarith [hc.1, hc.2]
  obtain ⟨η, h, hhK, F, hh, hsmall, horder, hpoint, heq, hK, hInt, hfront,
    hF, hformula, himage, hfour, hscalar, haway⟩ :=
    hannulus eps heps M g p₀ p₁ nk₀ nk₁ a b c ha hb hcabs hdisj q q' hqq'.symm
  have hav : Disjoint V hhK.carrier := (haway A hA V hV hlow havoid).1
  have hgap : ∀ w : Sphere 2, 0 < ν * (h w - a) := by
    rcases hν with rfl | rfl
    · simp only [one_mul] at hc ⊢
      rcases horder with horder | horder
      · exact fun w => sub_pos.mpr (horder w)
      · have hq := horder q
        rw [hpoint] at hq
        linarith [hc.1]
    · simp only [neg_one_mul] at hc ⊢
      rcases horder with horder | horder
      · have hq := horder q
        rw [hpoint] at hq
        linarith [hc.1]
      · exact fun w => by linarith [horder w]
  obtain ⟨w, _, hwmin⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 2))).exists_isMinOn
    ⟨nk₀.center, mem_univ _⟩
    ((continuous_const.mul (hh.continuous.sub continuous_const)).continuousOn)
  let r := ν * (h w - a)
  have hr : 0 < r := hgap w
  obtain ⟨v, t, ht, hv⟩ := hgerm r hr
  have htgap : t < ν * (h v - a) := ht.2.trans_le (hwmin (mem_univ v))
  have hmem : a + ν * t ∈ uIcc a (h v) := by
    rcases hν with rfl | rfl
    · have hvh : a < h v := by have := hgap v; linarith
      rw [uIcc_of_le hvh.le]
      constructor <;> nlinarith [ht.1, htgap]
    · have hvh : h v < a := by have := hgap v; linarith
      rw [uIcc_of_ge hvh.le]
      constructor <;> nlinarith [ht.1, htgap]
  exact disjoint_left.mp hav hv (hK.symm ▸ ⟨(v, a + ν * t), hmem, rfl⟩)


theorem exists_spatial_neck_complement_half_collar_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (ι : Type v) (p : ι → M)
          (nk : ∀ i, SpatialNeck g eps (p i)) (a : ι → ℝ),
          (∀ i, |a i| ≤ 3) →
          Pairwise (fun i j => Disjoint (range (fun q : Sphere 2 => (nk i).map (q, a i)))
            (range (fun q : Sphere 2 => (nk j).map (q, a j)))) →
          ∀ (i : ι) (ν A : ℝ) (x : M), (ν = 1 ∨ ν = -1) →
            A < (1 - 4323 * eps) * metricScalarAt g (p i) →
            let V := connectedComponentIn (⋃ j, range (fun q : Sphere 2 => (nk j).map (q, a j)))ᶜ x
            (V ∩ {z | metricScalarAt g z ≤ A}).Nonempty →
            (∀ r : ℝ, 0 < r → ∃ q : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
              (nk i).map (q, a i + ν * t) ∈ V) →
            (nk i).map '' {z : Cylinder | 0 < ν * (z.2 - a i) ∧ ν * (z.2 - a i) < 1 / 2} ⊆ V := by
  obtain ⟨eta, heta, hpair⟩ := exists_spatial_neck_half_collar_avoids_sphere_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g ι p nk a ha hdisjoint i ν A x hν hA V hlow hgerm
  let H : Set Cylinder := {z | 0 < ν * (z.2 - a i) ∧ ν * (z.2 - a i) < 1 / 2}
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (nk i).eps_pos).mpr (by linarith [(nk i).eps_small])
  have hHsource : H ⊆ (nk i).map.source := by
    intro z hz
    have hzabs : |z.2 - a i| < 1 / 2 := by
      change 0 < ν * (z.2 - a i) ∧ ν * (z.2 - a i) < 1 / 2 at hz
      rcases hν with rfl | rfl <;> rw [abs_lt] <;>
        constructor <;> nlinarith [hz.1, hz.2]
    exact (nk i).domain ⟨mem_univ _, by linarith [(abs_le.mp (ha i)).1, (abs_lt.mp hzabs).1],
      by linarith [(abs_le.mp (ha i)).2, (abs_lt.mp hzabs).2]⟩
  have havoid : ∀ j, Disjoint ((nk i).map '' H)
      (range (fun q : Sphere 2 => (nk j).map (q, a j))) := by
    intro j
    by_cases hij : i = j
    · subst j
      rw [disjoint_left]
      rintro z ⟨w, hw, rfl⟩ ⟨q, hq⟩
      have hsrc : (q, a i) ∈ (nk i).map.source := (nk i).domain
        ⟨mem_univ _, by linarith [(abs_le.mp (ha i)).1], by linarith [(abs_le.mp (ha i)).2]⟩
      have heq := congrArg Prod.snd ((nk i).map.injOn hsrc (hHsource hw) hq)
      change a i = w.2 at heq
      change 0 < ν * (w.2 - a i) ∧ ν * (w.2 - a i) < 1 / 2 at hw
      rw [← heq, sub_self, mul_zero] at hw
      exact (lt_irrefl _ hw.1)
    · exact hpair eps heps M g (p i) (p j) (nk i) (nk j) (a i) (a j) ν A
        (ha i) (ha j) hν hA (hdisjoint hij) V isPreconnected_connectedComponentIn hlow
        (disjoint_left.mpr (fun z hz hs => by
          have hzavoid := connectedComponentIn_subset _ x hz
          apply hzavoid
          rcases hs with hs | hs
          · exact mem_iUnion.mpr ⟨i, hs⟩
          · exact mem_iUnion.mpr ⟨j, hs⟩)) hgerm
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hHpre : IsPreconnected H := by
    rcases hν with rfl | rfl
    · have heq : H = univ ×ˢ Ioo (a i) (a i + 1 / 2) := by
        ext z
        change (0 < 1 * (z.2 - a i) ∧ 1 * (z.2 - a i) < 1 / 2) ↔
          (True ∧ a i < z.2 ∧ z.2 < a i + 1 / 2)
        simp only [true_and]
        constructor <;> rintro ⟨hz₁, hz₂⟩ <;> constructor <;> nlinarith
      rw [heq]
      exact isPreconnected_univ.prod isPreconnected_Ioo
    · have heq : H = univ ×ˢ Ioo (a i - 1 / 2) (a i) := by
        ext z
        change (0 < -1 * (z.2 - a i) ∧ -1 * (z.2 - a i) < 1 / 2) ↔
          (True ∧ a i - 1 / 2 < z.2 ∧ z.2 < a i)
        simp only [true_and]
        constructor <;> rintro ⟨hz₁, hz₂⟩ <;> constructor <;> nlinarith
      rw [heq]
      exact isPreconnected_univ.prod isPreconnected_Ioo
  have hpre : IsPreconnected ((nk i).map '' H) := hHpre.image (nk i).map
    ((nk i).map.contMDiffOn_toFun.continuousOn.mono hHsource)
  obtain ⟨q, t, ht, hseed⟩ := hgerm (1 / 2) (by norm_num)
  have htH : (q, a i + ν * t) ∈ H := by
    change 0 < ν * (a i + ν * t - a i) ∧ ν * (a i + ν * t - a i) < 1 / 2
    rcases hν with rfl | rfl <;> constructor <;> nlinarith [ht.1, ht.2]
  have hsub := hpre.subset_connectedComponentIn
    (F := (⋃ j, range (fun q : Sphere 2 => (nk j).map (q, a j)))ᶜ)
    ⟨(q, a i + ν * t), htH, rfl⟩
    (fun z hz => by
      intro hbarrier
      obtain ⟨j, hj⟩ := mem_iUnion.mp hbarrier
      exact disjoint_left.mp (havoid j) hz hj)
  rw [← connectedComponentIn_eq hseed] at hsub
  exact hsub


theorem exists_finite_disjoint_spatial_neck_spheres_tolerance_of_error
    (d : ℝ) (hd : 0 < d) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (ι : Type v) (p : ι → M)
          (nk : ∀ i, SpatialNeck g eps (p i)) (a : ι → ℝ) (s : Finset ι),
          (∀ i ∈ s, |a i| ≤ 3) →
          ∃ t : Finset ι, t ⊆ s ∧
            (t : Set ι).PairwiseDisjoint
              (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) ∧
            (∀ u : Finset ι, u ⊆ s →
              (u : Set ι).PairwiseDisjoint
                (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) →
              u.card ≤ t.card) ∧
            (s.Nonempty → t.Nonempty) ∧
            ∀ i ∈ s, i ∉ t → ∃ j ∈ t,
              ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
                ContMDiff I2 𝓘(ℝ) ∞ h ∧ (∀ q, |h q - a j| < d) ∧
                (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ q, (nk j).map (q, h q) = (nk i).map (η q, a i)) ∧
                range (fun q : Sphere 2 => (nk i).map (q, a i)) =
                  range (fun q : Sphere 2 => (nk j).map (q, h q)) := by
  obtain ⟨eta, heta, hgraph⟩ := exists_spatial_neck_level_graph_tolerance_of_error.{u} d hd
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g ι p nk a s ha
  obtain ⟨t, hts, htd, hmax, hmeet⟩ := exists_maximal_disjoint_subfamily
    (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) s
  refine ⟨t, hts, htd, hmax, ?_, ?_⟩
  · intro hs
    obtain ⟨i, hi⟩ := hs
    by_cases hit : i ∈ t
    · exact ⟨i, hit⟩
    · obtain ⟨j, hj, _⟩ := hmeet i hi hit
      exact ⟨j, hj⟩
  · intro i hi hit
    obtain ⟨j, hj, x, ⟨qi, hqi⟩, ⟨qj, hqj⟩⟩ := hmeet i hi hit
    obtain ⟨η, h, hh, hbound, _, hmem, heq⟩ := hgraph eps heps M g (p i) (p j)
      (nk i) (nk j) qi qj (a i) (a j)
      ((ha i hi).trans (by norm_num)) ((ha j (hts hj)).trans (by norm_num))
      (hqi.trans hqj.symm)
    refine ⟨j, hj, η, h, hh, hbound, hmem, heq, ?_⟩
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨η.symm q, ?_⟩
      change (nk j).map (η.symm q, h (η.symm q)) = (nk i).map (q, a i)
      rw [heq, η.apply_symm_apply]
    · rintro ⟨q, rfl⟩
      exact ⟨η q, (heq q).symm⟩


theorem exists_finite_disjoint_spatial_neck_spheres_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (ι : Type v) (p : ι → M)
          (nk : ∀ i, SpatialNeck g eps (p i)) (a : ι → ℝ) (s : Finset ι),
          (∀ i ∈ s, |a i| ≤ 3) →
          ∃ t : Finset ι, t ⊆ s ∧
            (t : Set ι).PairwiseDisjoint
              (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) ∧
            (∀ u : Finset ι, u ⊆ s →
              (u : Set ι).PairwiseDisjoint
                (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) →
              u.card ≤ t.card) ∧
            (s.Nonempty → t.Nonempty) ∧
            ∀ i ∈ s, i ∉ t → ∃ j ∈ t,
              ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
                ContMDiff I2 𝓘(ℝ) ∞ h ∧ (∀ q, |h q - a j| < 1 / 10) ∧
                (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
                (∀ q, (nk j).map (q, h q) = (nk i).map (η q, a i)) ∧
                range (fun q : Sphere 2 => (nk i).map (q, a i)) =
                  range (fun q : Sphere 2 => (nk j).map (q, h q)) := by
  exact exists_finite_disjoint_spatial_neck_spheres_tolerance_of_error (1 / 10) (by norm_num)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/DisjointSphereAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialHalfCollarSeparation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p₀ p₁ : M}

omit [T2Space M] in
private theorem SpatialNeck.half_collar_disjoint_of_level_slab
    (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
    (a b ν₀ ν₁ : ℝ) (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (hν₀ : ν₀ = 1 ∨ ν₀ = -1) (hν₁ : ν₁ = 1 ∨ ν₁ = -1)
    (hdisjoint : Disjoint (range (fun q : Sphere 2 => nk₀.map (q, a)))
      (range (fun q : Sphere 2 => nk₁.map (q, b))))
    (havoid₀ : Disjoint
      (nk₀.map '' {z : Cylinder | 0 < ν₀ * (z.2 - a) ∧ ν₀ * (z.2 - a) < 1 / 2})
      (range (fun q : Sphere 2 => nk₁.map (q, b))))
    (havoid₁ : Disjoint
      (nk₁.map '' {z : Cylinder | 0 < ν₁ * (z.2 - b) ∧ ν₁ * (z.2 - b) < 1 / 2})
      (range (fun q : Sphere 2 => nk₀.map (q, a))))
    (hslab : ∀ u₀ u₁ s₀ s₁, |s₀| ≤ 1 / 8 → |s₁| ≤ 1 / 8 →
      nk₀.map (u₀, a + s₀) = nk₁.map (u₁, b + s₁) →
      nk₀.map '' (univ ×ˢ Icc (a - 1) (a + 1)) ⊆
        nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
      ∀ q, |(nk₁.map.symm (nk₀.map (q, a))).2 - b| < 1 / 2) :
    Disjoint
      (nk₀.map '' {z : Cylinder | 0 < ν₀ * (z.2 - a) ∧ ν₀ * (z.2 - a) ≤ 1 / 8})
      (nk₁.map '' {z : Cylinder | 0 < ν₁ * (z.2 - b) ∧ ν₁ * (z.2 - b) ≤ 1 / 8}) := by
  rw [disjoint_left]
  rintro x ⟨⟨q₀, c₀⟩, hc₀, rfl⟩ ⟨⟨q₁, c₁⟩, hc₁, hmeet⟩
  let t₀ := ν₀ * (c₀ - a)
  let t₁ := ν₁ * (c₁ - b)
  have ht₀ : 0 < t₀ ∧ t₀ ≤ 1 / 8 := hc₀
  have ht₁ : 0 < t₁ ∧ t₁ ≤ 1 / 8 := hc₁
  have heq₀ : a + ν₀ * t₀ = c₀ := by rcases hν₀ with rfl | rfl <;> dsimp [t₀] <;> ring
  have heq₁ : b + ν₁ * t₁ = c₁ := by rcases hν₁ with rfl | rfl <;> dsimp [t₁] <;> ring
  have habs₀ : |ν₀ * t₀| ≤ 1 / 8 := by
    rcases hν₀ with rfl | rfl <;> simpa [abs_of_pos ht₀.1] using ht₀.2
  have habs₁ : |ν₁ * t₁| ≤ 1 / 8 := by
    rcases hν₁ with rfl | rfl <;> simpa [abs_of_pos ht₁.1] using ht₁.2
  obtain ⟨hsub, hcenter⟩ := hslab q₀ q₁ (ν₀ * t₀) (ν₁ * t₁) habs₀ habs₁
    (by rw [heq₀, heq₁]; exact hmeet.symm)
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk₀.eps_pos).mpr (by linarith [nk₀.eps_small])
  let γ : ℝ → M := fun t => nk₀.map (q₀, a + ν₀ * t)
  have hγsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t₀) :
      (q₀, a + ν₀ * t) ∈ nk₀.map.source := by
    apply nk₀.domain
    refine ⟨mem_univ _, ?_, ?_⟩ <;> rcases hν₀ with rfl | rfl <;>
      nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2, ht.1, ht.2, ht₀.2]
  have hγcontrol (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t₀) :
      γ t ∈ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
    apply hsub
    refine ⟨(q₀, a + ν₀ * t), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;>
      rcases hν₀ with rfl | rfl <;> nlinarith [ht.1, ht.2, ht₀.2]
  have hγtarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t₀) : γ t ∈ nk₁.map.target := by
    obtain ⟨z, hz, hzγ⟩ := hγcontrol t ht
    exact hzγ ▸ nk₁.map.map_source (nk₁.domain hz)
  have hγcont : ContinuousOn γ (Icc (0 : ℝ) t₀) :=
    nk₀.map.contMDiffOn_toFun.continuousOn.comp
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      hγsrc
  let f : ℝ → ℝ := fun t => ν₁ * ((nk₁.map.symm (γ t)).2 - b)
  have hf : ContinuousOn f (Icc (0 : ℝ) t₀) := continuousOn_const.mul
    ((continuous_snd.continuousOn.comp
      (nk₁.map.contMDiffOn_invFun.continuousOn.comp hγcont hγtarget)
      (fun _ _ => mem_univ _)).sub continuousOn_const)
  have hsource₁ : (q₁, c₁) ∈ nk₁.map.source := by
    rw [← heq₁]
    apply nk₁.domain
    refine ⟨mem_univ _, ?_, ?_⟩ <;> rcases hν₁ with rfl | rfl <;>
      nlinarith [(abs_le.mp hb).1, (abs_le.mp hb).2, ht₁.1, ht₁.2]
  have hfinal : f t₀ = t₁ := by
    dsimp only [f, γ]
    rw [heq₀, ← hmeet]
    have hinv := nk₁.map.left_inv hsource₁
    change nk₁.map.symm (nk₁.map (q₁, c₁)) = (q₁, c₁) at hinv
    rw [hinv]
  have hzero : 0 < f 0 := by
    by_contra hn
    have hf0 : f 0 ≤ 0 := le_of_not_gt hn
    obtain ⟨t, ht, hft⟩ := isPreconnected_Icc.intermediate_value
      (show (0 : ℝ) ∈ Icc 0 t₀ from ⟨le_rfl, ht₀.1.le⟩)
      (show t₀ ∈ Icc (0 : ℝ) t₀ from ⟨ht₀.1.le, le_rfl⟩)
      hf ⟨hf0, hfinal.symm ▸ ht₁.1.le⟩
    have hheight : (nk₁.map.symm (γ t)).2 = b := by
      change ν₁ * ((nk₁.map.symm (γ t)).2 - b) = 0 at hft
      rcases hν₁ with rfl | rfl <;> nlinarith
    have hsphere : γ t ∈ range (fun q : Sphere 2 => nk₁.map (q, b)) := by
      refine ⟨(nk₁.map.symm (γ t)).1, ?_⟩
      change nk₁.map ((nk₁.map.symm (γ t)).1, b) = γ t
      rw [← hheight]
      exact nk₁.map.right_inv (hγtarget t ht)
    by_cases ht0 : t = 0
    · have hbase : γ t = nk₀.map (q₀, a) := by simp [γ, ht0]
      exact disjoint_left.mp hdisjoint ⟨q₀, hbase.symm⟩ hsphere
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      apply disjoint_left.mp havoid₀ ?_ hsphere
      refine ⟨(q₀, a + ν₀ * t), ?_, rfl⟩
      change 0 < ν₀ * (a + ν₀ * t - a) ∧ ν₀ * (a + ν₀ * t - a) < 1 / 2
      rcases hν₀ with rfl | rfl <;> constructor <;> nlinarith [ht.2, ht₀.2]
  have hsmall : |f 0| < 1 / 2 := by
    have h := hcenter q₀
    rcases hν₁ with rfl | rfl
    · simpa [f, γ] using h
    · simpa [f, γ, abs_sub_comm] using h
  apply disjoint_left.mp havoid₁ ?_ ⟨q₀, rfl⟩
  refine ⟨nk₁.map.symm (γ 0), ⟨hzero, (abs_lt.mp hsmall).2⟩, ?_⟩
  exact (nk₁.map.right_inv (hγtarget 0 ⟨le_rfl, ht₀.1.le⟩)).trans (by simp [γ])


universe u

theorem exists_spatial_neck_disjoint_half_collars_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (a b ν₀ ν₁ A : ℝ), |a| ≤ 3 → |b| ≤ 3 →
          (ν₀ = 1 ∨ ν₀ = -1) → (ν₁ = 1 ∨ ν₁ = -1) →
          A < (1 - 4323 * eps) * metricScalarAt g p₀ →
          A < (1 - 4323 * eps) * metricScalarAt g p₁ →
          Disjoint (range (fun q : Sphere 2 => nk₀.map (q, a)))
            (range (fun q : Sphere 2 => nk₁.map (q, b))) →
          ∀ V : Set M, IsPreconnected V →
            (V ∩ {x | metricScalarAt g x ≤ A}).Nonempty →
            Disjoint V (range (fun q : Sphere 2 => nk₀.map (q, a)) ∪
              range (fun q : Sphere 2 => nk₁.map (q, b))) →
            (∀ r : ℝ, 0 < r → ∃ q : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
              nk₀.map (q, a + ν₀ * t) ∈ V) →
            (∀ r : ℝ, 0 < r → ∃ q : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
              nk₁.map (q, b + ν₁ * t) ∈ V) →
            Disjoint
              (nk₀.map '' {z : Cylinder | 0 ≤ ν₀ * (z.2 - a) ∧ ν₀ * (z.2 - a) ≤ 1 / 8})
              (nk₁.map '' {z : Cylinder | 0 ≤ ν₁ * (z.2 - b) ∧ ν₁ * (z.2 - b) ≤ 1 / 8}) := by
  obtain ⟨eta₀, heta₀, havoid⟩ := exists_spatial_neck_half_collar_avoids_sphere_tolerance.{u}
  obtain ⟨eta₁, heta₁, hslab⟩ := exists_spatial_neck_level_slab_tolerance.{u}
  refine ⟨min eta₀ eta₁, lt_min heta₀ heta₁, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ a b ν₀ ν₁ A
    ha hb hν₀ hν₁ hA₀ hA₁ hdisjoint V hV hlow hVavoid hgerm₀ hgerm₁
  have hav₀ := havoid eps (heps.trans (min_le_left _ _)) M g p₀ p₁ nk₀ nk₁
    a b ν₀ A ha hb hν₀ hA₀ hdisjoint V hV hlow hVavoid hgerm₀
  have hav₁ := havoid eps (heps.trans (min_le_left _ _)) M g p₁ p₀ nk₁ nk₀
    b a ν₁ A hb ha hν₁ hA₁ hdisjoint.symm V hV hlow
    (union_comm _ _ ▸ hVavoid) hgerm₁
  have hsmall := nk₀.half_collar_disjoint_of_level_slab nk₁ a b ν₀ ν₁ ha hb hν₀ hν₁
    hdisjoint hav₀ hav₁
    (hslab eps (heps.trans (min_le_right _ _)) M g p₀ p₁ nk₀ nk₁ · · a b · · ha hb)
  rw [disjoint_left]
  rintro x ⟨z₀, hz₀, rfl⟩ ⟨z₁, hz₁, hmeet⟩
  by_cases h₀ : ν₀ * (z₀.2 - a) = 0
  · have hz₀a : z₀.2 = a := by rcases hν₀ with rfl | rfl <;> nlinarith
    have hx₀ : nk₀.map z₀ ∈ range (fun q : Sphere 2 => nk₀.map (q, a)) :=
      ⟨z₀.1, by rw [← hz₀a]⟩
    by_cases h₁ : ν₁ * (z₁.2 - b) = 0
    · have hz₁b : z₁.2 = b := by rcases hν₁ with rfl | rfl <;> nlinarith
      apply disjoint_left.mp hdisjoint hx₀
      exact ⟨z₁.1, by rw [← hz₁b]; exact hmeet⟩
    · apply disjoint_left.mp hav₁ ?_ hx₀
      exact ⟨z₁, ⟨lt_of_le_of_ne hz₁.1 (Ne.symm h₁), by linarith [hz₁.2]⟩, hmeet⟩
  · by_cases h₁ : ν₁ * (z₁.2 - b) = 0
    · have hz₁b : z₁.2 = b := by rcases hν₁ with rfl | rfl <;> nlinarith
      apply disjoint_left.mp hav₀
        ⟨z₀, ⟨lt_of_le_of_ne hz₀.1 (Ne.symm h₀), by linarith [hz₀.2]⟩, rfl⟩
      exact ⟨z₁.1, by rw [← hz₁b]; exact hmeet⟩
    · exact disjoint_left.mp hsmall
        ⟨z₀, ⟨lt_of_le_of_ne hz₀.1 (Ne.symm h₀), hz₀.2⟩, rfl⟩
        ⟨z₁, ⟨lt_of_le_of_ne hz₁.1 (Ne.symm h₁), hz₁.2⟩, hmeet⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialHalfCollarSeparation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/FiniteDisjointBarriers.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}

private def SpatialNeck.signedLevelChart (nk : SpatialNeck g eps p)
    (a ν : ℝ) (hν : ν = 1 ∨ ν = -1) : OpenPartialHomeomorph Cylinder M :=
  let H : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, a + ν * z.2)
      invFun := fun z => (z.1, ν * (z.2 - a))
      left_inv := by
        intro z
        apply Prod.ext
        · rfl
        · rcases hν with rfl | rfl <;> ring
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · rcases hν with rfl | rfl <;> ring
      continuous_toFun := continuous_fst.prodMk
        (continuous_const.add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_const.mul (continuous_snd.sub continuous_const)) }
  H.transOpenPartialHomeomorph nk.map.toOpenPartialHomeomorph

private theorem SpatialNeck.signedLevelChart_apply (nk : SpatialNeck g eps p)
    (a ν : ℝ) (hν : ν = 1 ∨ ν = -1) (z : Cylinder) :
    nk.signedLevelChart a ν hν z = nk.map (z.1, a + ν * z.2) := rfl

private theorem SpatialNeck.signedLevelChart_source (nk : SpatialNeck g eps p)
    (a ν : ℝ) (hν : ν = 1 ∨ ν = -1) (ha : |a| ≤ 3) :
    univ ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ (nk.signedLevelChart a ν hν).source := by
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
  rintro ⟨q, t⟩ ⟨_, ht⟩
  change (q, a + ν * t) ∈ nk.map.source
  apply nk.domain
  refine ⟨mem_univ _, ?_, ?_⟩ <;> rcases hν with rfl | rfl <;>
    nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2, ht.1, ht.2]

private theorem SpatialNeck.signedLevelChart_image (nk : SpatialNeck g eps p)
    (a ν : ℝ) (hν : ν = 1 ∨ ν = -1) (D : Set ℝ) :
    nk.signedLevelChart a ν hν '' (univ ×ˢ D) =
      nk.map '' {z : Cylinder | ν * (z.2 - a) ∈ D} := by
  ext x
  constructor
  · rintro ⟨⟨q, t⟩, ht, rfl⟩
    refine ⟨(q, a + ν * t), ?_, rfl⟩
    change ν * (a + ν * t - a) ∈ D
    have heq : ν * (a + ν * t - a) = t := by rcases hν with rfl | rfl <;> ring
    exact heq.symm ▸ ht.2
  · rintro ⟨⟨q, t⟩, ht, rfl⟩
    refine ⟨(q, ν * (t - a)), ⟨mem_univ _, ht⟩, ?_⟩
    rw [nk.signedLevelChart_apply]
    have heq : a + ν * (ν * (t - a)) = t := by rcases hν with rfl | rfl <;> ring
    rw [heq]


universe u v

private theorem exists_spatial_neck_complement_retraction_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (ι : Type v) [Finite ι] (p : ι → M)
          (nk : ∀ i, SpatialNeck g eps (p i)) (a : ι → ℝ),
          (∀ i, |a i| ≤ 3) →
          Pairwise (fun i j => Disjoint (range (fun q : Sphere 2 => (nk i).map (q, a i)))
            (range (fun q : Sphere 2 => (nk j).map (q, a j)))) →
          ∀ (A : ℝ) (x : M), (∀ i, A < (1 - 4323 * eps) * metricScalarAt g (p i)) →
            metricScalarAt g x ≤ A →
            let V := connectedComponentIn (⋃ i, range (fun q : Sphere 2 => (nk i).map (q, a i)))ᶜ x
            let K := ⋃ i, (nk i).map '' (univ ×ˢ Icc (-4 : ℝ) 4)
            ∃ f : M → M, ContinuousOn f V ∧ f x = x ∧
              f '' V ⊆ V \ ⋃ i, (nk i).map '' (univ ×ˢ Ioo (a i - 1 / 100) (a i + 1 / 100)) ∧
              EqOn f id Kᶜ ∧ IsCompact K := by
  obtain ⟨eta₀, heta₀, hcomponent⟩ := exists_spatial_neck_complement_half_collar_tolerance.{u, v}
  obtain ⟨eta₁, heta₁, hseparate⟩ := exists_spatial_neck_disjoint_half_collars_tolerance.{u}
  obtain ⟨eta₂, heta₂, hcover⟩ := exists_spatial_neck_half_collar_cover_tolerance.{u, v}
  refine ⟨min eta₀ (min eta₁ eta₂), lt_min heta₀ (lt_min heta₁ heta₂), ?_⟩
  intro eps heps M _ _ _ _ g ι _ p nk a ha hdis A x hA hx V K
  classical
  let _ := Fintype.ofFinite ι
  let ν : Bool → ℝ := fun b => if b then 1 else - 1
  have hν (b : Bool) : ν b = 1 ∨ ν b = -1 := by cases b <;> simp [ν]
  let T : ι × Bool → OpenPartialHomeomorph Cylinder M :=
    fun j => (nk j.1).signedLevelChart (a j.1) (ν j.2) (hν j.2)
  let J : Finset (ι × Bool) := Finset.univ.filter (fun j =>
    ∀ r : ℝ, 0 < r → ∃ q : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
      (nk j.1).map (q, a j.1 + ν j.2 * t) ∈ V)
  by_cases hn : Nonempty ι
  swap
  · let _ : IsEmpty ι := not_nonempty_iff.mp hn
    refine ⟨id, continuous_id.continuousOn, rfl, ?_, ?_, ?_⟩
    · simpa only [image_id, iUnion_of_empty, sdiff_empty] using (subset_rfl : V ⊆ V)
    · exact fun _ _ => rfl
    · simp [K]
  let _ := hn
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (nk (Classical.choice hn)).eps_pos).mpr
      (by linarith [(nk (Classical.choice hn)).eps_small])
  have hsource4 (i : ι) : univ ×ˢ Icc (-4 : ℝ) 4 ⊆ (nk i).map.source := by
    intro z hz
    exact (nk i).domain ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hhigh (i : ι) (z : M) (hz : z ∈ (nk i).map '' (univ ×ˢ Icc (-4 : ℝ) 4)) :
      A < metricScalarAt g z := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact (hA i).trans_le ((nk i).scalar_bounds_on_image_window
      ⟨w, ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩, rfl⟩).1
  have hxoutside : x ∉ ⋃ i, range (fun q : Sphere 2 => (nk i).map (q, a i)) := by
    intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    obtain ⟨q, hq⟩ := hi
    exact (not_lt_of_ge hx) (hhigh i x
      ⟨(q, a i), ⟨mem_univ _, by linarith [(abs_le.mp (ha i)).1],
        by linarith [(abs_le.mp (ha i)).2]⟩, hq⟩)
  have hxV : x ∈ V := mem_connectedComponentIn hxoutside
  have hVlow : (V ∩ {z | metricScalarAt g z ≤ A}).Nonempty := ⟨x, hxV, hx⟩
  have hVavoid (i : ι) : Disjoint V (range fun q : Sphere 2 => (nk i).map (q, a i)) :=
    disjoint_left.mpr (fun z hz hi => connectedComponentIn_subset _ x hz (mem_iUnion.mpr ⟨i, hi⟩))
  have hTsource (j : ι × Bool) : univ ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ (T j).source :=
    (nk j.1).signedLevelChart_source (a j.1) (ν j.2) (hν j.2) (ha j.1)
  have hTzero (j : ι × Bool) : Disjoint (range fun q : Sphere 2 => T j (q, 0)) V := by
    simpa only [T, SpatialNeck.signedLevelChart_apply, mul_zero, add_zero] using (hVavoid j.1).symm
  have hTpos (j : ι × Bool) (hj : j ∈ J) : T j '' (univ ×ˢ Ioo (0 : ℝ) (1 / 2)) ⊆ V := by
    rw [show T j = (nk j.1).signedLevelChart (a j.1) (ν j.2) (hν j.2) from rfl,
      SpatialNeck.signedLevelChart_image]
    exact hcomponent eps (heps.trans (min_le_left _ _)) M g ι p nk a ha hdis
      j.1 (ν j.2) A x (hν j.2) (hA j.1) hVlow (Finset.mem_filter.mp hj).2
  have hTK (j : ι × Bool) : T j '' (univ ×ˢ Icc (0 : ℝ) (1 / 8)) ⊆ K := by
    rw [show T j = (nk j.1).signedLevelChart (a j.1) (ν j.2) (hν j.2) from rfl,
      SpatialNeck.signedLevelChart_image]
    rintro z ⟨w, hw, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨j.1, w, ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;>
      rcases hν j.2 with h | h <;> rw [h] at hw <;>
        nlinarith [hw.1, hw.2, (abs_le.mp (ha j.1)).1, (abs_le.mp (ha j.1)).2]
  have hTdis : (J : Set (ι × Bool)).Pairwise fun i j =>
      Disjoint (V ∩ T i '' (univ ×ˢ Icc (0 : ℝ) (1 / 8)))
        (V ∩ T j '' (univ ×ˢ Icc (0 : ℝ) (1 / 8))) := by
    intro i hi j hj hij
    by_cases hindex : i.1 = j.1
    · rw [disjoint_left]
      rintro z ⟨hzV, ⟨wi, hwi, hiz⟩⟩ ⟨_, ⟨wj, hwj, hjz⟩⟩
      have hmap : (nk i.1).map (wi.1, a i.1 + ν i.2 * wi.2) =
          (nk i.1).map (wj.1, a i.1 + ν j.2 * wj.2) := by
        have hh := hiz.trans hjz.symm
        change (nk i.1).map (wi.1, a i.1 + ν i.2 * wi.2) =
          (nk j.1).map (wj.1, a j.1 + ν j.2 * wj.2) at hh
        rw [← hindex] at hh
        exact hh
      have hisrc := hTsource i ⟨hwi.1, hwi.2.1, hwi.2.2.trans (by norm_num)⟩
      have hjsrc := hTsource j ⟨hwj.1, hwj.2.1, hwj.2.2.trans (by norm_num)⟩
      change (wi.1, a i.1 + ν i.2 * wi.2) ∈ (nk i.1).map.source at hisrc
      change (wj.1, a j.1 + ν j.2 * wj.2) ∈ (nk j.1).map.source at hjsrc
      rw [← hindex] at hjsrc
      have heq := congrArg Prod.snd ((nk i.1).map.injOn hisrc hjsrc hmap)
      have hsignne : i.2 ≠ j.2 := fun h => hij (Prod.ext hindex h)
      have hzero : wi.2 = 0 := by
        cases hi' : i.2 <;> cases hj' : j.2 <;> simp [hi', hj', ν] at hsignne heq <;>
          nlinarith [hwi.2.1, hwj.2.1]
      apply disjoint_left.mp (hTzero i) ?_ hzV
      refine ⟨wi.1, ?_⟩
      have hwi0 : wi = (wi.1, 0) := Prod.ext rfl hzero
      change T i (wi.1, 0) = z
      rw [← hwi0]
      exact hiz
    · have hVboth : Disjoint V (range (fun q : Sphere 2 => (nk i.1).map (q, a i.1)) ∪
          range (fun q : Sphere 2 => (nk j.1).map (q, a j.1))) := disjoint_union_right.mpr
            ⟨hVavoid i.1, hVavoid j.1⟩
      have hsmall := hseparate eps (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
        M g (p i.1) (p j.1) (nk i.1) (nk j.1) (a i.1) (a j.1) (ν i.2) (ν j.2) A
        (ha i.1) (ha j.1) (hν i.2) (hν j.2) (hA i.1) (hA j.1) (hdis hindex)
        V isPreconnected_connectedComponentIn hVlow hVboth
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have heq (k : ι × Bool) := (nk k.1).signedLevelChart_image (a k.1) (ν k.2) (hν k.2)
        (Icc (0 : ℝ) (1 / 8))
      have hTsmall : Disjoint (T i '' (univ ×ˢ Icc (0 : ℝ) (1 / 8)))
          (T j '' (univ ×ˢ Icc (0 : ℝ) (1 / 8))) := by
        change Disjoint ((nk i.1).signedLevelChart _ _ _ '' _)
          ((nk j.1).signedLevelChart _ _ _ '' _)
        rw [heq i, heq j]
        exact hsmall
      exact hTsmall.mono inter_subset_right inter_subset_right
  obtain ⟨f, hf, hmap, hfix, himage⟩ := OpenPartialHomeomorph.exists_finite_half_collar_retraction
    J T (fun _ => (1 / 2 : ℝ)) (fun _ => (1 / 8 : ℝ)) (by intros; norm_num)
    (by intros; norm_num) (fun j _ => hTsource j) (fun j _ => hTzero j) hTpos hTdis
  have hremove : (⋃ j ∈ J, T j '' (univ ×ˢ Ioo (0 : ℝ) (1 / 8))) ⊆ K := by
    intro z hz
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hz
    exact hTK j (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hj)
  have hxK : x ∉ K := by
    intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact (not_lt_of_ge hx) (hhigh i x hi)
  refine ⟨f, hf, hfix (fun hxrem => hxK (hremove hxrem)), ?_,
    (fun z hz => hfix (fun hrem => hz (hremove hrem))), ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    obtain ⟨hfwV, hfwavoid⟩ := hmap hw
    refine ⟨hfwV, ?_⟩
    intro hthinpoint
    obtain ⟨i, q, hq, heq⟩ := mem_iUnion.mp hthinpoint
    have hyoutside : (nk i).map q ∉ ⋃ j ∈ (Finset.univ : Finset ι),
        range (fun w : Sphere 2 => (nk j).map (w, a j)) := by
      simp only [Finset.mem_univ, iUnion_true]
      exact connectedComponentIn_subset _ x (heq.symm ▸ hfwV)
    obtain ⟨j, hj, ν', hν', hpoint, hgerm⟩ := hcover eps
      (heps.trans ((min_le_right _ _).trans (min_le_right _ _))) M g ι p nk a Finset.univ
      (fun i _ => ha i) i (Finset.mem_univ _) q.1 (q.2 - a i)
      (by rw [abs_lt]; exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      (by simpa only [add_sub_cancel] using hyoutside)
    have hcomp : connectedComponentIn
        (⋃ j ∈ (Finset.univ : Finset ι), range (fun w : Sphere 2 => (nk j).map (w, a j)))ᶜ
        ((nk i).map (q.1, a i + (q.2 - a i))) = V := by
      simp only [Finset.mem_univ, iUnion_true, add_sub_cancel]
      exact (connectedComponentIn_eq (heq.symm ▸ hfwV)).symm
    rw [hcomp] at hgerm
    obtain ⟨b, hb⟩ : ∃ b : Bool, ν b = ν' := by
      rcases hν' with h | h
      · exact ⟨true, by simpa [ν] using h.symm⟩
      · exact ⟨false, by simpa [ν] using h.symm⟩
    have hjJ : (j, b) ∈ J :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hb] using hgerm⟩
    apply hfwavoid
    refine mem_iUnion₂.mpr ⟨(j, b), hjJ, ?_⟩
    rw [show T (j, b) = (nk j).signedLevelChart (a j) (ν b) (hν b) from rfl,
      SpatialNeck.signedLevelChart_image]
    simpa only [hb, add_sub_cancel, heq, mem_Ioo] using hpoint
  · exact isCompact_iUnion (fun i => (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      ((nk i).map.contMDiffOn_toFun.continuousOn.mono (hsource4 i)))


theorem exists_finite_disjoint_spatial_neck_barriers_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (ι : Type v) (p : ι → M)
          (nk : ∀ i, SpatialNeck g eps (p i)) (a : ι → ℝ) (s : Finset ι),
          (∀ i ∈ s, |a i| ≤ 3) →
          ∀ (A : ℝ) (P : Set M), (∀ i ∈ s, A < (1 - 4323 * eps) * metricScalarAt g (p i)) →
            (∀ x ∈ P, metricScalarAt g x ≤ A →
              IsCompact (closure (connectedComponentIn
                (⋃ i ∈ s, range (fun q : Sphere 2 => (nk i).map (q, a i)))ᶜ x))) →
            ∃ t : Finset ι, t ⊆ s ∧
              (t : Set ι).PairwiseDisjoint
                (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) ∧
              (∀ u : Finset ι, u ⊆ s →
                (u : Set ι).PairwiseDisjoint
                  (fun i => range (fun q : Sphere 2 => (nk i).map (q, a i))) →
                u.card ≤ t.card) ∧
              (s.Nonempty → t.Nonempty) ∧
              ∀ x ∈ P, metricScalarAt g x ≤ A →
                let V := connectedComponentIn
                  (⋃ i ∈ t, range (fun q : Sphere 2 => (nk i).map (q, a i)))ᶜ x
                let W := connectedComponentIn
                  (⋃ i ∈ s, range (fun q : Sphere 2 => (nk i).map (q, a i)))ᶜ x
                IsCompact (closure V) ∧
                closure V ⊆ closure W ∪ ⋃ i ∈ t, (nk i).map '' (univ ×ˢ Icc (-4 : ℝ) 4) := by
  obtain ⟨eta₀, heta₀, hselect⟩ :=
    exists_finite_disjoint_spatial_neck_spheres_tolerance_of_error.{u, v} (1 / 100) (by norm_num)
  obtain ⟨eta₁, heta₁, hretract⟩ := exists_spatial_neck_complement_retraction_tolerance.{u, v}
  refine ⟨min eta₀ eta₁, lt_min heta₀ heta₁, ?_⟩
  intro eps heps M _ _ _ _ g ι p nk a s ha A P hA hcompact
  obtain ⟨t, hts, htdis, htmax, htne, hgraphs⟩ := hselect eps (heps.trans (min_le_left _ _))
    M g ι p nk a s ha
  refine ⟨t, hts, htdis, htmax, htne, ?_⟩
  intro x hxP hx V W
  let J := {i // i ∈ t}
  have hfinite : Finite J := inferInstance
  let K := ⋃ i ∈ t, (nk i).map '' (univ ×ˢ Icc (-4 : ℝ) 4)
  have hdisJ : Pairwise (fun i j : J =>
      Disjoint (range (fun q : Sphere 2 => (nk i.val).map (q, a i.val)))
        (range (fun q : Sphere 2 => (nk j.val).map (q, a j.val)))) := by
    intro i j hij
    exact htdis i.property j.property (fun h => hij (Subtype.ext h))
  have hcompJ : connectedComponentIn
      (⋃ i : J, range (fun q : Sphere 2 => (nk i.val).map (q, a i.val)))ᶜ x = V := by
    congr 2
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, i.property, hi⟩
    · rintro ⟨i, hi, hiz⟩
      exact ⟨⟨i, hi⟩, hiz⟩
  have hKJ : (⋃ i : J, (nk i.val).map '' (univ ×ˢ Icc (-4 : ℝ) 4)) = K := by
    ext z
    simp only [mem_iUnion, exists_prop, K]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, i.property, hi⟩
    · rintro ⟨i, hi, hiz⟩
      exact ⟨⟨i, hi⟩, hiz⟩
  obtain ⟨f, hf, hfx, himage, hfix, hKcompact⟩ := hretract eps (heps.trans (min_le_right _ _))
    M g J (fun i => p i.val) (fun i => nk i.val) (fun i => a i.val)
    (fun i => ha i.val (hts i.property)) hdisJ A x
    (fun i => hA i.val (hts i.property)) hx
  rw [hcompJ] at hf himage
  rw [hKJ] at hfix hKcompact
  have hcleared : f '' V ⊆ (⋃ i ∈ s, range (fun q : Sphere 2 => (nk i).map (q, a i)))ᶜ := by
    intro z hz
    obtain ⟨hzV, hzthin⟩ := himage hz
    intro hzold
    obtain ⟨i, hi, q, hq⟩ := mem_iUnion₂.mp hzold
    by_cases hit : i ∈ t
    · exact connectedComponentIn_subset _ x hzV (mem_iUnion₂.mpr ⟨i, hit, q, hq⟩)
    · obtain ⟨j, hj, η, h, hh, hsmall, hmem, heq, hrange⟩ := hgraphs i hi hit
      apply hzthin
      refine mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
      have hsource : (η.symm q, h (η.symm q)) ∈
          univ ×ˢ Ioo (a j - 1 / 100) (a j + 1 / 100) := by
        refine ⟨mem_univ _, ?_, ?_⟩ <;>
          linarith [(abs_lt.mp (hsmall (η.symm q))).1, (abs_lt.mp (hsmall (η.symm q))).2]
      refine ⟨(η.symm q, h (η.symm q)), hsource, ?_⟩
      rw [heq, η.apply_symm_apply]
      exact hq
  have hxV : x ∈ V := by
    apply mem_connectedComponentIn
    intro hxbar
    obtain ⟨i, hi, q, hq⟩ := mem_iUnion₂.mp hxbar
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (nk i).eps_pos).mpr (by linarith [(nk i).eps_small])
    have hscalar := (nk i).scalar_bounds_on_image_window
      ⟨(q, a i), ⟨mem_univ _, by linarith [(abs_le.mp (ha i (hts hi))).1],
        by linarith [(abs_le.mp (ha i (hts hi))).2]⟩, hq⟩
    exact (not_lt_of_ge hx) ((hA i (hts hi)).trans_le hscalar.1)
  have hsubimage : f '' V ⊆ W :=
    (isPreconnected_connectedComponentIn.image f hf).subset_connectedComponentIn
      ⟨x, hxV, hfx⟩ hcleared
  have hsub : V ⊆ closure W ∪ K := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact Or.inr hzK
    · exact Or.inl (subset_closure (hsubimage ⟨z, hz, hfix hzK⟩))
  have hclsub : closure V ⊆ closure W ∪ K :=
    closure_minimal hsub (isClosed_closure.union hKcompact.isClosed)
  exact ⟨((hcompact x hxP hx).union hKcompact).of_isClosed_subset isClosed_closure hclsub, hclsub⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/FiniteDisjointBarriers.lean ======
