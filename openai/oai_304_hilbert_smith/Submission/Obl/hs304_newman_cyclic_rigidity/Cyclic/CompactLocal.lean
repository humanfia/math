module

/- Adapted from the seed's `Submission/Seed/HSPort/hs_newman/Cyclic/CompactLocal.lean`
   (three-space): the Euclidean dimension is generalized from `3` to `k + 2` and the top degree
   from `3` to `k + 2`. -/

public import Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.GoodTransport
public import Submission.Seed.HSPort.hs_newman.Cyclic.CompactSupport

/-!
# Hatcher's Lemma 3.27 for compact sets in `(k + 2)`-manifolds

* `good_compl_biUnion_convex`: finite unions of compact convex sets in `ℝ^(k+2)` have good
  complements (Mayer–Vietoris induction from the convex case).
* `good_compl_compact_euclidean`: every compact subset of `ℝ^(k+2)` has good complement
  (compact support of relative classes plus a finite union of small balls).
* `good_compl_compact`: the same for compact subsets of Hausdorff spaces locally homeomorphic to
  open subsets of `ℝ^(k+2)` (charts, excision, Mayer–Vietoris induction).
* `exists_fundamental_class`, `fundamental_class_unique`: Lemma 3.27(b) for any compatible system
  of local classes (`IsLocalOrientation`).
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function Topology
open Submission.Seed.HSPort.hs_newman.Cyclic.Relative

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative

/-- Finitely many small closed balls about points of a compact set `K` cover `K` and avoid a
compact set `T` disjoint from `K`. -/
theorem exists_closedBalls_cover {k : ℕ} {K T : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    (hK : IsCompact K) (hT : IsCompact T) (hTK : T ⊆ Kᶜ) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin (k + 2)))) (r : EuclideanSpace ℝ (Fin (k + 2)) → ℝ),
      (∀ x ∈ F, x ∈ K ∧ 0 < r x) ∧ K ⊆ ⋃ x ∈ F, Metric.closedBall x (r x) ∧
        T ⊆ (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ := by
  -- about each point of `K` a closed ball missing `T`
  have h : ∀ x, ∃ ε > 0, x ∈ K → Metric.closedBall x ε ⊆ Tᶜ := by
    intro x
    by_cases hx : x ∈ K
    · have hxT : x ∉ T := fun h => hTK h hx
      obtain ⟨ε, hε, hεT⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hT.isClosed.isOpen_compl.mem_nhds hxT)
      exact ⟨ε, hε, fun _ => hεT⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr0 hr using h
  -- finitely many of the open balls cover `K`
  obtain ⟨F, hFK, hKF⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (r x))
    (fun x _ => Metric.ball_mem_nhds x (hr0 x))
  refine ⟨F, r, fun x hx => ⟨hFK x hx, hr0 x⟩, ?_, ?_⟩
  · exact hKF.trans (iUnion₂_mono fun x _ => Metric.ball_subset_closedBall)
  · intro t ht hmem
    obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp hmem
    exact hr x (hFK x hx) htx ht

/-- Finite unions of compact convex sets in `ℝ^(k+2)` have good complements. -/
theorem good_compl_biUnion_convex (k : ℕ) {ι : Type*} (s : Finset ι)
    (K : ι → Set (EuclideanSpace ℝ (Fin (k + 2))))
    (hK : ∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i)) : Good k (⋃ i ∈ s, K i)ᶜ := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty]
    exact good_univ k
  | insert i s hi ih =>
    have hKi := hK i (Finset.mem_insert_self i s)
    have hKs : ∀ j ∈ s, Convex ℝ (K j) ∧ IsCompact (K j) :=
      fun j hj => hK j (Finset.mem_insert_of_mem hj)
    -- `(K i ∪ A)ᶜ = (K i)ᶜ ∩ Aᶜ`, and `(K i)ᶜ ∪ Aᶜ = (⋃ j ∈ s, K i ∩ K j)ᶜ`
    rw [Finset.set_biUnion_insert, compl_union]
    refine Good.inter hKi.2.isClosed.isOpen_compl
      (s.isCompact_biUnion fun j hj => (hKs j hj).2).isClosed.isOpen_compl
      (good_compl_convex k hKi.1 hKi.2) (ih K hKs) ?_
    rw [← compl_inter, inter_iUnion₂]
    exact ih (fun j => K i ∩ K j)
      fun j hj => ⟨hKi.1.inter (hKs j hj).1, hKi.2.inter_right (hKs j hj).2.isClosed⟩

/-- **Hatcher, Lemma 3.27(a)** in `ℝ^(k+2)`. -/
theorem good_compl_compact_euclidean (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    (hK : IsCompact K) : Good k Kᶜ := by
  -- every class of `Kᶜ` comes from the complement of finitely many small closed balls about
  -- points of `K`
  have key : ∀ (n : ℕ) (a : homology Kᶜ n),
      ∃ (F : Finset (EuclideanSpace ℝ (Fin (k + 2)))) (r : EuclideanSpace ℝ (Fin (k + 2)) → ℝ),
        (∀ x ∈ F, x ∈ K ∧ 0 < r x) ∧
        ∃ (h : (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ ⊆ Kᶜ)
          (a' : homology (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ n), res h n a' = a := by
    intro n a
    obtain ⟨T, hTc, hTK, hT⟩ := exists_compact_support Kᶜ n a
    obtain ⟨F, r, hF, hKF, hTF⟩ := exists_closedBalls_cover hK hTc hTK
    have h : (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hKF
    obtain ⟨a', ha'⟩ := hT _ h hTF
    exact ⟨F, r, hF, h, a', ha'⟩
  have hgood : ∀ (F : Finset (EuclideanSpace ℝ (Fin (k + 2))))
      (r : EuclideanSpace ℝ (Fin (k + 2)) → ℝ),
      Good k (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ :=
    fun F r => good_compl_biUnion_convex k F _
      fun x _ => ⟨convex_closedBall x (r x), isCompact_closedBall x (r x)⟩
  refine ⟨fun n hn => ⟨fun a b => ?_⟩, fun a ha => ?_⟩
  · have hz : ∀ c : homology Kᶜ n, c = 0 := by
      intro c
      obtain ⟨F, r, -, h, c', rfl⟩ := key n c
      rw [((hgood F r).1 n hn).elim c' 0, map_zero]
    rw [hz a, hz b]
  · obtain ⟨F, r, hF, h, a', rfl⟩ := key (k + 2) a
    suffices ha' : a' = 0 by rw [ha', map_zero]
    apply (hgood F r).2
    intro y hy
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp hy)
    -- the restriction of `a'` to the complement of the ball about `x ∈ K` containing `y`
    -- vanishes, since it is detected at `x`, where it is the local class of `a` at `x`
    have hB : (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ ⊆ (Metric.closedBall x (r x))ᶜ :=
      compl_subset_compl.mpr (subset_biUnion_of_mem (u := fun x => Metric.closedBall x (r x)) hxF)
    have hxB : x ∈ Metric.closedBall x (r x) := Metric.mem_closedBall_self (hF x hxF).2.le
    have hb : res hB (k + 2) a' = 0 := by
      apply (convex_toPoint_bijective k (convex_closedBall x (r x))
        (isCompact_closedBall x (r x)) hxB (k + 2)).1
      rw [map_zero, toPoint_eq_atPoint, atPoint_res]
      have hx := ha x (fun h' => h' (hF x hxF).1)
      rw [atPoint_res] at hx
      exact hx
    have hy' := atPoint_res hB (x := y) (fun h' => h' hyx) (k + 2) a'
    rw [hb, map_zero] at hy'
    exact hy'.symm

/-- Spaces each of whose points has an open neighbourhood homeomorphic to an open subset of
`ℝ^(k+2)`. -/
@[expose] def LocallyEuclidean (k : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin (k + 2)))), IsOpen U ∧ x ∈ U ∧
    IsOpen V ∧ Nonempty (U ≃ₜ V)

/-- Single chart: a compact set inside an open set homeomorphic to an open subset of `ℝ^(k+2)`
has good complement (excision to the chart, transport along the chart, excision in
`ℝ^(k+2)`). -/
theorem good_compl_of_isCompact_subset_chart {k : ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] {U : Set X} {V : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hU : IsOpen U)
    (hV : IsOpen V) (e : U ≃ₜ V) {C : Set X} (hC : IsCompact C) (hCU : C ⊆ U) : Good k Cᶜ := by
  rw [good_iff_subtype hU hC.isClosed hCU]
  have hCU' : IsCompact (Subtype.val ⁻¹' C : Set U) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hCU]
    exact hC
  -- the compact subset of `V` corresponding to `C`
  have hD : IsCompact (e.symm ⁻¹' (Subtype.val ⁻¹' C) : Set V) :=
    e.symm.isCompact_preimage.mpr hCU'
  have hF : IsCompact (Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' C) : Set V) :
      Set (EuclideanSpace ℝ (Fin (k + 2)))) :=
    hD.image continuous_subtype_val
  have hFV : (Subtype.val '' (e.symm ⁻¹' (Subtype.val ⁻¹' C) : Set V) :
      Set (EuclideanSpace ℝ (Fin (k + 2)))) ⊆ V := by
    rintro _ ⟨p, _, rfl⟩
    exact p.2
  have hG := (good_iff_subtype hV hF.isClosed hFV).mp (good_compl_compact_euclidean k hF)
  rw [Subtype.val_injective.preimage_image] at hG
  refine Good.of_homeomorph e (fun x => ?_) hG
  simp only [mem_compl_iff, mem_preimage, Homeomorph.symm_apply_apply]

/-- Finite unions of compact sets, each inside a chart, have good complements
(Mayer–Vietoris induction; the overlap with the last set lies in its chart). -/
theorem good_compl_biUnion_of_charts {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    {ι : Type*} (t : Finset ι) (K U : ι → Set X)
    (hK : ∀ i ∈ t, IsCompact (K i) ∧ K i ⊆ U i ∧ IsOpen (U i) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin (k + 2))), IsOpen V ∧ Nonempty (U i ≃ₜ V)) :
    Good k (⋃ i ∈ t, K i)ᶜ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty]
    exact good_univ k
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, compl_union]
    obtain ⟨hKa, hKaU, hUa, V, hV, ⟨e⟩⟩ := hK a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, IsCompact (K i) ∧ K i ⊆ U i ∧ IsOpen (U i) ∧
        ∃ V : Set (EuclideanSpace ℝ (Fin (k + 2))), IsOpen V ∧ Nonempty (U i ≃ₜ V) :=
      fun i hi => hK i (Finset.mem_insert_of_mem hi)
    have hA : IsCompact (⋃ i ∈ s, K i) := s.isCompact_biUnion fun i hi => (hs i hi).1
    refine Good.inter hKa.isClosed.isOpen_compl hA.isClosed.isOpen_compl
      (good_compl_of_isCompact_subset_chart hUa hV e hKa hKaU) (ih hs) ?_
    rw [← compl_inter]
    exact good_compl_of_isCompact_subset_chart hUa hV e (hKa.inter_right hA.isClosed)
      (inter_subset_left.trans hKaU)

/-- Lemma 3.27(a) for locally Euclidean Hausdorff spaces: a compact set is a finite union of
compact sets inside charts. -/
theorem good_compl_compact_of_locallyEuclidean {k : ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] (hX : LocallyEuclidean k X) {K : Set X} (hK : IsCompact K) : Good k Kᶜ := by
  choose U V hU hxU hV he using hX
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover U (fun x _ => (hU x).mem_nhds (hxU x))
  obtain ⟨L, hLc, hLU, hKL⟩ := hK.finite_compact_cover t U (fun i _ => hU i) htK
  rw [hKL]
  exact good_compl_biUnion_of_charts t L U fun i _ => ⟨hLc i, hLU i, hU i, V i, hV i, he i⟩

/-- Gluing step for fundamental classes: classes of two compact sets with the given point values
glue to such a class of their union (relative Mayer–Vietoris; the two classes agree near the
intersection, by goodness of its complement). -/
theorem exists_class_union_of_good {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean k X) (o : ∀ x : X, homology ({x}ᶜ : Set X) (k + 2)) {A C : Set X}
    (hA : IsCompact A) (hC : IsCompact C)
    (hμA : ∃ μ : homology Aᶜ (k + 2), ∀ x (hx : x ∈ A), toPoint hx (k + 2) μ = o x)
    (hμC : ∃ μ : homology Cᶜ (k + 2), ∀ x (hx : x ∈ C), toPoint hx (k + 2) μ = o x) :
    ∃ μ : homology (A ∪ C)ᶜ (k + 2), ∀ x (hx : x ∈ A ∪ C), toPoint hx (k + 2) μ = o x := by
  obtain ⟨μA, hA'⟩ := hμA
  obtain ⟨μC, hC'⟩ := hμC
  have hG : Good k (Aᶜ ∪ Cᶜ) := by
    rw [← compl_inter]
    exact good_compl_compact_of_locallyEuclidean hX (hA.inter_right hC.isClosed)
  have hab : res (subset_union_left (s := Aᶜ) (t := Cᶜ)) (k + 2) μA =
      res (subset_union_right (s := Aᶜ) (t := Cᶜ)) (k + 2) μC := by
    rw [← sub_eq_zero]
    apply hG.2
    intro x hx
    have hxA : x ∈ A := by
      by_contra h
      exact hx (Or.inl h)
    have hxC : x ∈ C := by
      by_contra h
      exact hx (Or.inr h)
    rw [map_sub, atPoint_res, atPoint_res]
    change toPoint hxA (k + 2) μA - toPoint hxC (k + 2) μC = 0
    rw [hA' x hxA, hC' x hxC, sub_self]
  obtain ⟨c, hc1, hc2⟩ :=
    mv_glue hA.isClosed.isOpen_compl hC.isClosed.isOpen_compl (k + 2) μA μC hab
  have hsub : Aᶜ ∩ Cᶜ ⊆ (A ∪ C)ᶜ := fun x hx h => h.elim hx.1 hx.2
  refine ⟨res hsub (k + 2) c, fun x hx => ?_⟩
  unfold toPoint
  rw [res_res]
  rcases hx with hxA | hxC
  · rw [← hA' x hxA, ← hc1]
    unfold toPoint
    rw [res_res]
  · rw [← hC' x hxC, ← hc2]
    unfold toPoint
    rw [res_res]

/-- Finite unions of compact sets carrying classes with the given point values carry such a
class. -/
theorem exists_class_biUnion {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean k X) (o : ∀ x : X, homology ({x}ᶜ : Set X) (k + 2)) {ι : Type*}
    (t : Finset ι) (K : ι → Set X)
    (hK : ∀ i ∈ t, IsCompact (K i) ∧
      ∃ μ : homology (K i)ᶜ (k + 2), ∀ x (hx : x ∈ K i), toPoint hx (k + 2) μ = o x) :
    ∃ μ : homology (⋃ i ∈ t, K i)ᶜ (k + 2),
      ∀ x (hx : x ∈ ⋃ i ∈ t, K i), toPoint hx (k + 2) μ = o x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x hx => ?_⟩
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, mem_empty_iff_false] at hx
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsCompact (K i) ∧
        ∃ μ : homology (K i)ᶜ (k + 2), ∀ x (hx : x ∈ K i), toPoint hx (k + 2) μ = o x :=
      fun i hi => hK i (Finset.mem_insert_of_mem hi)
    have hA : IsCompact (⋃ i ∈ s, K i) := s.isCompact_biUnion fun i hi => (hs i hi).1
    have ha' := hK a (Finset.mem_insert_self a s)
    rw [Finset.set_biUnion_insert]
    exact exists_class_union_of_good hX o ha'.1 hA ha'.2 (ih hs)

/-- **Hatcher, Lemma 3.27(a)** for compact subsets of locally Euclidean Hausdorff spaces. -/
theorem good_compl_compact {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean k X) {K : Set X} (hK : IsCompact K) : Good k Kᶜ := by
  exact good_compl_compact_of_locallyEuclidean hX hK

/-- A compatible system of local classes in degree `k + 2`: near each point there is a compact
neighbourhood carrying a class that restricts to the given local classes. -/
@[expose] def IsLocalOrientation {X : Type} [TopologicalSpace X] (k : ℕ)
    (o : ∀ x : X, homology ({x}ᶜ : Set X) (k + 2)) : Prop :=
  ∀ x, ∃ B : Set X, IsCompact B ∧ B ∈ 𝓝 x ∧
    ∃ μ : homology Bᶜ (k + 2), ∀ y (hy : y ∈ B), toPoint hy (k + 2) μ = o y

/-- **Hatcher, Lemma 3.27(b)**: fundamental classes of compact sets. -/
theorem exists_fundamental_class {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean k X) {o : ∀ x : X, homology ({x}ᶜ : Set X) (k + 2)}
    (ho : IsLocalOrientation k o) {K : Set X} (hK : IsCompact K) :
    ∃ μ : homology Kᶜ (k + 2), ∀ x (hx : x ∈ K), toPoint hx (k + 2) μ = o x := by
  -- finitely many of the compact neighbourhoods `B x` cover `K`; restrict their classes to the
  -- pieces `K ∩ B x` and glue
  choose B hBc hBn μB hμB using ho
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover B (fun x _ => hBn x)
  have hKeq : K = ⋃ x ∈ t, (K ∩ B x) := by
    rw [← inter_iUnion₂]
    exact (inter_eq_left.mpr htK).symm
  rw [hKeq]
  refine exists_class_biUnion hX o t (fun x => K ∩ B x) fun x _ =>
    ⟨hK.inter_right (hBc x).isClosed,
      res (compl_subset_compl.mpr inter_subset_right) (k + 2) (μB x), fun y hy => ?_⟩
  unfold toPoint
  rw [res_res]
  exact hμB x y hy.2

/-- Classes of a compact set agreeing at every point are equal. -/
theorem fundamental_class_unique {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : LocallyEuclidean k X) {K : Set X} (hK : IsCompact K) {μ ν : homology Kᶜ (k + 2)}
    (h : ∀ x (hx : x ∈ K), toPoint hx (k + 2) μ = toPoint hx (k + 2) ν) : μ = ν := by
  rw [← sub_eq_zero]
  apply (good_compl_compact hX hK).2
  intro x hx
  have hxK : x ∈ K := notMem_compl_iff.mp hx
  change toPoint hxK (k + 2) (μ - ν) = 0
  rw [map_sub, h x hxK, sub_self]

end Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative
