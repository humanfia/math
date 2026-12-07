-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/DiscreteNeighborhoods.lean, DifferentialGeometry/Topology/Embedding/RealParameter.lean, DifferentialGeometry/Topology/PlanarJordan/BoundaryArc.lean, DifferentialGeometry/Topology/PlanarJordan/BoundaryFan.lean, DifferentialGeometry/Topology/PlanarJordan/VertexFan.lean, DifferentialGeometry/Topology/Order/DiscreteRange.lean, DifferentialGeometry/Topology/PlanarJordan/LocalArcStraightening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.TietzeExtension
import Submission.DG.External.Schoenflies.GeneralCrosscut
import Submission.DG.External.Schoenflies.Graph.VertexSquares
import Submission.DG.Topology.PlanarJordan.CrosscutExtension
import Submission.DG.Topology.PlanarJordan.VertexArcs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Topology.Homeomorph.UniformGluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/DiscreteNeighborhoods.lean ======
section


open Set Topology

namespace Metric

theorem exists_pairwise_disjoint_closedBall_of_isDiscrete
    {X ι : Type*} [PseudoMetricSpace X] {p : ι → X} (hp : Function.Injective p)
    (hdiscrete : IsDiscrete (range p)) {N : ι → Set X} (hN : ∀ i, N i ∈ 𝓝 (p i))
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i ∧ r i < δ i ∧ closedBall (p i) (r i) ⊆ N i) ∧
      Pairwise fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j)) := by
  choose R hR hsingle using fun i =>
    exists_closedBall_inter_eq_singleton_of_discrete hdiscrete (mem_range_self i)
  choose S hS hSN using fun i => mem_nhds_iff.mp (hN i)
  let r (i : ι) := min (R i / 3) (min (S i / 2) (δ i / 2))
  have hrR (i : ι) : r i ≤ R i / 3 := min_le_left _ _
  have hrS (i : ι) : r i ≤ S i / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ (i : ι) : r i ≤ δ i / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsep (i j : ι) (hij : i ≠ j) : R i < dist (p i) (p j) := by
    by_contra hnot
    have hmem : p j ∈ closedBall (p i) (R i) ∩ range p :=
      ⟨by rw [mem_closedBall, dist_comm]; exact not_lt.mp hnot, mem_range_self j⟩
    have heq : p j = p i := (hsingle i).subset hmem
    exact hij (hp heq.symm)
  refine ⟨r, fun i => ⟨lt_min (div_pos (hR i) (by norm_num))
    (lt_min (half_pos (hS i)) (half_pos (hδ i))), (hrδ i).trans_lt (half_lt_self (hδ i)),
    (closedBall_subset_ball ((hrS i).trans_lt (half_lt_self (hS i)))).trans (hSN i)⟩, ?_⟩
  intro i j hij
  apply closedBall_disjoint_closedBall
  have hsep₁ := hsep i j hij
  have hsep₂ := hsep j i hij.symm
  rw [dist_comm (p j) (p i)] at hsep₂
  linarith [hrR i, hrR j, hR i]

end Metric
end
-- ====== end DifferentialGeometry/Topology/DiscreteNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/RealParameter.lean ======
section


open Set Topology

theorem IsCompact.exists_continuous_leftInvOn
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]
    {K : Set ℝ} (hK : IsCompact K) {f : ℝ → X}
    (hf : ContinuousOn f K) (hi : InjOn f K) :
    ∃ g : X → ℝ, Continuous g ∧ LeftInvOn g f K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfc : Continuous (fun t : K => f t) := hf.domRestrict
  have hfi : Function.Injective (fun t : K => f t) := fun s t h => Subtype.ext (hi s.2 t.2 h)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' (hfc.isClosedEmbedding hfi)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K, ℝ))
  refine ⟨g, g.continuous, fun t ht => ?_⟩
  exact congrFun hg ⟨t, ht⟩

theorem IsCompact.exists_pairwise_disjoint_open_image_neighborhoods
    {X ι : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]
    {K : Set ℝ} (hK : IsCompact K) {f : ℝ → X}
    (hf : ContinuousOn f K) (hi : InjOn f K)
    {C V : ι → Set ℝ} (hCK : ∀ i, C i ⊆ K) (hV : ∀ i, IsOpen (V i))
    (hCV : ∀ i, C i ⊆ V i) (hdis : Pairwise fun i j => Disjoint (V i) (V j))
    {N : ι → Set X} (hN : ∀ i, N i ∈ 𝓝ˢ (f '' C i)) :
    ∃ U : ι → Set X,
      (∀ i, IsOpen (U i) ∧ f '' C i ⊆ U i ∧ U i ⊆ N i ∧ U i ∩ f '' K ⊆ f '' V i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  obtain ⟨g, hg, hgf⟩ := hK.exists_continuous_leftInvOn hf hi
  choose W hW hCW hWN using fun i => mem_nhdsSet_iff_exists.mp (hN i)
  refine ⟨fun i => W i ∩ g ⁻¹' V i, ?_, ?_⟩
  · intro i
    refine ⟨(hW i).inter ((hV i).preimage hg), ?_, inter_subset_left.trans (hWN i), ?_⟩
    · rintro x ⟨t, ht, rfl⟩
      refine ⟨hCW i (mem_image_of_mem f ht), ?_⟩
      change g (f t) ∈ V i
      rw [hgf (hCK i ht)]
      exact hCV i ht
    · rintro x ⟨hx, t, ht, rfl⟩
      exact ⟨t, hgf ht ▸ hx.2, rfl⟩
  · intro i j hij
    exact disjoint_left.mpr fun x hxi hxj => disjoint_left.mp (hdis hij) hxi.2 hxj.2
end
-- ====== end DifferentialGeometry/Topology/Embedding/RealParameter.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/BoundaryArc.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_isCutPair_inter_closed_eq_singleton {C F : Set Plane} {v : Plane}
    (hC : IsJordanCurve C) (hF : IsClosed F) (hCF : (C ∩ F).Nonempty)
    (hv : v ∈ C) (hvF : v ∉ F) :
    ∃ p ∈ F, ∃ A B, IsCutPair C v p A B ∧ A ∩ F = {p} := by
  obtain ⟨q, hqC, hqF⟩ := hCF
  have hvq : v ≠ q := fun heq => hvF (heq ▸ hqF)
  obtain ⟨A, B, hcut⟩ := exists_isCutPair hC hv hqC hvq
  obtain ⟨f, hf, hi, himage, hf0, hf1⟩ := hcut.fst
  obtain ⟨t, ht, _, htF, hbefore⟩ := exists_first_mem hf hF
    one_mem_I (hf1.symm ▸ hqF)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro heq
    apply hvF
    simpa only [← heq, hf0] using htF)
  let P := f '' Icc 0 t
  let T := f '' Icc t 1
  have hPI : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hTI : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  have hPA : P ⊆ A := himage ▸ image_mono hPI
  have hTA : T ⊆ A := himage ▸ image_mono hTI
  have hfirst : P ∩ F = {f t} := by
    apply Subset.antisymm
    · rintro x ⟨⟨s, hs, rfl⟩, hsF⟩
      have hst : s = t := le_antisymm hs.2 (not_lt.mp (fun hlt => hbefore s (hPI hs) hlt hsF))
      exact congrArg f hst
    · exact singleton_subset_iff.mpr ⟨⟨t, ⟨ht.1, le_rfl⟩, rfl⟩, htF⟩
  by_cases ht1 : t = 1
  · subst t
    refine ⟨q, hqF, A, B, hcut, ?_⟩
    simpa only [P, himage, hf1] using hfirst
  have htt : t < 1 := lt_of_le_of_ne ht.2 ht1
  have harcP : IsArcBetween P v (f t) := by
    simpa only [uIcc_of_le htpos.le, hf0] using
      isArcBetween_subarc_of_injOn_I hf hi zero_mem_I ht htpos.ne
  have harcT : IsArcBetween T (f t) q := by
    simpa only [uIcc_of_le ht.2, hf1] using
      isArcBetween_subarc_of_injOn_I hf hi ht one_mem_I ht1
  have hBT : ∀ x ∈ B, x ∈ T → x = q := by
    intro x hxB hxT
    have hx := hcut.inter_eq.subset ⟨hTA hxT, hxB⟩
    rcases hx with rfl | rfl
    · obtain ⟨s, hs, hsf⟩ := hxT
      have hs0 : s = 0 := hi (hTI hs) zero_mem_I (hsf.trans hf0.symm)
      exact (not_le_of_gt htpos (hs0 ▸ hs.1)).elim
    · rfl
  have hinterPB : P ∩ B = {v} := by
    apply Subset.antisymm
    · intro x hx
      rcases hcut.inter_eq.subset ⟨hPA hx.1, hx.2⟩ with rfl | rfl
      · rfl
      · obtain ⟨s, hs, hsf⟩ := hx.1
        have hs1 : s = 1 := hi (hPI hs) one_mem_I (hsf.trans hf1.symm)
        exact (not_le_of_gt htt (hs1 ▸ hs.2)).elim
    · exact singleton_subset_iff.mpr ⟨harcP.left_mem, hcut.snd.left_mem⟩
  have hinterPT : P ∩ T = {f t} := by
    apply Subset.antisymm
    · rintro x ⟨⟨s, hs, rfl⟩, ⟨u, hu, hus⟩⟩
      have hsu : s = u := hi (hPI hs) (hTI hu) hus.symm
      exact congrArg f (le_antisymm hs.2 (hsu ▸ hu.1))
    · exact singleton_subset_iff.mpr ⟨harcP.right_mem, harcT.left_mem⟩
  have hcover : P ∪ T = A := by
    change f '' Icc 0 t ∪ f '' Icc t 1 = A
    rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
    exact himage
  refine ⟨f t, htF, P, B ∪ T, ⟨harcP, hcut.snd.concatenate harcT.reverse hBT, ?_, ?_⟩, hfirst⟩
  · calc
      P ∪ (B ∪ T) = (P ∪ T) ∪ B := by ac_rfl
      _ = C := by rw [hcover, hcut.union_eq]
  · rw [inter_union_distrib_left, hinterPB, hinterPT]
    ext x
    simp [or_comm]

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/BoundaryArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/BoundaryFan.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_homeomorph_image_boundary_fan {ι : Type*} (s : Finset ι)
    {C : Set Plane} {v : Plane} {p : ι → Plane} {A B : ι → Set Plane}
    (hC : IsJordanCurve C) (hv : v ∈ C) (hp : ∀ i ∈ s, p i ∈ C)
    (hA : ∀ i ∈ s, IsArcBetween (A i) v (p i))
    (hB : ∀ i ∈ s, IsArcBetween (B i) v (p i))
    (hAI : ∀ i ∈ s, A i \ {v, p i} ⊆ inside C)
    (hBI : ∀ i ∈ s, B i \ {v, p i} ⊆ inside C)
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j = {v})
    (hBB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B i ∩ B j = {v}) :
    ∃ e : Plane ≃ₜ Plane, (∀ i ∈ s, e '' A i = B i) ∧ EqOn e id (inside C)ᶜ := by
  classical
  induction s using Finset.strongInductionOn generalizing C v p A B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨Homeomorph.refl Plane, by simp, fun _ _ => rfl⟩
    have hpv : ∀ i ∈ s, p i ≠ v := by
      intro i hi hpi
      obtain ⟨f, _, hfi, _, hf0, hf1⟩ := hA i hi
      exact zero_ne_one (hfi zero_mem_I one_mem_I (hf0.trans (hpi.symm.trans hf1.symm)))
    have hpinj : InjOn p (s : Set ι) := by
      intro i hi j hj hpij
      by_contra hij
      have hpiv : p i = v := (hAA i hi j hj hij).subset
        ⟨(hA i hi).right_mem, hpij.symm ▸ (hA j hj).right_mem⟩
      exact hpv i hi hpiv
    let F := p '' (s : Set ι)
    have hF : IsClosed F := (s.finite_toSet.image p).isClosed
    have hCF : (C ∩ F).Nonempty := by
      obtain ⟨i, hi⟩ := hs
      exact ⟨p i, hp i hi, i, hi, rfl⟩
    have hvF : v ∉ F := by
      rintro ⟨i, hi, hpi⟩
      exact hpv i hi hpi
    obtain ⟨q, hq, L, R, hcut, hLF⟩ :=
      exists_isCutPair_inter_closed_eq_singleton hC hF hCF hv hvF
    obtain ⟨i, hi, rfl⟩ := hq
    have hpR : ∀ j ∈ s.erase i, p j ∈ R \ {v, p i} := by
      intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      have hpji : p j ≠ p i := fun heq => hji (hpinj hjs hi heq)
      have hpL : p j ∉ L := by
        intro hpL
        exact hpji (hLF.subset ⟨hpL, j, hjs, rfl⟩)
      have hpLR : p j ∈ L ∪ R := hcut.union_eq.symm ▸ hp j hjs
      refine ⟨hpLR.resolve_left hpL, ?_⟩
      rintro (heq | heq)
      · exact hpv j hjs heq
      · exact hpji heq
    obtain ⟨f⟩ := exists_arcHomeo (hA i hi) (hB i hi)
    obtain ⟨e₀, he₀, hfix₀, _⟩ := exists_homeomorph_extending_crosscut
      hC (hA i hi) (hB i hi) hv (hp i hi) (hAI i hi) (hBI i hi) f
    have he₀A : e₀ '' A i = B i := he₀.image_eq.trans f.image_eq
    have he₀v : e₀ v = v := (he₀ (hA i hi).left_mem).trans f.map_left
    have he₀p : ∀ j ∈ s, e₀ (p j) = p j :=
      fun j hj => hfix₀ (fun hx => hx.1 (hp j hj))
    have he₀C : e₀ '' C = C := by
      have heq : EqOn e₀ id C := fun x hx => hfix₀ (fun hinside => hinside.1 hx)
      exact heq.image_eq.trans (image_id C)
    have hA₀ : ∀ j ∈ s, IsArcBetween (e₀ '' A j) v (p j) := by
      intro j hj
      simpa only [he₀v, he₀p j hj] using isArcBetween_image e₀ (hA j hj)
    have hAA₀ : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → (e₀ '' A j) ∩ (e₀ '' A k) = {v} := by
      intro j hj k hk hjk
      rw [← image_inter e₀.injective, hAA j hj k hk hjk, image_singleton, he₀v]
    have hA₀I : ∀ j ∈ s, (e₀ '' A j) \ {v, p j} ⊆ inside C := by
      intro j hj x hx
      obtain ⟨y, hy, rfl⟩ := hx.1
      have hyends : y ∉ ({v, p j} : Set Plane) := by
        rintro (rfl | rfl)
        · exact hx.2 (Or.inl he₀v)
        · exact hx.2 (Or.inr (he₀p j hj))
      have hmem : e₀ y ∈ e₀ '' inside C := ⟨y, hAI j hj ⟨hy, hyends⟩, rfl⟩
      rwa [image_inside, he₀C] at hmem
    have hnewA : ∀ j ∈ s.erase i, (e₀ '' A j) \ {v, p j} ⊆ inside (R ∪ B i) := by
      intro j hj
      have hjs := (Finset.mem_erase.mp hj).2
      apply arc_diff_subset_crosscut_side hC (hB i hi) hcut.symm (hBI i hi)
        (hA₀ j hjs) ?_ (hpR j hj)
      intro x hx
      refine ⟨hA₀I j hjs hx, ?_⟩
      intro hxi
      have hxv : x = v := (hAA₀ j hjs i hi (Finset.mem_erase.mp hj).1).subset
        ⟨hx.1, he₀A.symm ▸ hxi⟩
      exact hx.2 (Or.inl hxv)
    have hnewB : ∀ j ∈ s.erase i, B j \ {v, p j} ⊆ inside (R ∪ B i) := by
      intro j hj
      have hjs := (Finset.mem_erase.mp hj).2
      apply arc_diff_subset_crosscut_side hC (hB i hi) hcut.symm (hBI i hi)
        (hB j hjs) ?_ (hpR j hj)
      intro x hx
      refine ⟨hBI j hjs hx, ?_⟩
      intro hxi
      have hxv : x = v := (hBB j hjs i hi (Finset.mem_erase.mp hj).1).subset ⟨hx.1, hxi⟩
      exact hx.2 (Or.inl hxv)
    have hnewC := isJordanCurve_cut_arc_union (hB i hi) hcut.symm (hBI i hi)
    obtain ⟨e₁, he₁, hfix₁⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
      hnewC (Or.inr (hB i hi).left_mem) (fun j hj => Or.inl (hpR j hj).1)
      (fun j hj => hA₀ j (Finset.mem_erase.mp hj).2)
      (fun j hj => hB j (Finset.mem_erase.mp hj).2) hnewA hnewB
      (fun j hj k hk hjk => hAA₀ j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2 hjk)
      (fun j hj k hk hjk => hBB j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2 hjk)
    have hcover := (crosscut_regions hC (hB i hi) hcut.symm (hBI i hi)).1
    have hsmall : inside (R ∪ B i) ⊆ inside C \ B i :=
      fun _ hx => hcover.symm.subset (Or.inl hx)
    refine ⟨e₀.trans e₁, ?_, ?_⟩
    · intro j hj
      change (e₁ ∘ e₀) '' A j = B j
      rw [image_comp]
      by_cases hji : j = i
      · subst j
        rw [he₀A]
        have heq : EqOn e₁ id (B i) := fun _ hx => hfix₁ (fun hy => (hsmall hy).2 hx)
        exact heq.image_eq.trans (image_id (B i))
      · exact he₁ j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    · intro x hx
      change e₁ (e₀ x) = x
      rw [hfix₀ hx, id_eq]
      exact hfix₁ (fun hy => hx (hsmall hy).1)

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/BoundaryFan.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/VertexFan.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_homeomorph_extending_two_vertex_arcs
    {C A B A' B' : Set Plane} {v w p q : Plane}
    (hC : IsJordanCurve C) (hp : p ∈ C) (hq : q ∈ C)
    (hA : IsArcBetween A v p) (hB : IsArcBetween B v q)
    (hA' : IsArcBetween A' w p) (hB' : IsArcBetween B' w q)
    (hmeet : ∀ x ∈ A, x ∈ B → x = v)
    (hmeet' : ∀ x ∈ A', x ∈ B' → x = w)
    (hAI : A \ {p} ⊆ inside C) (hBI : B \ {q} ⊆ inside C)
    (hAI' : A' \ {p} ⊆ inside C) (hBI' : B' \ {q} ⊆ inside C)
    (f : ArcHomeo A A' v p w p) (g : ArcHomeo B B' v q w q) :
    ∃ e : Plane ≃ₜ Plane, EqOn e f.toFun A ∧ EqOn e g.toFun B ∧
      EqOn e id (inside C)ᶜ ∧ ∀ x, dist (e x) x ≤ Metric.diam (C ∪ inside C) := by
  classical
  have hagree : EqOn f.toFun g.toFun (A ∩ B) := by
    intro x hx
    rw [hmeet x hx.1 hx.2, f.map_left, g.map_left]
  have hsurj : SurjOn f.toFun (A ∩ B) (A' ∩ B') := by
    intro y hy
    rw [hmeet' y hy.1 hy.2]
    exact ⟨v, ⟨hA.left_mem, hB.left_mem⟩, f.map_left⟩
  obtain ⟨d, hdA, hdB⟩ := Homeomorph.exists_gluing_of_isCompact
    hA.isArc.isCompact hB.isArc.isCompact f.continuousOn_toFun g.continuousOn_toFun
    ⟨f.mapsTo, f.injOn, fun _ hy => f.image_eq.symm ▸ hy⟩
    ⟨g.mapsTo, g.injOn, fun _ hy => g.image_eq.symm ▸ hy⟩ hagree hsurj
  let φ : Plane → Plane := fun x => if hx : x ∈ A ∪ B then (d ⟨x, hx⟩ : Plane) else x
  let ψ : Plane → Plane := fun y => if hy : y ∈ A' ∪ B' then (d.symm ⟨y, hy⟩ : Plane) else y
  have hφ (x : Plane) (hx : x ∈ A ∪ B) : φ x = (d ⟨x, hx⟩ : Plane) := by
    simp only [φ, dite_eq_left hx]
  have hψ (y : Plane) (hy : y ∈ A' ∪ B') : ψ y = (d.symm ⟨y, hy⟩ : Plane) := by
    simp only [ψ, dite_eq_left hy]
  have hφcont : ContinuousOn φ (A ∪ B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp d.continuous).congr (fun x => (hφ x x.property).symm)
  have hψcont : ContinuousOn ψ (A' ∪ B') := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp d.symm.continuous).congr
      (fun y => (hψ y y.property).symm)
  have hφimage : φ '' (A ∪ B) = A' ∪ B' := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hφ x hx]
      exact (d ⟨x, hx⟩).property
    · intro y hy
      refine ⟨d.symm ⟨y, hy⟩, (d.symm ⟨y, hy⟩).property, ?_⟩
      rw [hφ _ (d.symm ⟨y, hy⟩).property]
      exact congrArg Subtype.val (d.apply_symm_apply ⟨y, hy⟩)
  let F : ArcHomeo (A ∪ B) (A' ∪ B') p q p q := {
    toFun := φ
    invFun := ψ
    continuousOn_toFun := hφcont
    continuousOn_invFun := hψcont
    leftInvOn := by
      intro x hx
      rw [hφ x hx, hψ _ (d ⟨x, hx⟩).property]
      exact congrArg Subtype.val (d.symm_apply_apply ⟨x, hx⟩)
    rightInvOn := by
      intro y hy
      rw [hψ y hy, hφ _ (d.symm ⟨y, hy⟩).property]
      exact congrArg Subtype.val (d.apply_symm_apply ⟨y, hy⟩)
    image_eq := hφimage
    map_left := (hφ p (Or.inl hA.right_mem)).trans ((hdA p hA.right_mem).trans f.map_right)
    map_right := (hφ q (Or.inr hB.right_mem)).trans ((hdB q hB.right_mem).trans g.map_right) }
  have hP := hA.reverse.concatenate hB hmeet
  have hQ := hA'.reverse.concatenate hB' hmeet'
  have hPI : (A ∪ B) \ {p, q} ⊆ inside C := by
    rintro x ⟨hx, hends⟩
    rcases hx with hx | hx
    · exact hAI ⟨hx, fun hxp => hends (Or.inl hxp)⟩
    · exact hBI ⟨hx, fun hxq => hends (Or.inr hxq)⟩
  have hQI : (A' ∪ B') \ {p, q} ⊆ inside C := by
    rintro x ⟨hx, hends⟩
    rcases hx with hx | hx
    · exact hAI' ⟨hx, fun hxp => hends (Or.inl hxp)⟩
    · exact hBI' ⟨hx, fun hxq => hends (Or.inr hxq)⟩
  obtain ⟨e, he, hfix, hdist⟩ :=
    exists_homeomorph_extending_crosscut hC hP hQ hp hq hPI hQI F
  refine ⟨e, ?_, ?_, hfix, hdist⟩
  · intro x hx
    exact (he (Or.inl hx)).trans ((hφ x (Or.inl hx)).trans (hdA x hx))
  · intro x hx
    exact (he (Or.inr hx)).trans ((hφ x (Or.inr hx)).trans (hdB x hx))

theorem exists_homeomorph_image_two_vertex_arcs
    {C A B A' B' : Set Plane} {v w p q : Plane}
    (hC : IsJordanCurve C) (hp : p ∈ C) (hq : q ∈ C)
    (hA : IsArcBetween A v p) (hB : IsArcBetween B v q)
    (hA' : IsArcBetween A' w p) (hB' : IsArcBetween B' w q)
    (hmeet : ∀ x ∈ A, x ∈ B → x = v)
    (hmeet' : ∀ x ∈ A', x ∈ B' → x = w)
    (hAI : A \ {p} ⊆ inside C) (hBI : B \ {q} ⊆ inside C)
    (hAI' : A' \ {p} ⊆ inside C) (hBI' : B' \ {q} ⊆ inside C) :
    ∃ e : Plane ≃ₜ Plane, e '' A = A' ∧ e '' B = B' ∧ e v = w ∧
      EqOn e id (inside C)ᶜ ∧ ∀ x, dist (e x) x ≤ Metric.diam (C ∪ inside C) := by
  obtain ⟨f⟩ := exists_arcHomeo hA hA'
  obtain ⟨g⟩ := exists_arcHomeo hB hB'
  obtain ⟨e, heA, heB, hfix, hdist⟩ := exists_homeomorph_extending_two_vertex_arcs
    hC hp hq hA hB hA' hB' hmeet hmeet' hAI hBI hAI' hBI' f g
  exact ⟨e, heA.image_eq.trans f.image_eq, heB.image_eq.trans g.image_eq,
    (heA hA.left_mem).trans f.map_left, hfix, hdist⟩

theorem exists_homeomorph_image_vertex_fan_of_nontrivial {ι : Type*} (s : Finset ι)
    (hs : s.Nontrivial) {C : Set Plane} {v : Plane} {p : ι → Plane} {A B : ι → Set Plane}
    (hC : IsJordanCurve C) (hp : ∀ i ∈ s, p i ∈ C)
    (hA : ∀ i ∈ s, IsArcBetween (A i) v (p i))
    (hB : ∀ i ∈ s, IsArcBetween (B i) v (p i))
    (hAI : ∀ i ∈ s, A i \ {p i} ⊆ inside C)
    (hBI : ∀ i ∈ s, B i \ {p i} ⊆ inside C)
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j = {v})
    (hBB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B i ∩ B j = {v}) :
    ∃ e : Plane ≃ₜ Plane, (∀ i ∈ s, e '' A i = B i) ∧
      e v = v ∧ EqOn e id (inside C)ᶜ := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := hs
  have hpv : ∀ k ∈ s, p k ≠ v := by
    intro k hk hpk
    obtain ⟨f, _, hfi, _, hf0, hf1⟩ := hA k hk
    exact zero_ne_one (hfi zero_mem_I one_mem_I (hf0.trans (hpk.symm.trans hf1.symm)))
  have hpinj : InjOn p (s : Set ι) := by
    intro k hk l hl hkl
    by_contra hne
    exact hpv k hk ((hAA k hk l hl hne).subset
      ⟨(hA k hk).right_mem, hkl.symm ▸ (hA l hl).right_mem⟩)
  obtain ⟨e₀, he₀i, he₀j, he₀v, hfix₀, _⟩ := exists_homeomorph_image_two_vertex_arcs
    hC (hp i hi) (hp j hj) (hA i hi) (hA j hj) (hB i hi) (hB j hj)
    (fun _ hx hy => (hAA i hi j hj hij).subset ⟨hx, hy⟩)
    (fun _ hx hy => (hBB i hi j hj hij).subset ⟨hx, hy⟩)
    (hAI i hi) (hAI j hj) (hBI i hi) (hBI j hj)
  have he₀p : ∀ k ∈ s, e₀ (p k) = p k :=
    fun k hk => hfix₀ (fun hx => hx.1 (hp k hk))
  have he₀C : e₀ '' C = C := by
    have heq : EqOn e₀ id C := fun _ hx => hfix₀ (fun hinside => hinside.1 hx)
    exact heq.image_eq.trans (image_id C)
  have hA₀ : ∀ k ∈ s, IsArcBetween (e₀ '' A k) v (p k) := by
    intro k hk
    simpa only [he₀v, he₀p k hk] using isArcBetween_image e₀ (hA k hk)
  have hAA₀ : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → (e₀ '' A k) ∩ (e₀ '' A l) = {v} := by
    intro k hk l hl hkl
    rw [← image_inter e₀.injective, hAA k hk l hl hkl, image_singleton, he₀v]
  have hA₀I : ∀ k ∈ s, (e₀ '' A k) \ {p k} ⊆ inside C := by
    intro k hk x hx
    obtain ⟨y, hy, rfl⟩ := hx.1
    have hyp : y ≠ p k := by
      rintro rfl
      exact hx.2 (he₀p k hk)
    have hmem : e₀ y ∈ e₀ '' inside C := ⟨y, hAI k hk ⟨hy, hyp⟩, rfl⟩
    rwa [image_inside, he₀C] at hmem
  let P := B i ∪ B j
  have hP : IsArcBetween P (p i) (p j) := (hB i hi).reverse.concatenate (hB j hj)
    (fun _ hx hy => (hBB i hi j hj hij).subset ⟨hx, hy⟩)
  have hvP : v ∈ P := Or.inl (hB i hi).left_mem
  have hPI : P \ {p i, p j} ⊆ inside C := by
    rintro x ⟨hx, hends⟩
    rcases hx with hx | hx
    · exact hBI i hi ⟨hx, fun hxp => hends (Or.inl hxp)⟩
    · exact hBI j hj ⟨hx, fun hxq => hends (Or.inr hxq)⟩
  obtain ⟨L, R, hcut⟩ := exists_isCutPair hC (hp i hi) (hp j hj)
    (fun heq => hij (hpinj hi hj heq))
  let t := (s.erase i).erase j
  let T (U : Set Plane) := t.filter (fun k => p k ∈ U)
  have hts : ∀ k ∈ t, k ∈ s := fun _ hk => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
  have htne : ∀ k ∈ t, k ≠ i ∧ k ≠ j := fun _ hk =>
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
  have hpends : ∀ k ∈ t, p k ∉ ({p i, p j} : Set Plane) := by
    intro k hk
    rintro (heq | heq)
    · exact (htne k hk).1 (hpinj (hts k hk) hi heq)
    · exact (htne k hk).2 (hpinj (hts k hk) hj heq)
  have hAavoid : ∀ k ∈ t, (e₀ '' A k) \ {v, p k} ⊆ inside C \ P := by
    intro k hk x hx
    refine ⟨hA₀I k (hts k hk) ⟨hx.1, fun heq => hx.2 (Or.inr heq)⟩, ?_⟩
    rintro (hxi | hxj)
    · exact hx.2 (Or.inl ((hAA₀ k (hts k hk) i hi (htne k hk).1).subset
        ⟨hx.1, he₀i.symm ▸ hxi⟩))
    · exact hx.2 (Or.inl ((hAA₀ k (hts k hk) j hj (htne k hk).2).subset
        ⟨hx.1, he₀j.symm ▸ hxj⟩))
  have hBavoid : ∀ k ∈ t, B k \ {v, p k} ⊆ inside C \ P := by
    intro k hk x hx
    refine ⟨hBI k (hts k hk) ⟨hx.1, fun heq => hx.2 (Or.inr heq)⟩, ?_⟩
    rintro (hxi | hxj)
    · exact hx.2 (Or.inl ((hBB k (hts k hk) i hi (htne k hk).1).subset ⟨hx.1, hxi⟩))
    · exact hx.2 (Or.inl ((hBB k (hts k hk) j hj (htne k hk).2).subset ⟨hx.1, hxj⟩))
  have hsideA {U V : Set Plane} (hc : IsCutPair C (p i) (p j) U V) :
      ∀ k ∈ T U, (e₀ '' A k) \ {v, p k} ⊆ inside (U ∪ P) := by
    intro k hk
    obtain ⟨hkt, hkp⟩ := Finset.mem_filter.mp hk
    exact arc_diff_subset_crosscut_side hC hP hc hPI (hA₀ k (hts k hkt))
      (hAavoid k hkt) ⟨hkp, hpends k hkt⟩
  have hsideB {U V : Set Plane} (hc : IsCutPair C (p i) (p j) U V) :
      ∀ k ∈ T U, B k \ {v, p k} ⊆ inside (U ∪ P) := by
    intro k hk
    obtain ⟨hkt, hkp⟩ := Finset.mem_filter.mp hk
    exact arc_diff_subset_crosscut_side hC hP hc hPI (hB k (hts k hkt))
      (hBavoid k hkt) ⟨hkp, hpends k hkt⟩
  have hside {U V : Set Plane} (hc : IsCutPair C (p i) (p j) U V) :
      ∃ e : Plane ≃ₜ Plane, (∀ k ∈ T U, e '' (e₀ '' A k) = B k) ∧
        EqOn e id (inside (U ∪ P))ᶜ := by
    have hsub : ∀ k ∈ T U, k ∈ s := fun k hk => hts k (Finset.mem_filter.mp hk).1
    exact exists_homeomorph_image_boundary_fan (T U)
      (isJordanCurve_cut_arc_union hP hc hPI) (Or.inr hvP)
      (fun _ hk => Or.inl (Finset.mem_filter.mp hk).2)
      (fun k hk => hA₀ k (hsub k hk)) (fun k hk => hB k (hsub k hk))
      (hsideA hc) (hsideB hc)
      (fun k hk l hl hkl => hAA₀ k (hsub k hk) l (hsub l hl) hkl)
      (fun k hk l hl hkl => hBB k (hsub k hk) l (hsub l hl) hkl)
  obtain ⟨e₁, he₁, hfix₁⟩ := hside hcut
  obtain ⟨e₂, he₂, hfix₂⟩ := hside hcut.symm
  obtain ⟨hcover, hdis, _, _⟩ := crosscut_regions hC hP hcut hPI
  have hsmall₁ : inside (L ∪ P) ⊆ inside C \ P := fun _ hx => hcover.symm.subset (Or.inl hx)
  have hsmall₂ : inside (R ∪ P) ⊆ inside C \ P := fun _ hx => hcover.symm.subset (Or.inr hx)
  have hsep₁ := jordan_curve_theorem (isJordanCurve_cut_arc_union hP hcut hPI)
  have hsep₂ := jordan_curve_theorem (isJordanCurve_cut_arc_union hP hcut.symm hPI)
  have hfixP₁ : EqOn e₁ id P := fun _ hx => hfix₁ (fun hy => (hsmall₁ hy).2 hx)
  have hfixP₂ : EqOn e₂ id P := fun _ hx => hfix₂ (fun hy => (hsmall₂ hy).2 hx)
  have hfixOther₁ : EqOn e₁ id (closure (inside (R ∪ P))) := fun _ hx =>
    hfix₁ (fun hy => disjoint_left.mp (hdis.closure_right hsep₁.isOpen_inside) hy hx)
  have hfixOther₂ : EqOn e₂ id (closure (inside (L ∪ P))) := fun _ hx =>
    hfix₂ (fun hy => disjoint_left.mp (hdis.closure_left hsep₂.isOpen_inside) hx hy)
  have hclose {D U : Set Plane} {a b : Plane} (hD : IsArcBetween D a b)
      (hDU : D \ {a, b} ⊆ U) : D ⊆ closure U := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact closure_mono hDU hD.left_mem_closure_diff
    by_cases hxb : x = b
    · subst x
      exact closure_mono hDU hD.right_mem_closure_diff
    exact subset_closure (hDU ⟨hx, fun hends => hends.elim hxa hxb⟩)
  refine ⟨(e₀.trans e₁).trans e₂, ?_, ?_, ?_⟩
  · intro k hk
    change (e₂ ∘ e₁ ∘ e₀) '' A k = B k
    rw [image_comp, image_comp]
    by_cases hki : k = i
    · subst k
      rw [he₀i, (hfixP₁.mono subset_union_left).image_eq, image_id]
      exact (hfixP₂.mono subset_union_left).image_eq.trans (image_id (B i))
    by_cases hkj : k = j
    · subst k
      rw [he₀j, (hfixP₁.mono subset_union_right).image_eq, image_id]
      exact (hfixP₂.mono subset_union_right).image_eq.trans (image_id (B j))
    have hkt : k ∈ t := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hk⟩⟩
    by_cases hkp : p k ∈ L
    · have hkL : k ∈ T L := Finset.mem_filter.mpr ⟨hkt, hkp⟩
      rw [he₁ k hkL]
      exact (hfixOther₂.mono (hclose (hB k hk) (hsideB hcut k hkL))).image_eq.trans (image_id (B k))
    · have hkpR : p k ∈ R := (hcut.union_eq.symm ▸ hp k hk).resolve_left hkp
      have hkR : k ∈ T R := Finset.mem_filter.mpr ⟨hkt, hkpR⟩
      rw [(hfixOther₁.mono (hclose (hA₀ k hk) (hsideA hcut.symm k hkR))).image_eq, image_id]
      exact he₂ k hkR
  · change e₂ (e₁ (e₀ v)) = v
    rw [he₀v, hfixP₁ hvP, id_eq, hfixP₂ hvP]
    rfl
  · intro x hx
    change e₂ (e₁ (e₀ x)) = x
    rw [hfix₀ hx, id_eq, hfix₁ (fun hy => hx (hsmall₁ hy).1), id_eq]
    exact hfix₂ (fun hy => hx (hsmall₂ hy).1)

theorem exists_homeomorph_radial_vertex_fan {ι : Type*} (s : Finset ι)
    (hs : s.Nontrivial) {A : ι → Set Plane} {v : Plane} {p : ι → Plane} {r : ℝ}
    (hr : 0 < r) (hp : ∀ i ∈ s, p i ∈ frontier (Plane.closedSquare v r))
    (hA : ∀ i ∈ s, IsArcBetween (A i) v (p i))
    (hAI : ∀ i ∈ s, A i \ {p i} ⊆ Plane.openSquare v r)
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j = {v}) :
    ∃ e : Plane ≃ₜ Plane, (∀ i ∈ s, e '' A i = segment ℝ v (p i)) ∧
      e v = v ∧ EqOn e id (Plane.openSquare v r)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  have hpdist : ∀ i ∈ s, Plane.supDist (p i) v = r := by
    intro i hi
    simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using hp i hi
  have hne : ∀ i ∈ s, v ≠ p i := by
    intro i hi heq
    have hd := hpdist i hi
    rw [← heq, Plane.supDist_self] at hd
    exact hr.ne' hd.symm
  have hpinj : InjOn p (s : Set ι) := by
    intro i hi j hj heq
    by_contra hij
    exact hne i hi ((hAA i hi j hj hij).subset
      ⟨(hA i hi).right_mem, heq.symm ▸ (hA j hj).right_mem⟩).symm
  have hradial : ∀ i ∈ s, segment ℝ v (p i) \ {p i} ⊆ Plane.openSquare v r := by
    intro i hi x hx
    change Plane.supDist x v < r
    rw [← hpdist i hi]
    exact Plane.supDist_lt_of_mem_segment (by rwa [hpdist i hi]) hx.1 hx.2
  have hrmeet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      segment ℝ v (p i) ∩ segment ℝ v (p j) = {v} := by
    intro i hi j hj hij
    apply Subset.antisymm
    · intro x hx
      exact Plane.radial_meet hr (hpdist i hi) (hpdist j hj)
        (fun heq => hij (hpinj hi hj heq)) (fun h => (h rfl).elim) hx.1 hx.2
    · exact singleton_subset_iff.mpr ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  obtain ⟨e, he, hev, hfix⟩ := exists_homeomorph_image_vertex_fan_of_nontrivial s hs
    (isJordanCurve_frontier_closedSquare v hr) hp hA
    (fun i hi => isArcBetween_segment (hne i hi))
    (by simpa only [inside_frontier_closedSquare] using hAI)
    (by simpa only [inside_frontier_closedSquare] using hradial) hAA hrmeet
  have hfix' : EqOn e id (Plane.openSquare v r)ᶜ := by
    simpa only [inside_frontier_closedSquare] using hfix
  refine ⟨e, he, hev, hfix', fun x => ?_⟩
  by_cases hx : x ∈ Plane.openSquare v r
  · have hex : e x ∈ Plane.openSquare v r := by
      by_contra hnot
      have heq : e x = x := e.injective (hfix' hnot)
      exact hnot (heq.symm ▸ hx)
    exact Metric.dist_le_diam_of_mem (Plane.isBounded_closedSquare v r)
      (Plane.openSquare_subset_closedSquare v r hex) (Plane.openSquare_subset_closedSquare v r hx)
  · rw [hfix' hx, id_eq, dist_self]
    exact Metric.diam_nonneg

theorem exists_homeomorph_image_two_vertex_arcs_radial
    {A B : Set Plane} {v p q : Plane} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ frontier (Plane.closedSquare v r))
    (hq : q ∈ frontier (Plane.closedSquare v r))
    (hA : IsArcBetween A v p) (hB : IsArcBetween B v q)
    (hmeet : ∀ x ∈ A, x ∈ B → x = v)
    (hAI : A \ {p} ⊆ Plane.openSquare v r) (hBI : B \ {q} ⊆ Plane.openSquare v r) :
    ∃ e : Plane ≃ₜ Plane, e '' A = segment ℝ v p ∧ e '' B = segment ℝ v q ∧
      e v = v ∧ EqOn e id (Plane.openSquare v r)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  let F : Bool → Set Plane | false => A | true => B
  let ends : Bool → Plane | false => p | true => q
  have hAB : A ∩ B = {v} := Subset.antisymm
    (fun x hx => hmeet x hx.1 hx.2)
    (singleton_subset_iff.mpr ⟨hA.left_mem, hB.left_mem⟩)
  obtain ⟨e, he, hev, hfix, hdist⟩ := exists_homeomorph_radial_vertex_fan
    (Finset.univ : Finset Bool)
    ⟨false, Finset.mem_univ _, true, Finset.mem_univ _, Bool.false_ne_true⟩
    (A := F) (p := ends) hr
    (by intro i _; cases i <;> assumption)
    (by intro i _; cases i <;> assumption)
    (by intro i _; cases i <;> assumption)
    (by
      intro i _ j _ hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hAB
      · exact (inter_comm B A).trans hAB
      · exact (hij rfl).elim)
  exact ⟨e, he false (Finset.mem_univ _), he true (Finset.mem_univ _), hev, hfix, hdist⟩

end DifferentialGeometry.Topology.PlanarJordan

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

theorem IsDrawing.exists_homeomorph_radial_vertex_fan
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {v : Plane} (hincident : (G.incidenceSet v).Nontrivial)
    {N : Set Plane} (hN : N ∈ nhds v) :
    ∃ r > 0, Plane.closedSquare v r ⊆ N ∧
      (∀ d ∈ E(G), ¬ G.Inc d v →
        Disjoint (Plane.closedSquare v r) (edgeArc drawing d)) ∧
      ∃ (A : {d // G.Inc d v} → Set Plane) (p : {d // G.Inc d v} → Plane)
        (e : Plane ≃ₜ Plane),
        (∀ d, A d ⊆ edgeArc drawing d ∧ IsArcBetween (A d) v (p d) ∧
          p d ∈ frontier (Plane.closedSquare v r) ∧ A d \ {p d} ⊆ Plane.openSquare v r) ∧
        (∀ d, e '' A d = segment ℝ v (p d)) ∧ e v = v ∧
        EqOn e id (Plane.openSquare v r)ᶜ ∧
        ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hincident
  have hfinite : ({d | G.Inc d v} : Set β).Finite := finite_incidenceSet v
  let _ : Fintype {d // G.Inc d v} := hfinite.fintype
  have hnontrivial : (Finset.univ : Finset {d // G.Inc d v}).Nontrivial :=
    ⟨⟨a, ha⟩, Finset.mem_univ _, ⟨b, hb⟩, Finset.mem_univ _,
      fun heq => hab (congrArg Subtype.val heq)⟩
  obtain ⟨r, hr, hN', hedge, A, p, hall, hmeet, _⟩ :=
    h.exists_vertex_arcs_in_square ha.vertex_mem hN
  have hp : ∀ d, p d ∈ frontier (Plane.closedSquare v r) :=
    fun d => Plane.frontier_openSquare_subset v r (hall d).2.2.1
  obtain ⟨e, he, hev, hfix, hdist⟩ :=
    DifferentialGeometry.Topology.PlanarJordan.exists_homeomorph_radial_vertex_fan
      Finset.univ hnontrivial hr (fun d _ => hp d) (fun d _ => (hall d).2.1)
      (fun d _ => (hall d).2.2.2) (fun d _ f _ hdf => hmeet d f hdf)
  exact ⟨r, hr, hN', hedge, A, p, e,
    fun d => ⟨(hall d).1, (hall d).2.1, hp d, (hall d).2.2.2⟩,
    fun d => he d (Finset.mem_univ _), hev, hfix, hdist⟩

theorem IsDrawing.exists_homeomorph_radial_vertex_arc_pair
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {v : Plane} {a b : β}
    (ha : G.Inc a v) (hb : G.Inc b v) (hab : a ≠ b)
    {N : Set Plane} (hN : N ∈ nhds v) :
    ∃ (r : ℝ) (A B : Set Plane) (p q : Plane) (e : Plane ≃ₜ Plane),
      0 < r ∧ Plane.closedSquare v r ⊆ N ∧
      (∀ d ∈ E(G), ¬ G.Inc d v →
        Disjoint (Plane.closedSquare v r) (edgeArc drawing d)) ∧
      A ⊆ edgeArc drawing a ∧ B ⊆ edgeArc drawing b ∧
      IsArcBetween A v p ∧ IsArcBetween B v q ∧
      p ∈ frontier (Plane.closedSquare v r) ∧ q ∈ frontier (Plane.closedSquare v r) ∧
      e '' A = segment ℝ v p ∧ e '' B = segment ℝ v q ∧ e v = v ∧
      EqOn e id (Plane.openSquare v r)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  obtain ⟨r, hr, hN', hedge, A, p, e, hall, he, hev, hfix, hdist⟩ :=
    h.exists_homeomorph_radial_vertex_fan ⟨a, ha, b, hb, hab⟩ hN
  let a' : {d // G.Inc d v} := ⟨a, ha⟩
  let b' : {d // G.Inc d v} := ⟨b, hb⟩
  exact ⟨r, A a', A b', p a', p b', e, hr, hN', hedge, (hall a').1, (hall b').1,
    (hall a').2.1, (hall b').2.1, (hall a').2.2.1, (hall b').2.2.1,
    he a', he b', hev, hfix, hdist⟩

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/VertexFan.lean ======

-- ====== begin DifferentialGeometry/Topology/Order/DiscreteRange.lean ======
section


open Set Topology

theorem StrictMono.isDiscrete_range_nat
    {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    {f : ℕ → X} (hf : StrictMono f) : IsDiscrete (range f) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro x ⟨n, rfl⟩
  cases n with
  | zero =>
    refine ⟨Iio (f 1), isOpen_Iio, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy, j, rfl⟩
      have hj : j = 0 := by have := hf.lt_iff_lt.mp hy; omega
      exact congrArg f hj
    · exact singleton_subset_iff.mpr ⟨hf (by omega), mem_range_self _⟩
  | succ n =>
    refine ⟨Ioo (f n) (f (n + 2)), isOpen_Ioo, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy, j, rfl⟩
      have hj : j = n + 1 := by
        have := hf.lt_iff_lt.mp hy.1
        have := hf.lt_iff_lt.mp hy.2
        omega
      exact congrArg f hj
    · exact singleton_subset_iff.mpr ⟨⟨hf (by omega), hf (by omega)⟩, mem_range_self _⟩

theorem StrictAnti.isDiscrete_range_nat
    {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    {f : ℕ → X} (hf : StrictAnti f) : IsDiscrete (range f) :=
  hf.dual_right.isDiscrete_range_nat
end
-- ====== end DifferentialGeometry/Topology/Order/DiscreteRange.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/LocalArcStraightening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_homeomorph_polygonal_subarcs_at_interior
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {N : Set Plane} (hN : N ∈ 𝓝 (f t)) :
    ∃ (r a b : ℝ) (e : Plane ≃ₜ Plane), 0 < r ∧ Plane.closedSquare (f t) r ⊆ N ∧
      0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
      f '' Icc a b ⊆ Plane.closedSquare (f t) r ∧
      IsPolygonal (e '' (f '' Icc a t)) ∧ IsPolygonal (e '' (f '' Icc t b)) ∧
      e (f t) = f t ∧ EqOn e id (Plane.openSquare (f t) r)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare (f t) r) := by
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hleft : IsArcBetween (f '' Icc 0 t) (f 0) (f t) := by
    simpa only [uIcc_of_le ht.1.le] using
      isArcBetween_subarc_of_injOn_I hf hi zero_mem_I htI ht.1.ne
  have hright : IsArcBetween (f '' Icc t 1) (f t) (f 1) := by
    simpa only [uIcc_of_le ht.2.le] using
      isArcBetween_subarc_of_injOn_I hf hi htI one_mem_I ht.2.ne
  have hZ : IsClosed ({f 0, f 1} : Set Plane) :=
    ((finite_singleton (f 1)).insert (f 0)).isClosed
  have htZ : f t ∉ ({f 0, f 1} : Set Plane) := by
    rintro (h0 | h1)
    · exact ht.1.ne' (hi htI zero_mem_I h0)
    · exact ht.2.ne (hi htI one_mem_I h1)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hN (hZ.isOpen_compl.mem_nhds htZ))
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hsub : Plane.closedSquare (f t) r ⊆ N \ {f 0, f 1} :=
    (Plane.closedSquare_subset_ball hρ).trans hball
  have hcenter : f t ∈ Plane.openSquare (f t) r := by
    change Plane.supDist (f t) (f t) < r
    simpa only [Plane.supDist_self] using hr
  have h0 : f 0 ∉ Plane.openSquare (f t) r := fun hx =>
    (hsub (Plane.openSquare_subset_closedSquare _ _ hx)).2 (Or.inl rfl)
  have h1 : f 1 ∉ Plane.openSquare (f t) r := fun hx =>
    (hsub (Plane.openSquare_subset_closedSquare _ _ hx)).2 (Or.inr rfl)
  obtain ⟨A, hAsub, p, hp, hA, hAI⟩ := exists_initial_arc_to_frontier hleft.reverse
    (Plane.isOpen_openSquare _ _) hcenter h0
  obtain ⟨B, hBsub, q, hq, hB, hBI⟩ := exists_initial_arc_to_frontier hright
    (Plane.isOpen_openSquare _ _) hcenter h1
  have hmeet : ∀ x ∈ A, x ∈ B → x = f t := by
    intro x hx hy
    obtain ⟨u, hu, rfl⟩ := hAsub hx
    obtain ⟨v, hv, heq⟩ := hBsub hy
    have huv := hi ⟨hu.1, hu.2.trans ht.2.le⟩ ⟨ht.1.le.trans hv.1, hv.2⟩ heq.symm
    exact congrArg f (le_antisymm hu.2 (huv.symm ▸ hv.1))
  have hpC := Plane.frontier_openSquare_subset _ _ hp
  have hqC := Plane.frontier_openSquare_subset _ _ hq
  obtain ⟨e, heA, heB, het, hefix, hedist⟩ :=
    exists_homeomorph_image_two_vertex_arcs_radial hr hpC hqC hA hB hmeet hAI hBI
  obtain ⟨a, ha, hfa⟩ := hAsub hA.right_mem
  obtain ⟨b, hb, hfb⟩ := hBsub hB.right_mem
  have hpnot : p ∉ Plane.openSquare (f t) r := by
    simpa only [(Plane.isOpen_openSquare _ _).interior_eq] using hp.2
  have hqnot : q ∉ Plane.openSquare (f t) r := by
    simpa only [(Plane.isOpen_openSquare _ _).interior_eq] using hq.2
  have hat : a < t := lt_of_le_of_ne ha.2 fun h => hpnot ((hfa.symm.trans (congrArg f h)).symm ▸
      hcenter)
  have htb : t < b := lt_of_le_of_ne hb.1 fun h => hqnot ((hfb.symm.trans (congrArg f h.symm)).symm
      ▸ hcenter)
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun h =>
    (hsub ((Plane.isClosed_closedSquare _ _).frontier_subset hpC)).2 (Or.inl (hfa.symm.trans
        (congrArg f h.symm)))
  have hb1 : b < 1 := lt_of_le_of_ne hb.2 fun h =>
    (hsub ((Plane.isClosed_closedSquare _ _).frontier_subset hqC)).2 (Or.inr (hfb.symm.trans
        (congrArg f h)))
  have hAsmall : IsArcBetween (f '' Icc a t) p (f t) := by
    simpa only [uIcc_of_le hat.le, hfa] using
      isArcBetween_subarc_of_injOn_I hf hi ⟨ha.1, ha.2.trans ht.2.le⟩ htI hat.ne
  have hBsmall : IsArcBetween (f '' Icc t b) (f t) q := by
    simpa only [uIcc_of_le htb.le, hfb] using
      isArcBetween_subarc_of_injOn_I hf hi htI ⟨ht.1.le.trans hb.1, hb.2⟩ htb.ne
  have hAeq : A = f '' Icc a t := hA.reverse.eq_of_subset_arc hAsmall hleft hAsub
    (image_mono (Icc_subset_Icc_left ha.1))
  have hBeq : B = f '' Icc t b := hB.eq_of_subset_arc hBsmall hright hBsub
    (image_mono (Icc_subset_Icc_right hb.2))
  have hAC : A ⊆ Plane.closedSquare (f t) r := by
    intro x hx
    by_cases hxp : x = p
    · exact hxp ▸ (Plane.isClosed_closedSquare _ _).frontier_subset hpC
    · exact Plane.openSquare_subset_closedSquare _ _ (hAI ⟨hx, hxp⟩)
  have hBC : B ⊆ Plane.closedSquare (f t) r := by
    intro x hx
    by_cases hxq : x = q
    · exact hxq ▸ (Plane.isClosed_closedSquare _ _).frontier_subset hqC
    · exact Plane.openSquare_subset_closedSquare _ _ (hBI ⟨hx, hxq⟩)
  refine ⟨r, a, b, e, hr, hsub.trans inter_subset_left, ha0, hat, htb, hb1, ?_, ?_, ?_, het, hefix,
      hedist⟩
  · rw [← Icc_union_Icc_eq_Icc hat.le htb.le, image_union, ← hAeq, ← hBeq]
    exact union_subset hAC hBC
  · rw [← hAeq, heA]
    exact isPolygonal_segment _ _
  · rw [← hBeq, heB]
    exact isPolygonal_segment _ _

theorem exists_homeomorph_polygonal_subarcs_of_isDiscrete
    {ι : Type*} {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {t : ι → ℝ} (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective t)
    (hdiscrete : IsDiscrete (range fun i => f (t i)))
    {N : ι → Set Plane} (hN : ∀ i, N i ∈ 𝓝 (f (t i)))
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) (hδlim : Filter.Tendsto δ Filter.cofinite (𝓝 0)) :
    ∃ (r a b : ι → ℝ) (e : Plane ≃ₜ Plane),
      (∀ i, 0 < r i ∧ Plane.closedSquare (f (t i)) (r i) ⊆ N i ∧
        0 < a i ∧ a i < t i ∧ t i < b i ∧ b i < 1 ∧
        f '' Icc (a i) (b i) ⊆ Plane.closedSquare (f (t i)) (r i) ∧
        IsPolygonal (e '' (f '' Icc (a i) (t i))) ∧
        IsPolygonal (e '' (f '' Icc (t i) (b i))) ∧ e (f (t i)) = f (t i)) ∧
      (Pairwise fun i j => Disjoint (Plane.closedSquare (f (t i)) (r i))
        (Plane.closedSquare (f (t j)) (r j))) ∧
      Filter.Tendsto (fun i => Metric.diam (Plane.closedSquare (f (t i)) (r i)))
        Filter.cofinite (𝓝 0) ∧
      EqOn e id (⋃ i, Plane.openSquare (f (t i)) (r i))ᶜ ∧
      ∀ i x, x ∈ Plane.closedSquare (f (t i)) (r i) →
        dist (e x) x ≤ Metric.diam (Plane.closedSquare (f (t i)) (r i)) := by
  have hp : Function.Injective fun i => f (t i) := fun i j hij =>
    hinj (hi ⟨(ht i).1.le, (ht i).2.le⟩ ⟨(ht j).1.le, (ht j).2.le⟩ hij)
  obtain ⟨R, hR, hRdis⟩ := Metric.exists_pairwise_disjoint_closedBall_of_isDiscrete hp hdiscrete hN
      hδ
  choose r a b g hr hsub ha hat htb hb hAB hpolyA hpolyB hcenter hfix hdist using fun i =>
    exists_homeomorph_polygonal_subarcs_at_interior hf hi (ht i)
      (Metric.ball_mem_nhds (f (t i)) (hR i).1)
  let C (i : ι) := Plane.closedSquare (f (t i)) (r i)
  have hCB (i : ι) : C i ⊆ Metric.closedBall (f (t i)) (R i) :=
    (hsub i).trans Metric.ball_subset_closedBall
  have hCN (i : ι) : C i ⊆ N i := (hCB i).trans (hR i).2.2
  have hdis : Pairwise fun i j => Disjoint (C i) (C j) :=
    fun i j hij => (hRdis hij).mono (hCB i) (hCB j)
  have hdiam (i : ι) : Metric.diam (C i) ≤ 2 * δ i :=
    (Metric.diam_le_of_subset_closedBall (hR i).1.le (hCB i)).trans
      (mul_le_mul_of_nonneg_left (hR i).2.1.le (by norm_num))
  have hcontract : Filter.Tendsto (fun i => Metric.diam (C i)) Filter.cofinite (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hδlim.const_mul 2) (fun _ => Metric.diam_nonneg) hdiam
  have hgfix (i : ι) : EqOn (g i) id (C i)ᶜ :=
    (hfix i).mono (compl_subset_compl.mpr (Plane.openSquare_subset_closedSquare _ _))
  obtain ⟨e, he, hefix⟩ := Homeomorph.exists_gluing_of_pairwise_disjoint_of_tendsto_diam g C
    hgfix hdis (fun i => Plane.isBounded_closedSquare _ _) hcontract
  refine ⟨r, a, b, e, ?_, hdis, hcontract, ?_, ?_⟩
  · intro i
    refine ⟨hr i, hCN i, ha i, hat i, htb i, hb i, hAB i, ?_, ?_, ?_⟩
    · rw [((he i).mono ((image_mono (Icc_subset_Icc_right (htb i).le)).trans (hAB i))).image_eq]
      exact hpolyA i
    · rw [((he i).mono ((image_mono (Icc_subset_Icc_left (hat i).le)).trans (hAB i))).image_eq]
      exact hpolyB i
    · rw [he i (Plane.mem_closedSquare_self _ (hr i).le)]
      exact hcenter i
  · intro x hx
    by_cases hxC : x ∈ ⋃ i, C i
    · obtain ⟨i, hiC⟩ := mem_iUnion.mp hxC
      rw [he i hiC]
      exact hfix i (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))
    · exact hefix hxC
  · intro i x hx
    rw [he i hx]
    exact hdist i x

theorem exists_homeomorph_polygonal_subarcs_of_strictAnti
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) (hanti : StrictAnti t)
    {N : ℕ → Set Plane} (hN : ∀ n, N n ∈ 𝓝 (f (t n))) :
    ∃ (a b : ℕ → ℝ) (e : Plane ≃ₜ Plane),
      (∀ n, 0 < a n ∧ a n < t n ∧ t n < b n ∧ b n < 1 ∧
        IsPolygonal (e '' (f '' Icc (a n) (t n))) ∧
        IsPolygonal (e '' (f '' Icc (t n) (b n))) ∧ e (f (t n)) = f (t n)) ∧
      e (f 0) = f 0 ∧ e (f 1) = f 1 ∧ EqOn e id (⋃ n, N n)ᶜ := by
  obtain ⟨g, hg, hgf⟩ := isCompact_I.exists_continuous_leftInvOn hf hi
  have htI (n : ℕ) : t n ∈ unitInterval := ⟨(ht n).1.le, (ht n).2.le⟩
  have hd : IsDiscrete (range fun n => f (t n)) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro x ⟨n, rfl⟩
    obtain ⟨V, hV, hVt⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      hanti.isDiscrete_range_nat (t n) (mem_range_self n)
    refine ⟨g ⁻¹' V, hV.preimage hg, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx, m, rfl⟩
      have htm : t m ∈ V := hgf (htI m) ▸ hx
      have heq : t m = t n := hVt.subset ⟨htm, mem_range_self m⟩
      exact congrArg f heq
    · apply singleton_subset_iff.mpr
      refine ⟨?_, mem_range_self n⟩
      change g (f (t n)) ∈ V
      rw [hgf (htI n)]
      exact (hVt.symm.subset rfl).1
  let Z : Set Plane := {f 0, f 1}
  have hZ : IsClosed Z := ((finite_singleton (f 1)).insert (f 0)).isClosed
  have htZ (n : ℕ) : f (t n) ∉ Z := by
    rintro (h0 | h1)
    · exact (ht n).1.ne' (hi (htI n) zero_mem_I h0)
    · exact (ht n).2.ne (hi (htI n) one_mem_I h1)
  have hN' (n : ℕ) : N n ∩ Zᶜ ∈ 𝓝 (f (t n)) :=
    Filter.inter_mem (hN n) (hZ.isOpen_compl.mem_nhds (htZ n))
  have hδ : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n := fun n => pow_pos (by norm_num) n
  have hδlim : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨r, a, b, e, hdata, _, _, hfix, _⟩ :=
    exists_homeomorph_polygonal_subarcs_of_isDiscrete hf hi ht hanti.injective hd hN' hδ hδlim
  have houtside : EqOn e id (⋃ n, N n ∩ Zᶜ)ᶜ := hfix.mono (compl_subset_compl.mpr
    (iUnion_mono fun n => (Plane.openSquare_subset_closedSquare _ _).trans (hdata n).2.1))
  have hfixZ : EqOn e id Z := by
    intro x hx
    apply houtside
    intro hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    exact hn.2 hx
  refine ⟨a, b, e, ?_, hfixZ (Or.inl rfl), hfixZ (Or.inr rfl), ?_⟩
  · intro n
    obtain ⟨_, _, ha, hat, htb, hb, _, hpolyA, hpolyB, he⟩ := hdata n
    exact ⟨ha, hat, htb, hb, hpolyA, hpolyB, he⟩
  · exact houtside.mono (compl_subset_compl.mpr (iUnion_mono fun _ => inter_subset_left))

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/LocalArcStraightening.lean ======
