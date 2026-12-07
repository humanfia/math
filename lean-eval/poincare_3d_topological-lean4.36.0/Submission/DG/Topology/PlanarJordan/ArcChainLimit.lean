-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PathConcatenation.lean, DifferentialGeometry/Topology/PlanarJordan/ArcChain.lean, DifferentialGeometry/Topology/PlanarJordan/ArcChainLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.PlanarJordan.VertexArcs
import Submission.DG.External.Schoenflies.SimpleArc
import Submission.DG.External.Schoenflies.MatchedArc

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PathConcatenation.lean ======
section


open Set Filter Topology

noncomputable def intervalConcatenation {X : Type*} (f : ℕ → ℝ → X) (t : ℝ) : X :=
  f ⌊t⌋₊ (t - ⌊t⌋₊)

theorem intervalConcatenation_eq_of_mem_Icc {X : Type*} {f : ℕ → ℝ → X}
    (hjoin : ∀ n, f n 1 = f (n + 1) 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (n : ℝ) (n + 1)) : intervalConcatenation f t = f n (t - n) := by
  by_cases htn : t = n + 1
  · subst t
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_cast]
    simp only [intervalConcatenation, Nat.floor_natCast, sub_self]
    rw [← hjoin n]
    congr 1
    push_cast
    ring
  · have hfloor : ⌊t⌋₊ = n := Nat.floor_eq_on_Ico n t ⟨ht.1, lt_of_le_of_ne ht.2 htn⟩
    simp only [intervalConcatenation, hfloor]

theorem continuousOn_intervalConcatenation {X : Type*} [TopologicalSpace X]
    {f : ℕ → ℝ → X} (hf : ∀ n, ContinuousOn (f n) (Icc 0 1))
    (hjoin : ∀ n, f n 1 = f (n + 1) 0) :
    ContinuousOn (intervalConcatenation f) (Ici 0) := by
  have hloc : LocallyFinite (fun n : ℕ => Icc (n : ℝ) (n + 1)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt x
    refine ⟨Iio (N : ℝ), Iio_mem_nhds hN, (finite_Iio N).subset ?_⟩
    rintro n ⟨y, hy, hyN⟩
    exact_mod_cast hy.1.trans_lt (Set.mem_Iio.mp hyN)
  have hcover : (⋃ n : ℕ, Icc (n : ℝ) (n + 1)) = Ici (0 : ℝ) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (Nat.cast_nonneg n).trans hn.1
    · intro x hx
      exact mem_iUnion.mpr ⟨⌊x⌋₊, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  rw [← hcover]
  apply hloc.continuousOn_iUnion (fun _ => isClosed_Icc)
  intro n
  have hmap : MapsTo (fun t : ℝ => t - n) (Icc (n : ℝ) (n + 1)) (Icc 0 1) := by
    intro t ht
    constructor <;> dsimp <;> linarith [ht.1, ht.2]
  exact ((hf n).comp (by fun_prop) hmap).congr
    (fun t ht => intervalConcatenation_eq_of_mem_Icc hjoin n ht)

theorem tendsto_intervalConcatenation {X : Type*} [TopologicalSpace X]
    {f : ℕ → ℝ → X} {x : X}
    (hf : Tendsto (fun n => f n '' Icc 0 1) atTop (𝓝 x).smallSets) :
    Tendsto (intervalConcatenation f) atTop (𝓝 x) := by
  have hfloor : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    Nat.floor_mono.tendsto_atTop_atTop fun n => ⟨(n : ℝ), by simp⟩
  apply (hf.comp hfloor).of_smallSets
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mem_image_of_mem (f ⌊t⌋₊) ⟨sub_nonneg.mpr (Nat.floor_le ht), (Nat.self_sub_floor_lt_one
      t).le⟩

theorem ContinuousOn.exists_continuousOn_Icc_of_tendsto_atTop
    {X : Type*} [TopologicalSpace X] {g : ℝ → X} {p : X}
    (hg : ContinuousOn g (Ici 0)) (hlim : Tendsto g atTop (𝓝 p)) :
    ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧ h 0 = p ∧ h 1 = g 0 ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, h t = g (t⁻¹ - 1) := by
  let h (t : ℝ) := if t = 0 then p else g (t⁻¹ - 1)
  have h0 : h 0 = p := by simp only [h, ite_true]
  have heq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : h t = g (t⁻¹ - 1) := by
    simp only [h, ht.1.ne', ite_false]
  have hmap : MapsTo (fun t : ℝ => t⁻¹ - 1) (Ioc 0 1) (Ici 0) :=
    fun t ht => sub_nonneg.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  have hcont : ContinuousOn h (Ioc 0 1) := by
    apply (hg.comp ?_ hmap).congr heq
    exact (continuousOn_id.inv₀ (s := Ioc (0 : ℝ) 1) (fun t ht => ht.1.ne')).sub continuousOn_const
  have hinv : Tendsto (fun t : ℝ => t⁻¹ - 1) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ)
        tendsto_inv_nhdsGT_zero
  have hzero : ContinuousWithinAt h (Ioc 0 1) 0 := by
    rw [ContinuousWithinAt, h0]
    refine ((hlim.comp hinv).mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq t ht).symm
  refine ⟨h, ?_, h0, ?_, heq⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · subst t
      simpa only [Ioc_insert_left (show (0 : ℝ) ≤ 1 by norm_num)] using hzero.insert
    · apply (hcont t ⟨ht0, ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)] with s hs hs0
      exact ⟨hs0, hs.2⟩
  · simpa only [inv_one, sub_self] using heq 1 ⟨zero_lt_one, le_rfl⟩
end
-- ====== end DifferentialGeometry/Topology/PathConcatenation.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcChain.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_subarcs_inter_eq_singleton
    {A B : Set Plane} {p q r : Plane} (hA : IsArcBetween A p q) (hB : IsArcBetween B q r)
    (hp : p ∉ B) (hr : r ∉ A) :
    ∃ (s : Plane) (C D : Set Plane), C ⊆ A ∧ D ⊆ B ∧
      IsArcBetween C p s ∧ IsArcBetween D s r ∧ C ∩ D = {s} := by
  obtain ⟨D, hDB, s, hs, hD, hDA⟩ :=
    exists_initial_arc_to_frontier hB.reverse hA.isArc.isClosed.isOpen_compl hr
      (not_not.mpr hA.right_mem)
  have hsA : s ∈ A := hA.isArc.isClosed.frontier_subset (by simpa only [frontier_compl] using hs)
  have hsB : s ∈ B := hDB hD.right_mem
  have hps : p ≠ s := fun heq => hp (heq ▸ hsB)
  obtain ⟨C, hCA, hC⟩ := hA.isArc.exists_isArcBetween_subset hA.left_mem hsA hps
  refine ⟨s, C, D, hCA, hDB, hC, hD.reverse, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxC, hxD⟩
    by_contra hxs
    exact hDA ⟨hxD, hxs⟩ (hCA hxC)
  · exact singleton_subset_iff.mpr ⟨hC.right_mem, hD.right_mem⟩

open Classical in
theorem exists_polygonal_arc_chain_of_isOpen_isConnected
    {O : ℕ → Set Plane} (hopen : ∀ n, IsOpen (O n)) (hconn : ∀ n, IsConnected (O n))
    (hmeet : ∀ n, (O n ∩ O (n + 1)).Nonempty)
    (hdis : ∀ n m, n + 1 < m → Disjoint (O n) (O m)) :
    ∃ (p : ℕ → Plane) (B : ℕ → Set Plane),
      (∀ n, p n ∈ O n ∧ IsArcBetween (B n) (p n) (p (n + 1)) ∧
        IsPolygonal (B n) ∧ B n ⊆ O (n + 1)) ∧
      (∀ n, B n ∩ B (n + 1) = {p (n + 1)}) ∧
      (∀ n m, n + 1 < m → Disjoint (B n) (B m)) ∧ Function.Injective p := by
  choose z hz using hmeet
  have hzne (n : ℕ) : z n ≠ z (n + 1) := by
    intro heq
    exact disjoint_left.mp (hdis n (n + 2) (by omega)) (hz n).1 (heq.symm ▸ (hz (n + 1)).2)
  choose A hAO hApoly hA using fun n => exists_simple_arc_of_isPreconnected
    (hopen (n + 1)) (hconn (n + 1)).isPreconnected (hz n).2 (hz (n + 1)).1 (hzne n)
  let S (n : ℕ) := {d : Plane × Set Plane //
    d.1 ∈ O n ∧ d.2 ⊆ A n ∧ IsArcBetween d.2 d.1 (z (n + 1))}
  have hstep (n : ℕ) (d : S n) :
      ∃ (e : S (n + 1)) (B : Set Plane), IsArcBetween B d.1.1 e.1.1 ∧ B ⊆ d.1.2 ∧
        B ∩ e.1.2 = {e.1.1} := by
    have hp : d.1.1 ∉ A (n + 1) := fun hp =>
      disjoint_left.mp (hdis n (n + 2) (by omega)) d.2.1 (hAO (n + 1) hp)
    have hr : z (n + 2) ∉ d.1.2 := fun hr =>
      disjoint_left.mp (hdis (n + 1) (n + 3) (by omega)) (hAO n (d.2.2.1 hr)) (hz (n + 2)).2
    obtain ⟨s, B, C, hBD, hCA, hB, hC, hBC⟩ :=
      exists_subarcs_inter_eq_singleton d.2.2.2 (hA (n + 1)) hp hr
    let e : S (n + 1) := ⟨(s, C), hAO n (d.2.2.1 (hBD hB.right_mem)), hCA, hC⟩
    exact ⟨e, B, hB, hBD, hBC⟩
  choose next B hB hBD hBC using hstep
  let start : S 0 := ⟨(z 0, A 0), (hz 0).1, Subset.rfl, hA 0⟩
  let state : (n : ℕ) → S n := Nat.rec start (fun n d => next n d)
  let p (n : ℕ) := (state n).1.1
  let C (n : ℕ) := B n (state n)
  have hCarc (n : ℕ) : IsArcBetween (C n) (p n) (p (n + 1)) := hB n (state n)
  have hCA (n : ℕ) : C n ⊆ A n := (hBD n (state n)).trans (state n).2.2.1
  have hCO (n : ℕ) : C n ⊆ O (n + 1) := (hCA n).trans (hAO n)
  have hpO (n : ℕ) : p n ∈ O n := (state n).2.1
  refine ⟨p, C, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hpO n, hCarc n, (hCarc n).isPolygonal_of_subset_arc (hA n) (hApoly n) (hCA n), hCO n⟩
  · intro n
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ (hBD (n + 1) (state (n + 1)))).trans (hBC n (state
        n)).subset
    · exact singleton_subset_iff.mpr ⟨(hCarc n).right_mem, (hCarc (n + 1)).left_mem⟩
  · intro n m hnm
    exact (hdis (n + 1) (m + 1) (by omega)).mono (hCO n) (hCO m)
  · intro n m hnm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_left.mp (hdis n (m + 1) (by omega)) (hpO n)
        (hnm.symm ▸ hCO m (hCarc m).left_mem)
    · exact disjoint_left.mp (hdis m (n + 1) (by omega)) (hpO m)
        (hnm ▸ hCO n (hCarc n).left_mem)

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcChain.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcChainLimit.lean ======
section


open Set Filter Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem isArcBetween_insert_iUnion_of_tendsto
    {A : ℕ → Set Plane} {p : ℕ → Plane} {q : Plane}
    (hA : ∀ n, IsArcBetween (A n) (p n) (p (n + 1)))
    (hmeet : ∀ n, A n ∩ A (n + 1) = {p (n + 1)})
    (hdis : ∀ n m, n + 1 < m → Disjoint (A n) (A m))
    (hq : ∀ n, q ∉ A n) (hlim : Tendsto A atTop (𝓝 q).smallSets) :
    IsArcBetween (insert q (⋃ n, A n)) q (p 0) := by
  choose f hf hi himage hf0 hf1 using hA
  have hjoin (n : ℕ) : f n 1 = f (n + 1) 0 := (hf1 n).trans (hf0 (n + 1)).symm
  let g := intervalConcatenation f
  have hg : ContinuousOn g (Ici 0) := continuousOn_intervalConcatenation hf hjoin
  have hgq : Tendsto g atTop (𝓝 q) :=
    tendsto_intervalConcatenation (by simpa only [himage] using hlim)
  have hfrac (t : ℝ) (ht : 0 ≤ t) : t - ⌊t⌋₊ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht), Nat.self_sub_floor_lt_one t⟩
  have hgA (t : ℝ) (ht : 0 ≤ t) : g t ∈ A ⌊t⌋₊ := by
    rw [← himage]
    exact mem_image_of_mem _ ⟨(hfrac t ht).1, (hfrac t ht).2.le⟩
  have hgend (t : ℝ) (ht : 0 ≤ t) : g t ≠ p (⌊t⌋₊ + 1) := by
    intro heq
    have ht1 := hi ⌊t⌋₊ ⟨(hfrac t ht).1, (hfrac t ht).2.le⟩ one_mem_I
      (heq.trans (hf1 ⌊t⌋₊).symm)
    exact (hfrac t ht).2.ne ht1
  have hglt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlt : ⌊x⌋₊ < ⌊y⌋₊) : g x ≠ g y := by
    intro heq
    have hxA := hgA x hx
    have hyA : g x ∈ A ⌊y⌋₊ := heq.symm ▸ hgA y hy
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hmore | hadj
    · exact disjoint_left.mp (hdis _ _ hmore) hxA hyA
    · have hcontact : g x ∈ A ⌊x⌋₊ ∩ A (⌊x⌋₊ + 1) := ⟨hxA, by
        rw [show ⌊x⌋₊ + 1 = ⌊y⌋₊ from hadj]
        exact hyA⟩
      exact hgend x hx ((hmeet ⌊x⌋₊).subset hcontact)
  have hgi : InjOn g (Ici 0) := by
    intro x hx y hy heq
    have hfloor : ⌊x⌋₊ = ⌊y⌋₊ := by
      rcases lt_trichotomy ⌊x⌋₊ ⌊y⌋₊ with hlt | he | hgt
      · exact False.elim (hglt hx hy hlt heq)
      · exact he
      · exact False.elim (hglt hy hx hgt heq.symm)
    have heq' : f ⌊x⌋₊ (x - ⌊x⌋₊) = f ⌊x⌋₊ (y - ⌊x⌋₊) := by
      simpa only [g, intervalConcatenation, ← hfloor] using heq
    have hty : y - ⌊x⌋₊ ∈ unitInterval := by
      simpa only [hfloor] using Ico_subset_Icc_self (hfrac y hy)
    have ht := hi ⌊x⌋₊ (Ico_subset_Icc_self (hfrac x hx)) hty heq'
    linarith
  have hgrange : g '' Ici 0 = ⋃ n, A n := by
    apply Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      exact mem_iUnion.mpr ⟨⌊t⌋₊, hgA t ht⟩
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨t, ht, rfl⟩ := (himage n).symm ▸ hn
      refine ⟨n + t, add_nonneg (Nat.cast_nonneg n) ht.1, ?_⟩
      have hnt : (n : ℝ) + t ∈ Icc (n : ℝ) (n + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change intervalConcatenation f (n + t) = f n t
      rw [intervalConcatenation_eq_of_mem_Icc hjoin n hnt]
      congr 1
      ring
  obtain ⟨h, hc, h0, h1, heq⟩ := hg.exists_continuousOn_Icc_of_tendsto_atTop hgq
  have hparam {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ t⁻¹ - 1 :=
    sub_nonneg.mpr ((one_le_inv₀ ht.1).mpr ht.2)
  have hnot {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : h t ≠ q := by
    rw [heq t ht]
    exact fun he => hq _ (he ▸ hgA _ (hparam ht))
  have hinj : InjOn h unitInterval := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · subst x
      by_cases hy0 : y = 0
      · exact hy0.symm
      · exact False.elim (hnot ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩ (hxy.symm.trans h0))
    by_cases hy0 : y = 0
    · subst y
      exact False.elim (hnot ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩ (hxy.trans h0))
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
    have hy' : y ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2⟩
    rw [heq x hx', heq y hy'] at hxy
    have harg := hgi (hparam hx') (hparam hy') hxy
    exact inv_injective (by linarith : x⁻¹ = y⁻¹)
  refine ⟨h, hc, hinj, ?_, h0, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · simp only [ht0, h0, mem_insert_iff, true_or]
      · have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        exact Or.inr (hgrange.subset ⟨t⁻¹ - 1, hparam ht', (heq t ht').symm⟩)
    · rintro x (rfl | hx)
      · exact ⟨0, zero_mem_I, h0⟩
      obtain ⟨t, ht, rfl⟩ := hgrange.symm.subset hx
      change 0 ≤ t at ht
      have ht1 : 0 < t + 1 := by linarith
      have hu : (t + 1)⁻¹ ∈ Ioc (0 : ℝ) 1 :=
        ⟨inv_pos.mpr ht1, (inv_le_one₀ ht1).mpr (by linarith)⟩
      refine ⟨(t + 1)⁻¹, ⟨hu.1.le, hu.2⟩, ?_⟩
      rw [heq _ hu, inv_inv, add_sub_cancel_right]
  · simpa only [g, intervalConcatenation, Nat.floor_zero, Nat.cast_zero, sub_self, hf0] using h1

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcChainLimit.lean ======
