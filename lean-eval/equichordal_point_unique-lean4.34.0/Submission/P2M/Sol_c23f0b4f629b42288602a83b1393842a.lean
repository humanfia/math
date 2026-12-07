import Submission.P2M.Context_c2491ac9b42f40a2b12dcc70e079bfdc
import Submission.Definitions.Def_Geometry_Equichordal_CircleDynamics
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
                                                          
                                                 
                     

namespace Geometry.Equichordal
open Topology Filter Metric Set

private theorem CircleTwoFixedData.arc_subset_compl (D : CircleTwoFixedData) (ε : Bool) :
    D.arc ε ⊆ {D.p, D.q}ᶜ := by
  intro x hx
  rw [D.arc_partition]
  cases ε <;> simp_all

private theorem CircleTwoFixedData.symm_arc_invariant (D : CircleTwoFixedData) (ε : Bool) :
    MapsTo D.T.symm (D.arc ε) (D.arc ε) := by
  intro x hx
  have hxcomp := D.arc_subset_compl ε hx
  have hxnep : x ≠ D.p := by
    intro h
    exact hxcomp (by simp [h])
  have hxneq : x ≠ D.q := by
    intro h
    exact hxcomp (by simp [h])
  have hyp : D.T.symm x ≠ D.p := by
    intro h
    have hp : D.T D.p = D.p := (D.fixed_iff D.p).2 (Or.inl rfl)
    apply hxnep
    calc
      x = D.T (D.T.symm x) := (D.T.apply_symm_apply x).symm
      _ = D.T D.p := congrArg D.T h
      _ = D.p := hp
  have hyq : D.T.symm x ≠ D.q := by
    intro h
    have hq : D.T D.q = D.q := (D.fixed_iff D.q).2 (Or.inr rfl)
    apply hxneq
    calc
      x = D.T (D.T.symm x) := (D.T.apply_symm_apply x).symm
      _ = D.T D.q := congrArg D.T h
      _ = D.q := hq
  have hycomp : D.T.symm x ∈ ({D.p, D.q} : Set D.C)ᶜ := by simp [hyp, hyq]
  rw [D.arc_partition] at hycomp
  rcases hycomp with hy | hy
  · cases ε with
    | false => exact hy
    | true =>
        exfalso
        have hxf : x ∈ D.arc false := by
          simpa only [D.T.apply_symm_apply] using D.arc_invariant false hy
        exact Set.disjoint_left.1 (D.arc_disjoint) hxf hx
  · cases ε with
    | false =>
        exfalso
        have hxt : x ∈ D.arc true := by
          simpa only [D.T.apply_symm_apply] using D.arc_invariant true hy
        exact Set.disjoint_left.1 (D.arc_disjoint) hx hxt
    | true => exact hy

private theorem circle_forward_arc_tendsto (D : CircleTwoFixedData) [T2Space D.C]
    (ε : Bool) (x : D.C) (hx : x ∈ D.arc ε) :
    Tendsto (fun n : ℕ => (D.T^[n]) x) atTop (𝓝 D.p) := by
  let z : ℕ → D.C := fun n => (D.T^[n]) x
  have hzmem : ∀ n, z n ∈ D.arc ε := fun n => (D.arc_invariant ε).iterate n hx
  let u : ℕ → ℝ := fun n => ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).1
  have huanti : Antitone u := antitone_nat_of_succ_le fun n => by
    change ((D.arcEquiv ε).symm ⟨z (n + 1), hzmem (n + 1)⟩).1 ≤
      ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).1
    simpa only [z, Function.iterate_succ_apply'] using
      (D.displacement_to_p ε (z n) (hzmem n)).le
  have hubdd : BddBelow (Set.range u) := by
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).2.1.le
  let l : ℝ := ⨅ n, u n
  have hul : Tendsto u atTop (𝓝 l) := tendsto_atTop_ciInf huanti hubdd
  have hl0 : 0 ≤ l :=
    le_ciInf fun n => ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).2.1.le
  have hl_le : l ≤ u 0 := ciInf_le hubdd 0
  have hl1 : l < 1 := hl_le.trans_lt ((D.arcEquiv ε).symm ⟨z 0, hzmem 0⟩).2.2
  have hl : l = 0 := by
    by_contra hlne
    have hlpos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hlne)
    let t : Set.Ioo (0 : ℝ) 1 := ⟨l, hlpos, hl1⟩
    let y : D.C := D.arcEquiv ε t
    have ht : Tendsto (fun n => (D.arcEquiv ε).symm ⟨z n, hzmem n⟩)
        atTop (𝓝 t) := by
      rw [tendsto_subtype_rng]
      exact hul
    have hzlim : Tendsto z atTop (𝓝 y) := by
      have hsub := (D.arcEquiv ε).continuous.continuousAt.tendsto.comp ht
      have h := continuous_subtype_val.continuousAt.tendsto.comp hsub
      refine h.congr' (Eventually.of_forall fun n => ?_)
      exact congrArg Subtype.val ((D.arcEquiv ε).apply_symm_apply ⟨z n, hzmem n⟩)
    have hzsucc : Tendsto (fun n => z (n + 1)) atTop (𝓝 y) :=
      hzlim.comp (tendsto_add_atTop_nat 1)
    have hTlim : Tendsto (fun n => z (n + 1)) atTop (𝓝 (D.T y)) := by
      have h := D.T.continuous.continuousAt.tendsto.comp hzlim
      refine h.congr' (Eventually.of_forall fun n => ?_)
      simpa only [Function.comp_apply, z, Nat.succ_eq_add_one] using
        (Function.iterate_succ_apply' D.T n x).symm
    have hfix : D.T y = y := tendsto_nhds_unique hTlim hzsucc
    have hyarc : y ∈ D.arc ε := (D.arcEquiv ε t).2
    have hycomp := D.arc_subset_compl ε hyarc
    rcases (D.fixed_iff y).1 hfix with hp | hq
    · exact hycomp (by simp [hp])
    · exact hycomp (by simp [hq])
  have hu0 : Tendsto u atTop (𝓝 0) := by simpa only [hl] using hul
  have huwithin : Tendsto u atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, Eventually.of_forall fun n =>
      ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).2.1⟩
  have hp := (D.coordinate_zero_tends_p ε).comp huwithin
  refine hp.congr' (Eventually.of_forall fun n => ?_)
  calc
    D.arcParam ε (u n) = D.arcEquiv ε ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩) := by
      simpa only [u] using D.arcParam_eq ε ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩)
    _ = z n := congrArg Subtype.val
      ((D.arcEquiv ε).apply_symm_apply ⟨z n, hzmem n⟩)

private theorem circle_backward_arc_tendsto (D : CircleTwoFixedData) [T2Space D.C]
    (ε : Bool) (x : D.C) (hx : x ∈ D.arc ε) :
    Tendsto (fun n : ℕ => (D.T.symm^[n]) x) atTop (𝓝 D.q) := by
  let z : ℕ → D.C := fun n => (D.T.symm^[n]) x
  have hzmem : ∀ n, z n ∈ D.arc ε := fun n => (D.symm_arc_invariant ε).iterate n hx
  let u : ℕ → ℝ := fun n => ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).1
  have humono : Monotone u := monotone_nat_of_le_succ fun n => by
    change ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).1 ≤
      ((D.arcEquiv ε).symm ⟨z (n + 1), hzmem (n + 1)⟩).1
    have hdisp := D.displacement_to_p ε (z (n + 1)) (hzmem (n + 1))
    have hT : D.T (z (n + 1)) = z n := by
      simp only [z, Function.iterate_succ_apply', D.T.apply_symm_apply]
    simpa only [hT] using hdisp.le
  have hubdd : BddAbove (Set.range u) := by
    refine ⟨1, ?_⟩
    rintro y ⟨n, rfl⟩
    exact ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).2.2.le
  let l : ℝ := ⨆ n, u n
  have hul : Tendsto u atTop (𝓝 l) := tendsto_atTop_ciSup humono hubdd
  have hl1 : l ≤ 1 :=
    ciSup_le fun n => ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).2.2.le
  have hu0_le : u 0 ≤ l := le_ciSup hubdd 0
  have hl0 : 0 < l := ((D.arcEquiv ε).symm ⟨z 0, hzmem 0⟩).2.1.trans_le hu0_le
  have hl : l = 1 := by
    by_contra hlne
    have hllt : l < 1 := lt_of_le_of_ne hl1 hlne
    let t : Set.Ioo (0 : ℝ) 1 := ⟨l, hl0, hllt⟩
    let y : D.C := D.arcEquiv ε t
    have ht : Tendsto (fun n => (D.arcEquiv ε).symm ⟨z n, hzmem n⟩)
        atTop (𝓝 t) := by
      rw [tendsto_subtype_rng]
      exact hul
    have hzlim : Tendsto z atTop (𝓝 y) := by
      have hsub := (D.arcEquiv ε).continuous.continuousAt.tendsto.comp ht
      have h := continuous_subtype_val.continuousAt.tendsto.comp hsub
      refine h.congr' (Eventually.of_forall fun n => ?_)
      exact congrArg Subtype.val ((D.arcEquiv ε).apply_symm_apply ⟨z n, hzmem n⟩)
    have hzsucc : Tendsto (fun n => z (n + 1)) atTop (𝓝 y) :=
      hzlim.comp (tendsto_add_atTop_nat 1)
    have hTlim : Tendsto z atTop (𝓝 (D.T y)) := by
      have h := D.T.continuous.continuousAt.tendsto.comp hzsucc
      refine h.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_apply, z, Function.iterate_succ_apply', D.T.apply_symm_apply]
    have hfix : D.T y = y := tendsto_nhds_unique hTlim hzlim
    have hyarc : y ∈ D.arc ε := (D.arcEquiv ε t).2
    have hycomp := D.arc_subset_compl ε hyarc
    rcases (D.fixed_iff y).1 hfix with hp | hq
    · exact hycomp (by simp [hp])
    · exact hycomp (by simp [hq])
  have hu1 : Tendsto u atTop (𝓝 1) := by simpa only [hl] using hul
  have huwithin : Tendsto u atTop (𝓝[Set.Iio 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hu1, Eventually.of_forall fun n =>
      ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩).2.2⟩
  have hq := (D.coordinate_one_tends_q ε).comp huwithin
  refine hq.congr' (Eventually.of_forall fun n => ?_)
  calc
    D.arcParam ε (u n) = D.arcEquiv ε ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩) := by
      simpa only [u] using D.arcParam_eq ε ((D.arcEquiv ε).symm ⟨z n, hzmem n⟩)
    _ = z n := congrArg Subtype.val
      ((D.arcEquiv ε).apply_symm_apply ⟨z n, hzmem n⟩)


end Geometry.Equichordal

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution (D : CircleTwoFixedData) (ε : Bool)
    (x : D.C) (hx : x ∈ D.arc ε) :
    Tendsto (fun n : ℕ => (D.T^[n]) x) atTop (𝓝 D.p) ∧
    Tendsto (fun n : ℕ => (D.T.symm^[n]) x) atTop (𝓝 D.q) := by
  let _ : T2Space D.C := (Classical.choice D.circle_equiv).symm.t2Space
  exact ⟨circle_forward_arc_tendsto D ε x hx, circle_backward_arc_tendsto D ε x hx⟩

