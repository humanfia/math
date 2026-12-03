/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarShapePath.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarShapePath.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicDensity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology Set
open scoped Classical

def dyadicTimeDomain : Set ℝ := range dyadicIndexTime

noncomputable def dyadicRepresentative (u : ℝ) : DyadicTimeIndex :=
  if h : ∃ q, dyadicIndexTime q = u then Classical.choose h else dyadicTop

theorem dyadicRepresentative_time {u : ℝ} (hu : u ∈ dyadicTimeDomain) :
    dyadicIndexTime (dyadicRepresentative u) = u := by
  classical
  unfold dyadicRepresentative
  split_ifs with h
  · exact Classical.choose_spec h
  · exact (h hu).elim

/-- A scalar path extending every dyadic shape on the same limiting
sequence. Its two ordered coordinates are b and a+time. -/
structure ScalarShapePath {γ β m : ℝ} {F : CriticalInput γ β m}
    {S : CriticalDyadicMeshes F} (R : DyadicShapeLimits S) where
  b : ℝ → ℝ
  a : ℝ → ℝ
  b_antitone : Antitone b
  a_time_monotone : Monotone (fun u => a u + u)
  b_dyadic : ∀ q, b (dyadicIndexTime q) = R.b q
  a_dyadic : ∀ q, a (dyadicIndexTime q) = R.a q
  bounds : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ b u ∧ b u ≤ a u ∧ a u + u ≤ 1 + m
  terminal : b 1 = 0 ∧ a 1 = m

theorem exists_scalar_shape_path {γ β m : ℝ} {F : CriticalInput γ β m}
    {S : CriticalDyadicMeshes F} (R : DyadicShapeLimits S) : Nonempty (ScalarShapePath R) := by
  classical
  let b : ℝ → ℝ := fun u => R.b (dyadicRepresentative u)
  let g : ℝ → ℝ := fun u => R.a (dyadicRepresentative u) + u
  have hb (q : DyadicTimeIndex) : b (dyadicIndexTime q) = R.b q := by
    exact (R.equal_time (dyadicRepresentative_time (mem_range_self q))).1
  have hg (q : DyadicTimeIndex) : g (dyadicIndexTime q) = R.a q + dyadicIndexTime q := by
    exact congrArg (fun x => x + dyadicIndexTime q)
      (R.equal_time (dyadicRepresentative_time (mem_range_self q))).2
  have hbounds (u : ℝ) (hu : u ∈ dyadicTimeDomain) :
      0 ≤ b u ∧ b u ≤ 1 + m ∧ 0 ≤ g u ∧ g u ≤ 1 + m := by
    obtain ⟨q, rfl⟩ := hu
    rw [hb, hg]
    exact ⟨(R.bounds q).1.1, (R.bounds q).1.2,
      add_nonneg (R.bounds q).2.1.1 (dyadicIndexTime_mem q).1.le, R.shape_horizon q⟩
  have hbanti : AntitoneOn b dyadicTimeDomain := by
    intro u hu v hv huv
    obtain ⟨q, rfl⟩ := hu
    obtain ⟨t, rfl⟩ := hv
    rw [hb, hb]
    exact (R.nesting huv).1
  have hgmono : MonotoneOn g dyadicTimeDomain := by
    intro u hu v hv huv
    obtain ⟨q, rfl⟩ := hu
    obtain ⟨t, rfl⟩ := hv
    rw [hg, hg]
    exact (R.nesting huv).2
  have hbb : BddBelow (b '' dyadicTimeDomain) := ⟨0, by
    rintro _ ⟨u, hu, rfl⟩; exact (hbounds u hu).1⟩
  have hbu : BddAbove (b '' dyadicTimeDomain) := ⟨1 + m, by
    rintro _ ⟨u, hu, rfl⟩; exact (hbounds u hu).2.1⟩
  have hgb : BddBelow (g '' dyadicTimeDomain) := ⟨0, by
    rintro _ ⟨u, hu, rfl⟩; exact (hbounds u hu).2.2.1⟩
  have hgu : BddAbove (g '' dyadicTimeDomain) := ⟨1 + m, by
    rintro _ ⟨u, hu, rfl⟩; exact (hbounds u hu).2.2.2⟩
  obtain ⟨B, hB, heB⟩ := hbanti.exists_antitone_extension hbb hbu
  obtain ⟨G, hG, heG⟩ := hgmono.exists_monotone_extension hgb hgu
  have hBq (q : DyadicTimeIndex) : B (dyadicIndexTime q) = R.b q :=
    (heB (mem_range_self q)).symm.trans (hb q)
  have hGq (q : DyadicTimeIndex) : G (dyadicIndexTime q) = R.a q + dyadicIndexTime q :=
    (heG (mem_range_self q)).symm.trans (hg q)
  have hB1 : B 1 = 0 := by
    rw [← dyadicIndexTime_top, hBq]
    exact (R.terminal dyadicTop dyadicIndexTime_top).1
  have hG1 : G 1 = m + 1 := by
    rw [← dyadicIndexTime_top, hGq, dyadicIndexTime_top]
    rw [(R.terminal dyadicTop dyadicIndexTime_top).2]
  refine ⟨{
    b := B
    a := fun u => G u - u
    b_antitone := hB
    a_time_monotone := by simpa only [sub_add_cancel] using hG
    b_dyadic := hBq
    a_dyadic := fun q => by rw [hGq]; ring
    bounds := ?_
    terminal := ⟨hB1, by rw [hG1]; ring⟩ }⟩
  intro u hu
  have hB0 : 0 ≤ B u := by simpa only [hB1] using hB hu.2
  have hGup : G u ≤ 1 + m := by
    have hh := hG hu.2
    rw [hG1] at hh
    linarith only [hh]
  have hBG : B u + u ≤ G u := by
    obtain ⟨q, hq, hlim⟩ := dyadic_lower_approximation hu.1 hu.2
    have hc : Tendsto (fun _ : ℕ => B u) atTop (𝓝 (B u)) := tendsto_const_nhds
    apply le_of_tendsto_of_tendsto (hc.add hlim) tendsto_const_nhds
    apply Eventually.of_forall
    intro n
    have hbb := hB (hq n).le
    have hgg := hG (hq n).le
    rw [hBq] at hbb
    rw [hGq] at hgg
    linarith only [hbb, hgg, (R.bounds (q n)).2.2]
  exact ⟨hB0, by linarith only [hBG], by simpa only [sub_add_cancel] using hGup⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
