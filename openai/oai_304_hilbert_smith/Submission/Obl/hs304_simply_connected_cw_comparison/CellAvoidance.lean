import Submission.Obl.hs304_simply_connected_cw_comparison.CellPerturbation
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Homotopy.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- Local relative removal of a cell center. The approximation hypothesis is
supplied by the Euclidean dimension inequality. -/
theorem cell_center_avoidance (n m : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    (Φ : C(closedBall (0 : Fin m → ℝ) 1, X))
    (hopen : IsOpenEmbedding (fun v : ball (0 : Fin m → ℝ) 1 ↦
      Φ ⟨v.val, ball_subset_closedBall v.property⟩))
    (happrox : ∀ f : C(closedBall (0 : Fin n → ℝ) 1, Fin m → ℝ),
      ∃ h : C(closedBall (0 : Fin n → ℝ) 1, Fin m → ℝ),
        (∀ x, dist (h x) (f x) < 1 / 8) ∧ ∀ x, h x ≠ 0)
    (g : C(closedBall (0 : Fin n → ℝ) 1, X)) :
    ∃ g' : C(closedBall (0 : Fin n → ℝ) 1, X),
      (∀ x, g' x ≠ Φ ⟨0, mem_closedBall_self zero_le_one⟩) ∧
      (∀ x, g' x = g x ∨ g' x ∈ range Φ) ∧
      Nonempty (g.HomotopyRel g'
        {x | g x ∉ range (fun v : ball (0 : Fin m → ℝ) 1 ↦
          Φ ⟨v.val, ball_subset_closedBall v.property⟩)}) := by
  classical
  let D := closedBall (0 : Fin n → ℝ) 1
  let B := closedBall (0 : Fin m → ℝ) (1 / 2)
  let Bs := closedBall (0 : Fin m → ℝ) (1 / 4)
  let ψ : ball (0 : Fin m → ℝ) 1 → X :=
    fun v ↦ Φ ⟨v.val, ball_subset_closedBall v.property⟩
  let i : C(B, closedBall (0 : Fin m → ℝ) 1) :=
    ⟨fun v ↦ ⟨v.val, closedBall_subset_closedBall (by norm_num) v.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let Φb : C(B, X) := Φ.comp i
  let Φs : C(Bs, X) := Φ.comp
    ⟨fun v ↦ ⟨v.val, closedBall_subset_closedBall (by norm_num) v.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hbembed : IsEmbedding Φb := by
    let j : B → ball (0 : Fin m → ℝ) 1 :=
      fun v ↦ ⟨v.val, mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp v.property).trans_lt (by norm_num))⟩
    have hj : IsEmbedding j := IsEmbedding.subtypeVal.codRestrict _ _
    exact hopen.isEmbedding.comp hj
  let e := hbembed.toHomeomorph
  let T : Set D := g ⁻¹' range Φb
  let Ts : Set D := g ⁻¹' range Φs
  let U : Set D := g ⁻¹' (ψ '' {v | ‖v.val‖ < 1 / 2})
  have hT : IsClosed T := (isCompact_range Φb.continuous).isClosed.preimage g.continuous
  have hTs : IsClosed Ts := (isCompact_range Φs.continuous).isClosed.preimage g.continuous
  have hU : IsOpen U :=
    (hopen.isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_subtype_val)
      continuous_const)).preimage g.continuous
  have hUT : U ⊆ T := by
    rintro x ⟨v, hv, heq⟩
    exact ⟨⟨v.val, mem_closedBall_zero_iff.mpr hv.le⟩, heq⟩
  have hsU : Ts ⊆ U := by
    rintro x ⟨v, heq⟩
    have hv : ‖v.val‖ < 1 / 2 :=
      (mem_closedBall_zero_iff.mp v.property).trans_lt (by norm_num)
    exact ⟨⟨v.val, mem_ball_zero_iff.mpr (hv.trans (by norm_num))⟩, hv, heq⟩
  let d : C(T, B) := (⟨e.symm, e.symm.continuous⟩ : C(range Φb, B)).comp
    ⟨fun x ↦ ⟨g x.val, x.property⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a : C(T, Fin m → ℝ) :=
    ⟨fun x ↦ (d x).val, continuous_subtype_val.comp d.continuous⟩
  have ha_norm (x : T) : ‖a x‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp (d x).property
  have ha_spec (x : T) : Φ (i (d x)) = g x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨g x.val, x.property⟩)
  obtain ⟨aext, haext⟩ := a.exists_restrict_eq hT
  have haext_spec (x : T) : aext x.val = a x := ContinuousMap.congr_fun haext x
  obtain ⟨h, hdist, hzero⟩ := happrox aext
  obtain ⟨β, hβ₀, hβ₁, hβ⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hTs (disjoint_compl_left_iff.mpr hsU)
  let γ : C(unitInterval × D, Fin m → ℝ) :=
    ⟨fun z ↦ CellPerturbation.perturb ((z.1 : ℝ) * β z.2) (aext z.2) (h z.2),
      (aext.continuous.comp continuous_snd).add
        (((continuous_subtype_val.comp continuous_fst).mul
          (β.continuous.comp continuous_snd)).smul
            ((h.continuous.comp continuous_snd).sub (aext.continuous.comp continuous_snd)))⟩
  have orig (x : T) : Φ (cubeClamp m (aext x.val)) = g x.val := by
    rw [haext_spec x]
    have hh : cubeClamp m (a x) = i (d x) := cubeClamp_fixed m (i (d x))
    rw [hh]
    exact ha_spec x
  have hfront (z : unitInterval × D)
      (hz : z ∈ frontier {z : unitInterval × D | z.2 ∈ T}) :
      Φ (cubeClamp m (γ z)) = g z.2 := by
    have hTc : IsClosed {z : unitInterval × D | z.2 ∈ T} := hT.preimage continuous_snd
    have hzT : z.2 ∈ T := by
      have hz' := hz.1
      rw [hTc.closure_eq] at hz'
      exact hz'
    have hzU : z.2 ∉ U := by
      intro hx
      have hsub : {z : unitInterval × D | z.2 ∈ U} ⊆ {z : unitInterval × D | z.2 ∈ T} :=
        fun _ hu ↦ hUT hu
      exact hz.2 (interior_maximal hsub (hU.preimage continuous_snd) hx)
    have hb : β z.2 = 0 := hβ₀ hzU
    have hg : γ z = aext z.2 := by simp only [γ, ContinuousMap.coe_mk, hb, mul_zero,
      CellPerturbation.perturb_zero]
    rw [hg]
    exact orig ⟨z.2, hzT⟩
  let H : C(unitInterval × D, X) :=
    ⟨fun z ↦ if z.2 ∈ T then Φ (cubeClamp m (γ z)) else g z.2,
      Continuous.if hfront (Φ.continuous.comp ((cubeClamp m).continuous.comp γ.continuous))
        (g.continuous.comp continuous_snd)⟩
  let g' : C(D, X) := H.comp ((ContinuousMap.const D (1 : unitInterval)).prodMk
    (ContinuousMap.id D))
  have hγnorm (t : unitInterval) (x : T) : ‖γ (t, x.val)‖ < 1 := by
    have hb₀ : 0 ≤ (t : ℝ) * β x.val := mul_nonneg t.property.1 (hβ x.val).1
    have hb₁ : (t : ℝ) * β x.val ≤ 1 :=
      mul_le_one₀ t.property.2 (hβ x.val).1 (hβ x.val).2
    have hh : ‖h x.val - aext x.val‖ < 1 / 8 := by
      simpa only [dist_eq_norm] using hdist x.val
    have ha : ‖aext x.val‖ ≤ 1 / 2 := by
      rw [haext_spec x]
      exact ha_norm x
    have he := CellPerturbation.norm_perturb_le hb₀ hb₁ (aext x.val) (h x.val)
    change ‖γ (t, x.val)‖ ≤ _ at he
    linarith
  refine ⟨g', ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxT : x ∈ T
    · have hγne : γ (1, x) ≠ 0 := by
        simp only [γ, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul]
        apply CellPerturbation.perturb_ne_zero (hβ x).1 (hβ x).2 (hzero x)
        intro hb
        have hnot : x ∉ Ts := fun hxs ↦ hb (hβ₁ hxs)
        have ha : 1 / 4 < ‖a ⟨x, hxT⟩‖ := by
          apply lt_of_not_ge
          intro ha
          apply hnot
          exact ⟨⟨a ⟨x, hxT⟩, mem_closedBall_zero_iff.mpr ha⟩, ha_spec ⟨x, hxT⟩⟩
        rw [haext_spec ⟨x, hxT⟩]
        have hh := hdist x
        rw [dist_eq_norm, haext_spec ⟨x, hxT⟩] at hh
        linarith
      have hclamp : cubeClamp m (γ (1, x)) =
          ⟨γ (1, x), mem_closedBall_zero_iff.mpr (hγnorm 1 ⟨x, hxT⟩).le⟩ :=
        cubeClamp_fixed m ⟨γ (1, x), mem_closedBall_zero_iff.mpr (hγnorm 1 ⟨x, hxT⟩).le⟩
      change (if x ∈ T then Φ (cubeClamp m (γ (1, x))) else g x) = _ at hx
      rw [ite_eq_left hxT, hclamp] at hx
      have he : (⟨γ (1, x), mem_ball_zero_iff.mpr (hγnorm 1 ⟨x, hxT⟩)⟩ :
          ball (0 : Fin m → ℝ) 1) = ⟨0, mem_ball_self zero_lt_one⟩ := hopen.injective hx
      exact hγne (congrArg Subtype.val he)
    · change (if x ∈ T then Φ (cubeClamp m (γ (1, x))) else g x) = _ at hx
      rw [ite_eq_right hxT] at hx
      exact hxT ⟨⟨0, mem_closedBall_self (by norm_num)⟩, hx.symm⟩
  · intro x
    by_cases hx : x ∈ T
    · exact Or.inr ⟨cubeClamp m (γ (1, x)), (ite_eq_left hx).symm⟩
    · exact Or.inl (ite_eq_right hx)
  · refine ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := ?_
      map_one_left := fun _ ↦ rfl
      prop' := ?_ }⟩
    · intro x
      change (if x ∈ T then Φ (cubeClamp m (γ (0, x))) else g x) = g x
      by_cases hx : x ∈ T
      · rw [ite_eq_left hx]
        have hg : γ (0, x) = aext x := by
          simp only [γ, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul,
            CellPerturbation.perturb_zero]
        rw [hg]
        exact orig ⟨x, hx⟩
      · exact ite_eq_right hx
    · intro t x hx
      have hxT : x ∉ T := by
        rintro ⟨v, hv⟩
        have hnorm : ‖v.val‖ < 1 :=
          (mem_closedBall_zero_iff.mp v.property).trans_lt (by norm_num)
        exact hx ⟨⟨v.val, mem_ball_zero_iff.mpr hnorm⟩, hv⟩
      exact ite_eq_right hxT

end Submission.Obl.hs304_simply_connected_cw_comparison
