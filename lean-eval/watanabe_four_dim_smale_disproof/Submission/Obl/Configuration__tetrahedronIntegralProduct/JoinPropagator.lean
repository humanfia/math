import Submission.Obl.Configuration__tetrahedronIntegralProduct.Restriction
import Submission.Lib.DiskGraphCalculus

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open Set Filter NormedSpace Submission.Lib Submission.Lib.TetrahedronIntegral
open scoped ContDiff Topology

noncomputable section
variable {p q : SmoothLoop} (u : Propagator p) (v : Propagator q)

private theorem splice_smooth_polar {z : PolarChart} (hs : z.1.1 ∈ Icc 0 1)
    (hr : 0 ≤ z.2.2.1) (hn : ‖z.2.2.2‖ = 1) :
    ContDiffAt ℝ ∞ (splice u.form v.form) z :=
  splice_smooth (u.smooth _ ⟨hs, firstTime_mem _⟩ hr hn)
    (v.smooth _ ⟨hs, secondTime_mem _⟩ hr hn)
    (v.smooth _ ⟨hs, le_rfl, zero_le_one⟩ hr hn)

private theorem closed_splice {z : PairChart} (hb : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2) :
    extDeriv (interior (splice u.form v.form)) z = 0 := by
  have hne : ∀ᶠ y : PairChart in 𝓝 z, y.2.1 ≠ y.2.2 :=
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds hn
  have hs : interior (splice u.form v.form) =ᶠ[𝓝 z] splice (interior u.form) (interior v.form) :=
    hne.mono fun y hy ↦ interior_splice _ _ hy
  have hterm {loop : SmoothLoop} (w : Propagator loop) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (ht : φ z.1.2 ∈ Icc 0 1) :
      DifferentiableAt ℝ (pull (changeTime φ) (interior w.form)) z ∧
        extDeriv (pull (changeTime φ) (interior w.form)) z = 0 := by
    have hc := contDiff_changeTime (X := E × E) hφ
    have hI := DiskGraphCalculus.differentiableAt_interior w
      (z := changeTime φ z) ⟨hb.1, ht⟩ hn
    refine ⟨(hI.comp z (hc.differentiable (by simp) z)).continuousAlternatingMapCompContinuousLinearMap
      ((hc.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero), ?_⟩
    unfold pull
    rw [extDeriv_pullback hI hc.contDiffAt (by simp), w.closed (changeTime φ z) ⟨hb.1, ht⟩ hn]
    ext
    rfl
  obtain ⟨h₁, c₁⟩ := hterm u _ firstTime_smooth (firstTime_mem _)
  obtain ⟨h₂, c₂⟩ := hterm v _ secondTime_smooth (secondTime_mem _)
  obtain ⟨h₀, c₀⟩ := hterm v (fun _ ↦ 0) contDiff_const ⟨le_rfl, zero_le_one⟩
  rw [hs.extDeriv_eq, splice, sub_eq_add_neg, ← neg_one_smul ℝ (pull _ (interior v.form)),
    extDeriv_add (h₁.add h₂) (h₀.const_smul _), extDeriv_add h₁ h₂, extDeriv_smul, c₁, c₂, c₀]
  simp

private theorem symmetric_splice {z : PairChart} (hb : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2) :
    pull (fiberMap Prod.swap) (interior (splice u.form v.form)) z =
      interior (splice u.form v.form) z := by
  obtain ⟨h, ht⟩ := exists_half u v z.1.2
  rw [pull_congr_value _ (h.pairs (fiberMap Prod.swap z) hb.1 ht hn.symm),
    pull_fiberMap_changeTime _ _ h.smooth (differentiableAt_snd.prodMk differentiableAt_fst), h.pairs z hb.1 ht hn]
  exact pull_congr_value _ (h.prop.symmetric _ ⟨hb.1, h.range_unit _⟩ hn)

private theorem collision_join {z : PairChart} (hb : z.1 ∈ square) (hn : z.2.2 ≠ 0) :
    pull collisionMap (splice u.form v.form) z =
      pull (frameVector (joinLoop p q)) DiskAngular.normalizedAngular z := by
  obtain ⟨h, ht⟩ := exists_half u v z.1.2
  have hcol : pull collisionMap h.prop.form (changeTime h.clock z) =
      pull (frameVector h.loop) DiskAngular.normalizedAngular (changeTime h.clock z) :=
    h.prop.collision _ ⟨hb.1, h.range_unit _⟩ hn
  rw [h.collision z hb.1 ht hn, pull_congr_value (changeTime h.clock) (x := z) hcol]
  let F := frameVector h.loop
  change pull (changeTime h.clock) (pull F DiskAngular.normalizedAngular) z = _
  have hc := contDiff_changeTime (X := E × E) h.smooth
  have hf := frameVector_smooth h.loop
  rw [pull_comp_at _ (hc.differentiable (by simp) z) (hf.differentiable (by simp) _)]
  apply pull_congr_map _ (timeDomain_uniqueDiff uniqueDiffOn_Icc_zero_one h.unique)
    (show z ∈ timeDomain (E × E) (Icc 0 1) h.times from ⟨⟨hb.1, ht⟩, trivial⟩) _
    ((hf.comp hc).differentiable (by simp) z) ((frameVector_smooth _).differentiable (by simp) z)
  intro y hy
  exact congrArg (fun L : E →L[ℝ] E ↦ L y.2.2) (h.frame _ hy.1.1 _ hy.1.2 _).symm

private theorem exteriorDifference_smooth (p : SmoothLoop) : ContDiff ℝ ∞ (exteriorDifference p) := by
  unfold exteriorDifference
  dsimp only
  have hp := p.smooth_motion
  fun_prop

private theorem exterior_join {z : PairChart} (hb : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2)
    (hR : max u.exterior.choose v.exterior.choose < max ‖z.2.1‖ ‖z.2.2‖) :
    interior (splice u.form v.form) z =
      pull (exteriorDifference (joinLoop p q)) DiskAngular.normalizedAngular z := by
  obtain ⟨h, ht⟩ := exists_half u v z.1.2
  rw [h.pairs z hb.1 ht hn, pull_congr_value (changeTime h.clock) (x := z)
    (h.prop.exterior.choose_spec.2 _ ⟨hb.1, h.range_unit _⟩ hn (h.radius_le.trans_lt hR))]
  have hc := contDiff_changeTime (X := E × E) h.smooth
  have hf := exteriorDifference_smooth h.loop
  rw [pull_comp_at _ (hc.differentiable (by simp) z) (hf.differentiable (by simp) _)]
  apply pull_congr_map _ (timeDomain_uniqueDiff uniqueDiffOn_univ h.unique)
    (show z ∈ timeDomain (E × E) univ h.times from ⟨⟨trivial, ht⟩, trivial⟩) _
    ((hf.comp hc).differentiable (by simp) _) ((exteriorDifference_smooth _).differentiable (by simp) _)
  intro y hy
  have hm (x : E) : (joinLoop p q).motion (y.1.2, x) = h.loop.motion (h.clock y.1.2, x) :=
    h.motion _ hy.1.2 x
  simp only [Function.comp_apply, exteriorDifference, changeTime, hm]

private abbrev SideChart := ℝ × E × E

private def sideDifference (g : ℝ × E → E) (z : SideChart) := g (z.1,z.2.2) - g (z.1,z.2.1)

private theorem sideDifference_smooth {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (sideDifference g) := by unfold sideDifference; fun_prop

private theorem pull_parameterSide {A : ThreeForm PolarChart} {a : ℝ} {g : ℝ × E → E}
    (h : SideTrace A (fun t ↦ (a, t)) g) (hg : ContDiff ℝ ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {z : SideChart} (ht : φ z.1 ∈ Icc 0 1) (hn : z.2.1 ≠ z.2.2) :
    pull (fun y : SideChart ↦ ((a, y.1), y.2)) (pull (changeTime φ) (interior A)) z =
      pull (sideDifference (fun y ↦ g (φ y.1, y.2))) DiskAngular.normalizedAngular z := by
  let side (y : SideChart) : PairChart := ((a,y.1),y.2)
  let T (y : SideChart) : SideChart := (φ y.1,y.2)
  have hs : ContDiff ℝ ∞ side := by unfold side; fun_prop
  have hT : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have hc := contDiff_changeTime (X := E × E) hφ
  change pull side (pull (changeTime φ) (interior A)) z =
    pull (sideDifference g ∘ T) DiskAngular.normalizedAngular z
  rw [pull_comp_at _ (hs.differentiable (by simp) _) (hc.differentiable (by simp) _),
    show changeTime (X := E × E) φ ∘ side = side ∘ T from rfl,
    ← pull_comp_at _ (hT.differentiable (by simp) _) (hs.differentiable (by simp) _),
    ← pull_comp_at _ (hT.differentiable (by simp) _) ((sideDifference_smooth hg).differentiable (by simp) _)]
  exact pull_congr_value _ (h _ ht hn)

private theorem bottom_join : SideTrace (splice u.form v.form) (fun t ↦ (0, t)) Prod.snd := by
  intro z _ hn
  obtain ⟨h, ht⟩ := exists_half u v z.1
  rw [pull_congr_value (fun y : SideChart ↦ ((0,y.1),y.2)) (x := z) (h.pairs ((0,z.1),z.2) ⟨le_rfl, zero_le_one⟩ ht hn)]
  exact pull_parameterSide h.prop.bottom contDiff_snd h.smooth (h.range_unit _) hn

private theorem top_join : SideTrace (splice u.form v.form) (fun t ↦ (1, t)) (joinMotion p q) := by
  intro z _ hn
  obtain ⟨h, ht⟩ := exists_half u v z.1
  rw [pull_congr_value (fun y : SideChart ↦ ((1,y.1),y.2)) (x := z) (h.pairs ((1,z.1),z.2) ⟨zero_le_one, le_rfl⟩ ht hn),
    pull_parameterSide h.prop.top h.loop.smooth_motion h.smooth (h.range_unit _) hn]
  change pull _ DiskAngular.normalizedAngular z = pull (sideDifference (joinMotion p q)) _ z
  have hp := h.loop.smooth_motion
  have hc := h.smooth
  apply pull_congr_map _ (h.unique.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E × E)))
    (show z ∈ h.times ×ˢ univ from ⟨ht,trivial⟩) _
    ((sideDifference_smooth (by fun_prop)).differentiable (by simp) z)
    ((sideDifference_smooth (joinLoop p q).smooth_motion).differentiable (by simp) z)
  intro y hy
  exact congrArg₂ (· - ·) (h.motion _ hy.1 y.2.2).symm (h.motion _ hy.1 y.2.1).symm

private theorem based_join (b : ℝ) (hb : b = 0 ∨ b = 1) :
    SideTrace (splice u.form v.form) (fun s ↦ (s, b)) Prod.snd := by
  intro z hs hn
  obtain ⟨h, ht⟩ := exists_half u v b
  let side (y : SideChart) : PairChart := ((y.1, b), y.2)
  have hf : ContDiff ℝ ∞ side := by unfold side; fun_prop
  have he : h.clock b = b := hb.elim (fun h₀ ↦ h₀ ▸ h.at_zero) (fun h₁ ↦ h₁ ▸ h.at_one)
  change pull side (interior (splice u.form v.form)) z = _
  rw [pull_congr_value side (h.pairs _ hs ht hn), pull_comp_at _ (hf.differentiable (by simp) _)
    ((contDiff_changeTime h.smooth).differentiable (by simp) _),
    show changeTime h.clock ∘ side = side from funext fun y ↦ by simp [side, changeTime, he]]
  rcases hb with rfl | rfl
  · exact h.prop.left z hs hn
  · exact h.prop.right z hs hn

/-- A normalized propagator on the smoothly concatenated loop. -/
def joinPropagator : Propagator (joinLoop p q) where
  form := splice u.form v.form
  smooth _ h := splice_smooth_polar u v h.1
  closed _ := closed_splice u v
  symmetric _ := symmetric_splice u v
  collision _ := collision_join u v
  exterior := ⟨_, u.exterior.choose_spec.1.trans_le (le_max_left _ _), fun _ ↦ exterior_join u v⟩
  bottom := bottom_join u v
  top := top_join u v
  left := based_join u v 0 (Or.inl rfl)
  right := based_join u v 1 (Or.inr rfl)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct
