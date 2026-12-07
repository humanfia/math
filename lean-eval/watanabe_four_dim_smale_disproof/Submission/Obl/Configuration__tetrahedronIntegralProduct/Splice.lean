import Submission.Obl.Configuration__tetrahedronIntegralProduct.Concatenation

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open Set Filter NormedSpace Submission.Lib Submission.Lib.TetrahedronIntegral
open scoped ContDiff Topology

noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem contDiffAt_pull {f : X → Y} {η : ThreeForm Y} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (he : ContDiffAt ℝ ∞ η (f x)) :
    ContDiffAt ℝ ∞ (pull f η) x := by
  have hcomp := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin 3) (G := ℝ) (Set.univ : Set (X →L[ℝ] Y))
  exact ((hcomp.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))).clm_apply (he.comp x hf))

theorem pull_congr_value (f : X → Y) {η θ : ThreeForm Y} {x : X} (h : η (f x) = θ (f x)) :
    pull f η x = pull f θ x := by simp only [pull, h]

theorem pull_congr_map {f g : X → Y} (η : ThreeForm Y) {x : X} {S : Set X}
    (hU : UniqueDiffOn ℝ S) (hx : x ∈ S) (he : EqOn f g S)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pull f η x = pull g η x := by
  rw [pull, he hx, ← hf.fderivWithin (hU x hx), fderivWithin_congr' he hx,
    hg.fderivWithin (hU x hx)]
  rfl

def timeDomain (X : Type*) (S J : Set ℝ) : Set (Base × X) := (S ×ˢ J) ×ˢ univ

theorem timeDomain_uniqueDiff {S J : Set ℝ} (hS : UniqueDiffOn ℝ S) (hJ : UniqueDiffOn ℝ J) :
    UniqueDiffOn ℝ (timeDomain X S J) := (hS.prod hJ).prod uniqueDiffOn_univ

/-- The ambient polar inputs can have different normal components at a seam.
Subtracting the second form at time zero gives a smooth ambient extension of
the joined tangential data. -/
def splice (A B : ThreeForm (Base × X)) : ThreeForm (Base × X) :=
  pull (changeTime firstTime) A + pull (changeTime secondTime) B -
    pull (changeTime (fun _ ↦ 0)) B

theorem splice_smooth {A B : ThreeForm (Base × X)} {z : Base × X}
    (hA : ContDiffAt ℝ ∞ A (changeTime firstTime z))
    (hB : ContDiffAt ℝ ∞ B (changeTime secondTime z))
    (h₀ : ContDiffAt ℝ ∞ B (changeTime (fun _ ↦ 0) z)) :
    ContDiffAt ℝ ∞ (splice A B) z :=
  ((contDiffAt_pull (contDiff_changeTime firstTime_smooth).contDiffAt hA).add
    (contDiffAt_pull (contDiff_changeTime secondTime_smooth).contDiffAt hB)).sub
    (contDiffAt_pull (contDiff_changeTime contDiff_const).contDiffAt h₀)

private theorem pull_changeTime_eqOn {φ ψ : ℝ → ℝ} (S : Set ℝ) (hS : UniqueDiffOn ℝ S)
    (he : EqOn φ ψ S) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (A : ThreeForm (Base × X)) {z : Base × X} (hz : z.1.2 ∈ S) :
    pull (changeTime φ) A z = pull (changeTime ψ) A z := by
  apply pull_congr_map A (timeDomain_uniqueDiff uniqueDiffOn_univ hS)
    (show z ∈ timeDomain X univ S from ⟨⟨trivial, hz⟩, trivial⟩) _
    ((contDiff_changeTime hφ).differentiable (by simp) _) ((contDiff_changeTime hψ).differentiable (by simp) _)
  intro y hy
  simp only [changeTime, he hy.1.2]

theorem splice_first (A B : ThreeForm (Base × X)) {z : Base × X} (ht : z.1.2 ≤ 1 / 2) :
    splice A B z = pull (changeTime firstTime) A z := by
  have h := pull_changeTime_eqOn (Iic (1 / 2)) (uniqueDiffOn_Iic _) (fun _ h ↦ secondTime_zero h)
    secondTime_smooth contDiff_const B ht
  simp [splice, h]

theorem splice_second (A B : ThreeForm (Base × X)) {z : Base × X} (ht : 1 / 2 ≤ z.1.2)
    (hends : pull (changeTime (fun _ ↦ 1)) A z = pull (changeTime (fun _ ↦ 0)) B z) :
    splice A B z = pull (changeTime secondTime) B z := by
  have h := pull_changeTime_eqOn (Ici (1 / 2)) (uniqueDiffOn_Ici _) (fun _ h ↦ firstTime_one h)
    firstTime_smooth contDiff_const A ht
  simp [splice, h, hends]

def fiberMap {X Y : Type*} (f : X → Y) (z : Base × X) : Base × Y := (z.1, f z.2)

theorem pull_fiberMap_changeTime (f : X → Y) (A : ThreeForm (Base × Y)) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {z : Base × X} (hf : DifferentiableAt ℝ f z.2) :
    pull (fiberMap f) (pull (changeTime φ) A) z = pull (changeTime φ) (pull (fiberMap f) A) z := by
  have hF (q : Base) : DifferentiableAt ℝ (fiberMap f) (q, z.2) :=
    differentiableAt_fst.prodMk (hf.comp (q, z.2) differentiableAt_snd)
  rw [pull_comp_at _ (hF z.1) ((contDiff_changeTime hφ).differentiable (by simp) _),
    pull_comp_at _ ((contDiff_changeTime hφ).differentiable (by simp) _) (hF _)]
  rfl

theorem pull_fiberMap_splice (f : X → Y) (A B : ThreeForm (Base × Y)) {z : Base × X}
    (hf : DifferentiableAt ℝ f z.2) :
    pull (fiberMap f) (splice A B) z = splice (pull (fiberMap f) A) (pull (fiberMap f) B) z := by
  calc
    _ = pull (fiberMap f) (pull (changeTime firstTime) A) z +
        pull (fiberMap f) (pull (changeTime secondTime) B) z -
        pull (fiberMap f) (pull (changeTime (fun _ ↦ 0)) B) z := by ext; rfl
    _ = _ := by
      rw [pull_fiberMap_changeTime f A firstTime_smooth hf,
        pull_fiberMap_changeTime f B secondTime_smooth hf,
        pull_fiberMap_changeTime f B contDiff_const hf]
      rfl

theorem interior_splice (A B : ThreeForm PolarChart) {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior (splice A B) z = splice (interior A) (interior B) z := by
  let f (y : E × E) : E × ℝ × E := (y.1, ‖y.2 - y.1‖, normalize (y.2 - y.1))
  apply pull_fiberMap_splice f A B
  have hd : DifferentiableAt ℝ (fun v : E × E ↦ v.2 - v.1) z.2 := by fun_prop
  have hn := hd.norm ℝ (sub_ne_zero.mpr hz.symm)
  exact differentiableAt_fst.prodMk (hn.prodMk ((hn.inv (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr hz.symm))).smul hd))

/-- At a based time, freezing the time variable pulls the interior form back
from the standard difference form on the spatial pair. -/
theorem frozen_interior {A : ThreeForm PolarChart} {b : ℝ}
    (h : SideTrace A (fun s ↦ (s, b)) Prod.snd) {z : PairChart}
    (hs : z.1.1 ∈ Icc 0 1) (hz : z.2.1 ≠ z.2.2) :
    pull (changeTime (fun _ ↦ b)) (interior A) z =
      pull (fun w : PairChart ↦ w.2.2 - w.2.1) DiskAngular.normalizedAngular z := by
  let drop (w : PairChart) := (w.1.1, w.2)
  let side (w : ℝ × E × E) := ((w.1, b), w.2)
  let diff (w : ℝ × E × E) := w.2.2 - w.2.1
  have hd : DifferentiableAt ℝ drop z := by unfold drop; fun_prop
  have hs' : DifferentiableAt ℝ side (drop z) := by unfold side; fun_prop
  have hdiff : DifferentiableAt ℝ diff (drop z) := by unfold diff; fun_prop
  change pull (side ∘ drop) (interior A) z = pull (diff ∘ drop) DiskAngular.normalizedAngular z
  rw [← pull_comp_at _ hd hs', ← pull_comp_at _ hd hdiff]
  exact pull_congr_value _ (h _ hs hz)

theorem joined_interior_first {p q : SmoothLoop} (u : Propagator p) (v : Propagator q)
    {z : PairChart} (hz : z.2.1 ≠ z.2.2) (ht : z.1.2 ≤ 1 / 2) :
    interior (splice u.form v.form) z = pull (changeTime firstTime) (interior u.form) z :=
  (interior_splice _ _ hz).trans (splice_first _ _ ht)

theorem joined_interior_second {p q : SmoothLoop} (u : Propagator p) (v : Propagator q)
    {z : PairChart} (hz : z.2.1 ≠ z.2.2) (hs : z.1.1 ∈ Icc 0 1) (ht : 1 / 2 ≤ z.1.2) :
    interior (splice u.form v.form) z = pull (changeTime secondTime) (interior v.form) z :=
  (interior_splice _ _ hz).trans (splice_second _ _ ht <|
    (frozen_interior u.right hs hz).trans (frozen_interior v.left hs hz).symm)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct
