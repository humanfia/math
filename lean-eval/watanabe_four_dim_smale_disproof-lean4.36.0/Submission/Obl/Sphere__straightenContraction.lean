import Mathlib
import Submission.Lib.DiffeomorphismLoops
import Submission.Lib.GermCutoffs
import Submission.Obl.Sphere__straightenContraction.Transport

open Set Function Metric
open scoped ContDiff Manifold Topology
open Submission.Lib.DiffeomorphismLoops

namespace Submission.Obl.Sphere__straightenContraction

/-- Realize the germ of the deformation by a jointly smooth family of sphere
permutations. The realization is the identity on every slice fixed on `U`. -/
theorem exists_correction (a : Sphere) {g : SphereLoop} (k : Deformation g)
    (hj : ∀ b, FixesFirstJet a (k.perm b)) {U : Set Sphere} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ C : B → Equiv.Perm Sphere,
      ContMDiff (parameterModel.prod (𝓡 4)) (𝓡 4) ∞ (fun z : B × Sphere ↦ C z.1 z.2) ∧
      ContMDiff (parameterModel.prod (𝓡 4)) (𝓡 4) ∞ (fun z : B × Sphere ↦ (C z.1).symm z.2) ∧
      (∀ b, (∀ y ∈ U, k.perm b y = y) → C b = Equiv.refl Sphere) ∧
      ∃ W : Set Sphere, IsOpen W ∧ a ∈ W ∧ ∀ b y, y ∈ W → C b y = k.perm b y := by
  obtain ⟨u, hu, h0u, huU, hmaps⟩ := common_chart_domain k a (fun b ↦ (hj b).1) hU haU
  obtain ⟨R, hR, hRu⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h0u)
  have hds := (displacement_smooth k a hmaps).mono (prod_mono_right hRu)
  obtain ⟨r, hr, c, e, hcR, hcr, hc0, he, hes, heis⟩ :=
    Lib.GermCutoffs.extendDisplacement (s := square) (isCompact_Icc.prod isCompact_Icc)
      ((convex_Icc ..).prod (convex_Icc ..)) (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one)
      hR (displacement k a).uncurry hds (fun p _ ↦ displacement_zero k a hj p)
      (fun p _ ↦ displacement_derivative k a hj p)
  let C (b : B) := extendChartPerm a (e (coordinates b))
  have heval (b : B) (v : V) : e (coordinates b) v =
      v + (poleChart a (k.perm b ((poleChart a).symm (c v))) - c v) := by
    simpa only [displacement, uncurry, inChart, parameters_coordinates] using
      he (coordinates b) (coordinates_mem b) v
  have hoff (b : B) (v : V) (hv : v ∉ closedBall 0 R) : e (coordinates b) v = v := by
    have hlarge : R ≤ ‖v‖ := (lt_of_not_ge (fun h ↦ hv (mem_closedBall_zero_iff.mpr h))).le
    rw [he _ (coordinates_mem b), hc0 _ hlarge,
      show (displacement k a).uncurry (coordinates b, 0) = 0 from displacement_zero k a hj _,
      add_zero]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · exact extendChartPerm_smooth (J := parameterModel) a (fun b ↦ e (coordinates b))
      (pullback_square_smooth (fun z ↦ e z.1 z.2) hes) (isCompact_closedBall 0 R) hoff
  · simp only [C, extendChartPerm_symm]
    apply extendChartPerm_smooth (J := parameterModel) a (fun b ↦ (e (coordinates b)).symm)
      (pullback_square_smooth (fun z ↦ (e z.1).symm z.2) heis) (isCompact_closedBall 0 R)
    intro b v hv
    exact (e (coordinates b)).symm_apply_eq.mpr (hoff b v hv).symm
  · intro b hfixed
    have hid : e (coordinates b) = Equiv.refl V := by
      apply Equiv.ext
      intro v
      have hcU := huU (c v) (hRu (mem_ball_zero_iff.mpr (hcR v)))
      rw [heval, hfixed _ hcU, toChart_fromChart, sub_self, add_zero]
      rfl
    exact (congrArg (extendChartPerm a) hid).trans (extendChartPerm_refl a)
  · refine ⟨(poleChart a).source ∩ (poleChart a) ⁻¹' ball 0 (min r R),
      (poleChart a).isOpen_inter_preimage isOpen_ball,
      ⟨mem_chart_source V a, by simp [poleChart_center, lt_min hr hR]⟩, ?_⟩
    intro b y hy
    let v := poleChart a y
    have hv : ‖v‖ < min r R := mem_ball_zero_iff.mp hy.2
    have hvy : (poleChart a).symm v = y := (poleChart a).left_inv hy.1
    have hb : k.perm b y ∈ (poleChart a).source := by
      have hm := hmaps (show (coordinates b, v) ∈ square ×ˢ u from
        ⟨coordinates_mem b, hRu (mem_ball_zero_iff.mpr (lt_min_iff.mp hv).2)⟩)
      simpa only [inChart, parameters_coordinates, hvy] using hm
    have heq : e (coordinates b) v = poleChart a (k.perm b y) := by
      rw [heval, hcr _ (lt_min_iff.mp hv).1.le, hvy]
      abel
    change extendChartPerm a _ y = _
    rw [extendChartPerm_apply hy.1, show e (coordinates b) (poleChart a y) = _ from heq,
      (poleChart a).left_inv hb]

end Submission.Obl.Sphere__straightenContraction

open Submission.Obl.Sphere__straightenContraction in
theorem Submission.Sphere.straightenContraction : ∀ (a : Submission.Lib.DiffeomorphismLoops.Sphere) (g : Submission.Lib.DiffeomorphismLoops.SphereLoop), Submission.Lib.DiffeomorphismLoops.FixesNear a g.perm → ∀ k : Submission.Lib.DiffeomorphismLoops.Deformation g, k.IsContraction → (∀ b, Submission.Lib.DiffeomorphismLoops.FixesFirstJet a (k.perm b)) → ∃ h : Submission.Lib.DiffeomorphismLoops.Deformation g, h.IsContraction ∧ Submission.Lib.DiffeomorphismLoops.FixesNear a h.perm := by
  intro a g ⟨U, hU, haU, hg⟩ k hk hj
  obtain ⟨C, hs, hi, hfixed, W, hW, haW, hagree⟩ := exists_correction a k hj hU haU
  let f (b : B) := (k.perm b).trans (C b).symm
  have hpar : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) parameterModel ∞
      (fun z : unitInterval × unitInterval × Sphere ↦ (z.1, z.2.1)) :=
    contMDiff_fst.prodMk contMDiff_snd.fst
  have hslice (b : B) (hb : ∀ y ∈ U, k.perm b y = y) : f b = k.perm b := by
    simp [f, hfixed b hb]
  have hid (b : B) (hb : k.perm b = Equiv.refl Sphere) : f b = Equiv.refl Sphere :=
    (hslice b (fun y _ ↦ by rw [hb]; rfl)).trans hb
  let h : Deformation g := {
    perm := f
    smooth := hi.comp (hpar.prodMk k.smooth)
    smooth_inv := k.smooth_inv.comp (contMDiff_fst.prodMk
      (contMDiff_snd.fst.prodMk (hs.comp (hpar.prodMk contMDiff_snd.snd))))
    initial := fun x ↦ (hslice (x, 0) (fun y hy ↦ by rw [k.initial]; exact hg x y hy)).trans
      (k.initial x)
    left := fun t ↦ hid (0, t) (k.left t)
    right := fun t ↦ hid (1, t) (k.right t) }
  refine ⟨h, fun x ↦ hid (x, 1) (hk x), W, hW, haW, ?_⟩
  intro b y hy
  change (C b).symm (k.perm b y) = y
  rw [← hagree b y hy, Equiv.symm_apply_apply]
