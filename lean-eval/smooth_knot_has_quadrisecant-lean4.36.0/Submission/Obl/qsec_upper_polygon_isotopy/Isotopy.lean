import Submission.Obl.qsec_upper_polygon_isotopy.Estimates

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.qsec_upper_polygon_isotopy

def C1Isotopy (r g : ℝ → Space) : Prop :=
  ∃ H : ℝ → ℝ → Space,
    Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧
    (∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)) ∧
    Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => H t s) period ∧
      Set.InjOn (fun t : ℝ => H t s) (Set.Ico 0 period) ∧
      ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) ∧
    (∀ t : ℝ, H t 0 = r t) ∧ (∀ t : ℝ, H t 1 = g t)

lemma deriv_shift (r : ℝ → Space) (a t : ℝ) :
    deriv (fun x => r (a + x)) t = deriv r (a + t) := by
  simpa only [add_comm] using deriv_comp_add_const r a t

lemma shift_periodic {r : ℝ → Space} (hp : Function.Periodic r period) (a : ℝ) :
    Function.Periodic (fun t => r (a + t)) period := by
  intro t
  dsimp only
  rw [← add_assoc, hp (a + t)]

lemma shift_inj {r : ℝ → Space} (hr : IsSmoothKnot r) (a : ℝ) :
    Set.InjOn (fun t => r (a + t)) (Set.Ico 0 period) := by
  intro x hx y hy hxy
  have he := Knot.injOn_Ico hr a
    (show a + x ∈ Set.Ico a (a + period) by constructor <;> linarith [hx.1, hx.2])
    (show a + y ∈ Set.Ico a (a + period) by constructor <;> linarith [hy.1, hy.2]) hxy
  linarith

lemma exists_shift_stability {r : ℝ → Space} (hr : IsSmoothKnot r) :
    ∃ η : ℝ, 0 < η ∧ ∀ (a : ℝ) (g : ℝ → Space),
      Function.Periodic g period → Differentiable ℝ g →
      (∀ t : ℝ, ‖deriv g t - deriv r (a + t)‖ ≤ η) →
      Set.InjOn g (Set.Ico 0 period) ∧ ∀ t : ℝ, deriv g t ≠ 0 := by
  obtain ⟨κ, hκ, hb⟩ := exists_uniform_chordArc (H := fun t _ => r t)
    (fun _ => Knot.differentiable hr) ((Knot.continuous_deriv hr).comp continuous_fst)
    (fun _ _ => ⟨hr.periodic, hr.injective_on_period, Knot.deriv_ne_zero hr⟩)
  obtain ⟨hD, hC⟩ := hb 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨κ / 2, by positivity, fun a g hgp hgd he => ?_⟩
  apply injOn_regular_of_deriv_close (f := fun t => r (a + t)) hgp
    ((Knot.differentiable hr).comp ((differentiable_const a).add differentiable_id)) hgd
    (κ := κ) (η := κ / 2)
  · intro t
    rw [deriv_shift]
    exact hD (a + t)
  · intro x d hd
    simpa only [add_assoc] using hC (a + x) d hd
  · intro t
    rw [deriv_shift]
    exact he t
  · linarith

lemma isotopy_of_shift_close {r g : ℝ → Space} (hr : IsSmoothKnot r)
    (hg : ContDiff ℝ 1 g) (hgp : Function.Periodic g period) (a η : ℝ) (hη : 0 ≤ η)
    (hstab : ∀ h : ℝ → Space, Function.Periodic h period → Differentiable ℝ h →
      (∀ t : ℝ, ‖deriv h t - deriv r (a + t)‖ ≤ η) →
      Set.InjOn h (Set.Ico 0 period) ∧ ∀ t : ℝ, deriv h t ≠ 0)
    (hclose : ∀ t : ℝ, ‖deriv g t - deriv r (a + t)‖ ≤ η) : C1Isotopy r g := by
  let A : ℝ → ℝ → Space := fun t s => r (2 * s * a + t)
  let B : ℝ → ℝ → Space := fun t s => r (a + t) + (2 * s - 1) • (g t - r (a + t))
  have hAd (t s : ℝ) : deriv (fun x => A x s) t = deriv r (2 * s * a + t) :=
    deriv_shift r (2 * s * a) t
  have hBd (t s : ℝ) : deriv (fun x => B x s) t =
      deriv r (a + t) + (2 * s - 1) • (deriv g t - deriv r (a + t)) := by
    have hR : HasDerivAt (fun x => r (a + x)) (deriv r (a + t)) t := by
      convert (Knot.hasDerivAt hr (a + t)).scomp t
        ((hasDerivAt_id t).const_add a) using 1 <;> first | rfl | simp
    have h := hR.add (((hg.differentiable_one t).hasDerivAt.sub hR).const_smul (2 * s - 1))
    exact h.deriv
  have hAc : Continuous (fun p : ℝ × ℝ => A p.1 p.2) :=
    (Knot.continuous hr).comp
      (((continuous_const.mul continuous_snd).mul continuous_const).add continuous_fst)
  have hBc : Continuous (fun p : ℝ × ℝ => B p.1 p.2) := by
    exact ((Knot.continuous hr).comp (continuous_const.add continuous_fst)).add
      (((continuous_const.mul continuous_snd).sub continuous_const).smul
        ((hg.continuous.comp continuous_fst).sub
          ((Knot.continuous hr).comp (continuous_const.add continuous_fst))))
  have hAD : Continuous (fun p : ℝ × ℝ => deriv (fun t => A t p.2) p.1) := by
    simp_rw [hAd]
    exact (Knot.continuous_deriv hr).comp
      (((continuous_const.mul continuous_snd).mul continuous_const).add continuous_fst)
  have hBD : Continuous (fun p : ℝ × ℝ => deriv (fun t => B t p.2) p.1) := by
    simp_rw [hBd]
    exact ((Knot.continuous_deriv hr).comp (continuous_const.add continuous_fst)).add
      (((continuous_const.mul continuous_snd).sub continuous_const).smul
        ((hg.continuous_deriv_one.comp continuous_fst).sub
          ((Knot.continuous_deriv hr).comp (continuous_const.add continuous_fst))))
  have hAs (s : ℝ) : ContDiff ℝ 1 (fun t => A t s) :=
    (Knot.contDiff hr 1).comp (contDiff_const.add contDiff_id)
  have hBs (s : ℝ) : ContDiff ℝ 1 (fun t => B t s) :=
    ((Knot.contDiff hr 1).comp (contDiff_const.add contDiff_id)).add
      ((hg.sub ((Knot.contDiff hr 1).comp (contDiff_const.add contDiff_id))).const_smul (2 * s - 1))
  have heq (t : ℝ) : A t (1 / 2) = B t (1 / 2) := by norm_num [A, B]
  obtain ⟨hH, hHD, hHs, _⟩ := concat_horizontal_pasting_data (1 / 2) A B
    ⟨hAc, hAD, hAs⟩ ⟨hBc, hBD, hBs⟩ heq
  refine ⟨fun t s => if s ≤ 1 / 2 then A t s else B t s,
    hH, fun s => (hHs s).differentiable_one, hHD, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hs' : s ≤ 1 / 2
    · simp only [ite_eq_left hs']
      refine ⟨shift_periodic hr.periodic (2 * s * a), shift_inj hr (2 * s * a), ?_⟩
      intro t
      rw [hAd]
      exact Knot.deriv_ne_zero hr _
    · simp only [ite_eq_right hs']
      have hBp : Function.Periodic (fun t => B t s) period := by
        intro t
        dsimp [B]
        rw [← add_assoc, hr.periodic (a + t), hgp t]
      refine ⟨hBp, hstab _ hBp (hBs s).differentiable_one ?_⟩
      intro t
      rw [hBd, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (show 0 ≤ 2 * s - 1 by linarith)]
      calc
        (2 * s - 1) * ‖deriv g t - deriv r (a + t)‖ ≤ (2 * s - 1) * η :=
          mul_le_mul_of_nonneg_left (hclose t) (by linarith)
        _ ≤ η := by nlinarith [hs.2]
  · intro t
    norm_num [A]
  · intro t
    norm_num [B]

end Submission.Obl.qsec_upper_polygon_isotopy
