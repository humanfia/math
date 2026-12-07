import Submission.Lib.TetrahedronTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth fiber coordinates on a cylinder obtained by cutting a flat disk
bundle with commuting monodromies. A compactly supported isotopy of the
vertical monodromy determines the entire change of coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib.TetrahedronIntegral Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

def endClock (t : ℝ) : ℝ := Real.smoothTransition (2*t - 1/2)

theorem smooth_endClock : ContDiff ℝ ∞ endClock :=
  Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun t : ℝ ↦ 2*t - 1/2))

theorem endClock_zero {t : ℝ} (ht : t ≤ 1/4) : endClock t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem endClock_one {t : ℝ} (ht : 3/4 ≤ t) : endClock t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def extendStrips {X Y : Type*} (f : ℤ → ℝ → X → Y) (t : ℝ) (x : X) : Y :=
  f ⌊t⌋ (endClock (Int.fract t)) x

private theorem extendStrips_at_integer {X Y : Type*} {f : ℤ → ℝ → X → Y}
    (seam : ∀ n x, f n 1 x = f (n+1) 0 x) {n : ℤ} {t : ℝ}
    (hl : (n:ℝ) - 1/4 < t) (hr : t < (n:ℝ) + 1/4) (x : X) :
    extendStrips f t x = f n 0 x := by
  by_cases hn : (n:ℝ) ≤ t
  · have hf : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hn, by linarith⟩
    simp only [extendStrips, Int.fract, hf, endClock_zero (by linarith : t - n ≤ 1/4)]
  · have hf : ⌊t⌋ = n-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have hc : 3/4 ≤ t - ((n-1:ℤ):ℝ) := by push_cast; linarith
    unfold extendStrips
    rw [Int.fract, hf, endClock_one hc]
    simpa using seam (n-1) x

private theorem smooth_extendStrips {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℤ → ℝ → X → Y} (hs : ∀ n, ContDiff ℝ ∞ (fun z : ℝ × X ↦ f n z.1 z.2))
    (seam : ∀ n x, f n 1 x = f (n+1) 0 x) :
    ContDiff ℝ ∞ (fun z : ℝ × X ↦ extendStrips f z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let n := ⌊z.1⌋
  have hl : (n:ℝ) ≤ z.1 := Int.floor_le _
  have hr : z.1 < (n:ℝ) + 1 := Int.lt_floor_add_one _
  rcases hl.eq_or_lt with h | h
  · have hn := (isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show z ∈ (Prod.fst : ℝ × X → ℝ) ⁻¹' Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) by
        change (n:ℝ)-1/4 < z.1 ∧ z.1 < (n:ℝ)+1/4; constructor <;> linarith)
    have hg : ContDiff ℝ ∞ (fun w : ℝ × X ↦ f n 0 w.2) :=
      (hs n).comp (contDiff_const.prodMk contDiff_snd)
    apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    exact extendStrips_at_integer seam hw.1 hw.2 _
  · have hn := (isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show z ∈ (Prod.fst : ℝ × X → ℝ) ⁻¹' Ioo (n:ℝ) ((n:ℝ)+1) from ⟨h,hr⟩)
    have hg : ContDiff ℝ ∞ (fun w : ℝ × X ↦ f n (endClock (w.1 - n)) w.2) :=
      (hs n).comp ((smooth_endClock.comp (contDiff_fst.sub contDiff_const)).prodMk contDiff_snd)
    apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    have hf : ⌊w.1⌋ = n := Int.floor_eq_iff.mpr ⟨hw.1.le,hw.2⟩
    simp [extendStrips, Int.fract, hf]

/-- The vertical parameter of a flattened square, repeated on the circle. -/
def circleClock (t : ℝ) : ℝ := endClock (Int.fract t)

theorem circleClock_periodic : Function.Periodic circleClock 1 := by
  intro t
  simp only [circleClock, Int.fract_add_one]

theorem circleClock_mem (t : ℝ) : circleClock t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem circleClock_zero : circleClock 0 = 0 := by
  simp only [circleClock, Int.fract_zero, endClock_zero (by norm_num : (0 : ℝ) ≤ 1/4)]

theorem circleClock_eq {t : ℝ} (hl : 0 ≤ t) (hr : t < 1) :
    circleClock t = endClock t := by
  rw [circleClock, Int.fract_eq_self.mpr ⟨hl, hr⟩]

/-- Smooth gluing for a family with matching endpoints and an arbitrary
number of smooth parameters in the second input. -/
theorem smooth_circleClock {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y}
    (hf : ContDiff ℝ ∞ (fun z : ℝ × X ↦ f z.1 z.2)) (seam : ∀ x, f 1 x = f 0 x) :
    ContDiff ℝ ∞ (fun z : ℝ × X ↦ f (circleClock z.1) z.2) :=
  smooth_extendStrips (f := fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ seam)

/-- Descend a square map after a time-dependent change of its spatial inputs. -/
def cutSquare {X Y : Type*} (f : Base × X → Y) (g : ℝ × X → X) (z : Base × X) : Y :=
  f ((z.1.1,circleClock z.1.2), g (circleClock z.1.2,z.2))

theorem periodic_cutSquare {X Y : Type*} (f : Base × X → Y) (g : ℝ × X → X) (s : ℝ) (x : X) :
    Function.Periodic (fun t ↦ cutSquare f g ((s,t),x)) 1 := by
  intro t
  simp only [cutSquare, circleClock_periodic t]

theorem smooth_cutSquare {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Base × X → Y} {g : ℝ × X → X}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (seam : ∀ s x, f ((s,1),g (1,x)) = f ((s,0),g (0,x))) :
    ContDiff ℝ ∞ (cutSquare f g) := by
  let p (t : ℝ) (u : ℝ × X) := f ((u.1,t),g (t,u.2))
  have hp : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × X) ↦ p z.1 z.2) := by
    exact hf.comp (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
      (hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  exact (smooth_circleClock hp (fun u ↦ seam u.1 u.2)).comp
    ((contDiff_snd.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

private theorem smooth_permPower (b : E ≃ₘ[ℝ] E) (n : ℤ) :
    ContDiff ℝ ∞ (b.toEquiv ^ n : Equiv.Perm E) :=
  zpow_induction_left (P := fun e : Equiv.Perm E ↦ ContDiff ℝ ∞ e)
    contDiff_id (fun _ he ↦ b.contDiff.comp he) (fun _ he ↦ b.symm.contDiff.comp he) n

private def diskPower (b : E ≃ₘ[ℝ] E) (n : ℤ) : E ≃ₘ[ℝ] E where
  toEquiv := b.toEquiv ^ n
  contMDiff_toFun := (smooth_permPower b n).contMDiff
  contMDiff_invFun := by
    change ContMDiff _ _ _ ((b.toEquiv ^ n)⁻¹ : Equiv.Perm E)
    rw [← zpow_neg]
    exact (smooth_permPower b (-n)).contMDiff

/-- A jointly smooth compactly supported isotopy from the identity to a
vertical monodromy. Only the unit parameter interval needs a common collar. -/
structure MonodromyIsotopy (b : E ≃ₘ[ℝ] E) where
  path : ℝ → E ≃ₘ[ℝ] E
  smooth : ContDiff ℝ ∞ (fun z : ℝ × E ↦ path z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : ℝ × E ↦ (path z.1).symm z.2)
  start : path 0 = Diffeomorph.refl _ _ _
  finish : path 1 = b
  collar : ∃ r < (1:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E, r < ‖x‖ → path t x = x

namespace MonodromyIsotopy

variable {b : E ≃ₘ[ℝ] E} (H : MonodromyIsotopy b)

/-- The trivialization on the universal cover of the vertical circle. -/
def lift (t : ℝ) : E ≃ₘ[ℝ] E :=
  (H.path (endClock (Int.fract t))).trans (diskPower b ⌊t⌋)

theorem lift_zero : H.lift 0 = Diffeomorph.refl _ _ _ := by
  ext1 x
  change (b.toEquiv ^ ⌊(0:ℝ)⌋) (H.path (endClock (Int.fract 0)) x) = x
  simp only [Int.fract_zero, Int.floor_zero, zpow_zero, endClock_zero (by norm_num : (0:ℝ) ≤ 1/4), H.start]
  rfl

theorem lift_shift (t : ℝ) (x : E) : H.lift (t+1) x = b (H.lift t x) := by
  change (b.toEquiv ^ ⌊t+1⌋) (H.path (endClock (Int.fract (t+1))) x) = _
  rw [Int.fract_add_one, Int.floor_add_one]
  change (b.toEquiv ^ (⌊t⌋+1)) _ = (b.toEquiv * b.toEquiv^⌊t⌋) _
  rw [add_comm ⌊t⌋ 1, zpow_add, zpow_one]
  rfl

theorem smooth_lift : ContDiff ℝ ∞ (fun z : ℝ × E ↦ H.lift z.1 z.2) := by
  apply smooth_extendStrips (f := fun n t x ↦ diskPower b n (H.path t x))
  · exact fun n ↦ (diskPower b n).contDiff.comp H.smooth
  · intro n x
    rw [H.start, H.finish]
    change (b.toEquiv ^ n * b.toEquiv) x = (b.toEquiv ^ (n+1)) x
    rw [zpow_add_one]

theorem smooth_lift_inv : ContDiff ℝ ∞ (fun z : ℝ × E ↦ (H.lift z.1).symm z.2) := by
  apply smooth_extendStrips (f := fun n t x ↦ (H.path t).symm ((diskPower b n).symm x))
  · intro n
    exact H.smooth_inv.comp (contDiff_fst.prodMk ((diskPower b n).symm.contDiff.comp contDiff_snd))
  · intro n x
    apply (diskPower b (n+1)).injective
    rw [H.start, H.finish]
    change (b.toEquiv ^ (n+1)) (b.symm ((diskPower b n).symm x)) =
      diskPower b (n+1) ((diskPower b (n+1)).symm x)
    rw [Diffeomorph.apply_symm_apply]
    rw [zpow_add_one]
    change diskPower b n (b (b.symm ((diskPower b n).symm x))) = x
    simp

theorem lift_collar : ∃ r < (1:ℝ), ∀ t (x : E), r < ‖x‖ → H.lift t x = x := by
  obtain ⟨r, hr, h⟩ := H.collar
  refine ⟨r,hr,fun t x hx ↦ ?_⟩
  have hb : b x = x := H.finish ▸ h 1 ⟨zero_le_one,le_rfl⟩ x hx
  have hc := h (endClock (Int.fract t))
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ x hx
  change (b.toEquiv ^ ⌊t⌋) (H.path (endClock (Int.fract t)) x) = x
  rw [hc]
  apply zpow_induction_left (P := fun p : Equiv.Perm E ↦ p x = x) rfl
  · intro e he
    change b (e x) = x
    rwa [he]
  · intro e he
    change b.symm (e x) = x
    rw [he, ← hb, Diffeomorph.symm_apply_apply, hb]

/-- Horizontal clutch as seen in the periodic chart. -/
def clutch (a : E ≃ₘ[ℝ] E) (t : ℝ) : E ≃ₘ[ℝ] E :=
  ((H.lift t).trans a).trans (H.lift t).symm

theorem periodic_clutch (a : E ≃ₘ[ℝ] E) (hab : Function.Commute a b) :
    Function.Periodic (H.clutch a) 1 := by
  intro t
  ext1 x
  apply (H.lift (t+1)).injective
  change H.lift (t+1) ((H.lift (t+1)).symm (a (H.lift (t+1) x))) =
    H.lift (t+1) ((H.lift t).symm (a (H.lift t x)))
  rw [Diffeomorph.apply_symm_apply, H.lift_shift, H.lift_shift, Diffeomorph.apply_symm_apply, hab]

theorem smooth_clutch (a : E ≃ₘ[ℝ] E) :
    ContDiff ℝ ∞ (fun z : ℝ × E ↦ H.clutch a z.1 z.2) :=
  H.smooth_lift_inv.comp (contDiff_fst.prodMk (a.contDiff.comp H.smooth_lift))

theorem clutch_collar (a : E ≃ₘ[ℝ] E)
    (ha : ∃ r < (1:ℝ), ∀ x : E, r < ‖x‖ → a x = x) :
    ∃ r < (1:ℝ), ∀ t (x : E), r < ‖x‖ → H.clutch a t x = x := by
  obtain ⟨r, hr, h⟩ := H.lift_collar
  obtain ⟨s, hs, h'⟩ := ha
  refine ⟨max r s, max_lt hr hs, fun t x hx ↦ ?_⟩
  have hh := h t x (lt_of_le_of_lt (le_max_left _ _) hx)
  change (H.lift t).symm (a (H.lift t x)) = x
  rw [hh, h' x (lt_of_le_of_lt (le_max_right _ _) hx), ← hh, Diffeomorph.symm_apply_apply, hh]

end MonodromyIsotopy

end

end Submission.Obl.Surgery__localizedTetrahedronTori
