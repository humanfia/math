import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.C1Family
import Submission.Seed.Quadrisecant.Reparam
import Submission.Seed.Quadrisecant.StandardCircle
import Submission.Seed.Quadrisecant.PlanarCircle

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Obl.qsec_triangle_average_isotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Regular (f : ℝ → E) : Prop :=
  ContDiff ℝ 1 f ∧ Function.Periodic f period ∧ Set.InjOn f (Set.Ico 0 period) ∧
    ∀ t, deriv f t ≠ 0

def Isotopic (f g : ℝ → E) : Prop :=
  ∃ H : ℝ → ℝ → E,
    Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧
    (∀ s, ContDiff ℝ 1 (fun t => H t s)) ∧
    Continuous (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, Regular (fun t => H t s)) ∧
    (∀ t, H t 0 = f t) ∧ (∀ t, H t 1 = g t)

theorem Isotopic.refl {f : ℝ → E} (hf : Regular f) : Isotopic f f := by
  refine ⟨fun t _ => f t, hf.1.continuous.comp continuous_fst, fun _ => hf.1,
    (hf.1.continuous_deriv le_rfl).comp continuous_fst, fun _ _ => hf, ?_, ?_⟩ <;>
    intro t <;> rfl

theorem Isotopic.symm {f g : ℝ → E} (h : Isotopic f g) : Isotopic g f := by
  rcases h with ⟨H, hc, hd, hdc, hr, h0, h1⟩
  have hmap : Continuous (fun p : ℝ × ℝ => (p.1, 1 - p.2)) := by fun_prop
  refine ⟨fun t s => H t (1 - s), hc.comp hmap, fun s => hd _, hdc.comp hmap,
    ?_, ?_, ?_⟩
  · intro s hs
    exact hr _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · simpa using h1
  · simpa using h0

theorem Isotopic.trans {f g k : ℝ → E} (h : Isotopic f g) (h' : Isotopic g k) :
    Isotopic f k := by
  rcases h with ⟨H, hc, hd, hdc, hr, h0, h1⟩
  rcases h' with ⟨K, kc, kd, kdc, kr, k0, k1⟩
  let A : ℝ → ℝ → E := fun t s => H t (2 * s)
  let B : ℝ → ℝ → E := fun t s => K t (2 * s - 1)
  have ha : Continuous (fun p : ℝ × ℝ => A p.1 p.2) :=
    hc.comp (show Continuous (fun p : ℝ × ℝ => (p.1, 2 * p.2)) by fun_prop)
  have hb : Continuous (fun p : ℝ × ℝ => B p.1 p.2) :=
    kc.comp (show Continuous (fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1)) by fun_prop)
  have hda : Continuous (fun p : ℝ × ℝ => deriv (fun t => A t p.2) p.1) :=
    hdc.comp (show Continuous (fun p : ℝ × ℝ => (p.1, 2 * p.2)) by fun_prop)
  have hdb : Continuous (fun p : ℝ × ℝ => deriv (fun t => B t p.2) p.1) :=
    kdc.comp (show Continuous (fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1)) by fun_prop)
  have hab : ∀ t, A t (1 / 2) = B t (1 / 2) := by
    intro t
    simp only [A, B, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), sub_self]
    exact (h1 t).trans (k0 t).symm
  let L : ℝ → ℝ → E := fun t s => if s ≤ 1 / 2 then A t s else B t s
  have hder (t s : ℝ) : deriv (fun t => L t s) t =
      if s ≤ 1 / 2 then deriv (fun t => A t s) t else deriv (fun t => B t s) t := by
    by_cases hs : s ≤ 1 / 2
    · simp only [L, ite_eq_left hs]
    · simp only [L, ite_eq_right hs]
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ha.if_le hb continuous_snd continuous_const (fun p hp => hp ▸ hab p.1)
  · intro s
    by_cases hs : s ≤ 1 / 2
    · simpa only [L, ite_eq_left hs, A] using hd (2 * s)
    · simpa only [L, ite_eq_right hs, B] using kd (2 * s - 1)
  · simp_rw [hder]
    exact hda.if_le hdb continuous_snd continuous_const (fun p hp => by
      rw [hp, funext hab])
  · intro s hs
    by_cases hhalf : s ≤ 1 / 2
    · simpa only [L, ite_eq_left hhalf, A] using hr (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · simpa only [L, ite_eq_right hhalf, B] using kr (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  · intro t
    simpa [L, A] using h0 t
  · intro t
    simpa only [L, B, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using k1 t

theorem deriv_affine (L : E →L[ℝ] F) (c : F) {f : ℝ → E}
    (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun t => c + L (f t)) t = L (deriv f t) :=
  ((L.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).const_add c).deriv

theorem Regular.affine {f : ℝ → E} (hf : Regular f) (L : E →L[ℝ] F)
    (hL : Function.Injective L) (c : F) : Regular (fun t => c + L (f t)) := by
  refine ⟨contDiff_const.add (L.contDiff.comp hf.1), ?_, ?_, ?_⟩
  · intro t
    change c + L (f (t + period)) = c + L (f t)
    rw [hf.2.1 t]
  · intro t ht u hu he
    exact hf.2.2.1 ht hu (hL (add_left_cancel he))
  · intro t he
    rw [deriv_affine L c hf.1.differentiable_one] at he
    exact hf.2.2.2 t (hL (he.trans L.map_zero.symm))

theorem Isotopic.affine {f g : ℝ → E} (h : Isotopic f g) (L : E →L[ℝ] F)
    (hL : Function.Injective L) (c : F) :
    Isotopic (fun t => c + L (f t)) (fun t => c + L (g t)) := by
  rcases h with ⟨H, hc, hd, hdc, hr, h0, h1⟩
  refine ⟨fun t s => c + L (H t s), continuous_const.add (L.continuous.comp hc),
    fun s => contDiff_const.add (L.contDiff.comp (hd s)), ?_,
    fun s hs => (hr s hs).affine L hL c, ?_, ?_⟩
  · simp_rw [deriv_affine L c (hd _).differentiable_one]
    exact L.continuous.comp hdc
  · intro t
    simp only [h0]
  · intro t
    simp only [h1]

theorem isotopic_shift {f : ℝ → Space} (hf : Regular f) (a : ℝ) :
    Isotopic (fun t => f (t + a)) f := by
  let φ : ℝ → ℝ := fun t => t + a
  have hφ : Submission.Seed.Quadrisecant.PositiveCircleReparam φ := by
    refine ⟨by fun_prop, fun t => by dsimp [φ]; ring, ?_⟩
    intro t
    simp [φ]
  obtain ⟨hc, hd, hdc, h0, h1⟩ := Submission.Seed.Quadrisecant.reparam_family hf.1 hφ
  exact ⟨_, hc, hd, hdc, fun s hs =>
    Submission.Seed.Quadrisecant.reparam_slice hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hφ hs,
    h0, h1⟩

theorem regular_circle : Regular (fun t : ℝ => (Real.cos t, Real.sin t)) := by
  obtain ⟨hc, hp, hi, hd⟩ := Submission.Seed.Quadrisecant.planar_circle_c1_data
  exact ⟨hc, hp, hi, fun t => by rw [(hd t).1]; exact (hd t).2.1⟩

end Submission.Obl.qsec_triangle_average_isotopy
