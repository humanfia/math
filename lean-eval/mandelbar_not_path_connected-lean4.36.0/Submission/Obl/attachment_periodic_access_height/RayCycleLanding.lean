import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NoncriticalParameterAngle
import Submission.Obl.attachment_periodic_access_height.CharacteristicItinerary
import Submission.Obl.attachment_periodic_access_height.RootSeparation

/-!
# Landing along a finite angle orbit
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma rayPoint_emod (k : ℤ) (s : ℝ) : rayPoint (k % 1023) s = rayPoint k s := by
  rw [rayPoint_eq_rpt, rayPoint_eq_rpt]
  have h : ((k % 1023 : ℤ) : ℝ) / 1023 + (k / 1023 : ℤ) = (k : ℝ) / 1023 := by
    have hh : (k % 1023 : ℤ) + 1023 * (k / 1023) = k := by omega
    have hh' := congrArg (fun z : ℤ => (z : ℝ)) hh
    push_cast at hh'
    linarith
  rw [← h, rpt_add_int]

lemma ray_emod (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) :
    ray b (k % 1023) = ray b k := by
  funext s
  simp only [ray, rayPoint_emod]

lemma portraitNumerator_succ (k : ℤ) (i : ℕ) :
    portraitNumerator k (i + 1) = (-2 * portraitNumerator k i) % 1023 := by
  unfold portraitNumerator
  rw [pow_succ]
  have h : (-2 : ℤ) ^ i * -2 * k = -2 * ((-2 : ℤ) ^ i * k) := by ring
  rw [h, Int.mul_emod, Int.mul_emod (-2) (((-2 : ℤ) ^ i * k) % 1023), Int.emod_emod]

/-- The functional equation for one dynamical iterate transports landing to
every ray in the normalized angle orbit. -/
theorem ray_landing_orbit_of_forward {c p : ℂ} (k : ℤ)
    (hforward : ∀ l : ℤ, ∀ s : ℝ,
      Tantibar c (ray (bchart c) l s) = ray (bchart c) (-2 * l) (s + 1 / 10))
    (hland : Tendsto (ray (bchart c) k) atBot (𝓝 p)) (i : ℕ) :
    Tendsto (ray (bchart c) (portraitNumerator k i)) atBot
      (𝓝 ((Tantibar c)^[i] p)) := by
  induction i with
  | zero => simpa [portraitNumerator, ray_emod] using hland
  | succ i ih =>
    rw [portraitNumerator_succ, ray_emod, Function.iterate_succ_apply']
    have h := ((continuous_iterate_tantibar' c 1).tendsto ((Tantibar c)^[i] p)).comp
      (ih.comp (tendsto_atBot_add_const_right _ (-(1 / 10 : ℝ)) tendsto_id))
    refine h.congr (fun s => ?_)
    simp only [Function.comp_apply, Function.iterate_one, id_eq, hforward]
    congr 1
    ring

/-- Only ten exclusions are needed for a periodic portrait, so they hold on
one parameter neighborhood. -/
theorem noncritical_portrait_of_repelling_orbit {c p : ℂ} (hc : c ∈ Mandelbar)
    (k : ℤ)
    (hforward : ∀ l : ℤ, ∀ s : ℝ,
      Tantibar c (ray (bchart c) l s) = ray (bchart c) (-2 * l) (s + 1 / 10))
    (hland : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp : (Tantibar c)^[10] p = p)
    (hrep : ∀ i : ℕ, 1 < ‖deriv ((Tantibar c)^[10]) ((Tantibar c)^[i] p)‖) :
    ∀ᶠ a in 𝓝 c, a ∉ Mandelbar → ∀ φ : ℝ,
      ppar a = rpt (2 * green a 0) φ →
      ∀ i < 10, ∀ m : ℤ, -2 * ((portraitNumerator k i : ℝ) / 1023) - φ ≠ m := by
  have heach (i : Fin 10) : ∀ᶠ a in 𝓝 c, a ∉ Mandelbar → ∀ φ : ℝ,
      ppar a = rpt (2 * green a 0) φ →
      ∀ m : ℤ, -2 * ((portraitNumerator k i.val : ℝ) / 1023) - φ ≠ m := by
    have hl := ray_landing_orbit_of_forward k hforward hland (i.val + 1)
    rw [portraitNumerator_succ, ray_emod] at hl
    have hfix : (Tantibar c)^[10] ((Tantibar c)^[i.val + 1] p) =
        (Tantibar c)^[i.val + 1] p := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
    exact parameter_angle_noncritical_near_repelling hc (portraitNumerator k i.val)
      hl hfix (hrep (i.val + 1))
  filter_upwards [eventually_all.mpr heach] with a ha haM φ hφ i hi
  exact ha ⟨i, hi⟩ haM φ hφ

end Submission.Obl.attachment_periodic_access_height
