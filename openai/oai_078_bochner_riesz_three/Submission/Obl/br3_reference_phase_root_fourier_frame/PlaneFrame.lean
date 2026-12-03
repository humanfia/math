import Mathlib
import Submission.Obl.br3_reference_phase_root_fourier_frame.WindowFrame

/-!
# Local Fourier frames on the Euclidean plane

The Parseval frame identities of `WindowFrame` (stated on `Fin 2 → ℝ`) transferred to
`EuclideanSpace ℝ (Fin 2)` through the volume-preserving map `WithLp.toLp 2`.

For windows `w j` with `∑ⱼ |w j v|² = 1`, each supported where `|(v - c j) i| < s / 2`, and a
unimodular multiplier `m`, the atoms
`planeAtom w m c s j n v = s⁻¹ w j v · m v · exp (2πi ∑ᵢ nᵢ (v - c j)ᵢ / s)` satisfy
`∑_{j,n} conj (coef g) · coef f = ∫ conj g · f` and `∑_{j,n} |coef f|² = ∫ |f|²`,
where `coef f = ∫ conj (atom) · f`.
-/

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.PlaneFrame

open BoxFourier WindowFrame

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem integral_toLp (F : Plane → ℂ) :
    ∫ y : Fin 2 → ℝ, F (WithLp.toLp 2 y) = ∫ v, F v :=
  (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding F

theorem integral_toLp_real (F : Plane → ℝ) :
    ∫ y : Fin 2 → ℝ, F (WithLp.toLp 2 y) = ∫ v, F v :=
  (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding F

theorem memLp_toLp {F : Plane → ℂ} (hF : MemLp F 2 volume) :
    MemLp (fun y : Fin 2 → ℝ => F (WithLp.toLp 2 y)) 2 volume :=
  hF.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin 2))

/-- The atoms of the local Fourier frame on the plane. -/
noncomputable def planeAtom {ι : Type*} (w : ι → Plane → ℂ) (m : Plane → ℂ) (c : ι → Plane)
    (s : ℝ) (j : ι) (n : Fin 2 → ℤ) (v : Plane) : ℂ :=
  (s⁻¹ : ℂ) * w j v * m v * boxExp n (s⁻¹ • (WithLp.ofLp v - WithLp.ofLp (c j)))

/-- The coefficients against the plane atoms. -/
noncomputable def planeCoef {ι : Type*} (w : ι → Plane → ℂ) (m : Plane → ℂ) (c : ι → Plane)
    (s : ℝ) (j : ι) (n : Fin 2 → ℤ) (f : Plane → ℂ) : ℂ :=
  ∫ v, conj (planeAtom w m c s j n v) * f v

theorem atom_eq_planeAtom {ι : Type*} (w : ι → Plane → ℂ) (m : Plane → ℂ) (c : ι → Plane)
    {s : ℝ} (hs : 0 < s) (j : ι) (n : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    atom (fun y => w j (WithLp.toLp 2 y)) (fun y => m (WithLp.toLp 2 y)) (WithLp.ofLp (c j)) s n y =
      planeAtom w m c s j n (WithLp.toLp 2 y) := by
  have hsq : Real.sqrt (s ^ Fintype.card (Fin 2)) = s := by
    rw [Fintype.card_fin, Real.sqrt_sq hs.le]
  simp only [atom, planeAtom, hsq, WithLp.ofLp_toLp]
  push_cast
  ring

theorem coef_eq_planeCoef {ι : Type*} (w : ι → Plane → ℂ) (m : Plane → ℂ) (c : ι → Plane)
    {s : ℝ} (hs : 0 < s) (j : ι) (n : Fin 2 → ℤ) (f : Plane → ℂ) :
    coef (fun y => w j (WithLp.toLp 2 y)) (fun y => m (WithLp.toLp 2 y)) (WithLp.ofLp (c j)) s n
        (fun y => f (WithLp.toLp 2 y)) =
      planeCoef w m c s j n f := by
  simp only [coef, planeCoef, atom_eq_planeAtom w m c hs]
  exact integral_toLp (fun v => conj (planeAtom w m c s j n v) * f v)

/-- The support condition in the box coordinates. -/
theorem mem_box_of_abs_lt {s : ℝ} (hs : 0 < s) {c v : Plane}
    (h : ∀ i, |v i - c i| < s / 2) :
    s⁻¹ • (WithLp.ofLp v - WithLp.ofLp c) ∈ box (fun _ : Fin 2 => (-1 / 2 : ℝ)) := by
  intro i
  have hi := h i
  rw [abs_lt] at hi
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  constructor
  · rw [show (-1 / 2 : ℝ) = s⁻¹ * (-(s / 2)) by field_simp]
    exact mul_lt_mul_of_pos_left (by linarith [hi.1]) (inv_pos.mpr hs)
  · rw [show (-1 / 2 : ℝ) + 1 = s⁻¹ * (s / 2) by field_simp; ring]
    exact (mul_lt_mul_of_pos_left (by linarith [hi.2]) (inv_pos.mpr hs)).le

variable {ι : Type*} [Countable ι]

/-- **Parseval for pairings of a local Fourier frame on the plane.** -/
theorem hasSum_planeFrame {w : ι → Plane → ℂ} {m : Plane → ℂ} {c : ι → Plane} {s : ℝ}
    (hw : ∀ j, Measurable (w j)) (hm : Measurable m) (hm1 : ∀ v, ‖m v‖ = 1)
    (hpart : ∀ v, HasSum (fun j => ‖w j v‖ ^ 2) 1) (hs : 0 < s)
    (hsupp : ∀ j v, w j v ≠ 0 → ∀ i, |v i - c j i| < s / 2) {f g : Plane → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    HasSum (fun p : ι × (Fin 2 → ℤ) =>
        conj (planeCoef w m c s p.1 p.2 g) * planeCoef w m c s p.1 p.2 f)
      (∫ v, conj (g v) * f v) := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  have h := hasSum_frame (ι := ι) (d := Fin 2)
    (χ := fun j y => w j (WithLp.toLp 2 y)) (c := fun j => WithLp.ofLp (c j))
    (m := fun y => m (WithLp.toLp 2 y)) (fun j => (hw j).comp hmeas) (hm.comp hmeas)
    (fun y => hm1 _) (fun y => hpart _) (a := fun _ => (-1 / 2 : ℝ)) hs
    (fun j y hy => by
      have := mem_box_of_abs_lt hs (hsupp j _ hy)
      simpa using this)
    (memLp_toLp hf) (memLp_toLp hg)
  simp only [coef_eq_planeCoef w m c hs] at h
  rwa [integral_toLp (fun v => conj (g v) * f v)] at h

/-- **Parseval for the norms of a local Fourier frame on the plane.** -/
theorem hasSum_planeFrame_sq {w : ι → Plane → ℂ} {m : Plane → ℂ} {c : ι → Plane} {s : ℝ}
    (hw : ∀ j, Measurable (w j)) (hm : Measurable m) (hm1 : ∀ v, ‖m v‖ = 1)
    (hpart : ∀ v, HasSum (fun j => ‖w j v‖ ^ 2) 1) (hs : 0 < s)
    (hsupp : ∀ j v, w j v ≠ 0 → ∀ i, |v i - c j i| < s / 2) {f : Plane → ℂ}
    (hf : MemLp f 2 volume) :
    HasSum (fun p : ι × (Fin 2 → ℤ) => ‖planeCoef w m c s p.1 p.2 f‖ ^ 2) (∫ v, ‖f v‖ ^ 2) := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable
  have h := hasSum_frame_sq (ι := ι) (d := Fin 2)
    (χ := fun j y => w j (WithLp.toLp 2 y)) (c := fun j => WithLp.ofLp (c j))
    (m := fun y => m (WithLp.toLp 2 y)) (fun j => (hw j).comp hmeas) (hm.comp hmeas)
    (fun y => hm1 _) (fun y => hpart _) (a := fun _ => (-1 / 2 : ℝ)) hs
    (fun j y hy => by
      have := mem_box_of_abs_lt hs (hsupp j _ hy)
      simpa using this)
    (memLp_toLp hf)
  simp only [coef_eq_planeCoef w m c hs] at h
  rwa [integral_toLp_real (fun v => ‖f v‖ ^ 2)] at h

end Submission.Obl.br3_reference_phase_root_fourier_frame.PlaneFrame
