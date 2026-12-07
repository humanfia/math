import Mathlib
import ChallengeDeps

/-!
# Nonnegative sectional curvature from PIC2

Extend each orthonormal pair to a four-frame and use the PIC2 inequality
with both parameters zero.
-/

namespace Submission.Obl.SphereFlow__PIC2__pic2_sectional_nonneg

/-- Extend an orthonormal pair to a four-frame with the pair in slots zero and two. -/
theorem exists_orthonormal_frame (n : ℕ) (hn : 4 ≤ n) (u v : Fin n → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1)
    (huv : ∑ i, u i * v i = 0) :
    ∃ e : Fin 4 → Fin n → ℝ,
      (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) ∧
      e 0 = u ∧ e 2 = v := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  let f : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i => if i = i0 then WithLp.toLp 2 u else WithLp.toLp 2 v
  let s : Set (Fin n) := {i0, i2}
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = i0 ∨ a = i2 := by simpa [s] using ha
    have hb' : b = i0 ∨ b = i2 := by simpa [s] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      simp only [Set.domRestrict, f, ite_true, ite_false, h02, h02.symm,
        PiLp.inner_apply, Real.inner_apply,
        Subtype.mk.injEq, hu, hv, huv, mul_comm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
  let e : Fin 4 → Fin n → ℝ := fun a i => b (Fin.castLE hn a) i
  refine ⟨e, ?_, ?_, ?_⟩
  · intro a c
    simpa [e, PiLp.inner_apply, mul_comm] using b.inner_eq_ite (Fin.castLE hn a) (Fin.castLE hn c)
  · have h := hb i0 (by simp [s])
    have he : Fin.castLE hn (0 : Fin 4) = i0 := rfl
    funext i
    simpa [e, he, f] using congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) h
  · have h := hb i2 (by simp [s])
    have he : Fin.castLE hn (2 : Fin 4) = i2 := rfl
    funext i
    simpa [e, he, f, h02.symm] using congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) h

end Submission.Obl.SphereFlow__PIC2__pic2_sectional_nonneg

theorem Submission.SphereFlow.PIC2.pic2_sectional_nonneg : ∀ n : ℕ, 4 ≤ n → ∀ S : Fin n → Fin n → Fin n → Fin n → ℝ, (∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * (e 0) i * (e 2) j * (e 0) k * (e 2) l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * (e 0) i * (e 3) j * (e 0) k * (e 3) l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * (e 1) i * (e 2) j * (e 1) k * (e 2) l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * (e 1) i * (e 3) j * (e 1) k * (e 3) l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) → (∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 → (∑ i, u i * v i) = 0 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l)) := by
  classical
  intro n hn S hpic u v hu hv huv
  obtain ⟨e, he, he0, he2⟩ :=
    Submission.Obl.SphereFlow__PIC2__pic2_sectional_nonneg.exists_orthonormal_frame
      n hn u v hu hv huv
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  simpa [he0, he2] using hpic e he 0 0 hzero hzero
