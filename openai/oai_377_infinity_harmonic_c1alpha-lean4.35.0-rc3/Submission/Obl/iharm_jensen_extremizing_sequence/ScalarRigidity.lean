import Submission.Obl.iharm_jensen_extremizing_sequence.Midpoint
import Submission.Lib.IHarmQuadratic

open Filter Set
open scoped Topology

namespace Submission.Obl.iharm_jensen_extremizing_sequence

lemma midpoint_le_of_quadratic_upper_ordered (f : ℝ → ℝ) (hc : Continuous f)
    (hupper : ∀ (A B D z : ℝ), A * z ^ 2 + B * z + D = f z →
      (∀ᶠ s in 𝓝 z, f s ≤ A * s ^ 2 + B * s + D) → 0 ≤ A)
    {a b : ℝ} (hab : a < b) :
    f ((a + b) / 2) ≤ (f a + f b) / 2 := by
  by_contra h
  have hgap : 0 < f ((a + b) / 2) - (f a + f b) / 2 := by linarith
  let m := (a + b) / 2
  let α := (f b - f a) / (b - a)
  let β := f a - α * a
  let δ := (f m - (f a + f b) / 2) / (b - a) ^ 2
  have hδ : 0 < δ := div_pos hgap (sq_pos_of_pos (sub_pos.mpr hab))
  let B := α + δ * (a + b)
  let D := β - δ * a * b
  let Q : ℝ → ℝ := fun s => -δ * s ^ 2 + B * s + D
  have hQ (s : ℝ) : Q s = α * s + β + δ * (s - a) * (b - s) := by
    dsimp [Q, B, D]
    ring
  have hα : α * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have hQa : Q a = f a := by rw [hQ]; dsimp [β]; ring
  have hQb : Q b = f b := by rw [hQ]; dsimp [β]; nlinarith
  have hmid : 0 < f m - Q m := by
    rw [hQ]
    have hline : α * m + β = (f a + f b) / 2 := by dsimp [m, β]; nlinarith [hα]
    rw [hline]
    have hprod : (m - a) * (b - m) = (b - a) ^ 2 / 4 := by dsimp [m]; ring
    have hδprod : δ * (m - a) * (b - m) = (f m - (f a + f b) / 2) / 4 := by
      rw [mul_assoc, hprod]
      dsimp [δ]
      field_simp [sub_ne_zero.mpr hab.ne']
    rw [hδprod]
    linarith
  have hcont : Continuous (fun s => f s - Q s) := by dsimp [Q]; fun_prop
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    hcont.continuousOn
  have hm : m ∈ Icc a b := by dsimp [m]; constructor <;> linarith
  have hpos : 0 < f z - Q z := hmid.trans_le (hmax hm)
  have haz : a < z := lt_of_le_of_ne hz.1 (by
    intro he
    subst z
    rw [hQa, sub_self] at hpos
    exact hpos.ne' rfl)
  have hzb : z < b := lt_of_le_of_ne hz.2 (by
    intro he
    subst z
    rw [hQb, sub_self] at hpos
    exact hpos.ne' rfl)
  have hevent : ∀ᶠ s in 𝓝 z, f s ≤ -δ * s ^ 2 + B * s + (D + (f z - Q z)) := by
    filter_upwards [Ioo_mem_nhds haz hzb] with s hs
    have hh := hmax ⟨hs.1.le, hs.2.le⟩
    dsimp [Q] at hh ⊢
    linarith
  have htouch : -δ * z ^ 2 + B * z + (D + (f z - Q z)) = f z := by dsimp [Q]; ring
  have hcurv := hupper (-δ) B (D + (f z - Q z)) z htouch hevent
  linarith

lemma midpoint_le_of_quadratic_upper (f : ℝ → ℝ) (hc : Continuous f)
    (hupper : ∀ (A B D z : ℝ), A * z ^ 2 + B * z + D = f z →
      (∀ᶠ s in 𝓝 z, f s ≤ A * s ^ 2 + B * s + D) → 0 ≤ A)
    (a b : ℝ) : f ((a + b) / 2) ≤ (f a + f b) / 2 := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact midpoint_le_of_quadratic_upper_ordered f hc hupper h
  · simp
  · simpa [add_comm] using midpoint_le_of_quadratic_upper_ordered f hc hupper h

lemma affine_of_quadratic_tests (f : ℝ → ℝ) (hc : Continuous f)
    (htest : ∀ (A B D z : ℝ), A * z ^ 2 + B * z + D = f z →
      ((∀ᶠ s in 𝓝 z, f s ≤ A * s ^ 2 + B * s + D) → 0 ≤ A) ∧
      ((∀ᶠ s in 𝓝 z, A * s ^ 2 + B * s + D ≤ f s) → A ≤ 0)) :
    ∃ q b : ℝ, ∀ t, f t = q * t + b := by
  have hup := midpoint_le_of_quadratic_upper f hc (fun A B D z he => (htest A B D z he).1)
  have hneg : ∀ a b : ℝ, -f ((a + b) / 2) ≤ (-f a + -f b) / 2 := by
    apply midpoint_le_of_quadratic_upper (fun t => -f t) hc.neg
    intro A B D z he hu
    have he' : -A * z ^ 2 + -B * z + -D = f z := by linarith
    have hl : ∀ᶠ s in 𝓝 z, -A * s ^ 2 + -B * s + -D ≤ f s := by
      filter_upwards [hu] with s hs
      linarith
    have hh := (htest (-A) (-B) (-D) z he').2 hl
    linarith
  have hm (a b : ℝ) : f (midpoint ℝ a b) = (f a + f b) / 2 := by
    have heq : midpoint ℝ a b = (a + b) / 2 := by
      simp [midpoint_eq_smul_add, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact le_antisymm (hup a b) (by linarith [hneg a b])
  obtain ⟨q, b, he⟩ := affine_of_midpoint f hc hm
  exact ⟨q, b, fun t => by simpa [real_inner_comm, mul_comm] using he t⟩

end Submission.Obl.iharm_jensen_extremizing_sequence
