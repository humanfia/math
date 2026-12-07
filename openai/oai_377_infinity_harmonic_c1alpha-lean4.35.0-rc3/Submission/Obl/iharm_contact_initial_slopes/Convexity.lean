import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

private lemma deriv_quadratic (A B C t : ℝ) :
    deriv (fun s : ℝ => A + B * s + C * s ^ 2) t = B + 2 * C * t := by
  have hd := ((hasDerivAt_const t A).add ((hasDerivAt_id t).const_mul B)).add
    (((hasDerivAt_id t).pow 2).const_mul C)
  have hd' : HasDerivAt (fun s : ℝ => A + B * s + C * s ^ 2)
      (0 + B * 1 + C * (2 * t ^ (2 - 1) * 1)) t := hd
  convert hd'.deriv using 1 <;> ring

private lemma deriv2_quadratic (A B C t : ℝ) :
    deriv (deriv (fun s : ℝ => A + B * s + C * s ^ 2)) t = 2 * C := by
  have heq : deriv (fun s : ℝ => A + B * s + C * s ^ 2) =
      fun s => B + 2 * C * s := funext (deriv_quadratic A B C)
  rw [heq]
  simpa only [zero_add, mul_one, Pi.add_def, id_eq] using
    ((hasDerivAt_const t B).add ((hasDerivAt_id t).const_mul (2 * C))).deriv

/-- The one dimensional viscosity criterion for convexity, proved by comparison with
a strictly concave quadratic above a chord. -/
theorem convexOn_of_upper_tests {g : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hg : ContinuousOn g I)
    (hsub : ∀ t ∈ interior I, ∀ ψ : ℝ → ℝ,
      ContDiffAt ℝ 2 ψ t → ψ t = g t → (∀ᶠ s in 𝓝 t, g s ≤ ψ s) →
      0 ≤ deriv (deriv ψ) t) : ConvexOn ℝ I g := by
  apply LinearOrder.convexOn_of_lt hI
  intro a ha b hb hab α β hα hβ hαβ
  simp only [smul_eq_mul]
  let u := α * a + β * b
  have hau : a < u := by
    dsimp [u]
    linear_combination β * hab - a * hαβ
  have hub : u < b := by
    dsimp [u]
    linear_combination α * hab + b * hαβ
  let L : ℝ → ℝ := fun s => g a + (g b - g a) / (b - a) * (s - a)
  have hLa : L a = g a := by simp [L]
  have hLb : L b = g b := by dsimp [L]; field_simp; ring
  have hLu : L u = α * g a + β * g b := by
    dsimp [L, u]
    field_simp [(sub_pos.mpr hab).ne']
    linear_combination (g b * a - g a * b) * hαβ
  by_contra! hgap
  have hgap' : 0 < g u - L u := by rw [hLu]; linarith
  let ε : ℝ := (g u - L u) / (2 * (u - a) * (b - u))
  have hε : 0 < ε := div_pos hgap' (by positivity)
  let Q : ℝ → ℝ := fun s => L s + ε * (s - a) * (b - s)
  have hQ : Continuous Q := by dsimp [Q, L]; fun_prop
  have hIa : Icc a b ⊆ I := hI.ordConnected.out ha hb
  have hcont : ContinuousOn (fun s => g s - Q s) (Icc a b) :=
    (hg.mono hIa).sub hQ.continuousOn
  obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont
  have hupos : 0 < g u - Q u := by
    dsimp [Q]
    have heq : ε * (u - a) * (b - u) = (g u - L u) / 2 := by
      dsimp [ε]
      field_simp [(sub_pos.mpr hau).ne', (sub_pos.mpr hub).ne']
      <;> ring
    rw [heq]
    linarith
  have hcpos : 0 < g c - Q c := lt_of_lt_of_le hupos (hcmax ⟨hau.le, hub.le⟩)
  have hca : a < c := by
    by_contra! h
    have hceq : c = a := le_antisymm h hc.1
    subst c
    simpa [Q, hLa] using hcpos
  have hcb : c < b := by
    by_contra! h
    have hceq : c = b := le_antisymm hc.2 h
    subst c
    simpa [Q, hLb] using hcpos
  have hci : c ∈ interior I := by
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (Icc_mem_nhds hca hcb) hIa)
  let ψ : ℝ → ℝ := fun s => Q s + (g c - Q c)
  have hψ : ContDiffAt ℝ 2 ψ c := by dsimp [ψ, Q, L]; fun_prop
  have htouch : ψ c = g c := by dsimp [ψ]; ring
  have hupper : ∀ᶠ s in 𝓝 c, g s ≤ ψ s := by
    filter_upwards [Icc_mem_nhds hca hcb] with s hs
    have hm : g s - Q s ≤ g c - Q c := hcmax hs
    dsimp [ψ]
    linarith
  have hnonneg := hsub c hci ψ hψ htouch hupper
  have hpoly : ψ = fun s =>
      (g a - (g b - g a) / (b - a) * a - ε * a * b + (g c - Q c)) +
      ((g b - g a) / (b - a) + ε * (a + b)) * s + (-ε) * s ^ 2 := by
    funext s
    dsimp [ψ, Q, L]
    ring
  rw [hpoly, deriv2_quadratic] at hnonneg
  linarith

end Submission.Obl.iharm_contact_initial_slopes
