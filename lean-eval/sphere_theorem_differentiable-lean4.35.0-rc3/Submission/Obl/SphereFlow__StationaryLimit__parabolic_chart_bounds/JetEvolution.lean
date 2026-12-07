import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Charts
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Spatial
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1Tame

/-! Evolution identities for the squares of coordinate derivatives. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- The principal part of a scalar operator in two real coordinates. -/
noncomputable def principalL (a : Fin 2 → Fin 2 → R2 → ℝ) (f : R2 → ℝ) (z : R2) : ℝ :=
  ∑ i, ∑ j, a i j z * pd (eb i) (pd (eb j) f) z

/-- Its gradient bilinear form. -/
noncomputable def principalG (a : Fin 2 → Fin 2 → R2 → ℝ)
    (f g : R2 → ℝ) (z : R2) : ℝ :=
  ∑ i, ∑ j, a i j z * pd (eb i) f z * pd (eb j) g z

/-- Product rule for two possibly distinct coordinate directions. -/
theorem pd_pd_mul {Ω : Set R2} (hΩ : IsOpen Ω) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {z : R2} (hz : z ∈ Ω) (v w : R2) :
    pd v (pd w (fun y => f y * g y)) z =
      f z * pd v (pd w g) z + g z * pd v (pd w f) z +
        pd v f z * pd w g z + pd v g z * pd w f z := by
  have hdf := pd_contDiffOn hΩ hf w
  have hdg := pd_contDiffOn hΩ hg w
  have hf' := (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hg' := (hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hdf' := (hdf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hdg' := (hdg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have he : pd w (fun y => f y * g y) =ᶠ[𝓝 z]
      fun y => f y * pd w g y + g y * pd w f y := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact fieldD_mul (fun _ => w)
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
  change fieldD (fun _ => v) _ z = _
  rw [fieldD_congr he, fieldD_add _ (hf'.fun_mul hdg') (hg'.fun_mul hdf'),
    fieldD_mul _ hf' hdg', fieldD_mul _ hg' hdf']
  dsimp only [fieldD, pd]
  ring

theorem principalL_sq {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω)
    (a : Fin 2 → Fin 2 → R2 → ℝ) :
    principalL a (fun y => f y ^ 2) z =
      2 * f z * principalL a f z + 2 * principalG a f f z := by
  unfold principalL principalG
  simp only [pow_two, pd_pd_mul hΩ hf hf hz]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → R2 → ℝ} {z : R2}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (v : R2) :
    pd v (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, pd v (f i) z := by
  simp only [pd, fderiv_fun_sum hf, sum_apply]

theorem principalL_sum {ι : Type*} (s : Finset ι) {Ω : Set R2} (hΩ : IsOpen Ω)
    {f : ι → R2 → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) Ω)
    {z : R2} (hz : z ∈ Ω) (a : Fin 2 → Fin 2 → R2 → ℝ) :
    principalL a (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, principalL a (f i) z := by
  have he (v : R2) : pd v (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 z]
      fun y => ∑ i ∈ s, pd v (f i) y := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact pd_sum s (fun i hi => ((hf i hi).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) v
  have htwo (v w : R2) : pd v (pd w (fun y => ∑ i ∈ s, f i y)) z =
      ∑ i ∈ s, pd v (pd w (f i)) z := by
    change fieldD (fun _ => v) _ z = _
    rw [fieldD_congr (he w)]
    exact pd_sum s (fun i hi => ((pd_contDiffOn hΩ (hf i hi) w).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)) v
  simp only [principalL, htwo, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ l ∈ s, ∑ j, a i j z * pd (eb i) (pd (eb j) (f l)) z := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem principalL_hs2 {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (n : ℕ)
    (a : Fin 2 → Fin 2 → R2 → ℝ) :
    principalL a (hs2 n f) z =
      ∑ wd : Fin n → Fin 2,
        (2 * dw wd f z * principalL a (dw wd f) z +
          2 * principalG a (dw wd f) (dw wd f) z) := by
  change principalL a (fun y => ∑ wd : Fin n → Fin 2, dw wd f y ^ 2) z = _
  rw [principalL_sum Finset.univ hΩ
    (fun wd _ => by simpa only [Pi.pow_apply] using (dw_contDiffOn hΩ hf wd).pow 2) hz]
  exact Finset.sum_congr rfl fun wd _ => principalL_sq hΩ (dw_contDiffOn hΩ hf wd) hz a

/-- Ellipticity controls the next derivative square sum. -/
theorem principalG_hs2_lower {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (n : ℕ)
    (a : Fin 2 → Fin 2 → R2 → ℝ) {c : ℝ}
    (ha : ∀ v : Fin 2 → ℝ, c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, a i j z * v i * v j) :
    c * hs2 (n + 1) f z ≤
      ∑ wd : Fin n → Fin 2, principalG a (dw wd f) (dw wd f) z := by
  rw [hs2_succ (hf.contDiffAt (hΩ.mem_nhds hz)), Finset.mul_sum]
  exact Finset.sum_le_sum fun wd _ => ha (fun i => pd (eb i) (dw wd f) z)

/-- A word derivative of a jointly smooth family is jointly smooth. -/
theorem contDiffOn_spacetime_dw {S : Set (ℝ × R2)} (hS : IsOpen S)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S)
    {n : ℕ} (wd : Fin n → Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 => dw wd (u p.1) p.2) S := by
  intro p hp
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => R2) ℝ
    (fun i => eb (wd i))).contDiff.contDiffAt).comp p
      (contDiffAt_spatialJet (hu.contDiffAt (hS.mem_nhds hp)) n)).contDiffWithinAt

theorem spacetime_dw_cons {S : Set (ℝ × R2)} (hS : IsOpen S)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S)
    {p : ℝ × R2} (hp : p ∈ S) {n : ℕ} (wd : Fin n → Fin 2) (i : Fin 2) :
    dw (Fin.cons i wd) (u p.1) p.2 =
      fieldD (spatialField (fun _ : R2 => eb i))
        (fun q : ℝ × R2 => dw wd (u q.1) q.2) p := by
  have hpair : ContDiffAt ℝ ∞ (fun z : R2 => (p.1, z)) p.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hslice : ContDiffAt ℝ ∞ (u p.1) p.2 := by
    have h := (hu.contDiffAt (hS.mem_nhds hp)).comp p.2 hpair
    exact h
  rw [dw_cons hslice]
  exact (fieldD_spatial_eq_fderiv (A := fun _ : R2 => eb i)
    ((contDiffOn_spacetime_dw hS hu wd).contDiffAt
      (hS.mem_nhds hp) |>.differentiableAt (by simp))).symm

/-- Time differentiation commutes with every fixed coordinate word. -/
theorem deriv_spacetime_dw {S : Set (ℝ × R2)} (hS : IsOpen S)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S)
    {n : ℕ} (wd : Fin n → Fin 2) {p : ℝ × R2} (hp : p ∈ S) :
    deriv (fun t => dw wd (u t) p.2) p.1 =
      dw wd (fun z => deriv (fun t => u t z) p.1) p.2 := by
  induction n generalizing p with
  | zero => simp only [dw_zero]
  | succ n ih =>
    let G : ℝ × R2 → ℝ := fun q => dw (Fin.tail wd) (u q.1) q.2
    let ut : ℝ → R2 → ℝ := fun t z => deriv (fun s => u s z) t
    have hG : ContDiffOn ℝ ∞ G S := contDiffOn_spacetime_dw hS hu _
    have hut : ContDiffOn ℝ ∞ (fun q : ℝ × R2 => ut q.1 q.2) S :=
      fun q hq => (contDiffAt_timeDeriv (hu.contDiffAt (hS.mem_nhds hq))).contDiffWithinAt
    have hc : (fun q : ℝ × R2 => dw wd (u q.1) q.2) =ᶠ[𝓝 p]
        fieldD (spatialField (fun _ : R2 => eb (wd 0))) G := by
      filter_upwards [hS.mem_nhds hp] with q hq
      have := spacetime_dw_cons hS hu hq (Fin.tail wd) (wd 0)
      simpa only [Fin.cons_self_tail] using this
    have ht : fieldD timeField G =ᶠ[𝓝 p]
        fun q : ℝ × R2 => dw (Fin.tail wd) (ut q.1) q.2 := by
      filter_upwards [hS.mem_nhds hp] with q hq
      rw [fieldD_time_eq_deriv ((hG.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp))]
      exact ih (Fin.tail wd) hq
    rw [← fieldD_time_eq_deriv
      ((contDiffOn_spacetime_dw hS hu wd).contDiffAt
        (hS.mem_nhds hp) |>.differentiableAt (by simp)),
      fieldD_congr hc, fieldD_time_spatial_comm (differentiableAt_const _)
        (hG.contDiffAt (hS.mem_nhds hp)), fieldD_congr ht]
    have h := spacetime_dw_cons hS hut hp (Fin.tail wd) (wd 0)
    simpa only [Fin.cons_self_tail] using h.symm

/-- The time derivative of the squared jet is the sum of the differentiated
word components. -/
theorem hasDerivAt_hs2 {S : Set (ℝ × R2)} (hS : IsOpen S)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) S)
    {p : ℝ × R2} (hp : p ∈ S) (n : ℕ) :
    HasDerivAt (fun t => hs2 n (u t) p.2)
      (∑ wd : Fin n → Fin 2, 2 * dw wd (u p.1) p.2 *
        dw wd (fun z => deriv (fun t => u t z) p.1) p.2) p.1 := by
  have hd (wd : Fin n → Fin 2) : HasDerivAt (fun t => dw wd (u t) p.2)
      (dw wd (fun z => deriv (fun t => u t z) p.1) p.2) p.1 := by
    rw [← deriv_spacetime_dw hS hu wd hp]
    exact (((contDiffOn_spacetime_dw hS hu wd).contDiffAt (hS.mem_nhds hp)).differentiableAt
      (by simp) |>.comp p.1 ((differentiableAt_id).prodMk (differentiableAt_const p.2))).hasDerivAt
  have hsq (wd : Fin n → Fin 2) := (hd wd).pow 2
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun wd _ => hsq wd) using 1 <;>
    simp [hs2, dw, Pi.pow_apply]

/-- Exact jet-square evolution with the top-order diffusion separated out. -/
theorem hs2_evolution {J : Set ℝ} {Ω : Set R2} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {u : ℝ → R2 → ℝ} (hu : ContDiffOn ℝ ∞ (fun p : ℝ × R2 => u p.1 p.2) (J ×ˢ Ω))
    {t : ℝ} (ht : t ∈ J) {z : R2} (hz : z ∈ Ω) (n : ℕ)
    (a : Fin 2 → Fin 2 → R2 → ℝ) (e : ℝ) :
    deriv (fun s => hs2 n (u s) z) t - e * principalL a (hs2 n (u t)) z =
      2 * ∑ wd : Fin n → Fin 2,
        dw wd (u t) z * (dw wd (fun y => deriv (fun s => u s y) t) z -
          e * principalL a (dw wd (u t)) z) -
      2 * e * ∑ wd : Fin n → Fin 2, principalG a (dw wd (u t)) (dw wd (u t)) z := by
  have hs : ContDiffOn ℝ ∞ (u t) Ω := by
    have h := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => show (t, y) ∈ J ×ˢ Ω from ⟨ht, hy⟩)
    exact h
  rw [(hasDerivAt_hs2 (hJ.prod hΩ) hu (p := (t, z)) ⟨ht, hz⟩ n).deriv,
    principalL_hs2 hΩ hs hz]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun wd _ => by ring

/-- Smoothness of the scalar squared-jet norm. -/
theorem contDiffOn_hs2 {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) : ContDiffOn ℝ ∞ (hs2 n f) Ω := by
  exact ContDiffOn.sum fun wd _ => (dw_contDiffOn hΩ hf wd).pow 2

theorem pd_hs2 {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (n : ℕ) (v : R2) :
    pd v (hs2 n f) z = ∑ wd : Fin n → Fin 2, 2 * dw wd f z * pd v (dw wd f) z := by
  change pd v (fun y => ∑ wd : Fin n → Fin 2, dw wd f y ^ 2) z = _
  rw [pd_sum Finset.univ (f := fun wd y => dw wd f y ^ 2) (fun wd _ => by
    exact ((dw_contDiffOn hΩ hf wd).contDiffAt (hΩ.mem_nhds hz) |>.differentiableAt (by simp)).pow 2) v]
  exact Finset.sum_congr rfl fun wd _ => fieldD_sq (fun _ => v)
    ((dw_contDiffOn hΩ hf wd).contDiffAt (hΩ.mem_nhds hz) |>.differentiableAt (by simp))

/-- The gradient of a squared jet satisfies the standard Cauchy--Schwarz
bound by two successive jet-square sums. -/
theorem gradient_hs2_sq_le {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (n : ℕ) :
    (∑ i : Fin 2, pd (eb i) (hs2 n f) z ^ 2) ≤
      4 * hs2 n f z * hs2 (n + 1) f z := by
  have hi (i : Fin 2) : pd (eb i) (hs2 n f) z ^ 2 ≤
      4 * hs2 n f z * ∑ wd : Fin n → Fin 2, pd (eb i) (dw wd f) z ^ 2 := by
    rw [pd_hs2 hΩ hf hz]
    have he : (∑ wd : Fin n → Fin 2, 2 * dw wd f z * pd (eb i) (dw wd f) z) =
        2 * ∑ wd : Fin n → Fin 2, dw wd f z * pd (eb i) (dw wd f) z := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [he, mul_pow]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun wd : Fin n → Fin 2 => dw wd f z)
      (fun wd : Fin n → Fin 2 => pd (eb i) (dw wd f) z)
    change (∑ wd, dw wd f z * pd (eb i) (dw wd f) z) ^ 2 ≤
      hs2 n f z * ∑ wd, pd (eb i) (dw wd f) z ^ 2 at h
    nlinarith
  calc
    _ ≤ ∑ i : Fin 2, 4 * hs2 n f z * ∑ wd : Fin n → Fin 2, pd (eb i) (dw wd f) z ^ 2 :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, hs2_succ (hf.contDiffAt (hΩ.mem_nhds hz))]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
