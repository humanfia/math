import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.Basic
import Submission.Seed.Quadrisecant.StandardCircle
import Submission.Seed.Quadrisecant.ChordArc
import Submission.Seed.Quadrisecant.TrigApprox

/-!
# Child A: a C¹ isotopy through regular periodic embeddings gives `IsUnknotted` (A2 + A3)

* `exists_analytic_approx` (A2, vector form): for a family `H` as in child A and `η > 0` there is a
  jointly analytic `P`, `2π`-periodic in `t`, with `‖∂ₜP - ∂ₜH‖ ≤ η` on `ℝ × [0,1]`.
* `isUnknotted_of_c1_isotopy` (A, with exactly the frozen type of the split child
  `qsec_isUnknotted_of_c1_isotopy`): the endpoint correction
  `R t s = P t s + (1 - s) • (r t - P t 0) + s • (standardCircle t - P t 1)` is analytic on `ℝ²`,
  has the exact endpoints, and each slice `s ∈ [0,1]` is `ε`-close in derivative to `H (·, s)`,
  hence a smooth knot by C¹ stability (`exists_stability`).
-/

open LeanEval.KnotTheory.Quadrisecant
open scoped ContDiff

namespace Submission.Seed.Quadrisecant

/-- Clamp to `[0,1]`. -/
noncomputable def clamp01 (s : ℝ) : ℝ := max 0 (min s 1)

theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp01 s = s := by
  unfold clamp01; rw [min_eq_left hs.2, max_eq_right hs.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Components of a Euclidean vector bounded by `η / 2` give norm at most `η`. -/
theorem norm_le_of_forall_abs_le {x : Space} {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, |x i| ≤ η / 2) :
    ‖x‖ ≤ η := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ η ^ 2 := by
    have : ∀ i, ‖x i‖ ^ 2 ≤ (η / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (η / 2) ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = 3 * (η / 2) ^ 2 := by simp
      _ ≤ η ^ 2 := by nlinarith
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hsum
    _ = η := Real.sqrt_sq hη

/-- **A2 (vector form).** -/
theorem exists_analytic_approx (H : ℝ → ℝ → Space)
    (hd : ∀ s : ℝ, Differentiable ℝ (fun t => H t s))
    (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1))
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => H t s) period ∧
      Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ P : ℝ → ℝ → Space, ContDiff ℝ ω (fun p : ℝ × ℝ => P p.1 p.2) ∧
      (∀ s, Function.Periodic (fun t => P t s) period) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t,
        ‖deriv (fun t => P t s) t - deriv (fun t => H t s) t‖ ≤ η := by
  -- components of `∂ₜH (t, clamp s)`
  let G : Fin 3 → ℝ → ℝ → ℝ := fun i t s => deriv (fun t => H t (clamp01 s)) t i
  have hGc : ∀ i, Continuous (fun p : ℝ × ℝ => G i p.1 p.2) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hdH.comp (continuous_fst.prodMk (continuous_clamp01.comp continuous_snd)))
  have hGp : ∀ i s, Function.Periodic (fun t => G i t s) period := fun i s t => by
    have := deriv_periodic_of_periodic (hs (clamp01 s) (clamp01_mem s)).1 t
    simp only [G]
    rw [this]
  have hGm : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..period, G i t s = 0 := by
    intro i s hs'
    simp only [G, clamp01_of_mem hs']
    have hder : ∀ t, HasDerivAt (fun t => H t s i) (deriv (fun t => H t s) t i) t := fun t =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ((hd s) t).hasDerivAt
    have hcont : Continuous fun t => deriv (fun t => H t s) t i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hdH.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hcont.intervalIntegrable _ _)]
    have := (hs s hs').1 0
    simp only [zero_add] at this
    rw [this, sub_self]
  have hex : ∀ i, ∃ F : ℝ → ℝ → ℝ, ContDiff ℝ ω (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ s, Function.Periodic (fun t => F t s) period) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t, |deriv (fun t => F t s) t - G i t s| ≤ η / 2 :=
    fun i => exists_analytic_periodic_deriv_near (G i) (hGc i) (hGp i) (hGm i) (by positivity)
  choose F hF hFp hFd using hex
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨fun t s => e (fun i => F i t s), ?_, ?_, ?_⟩
  · exact e.contDiff.comp (contDiff_pi.2 fun i => hF i)
  · intro s t
    simp only
    congr 1
    funext i
    exact hFp i s t
  · intro s hs' t
    have hFdiff : ∀ i, Differentiable ℝ (fun t => F i t s) := fun i =>
      ((hF i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    have hPd : HasDerivAt (fun t => e (fun i => F i t s))
        (e (fun i => deriv (fun t => F i t s) t)) t :=
      e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i => (hFdiff i t).hasDerivAt)
    rw [hPd.deriv]
    apply norm_le_of_forall_abs_le hη.le
    intro i
    have := hFd i s hs' t
    simp only [G, clamp01_of_mem hs'] at this
    simpa [e] using this


/-- **Child A** (`qsec_isUnknotted_of_c1_isotopy`, same statement): a C¹ isotopy (C¹ in `t` with
jointly continuous `∂ₜ`) through regular `2π`-periodic embeddings from `r` to `standardCircle`
gives `IsUnknotted r`. -/
theorem isUnknotted_of_c1_isotopy (r : ℝ → Space) (hr : IsSmoothKnot r)
    (H : ℝ → ℝ → Space)
    (_hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2))
    (hd : ∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s))
    (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1))
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => H t s) period ∧
      Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0)
    (h0 : ∀ t : ℝ, H t 0 = r t)
    (h1 : ∀ t : ℝ, H t 1 = standardCircle t) :
    IsUnknotted r := by
  obtain ⟨ε, hε, hstab⟩ := exists_stability hd hdH hs
  obtain ⟨P, hPω, hPper, hPd⟩ := exists_analytic_approx H hd hdH hs (η := ε / 2) (by positivity)
  have hPdiff : ∀ s, Differentiable ℝ (fun t => P t s) := fun s =>
    (hPω.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  let R : ℝ → ℝ → Space := fun t s =>
    P t s + (1 - s) • (r t - P t 0) + s • (standardCircle t - P t 1)
  have hRω : ContDiff ℝ ω (fun p : ℝ × ℝ => R p.1 p.2) := by
    have hP0 : ContDiff ℝ ω (fun p : ℝ × ℝ => P p.1 0) :=
      hPω.comp (contDiff_fst.prodMk contDiff_const)
    have hP1 : ContDiff ℝ ω (fun p : ℝ × ℝ => P p.1 1) :=
      hPω.comp (contDiff_fst.prodMk contDiff_const)
    have hr' : ContDiff ℝ ω (fun p : ℝ × ℝ => r p.1) := hr.smooth.comp contDiff_fst
    have hc' : ContDiff ℝ ω (fun p : ℝ × ℝ => standardCircle p.1) :=
      contDiff_standardCircle.comp contDiff_fst
    exact (hPω.add ((contDiff_const.sub contDiff_snd).smul (hr'.sub hP0))).add
      (contDiff_snd.smul (hc'.sub hP1))
  -- `H (·, 0) = r`, `H (·, 1) = standardCircle`
  have hH0 : (fun t => H t 0) = r := funext h0
  have hH1 : (fun t => H t 1) = standardCircle := funext h1
  refine ⟨R, hRω, fun t => by simp [R], fun t => by simp [R], fun s hs' => ?_⟩
  have hper : Function.Periodic (fun t => R t s) period := by
    intro t
    have e1 := hPper s t
    have e2 := hPper 0 t
    have e3 := hPper 1 t
    simp only at e1 e2 e3
    simp only [R]
    rw [e1, e2, e3, hr.periodic t, standardCircle_periodic t]
  have hRd : ∀ t, HasDerivAt (fun t => R t s)
      (deriv (fun t => P t s) t + (1 - s) • (deriv r t - deriv (fun t => P t 0) t) +
        s • (deriv standardCircle t - deriv (fun t => P t 1) t)) t := by
    intro t
    exact (((hPdiff s) t).hasDerivAt.add
      ((((Knot.differentiable hr) t).hasDerivAt.sub ((hPdiff 0) t).hasDerivAt).const_smul
        (1 - s))).add
      (((hasDerivAt_standardCircle t).sub ((hPdiff 1) t).hasDerivAt).const_smul s |>.congr_deriv
        (by rw [deriv_standardCircle]))
  have hRdiff : Differentiable ℝ (fun t => R t s) := fun t => (hRd t).differentiableAt
  have hclose : ∀ t, ‖deriv (fun t => R t s) t - deriv (fun t => H t s) t‖ ≤ ε := by
    intro t
    rw [(hRd t).deriv]
    have ha := hPd s hs' t
    have hb := hPd 0 ⟨le_rfl, zero_le_one⟩ t
    have hc := hPd 1 ⟨zero_le_one, le_rfl⟩ t
    rw [hH0] at hb
    rw [hH1] at hc
    have hs0 : 0 ≤ 1 - s := by linarith [hs'.2]
    have hs1 : 0 ≤ s := hs'.1
    have key : deriv (fun t => P t s) t + (1 - s) • (deriv r t - deriv (fun t => P t 0) t) +
        s • (deriv standardCircle t - deriv (fun t => P t 1) t) - deriv (fun t => H t s) t =
        (deriv (fun t => P t s) t - deriv (fun t => H t s) t) -
          (1 - s) • (deriv (fun t => P t 0) t - deriv r t) -
          s • (deriv (fun t => P t 1) t - deriv standardCircle t) := by
      simp only [smul_sub]; abel
    rw [key]
    calc ‖(deriv (fun t => P t s) t - deriv (fun t => H t s) t) -
          (1 - s) • (deriv (fun t => P t 0) t - deriv r t) -
          s • (deriv (fun t => P t 1) t - deriv standardCircle t)‖
        ≤ ‖deriv (fun t => P t s) t - deriv (fun t => H t s) t‖ +
          ‖(1 - s) • (deriv (fun t => P t 0) t - deriv r t)‖ +
          ‖s • (deriv (fun t => P t 1) t - deriv standardCircle t)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = ‖deriv (fun t => P t s) t - deriv (fun t => H t s) t‖ +
          (1 - s) * ‖deriv (fun t => P t 0) t - deriv r t‖ +
          s * ‖deriv (fun t => P t 1) t - deriv standardCircle t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs1]
      _ ≤ ε / 2 + (1 - s) * (ε / 2) + s * (ε / 2) := by
        gcongr
      _ = ε := by ring
  obtain ⟨hinj, hreg⟩ := hstab s hs' (fun t => R t s) hper hRdiff hclose
  have hsm : ContDiff ℝ ⊤ (fun t => R t s) := by
    have := hRω.comp (contDiff_id.prodMk (contDiff_const (c := s)))
    exact this
  exact ⟨hsm, hper, hinj, hreg⟩

end Submission.Seed.Quadrisecant
