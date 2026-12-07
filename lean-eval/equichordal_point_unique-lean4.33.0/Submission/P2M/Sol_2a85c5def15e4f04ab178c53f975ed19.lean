import Submission.P2M.Context_bd358ab76fbc4908b8d22b496f57282c
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_iterate_stage_formula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
                                                                                    
                                            
                                        

open Geometry.Equichordal Metric Set Topology Filter

theorem _root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    let a := (⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
      ⟨0, by simpa using D.r_pos⟩⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)
    T.shift a = a ∧
      (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
        ∀ U ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, MapsTo (T.shift^[n]) K U) ∧
      (∀ x, Tendsto (fun n : ℕ => T.shift^[n] x) atTop (𝓝 a)) ∧
      ∀ n : ℕ, 0 < n → ∀ x, T.shift^[n] x = x ↔ x = a := by
  classical
  dsimp only
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let : T2Space X := T.hausdorff
  let B := ball (0 : ℂ) D.r
  let z₀ : B := ⟨0, by simpa [B] using D.r_pos⟩
  let j : B → X := fun z => ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D) z⟩⟧
  let a : X := j z₀
  obtain ⟨hj, hbase, hiter, hscale⟩ := rawBoundaryTrajectory_iterate_stage_formula cfg D T
  have hs₀ : boundaryHistoryScale D z₀ = z₀ := by
    apply Subtype.ext
    change (D.B.μ : ℂ) * 0 = 0
    exact mul_zero _
  have hfixed : T.shift a = a := (hbase z₀).trans (congrArg j hs₀)
  have huniform : ∀ K : Set X, IsCompact K →
      ∀ U ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, MapsTo (T.shift^[n]) K U := by
    intro K hK U hU
    obtain ⟨E, hE⟩ := T.compact_exhaustion
    obtain ⟨i, hKi⟩ := E.exists_superset_of_isCompact hK
    obtain ⟨n, L, _, hL⟩ := hE i
    have hneigh : j ⁻¹' U ∈ 𝓝 z₀ := hj.continuous.continuousAt hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hneigh
    have hpow : Tendsto (fun k : ℕ => D.B.μ^k * D.r) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.B.μ_mem.1.le
        D.B.μ_mem.2).mul_const D.r
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 ε hε)
    refine eventually_atTop.mpr ⟨n + N, ?_⟩
    intro m hm x hx
    obtain ⟨y, _, rfl⟩ := show x ∈
        (fun y : BoundaryAnchoredHistory D n => (⟦⟨n, y⟩⟧ : X)) '' L by
      rw [hL]
      exact hKi hx
    have hm' : m = n + (m - n) := by omega
    rw [hm', hiter]
    apply hεU
    change dist ((boundaryHistoryScale D)^[m - n] (anchoredHistoryParameter y)) z₀ < ε
    rw [Subtype.dist_eq]
    change dist (((boundaryHistoryScale D)^[m - n] (anchoredHistoryParameter y)).val)
      (0 : ℂ) < ε
    rw [dist_zero_right, hscale, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1]
    have hy : ‖(anchoredHistoryParameter y).val‖ < D.r := by
      simpa only [mem_ball, dist_zero_right] using (anchoredHistoryParameter y).property
    exact (mul_le_mul_of_nonneg_left hy.le
      (pow_nonneg D.B.μ_mem.1.le _)).trans_lt (hN _ (by omega))
  have hlim (x : X) : Tendsto (fun n : ℕ => T.shift^[n] x) atTop (𝓝 a) := by
    apply tendsto_def.mpr
    intro U hU
    exact (huniform {x} isCompact_singleton U hU).mono fun n hn => hn (mem_singleton x)
  refine ⟨hfixed, huniform, hlim, ?_⟩
  intro n hn x
  constructor
  · intro hx
    by_contra hxa
    have hU : ({x}ᶜ : Set X) ∈ 𝓝 a :=
      isClosed_singleton.isOpen_compl.mem_nhds (fun h => hxa h.symm)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (huniform {x} isCompact_singleton _ hU)
    have hperiod : Function.IsPeriodicPt T.shift n x := hx
    have heq : T.shift^[n * N] x = x := hperiod.mul_const N
    have hxU := hN (n * N) (by nlinarith) (mem_singleton x)
    exact hxU heq
  · rintro rfl
    exact (show Function.IsFixedPt T.shift a from hfixed).iterate n

