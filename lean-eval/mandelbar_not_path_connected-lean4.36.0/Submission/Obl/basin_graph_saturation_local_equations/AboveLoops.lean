import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.UpperEnd
import Submission.Obl.basin_graph_saturation_local_equations.Loops
import Submission.Obl.basin_graph_saturation_local_equations.Landing

/-!
# A Julia point of the repelling cylinder above all access loops

The upper end of the cylinder is not escaping (`UpperEnd.lean`), so far up there is a point of the
filled Julia set. Going down vertically from it to a ray, the last point of the interior of the
filled Julia set is followed by a Julia point `y`. The vertical half-line above `y` meets no loop
(its points are not escaping, or lie above all loops), so every loop winds once around `y`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)
open Submission.Obl.periodic_escaping_access_fundamental_loop (Outgoing)
open scoped unitInterval

variable {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

/-- `exp (2πi ζ)`, the projection of the half-plane to the cylinder `ℂ*`. -/
noncomputable def cyl (ζ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ζ)

lemma norm_cyl (ζ : ℂ) : ‖cyl ζ‖ = Real.exp (-(2 * Real.pi * ζ.im)) := by
  rw [cyl, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

lemma continuous_cyl : Continuous cyl := by unfold cyl; fun_prop

/-- **A Julia point above all loops.** -/
theorem exists_julia_above_loops (hb : IsBoettcher c b) (hΨ : Outgoing ((Tantibar c)^[5]) z Ψ R)
    {A : Set ℂ} {Γ : ℂ → C(Circle, ℂ)} {S M' εl : ℝ} (hS : R + 2 ≤ S)
    (hfar : ∀ ξ ∈ A, ∀ (ζ : ℂ) (t : Circle), ζ.re < -S → Γ ξ t = cyl ζ → Escapes c (Ψ ζ))
    (hhigh : ∀ ξ ∈ A, ∀ (ζ : ℂ) (t : Circle), M' < ζ.im → Γ ξ t ≠ cyl ζ)
    (hεl : 0 < εl)
    (hwind0 : ∀ ξ ∈ A, ∀ p : ℂ, ∀ hp : (∀ t, Γ ξ t ≠ p), ‖p‖ < εl → windAbout (Γ ξ) p hp = 1)
    (hray : ∀ x : ℝ, x < -S → ∃ ζ : ℂ, ζ.re = x ∧ ζ.im ≤ M' ∧ Escapes c (Ψ ζ)) :
    ∃ ζ : ℂ, ζ.re < -S ∧ Ψ ζ ∈ frontier (filledJulia c) ∧
      ∃ hnot : (∀ ξ ∈ A, ∀ t, Γ ξ t ≠ cyl ζ),
        ∀ ξ (hξ : ξ ∈ A), windAbout (Γ ξ) (cyl ζ) (hnot ξ hξ) = 1 := by
  set K := filledJulia c with hK
  have hKc : IsClosed K := Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c
  -- a non-escaping point far up
  have hup : ¬ ∀ ζ : ℂ, ζ.re < -S → M' < ζ.im → Escapes c (Ψ ζ) :=
    fun h => not_escaping_upper_strip hb hΨ S M' h
  push Not at hup
  obtain ⟨ζ₁, hζ₁re, hζ₁im, hζ₁K⟩ := hup
  set x := ζ₁.re with hx
  -- the vertical line through `ζ₁`
  set v : ℝ → ℂ := fun τ => (x : ℂ) + (τ : ℂ) * Complex.I with hv
  have hvre : ∀ τ, (v τ).re = x := fun τ => by simp [hv]
  have hvim : ∀ τ, (v τ).im = τ := fun τ => by simp [hv]
  have hv₁ : v ζ₁.im = ζ₁ := by apply Complex.ext <;> simp [hv, hx]
  have hHR : ∀ τ, (v τ) ∈ {w : ℂ | w.re < -R} := fun τ => by
    show (v τ).re < -R
    rw [hvre]; linarith
  have hΨv : Continuous fun τ => Ψ (v τ) := by
    refine hΨ.diff.continuousOn.comp_continuous (by fun_prop) hHR
  -- points above the Julia point we choose are off the loops
  have hoff : ∀ ζ : ℂ, ζ.re < -S → (¬ Escapes c (Ψ ζ) ∨ M' < ζ.im) →
      ∀ ξ ∈ A, ∀ t, Γ ξ t ≠ cyl ζ := by
    intro ζ hζ hor ξ hξ t ht
    rcases hor with h | h
    · exact h (hfar ξ hξ ζ t hζ ht)
    · exact hhigh ξ hξ ζ t h ht
  -- the Julia point: the lowest point of the interior segment below `ζ₁`
  obtain ⟨τy, hτyle, hyJ, habove⟩ : ∃ τy : ℝ, τy ≤ ζ₁.im ∧ Ψ (v τy) ∈ frontier K ∧
      ∀ τ, τy ≤ τ → (¬ Escapes c (Ψ (v τ)) ∨ M' < τ) := by
    by_cases hint : Ψ ζ₁ ∈ interior K
    · obtain ⟨ζ₀, hζ₀re, hζ₀im, hζ₀esc⟩ := hray x hζ₁re
      have hv₀ : v ζ₀.im = ζ₀ := by apply Complex.ext <;> simp [hv, hζ₀re]
      set T : Set ℝ := Icc ζ₀.im ζ₁.im ∩ (fun τ => Ψ (v τ)) ⁻¹' (interior K)ᶜ with hT
      have hTc : IsClosed T :=
        isClosed_Icc.inter (isOpen_interior.isClosed_compl.preimage hΨv)
      have hab : ζ₀.im ≤ ζ₁.im := by linarith
      have hT₀ : ζ₀.im ∈ T := by
        refine ⟨⟨le_rfl, hab⟩, ?_⟩
        show Ψ (v ζ₀.im) ∉ interior K
        rw [hv₀]
        intro h
        exact (mem_filledJulia_iff.mp (interior_subset h)) hζ₀esc
      have hTbdd : BddAbove T := ⟨ζ₁.im, fun τ hτ => hτ.1.2⟩
      set τy := sSup T with hτy
      have hτyT : τy ∈ T := hTc.csSup_mem ⟨_, hT₀⟩ hTbdd
      have hτyle : τy ≤ ζ₁.im := hτyT.1.2
      have hτylt : τy < ζ₁.im := by
        rcases hτyle.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hτyT.2
          simp only [mem_preimage, mem_compl_iff] at this
          rw [h, hv₁] at this
          exact this hint
      have hint' : ∀ τ, τy < τ → τ ≤ ζ₁.im → Ψ (v τ) ∈ interior K := by
        intro τ h1 h2
        by_contra hn
        have hmem : τ ∈ T := ⟨⟨by linarith [hτyT.1.1], h2⟩, hn⟩
        exact absurd (le_csSup hTbdd hmem) (not_le.mpr h1)
      refine ⟨τy, hτyle, ?_, ?_⟩
      · rw [hKc.frontier_eq]
        refine ⟨?_, hτyT.2⟩
        -- a limit of interior points
        have hlim : Tendsto (fun τ => Ψ (v τ)) (𝓝[>] τy) (𝓝 (Ψ (v τy))) :=
          (hΨv.tendsto τy).mono_left nhdsWithin_le_nhds
        apply hKc.mem_of_tendsto hlim
        filter_upwards [Ioo_mem_nhdsGT hτylt] with τ hτ
        exact interior_subset (hint' τ hτ.1 hτ.2.le)
      · intro τ hτ
        rcases hτ.lt_or_eq with h | h
        · by_cases h2 : τ ≤ ζ₁.im
          · exact Or.inl (mem_filledJulia_iff.mp (interior_subset (hint' τ h h2)))
          · exact Or.inr (by linarith)
        · subst h
          exact Or.inl (mem_filledJulia_iff.mp (hKc.frontier_subset (by
            rw [hKc.frontier_eq]
            exact ⟨by
              have hlim : Tendsto (fun τ => Ψ (v τ)) (𝓝[>] τy) (𝓝 (Ψ (v τy))) :=
                (hΨv.tendsto τy).mono_left nhdsWithin_le_nhds
              apply hKc.mem_of_tendsto hlim
              filter_upwards [Ioo_mem_nhdsGT hτylt] with τ hτ
              exact interior_subset (hint' τ hτ.1 hτ.2.le), hτyT.2⟩)))
    · refine ⟨ζ₁.im, le_rfl, ?_, ?_⟩
      · rw [hKc.frontier_eq, hv₁]
        exact ⟨mem_filledJulia_iff.mpr hζ₁K, hint⟩
      · intro τ hτ
        rcases hτ.lt_or_eq with h | h
        · exact Or.inr (by linarith)
        · subst h
          rw [hv₁]
          exact Or.inl hζ₁K
  -- the winding numbers
  set ζy := v τy with hζy
  have hζyre : ζy.re < -S := by rw [hζy, hvre]; exact hζ₁re
  have hyK : ¬ Escapes c (Ψ ζy) :=
    mem_filledJulia_iff.mp (hKc.frontier_subset hyJ)
  have hnot : ∀ ξ ∈ A, ∀ t, Γ ξ t ≠ cyl ζy := fun ξ hξ t =>
    hoff ζy hζyre (Or.inl hyK) ξ hξ t
  refine ⟨ζy, hζyre, hyJ, hnot, fun ξ hξ => ?_⟩
  -- move up to a point of small modulus
  obtain ⟨T, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ Real.exp (-(2 * Real.pi * (τy + T))) < εl := by
    obtain ⟨T, hT⟩ := exists_nat_gt ((-Real.log εl) / (2 * Real.pi) - τy)
    refine ⟨max T 0, le_max_right _ _, ?_⟩
    rw [← Real.lt_log_iff_exp_lt hεl]
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : (-Real.log εl) / (2 * Real.pi) < τy + max (T : ℝ) 0 := by
      have := le_max_left (T : ℝ) 0; linarith
    rw [div_lt_iff₀ h2pi] at h1
    linarith
  let p : C(I, ℂ) := ⟨fun s => cyl (v (τy + (s : ℝ) * T)), continuous_cyl.comp (by fun_prop)⟩
  have hp : ∀ s t, Γ ξ t ≠ p s := by
    intro s t
    have hs := s.2.1
    have hle : τy ≤ τy + (s : ℝ) * T := by nlinarith [hT.1]
    exact hoff _ (by rw [hvre]; exact hζ₁re) (by rw [hvim]; exact habove _ hle) ξ hξ t
  have hpath := windAbout_path (Γ ξ) p hp
  have e0 : p 0 = cyl ζy := by simp [p, hζy]
  have hc0 : windAbout (Γ ξ) (p 0) (hp 0) = windAbout (Γ ξ) (cyl ζy) (hnot ξ hξ) := by
    unfold windAbout
    exact Submission.Seed.MandelbrotConnected.Winding.winding_congr (by rw [e0]) _ _
  have hsmall : ‖p 1‖ < εl := by
    simp only [p, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul]
    rw [norm_cyl, hvim]
    exact hT.2
  rw [← hc0, hpath]
  exact hwind0 ξ hξ (p 1) (hp 1) hsmall

end Submission.Obl.basin_graph_saturation_local_equations
