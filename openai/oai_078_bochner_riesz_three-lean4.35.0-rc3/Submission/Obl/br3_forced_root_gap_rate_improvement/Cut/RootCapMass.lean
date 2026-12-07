/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootCapMass.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.RootCapBessel
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Classical MeasureTheory
open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Physical mass in a literal root query is controlled by the ORIGINAL
coefficient energy in its enlarged rectangle and an explicit arbitrarily
high order tail. The analytic assumptions permit duration zero. Constants
precede the frequency, duration, finite populations, query and enlargement. -/
theorem exists_root_cap_mass_bound (B : ClassBounds) (hR : 0 ≤ B.R)
    (ha₀ : 0 < B.a₀)
    (hA : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k,
      B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B → 0 ≤ S.t →
      ∀ (k : ℤ) (𝒪 : Finset (Fin S.m)), (∀ O ∈ 𝒪, S.box (S.c O) = k) →
      ∀ T : ℝ, 1 ≤ T → ∀ (U : E2 →ₗᵢ[ℝ] E2) (zv zx : E2)
        (αv βv αx βx : ℝ),
      (∀ O ∈ 𝒪, InRect U zv αv βv (S.W O) ∧
        InRect U zx αx βx (S.Y O - (S.c O - (1 / 2 : ℝ)) • S.W O)) →
      (∑ O ∈ 𝒪, S.mass O) ≤
        C * (∑ i, if InRect U zv (αv + 2 * B.R * S.ρt) (βv + 2 * B.R * S.ρt) (S.V i) ∧
            InRect U zx (αx + (T + 2 * B.R) * S.ρt)
              (βx + (T + 2 * B.R) * S.ρt) (S.X i)
          then ‖S.co i‖ ^ 2 else 0) +
          (C / T ^ (2 * (N + 1))) * ∑ i, ‖S.co i‖ ^ 2 := by
  obtain ⟨A₀, hA₀, hAgevrey⟩ := hA
  obtain ⟨C, hC, hcap⟩ := Cut.Cap.exists_moving_root_cap_bessel_bound B.R B.R
    B.a₀ B.a₁ A₀ 1 hR hR ha₀ hA₀ B.J B.J B.M B.M N
  refine ⟨C, hC, ?_⟩
  intro S hS ht k 𝒪 hbox T hT U zv zx αv βv αx βx hquery
  have hlam := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos hS
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hρ0ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht
  have hρt1 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_le_one hS
  have hphase := inClass_phase hS
  have hphase' : br3_restricted_root_packet_bounds.IsRootPhase
      B.a₀ B.a₁ A₀ S.σ S.ζ S.Φ :=
    ⟨hphase.2.1, hphase.2.2.1, hphase.2.2.2.1, hphase.2.2.2.2.1,
      fun j q => (hphase.2.2.2.2.2.1 j q).trans (hAgevrey j), hphase.2.2.2.2.2.2⟩
  have hscale : S.lam * S.ρ0 ^ 2 = 1 := by
    rw [rho0_sq hS, mul_inv_cancel₀ hlam.ne']
  by_cases hO : 𝒪 = ∅
  · simp only [hO, Finset.sum_empty]
    positivity
  obtain ⟨O₀, hO₀⟩ := Finset.nonempty_iff_ne_empty.mpr hO
  let cb := S.boxCenter k
  have hcb : cb ∈ Set.Icc (0 : ℝ) 1 := by
    change TimeBoxes.center S.nt k ∈ Set.Icc (0 : ℝ) 1
    rw [← hbox O₀ hO₀]
    exact TimeBoxes.center_mem S.nt (inClass_siteWindow hS O₀).1
  let enc : Fin (Fintype.card {O // O ∈ 𝒪}) ≃ {O // O ∈ 𝒪} :=
    (Fintype.equivFin {O // O ∈ 𝒪}).symm
  have hcols : ∀ i, S.col i < B.J := by
    rcases hS with ⟨-, -, -, -, -, -, -, -, h, -⟩
    exact h
  have hseps : ∀ i j, i ≠ j → S.col i = S.col j →
      S.ρ0 ≤ ‖S.V i - S.V j‖ ∨ S.ρ0 ≤ ‖S.X i - S.X j‖ := by
    rcases hS with ⟨-, -, -, -, -, -, -, -, -, h, -⟩
    exact h
  let cols : Fin S.n → Fin B.J := fun i => ⟨S.col i, hcols i⟩
  have hsiteSep := inClass_siteSep hS
  let colt : Fin (Fintype.card {O // O ∈ 𝒪}) → Fin B.J :=
    fun i => ⟨S.scol (enc i).val, hsiteSep.1 _⟩
  have htarget : ∀ i j, i ≠ j → colt i = colt j →
      S.ρt ≤ ‖S.W (enc i).val - S.W (enc j).val‖ ∨
      (S.lam * S.ρt)⁻¹ ≤
        ‖(S.Y (enc i).val + (cb - S.c (enc i).val) • S.W (enc i).val) -
          (S.Y (enc j).val + (cb - S.c (enc j).val) • S.W (enc j).val)‖ := by
    intro i j hij hc
    have hij' : (enc i).val ≠ (enc j).val := by
      intro hh
      exact hij (enc.injective (Subtype.ext hh))
    have hb := (hbox _ (enc i).property).trans (hbox _ (enc j).property).symm
    have hh := hsiteSep.2 _ _ hij' (congrArg Fin.val hc) hb
    have hσ : (S.lam * S.ρt)⁻¹ = S.σt := TimeScales.position_radius hlam hS.1 S.t
    simpa only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos,
      hbox _ (enc i).property, hbox _ (enc j).property, ← hσ, cb] using hh
  have hclose (i : Fin (Fintype.card {O // O ∈ 𝒪})) :
      |S.lam * S.ρt ^ 2 * (S.c (enc i).val - cb)| ≤ 1 := by
    have hh := TimeScales.box_uncertainty hlam hS.1 S.t (inClass_siteWindow hS (enc i).val).1
    change |S.lam * S.ρt ^ 2 *
      (S.c (enc i).val - S.boxCenter (S.box (S.c (enc i).val)))| ≤ 1 at hh
    simpa only [hbox _ (enc i).property, cb] using hh
  have hsyn : scaleSynthesis S.Φ S.lam (1 / 2) S.ρ0 S.V S.X S.η S.co = S.input := by
    have hs := (superpos_eq_scaleSynthesis (S := S) Finset.univ S.co).symm
    have hext : Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.extCo
        (Finset.univ : Finset (Fin S.n)) S.co = S.co := by
      funext i
      simp only [Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.extCo,
        Finset.mem_univ, ite_true]
    rw [hext] at hs
    exact hs.trans (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.input_eq_superpos S).symm
  have hpair (O : Fin S.m) :
      (S.ρt⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.input v‖) ^ 2 = S.mass O := by
    simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.mass,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρt.le)]
  have hh := hcap S.lam hlam S.σ hphase.1 S.ζ S.Φ hphase' (1 / 2) cb
    (by constructor <;> norm_num) hcb S.ρ0 S.ρt hρ0 hρ0ρt hρt1 hscale
    S.n S.V S.X S.η S.co cols
    (fun i j hij hc => hseps i j hij (congrArg Fin.val hc))
    (fun i => ⟨(inClass_atomWindow hS i).1, (inClass_atomWindow hS i).2.1⟩)
    (fun i => ⟨(inClass_atomWindow hS i).2.2.1, (inClass_atomWindow hS i).2.2.2⟩)
    (Fintype.card {O // O ∈ 𝒪}) (fun i => S.c (enc i).val)
    (fun i => S.W (enc i).val) (fun i => S.Y (enc i).val)
    (fun i => S.ψ (enc i).val) colt
    (fun i => (inClass_siteWindow hS (enc i).val).1) hclose htarget
    (fun i => ⟨(inClass_siteWindow hS (enc i).val).2.1,
      (inClass_siteWindow hS (enc i).val).2.2.1⟩)
    (fun i => ⟨(inClass_siteWindow hS (enc i).val).2.2.2.1,
      (inClass_siteWindow hS (enc i).val).2.2.2.2⟩)
    T hT U zv zx αv βv αx βx (fun i => hquery _ (enc i).property)
  simp_rw [hsyn, hpair] at hh
  have hsum : (∑ i, S.mass (enc i).val) = ∑ O ∈ 𝒪, S.mass O :=
    (enc.sum_comp (fun O => S.mass O.val)).trans (Finset.sum_coe_sort 𝒪 S.mass)
  rw [hsum] at hh
  exact hh

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
