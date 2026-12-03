import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsFinite
import Submission.Obl.br3_isotropic_uniform_rate_gap.StripSelection

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open scoped Classical

/-- The star argument on an arbitrary finite sample space.  Only the point and
velocity observations are aggregated; particle information stays in its actual law. -/
theorem observation_strip_mass {Ω I J T : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (point : Ω → I) (slope : Ω → J) (particle : Ω → T)
    (Q : I → Fin 3 → ℤ) (hQ : Function.Injective Q) (v : J → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 2)
    (hslope : ∀ ω ω', particle ω' = particle ω → slope ω' = slope ω)
    (S : Finset I) (hsupport : ∀ ω, 0 < P ω → point ω ∈ S)
    (K E : ℝ) (hK : 1 ≤ K) (hcard : ((S.image Q).card : ℝ) ≤ K)
    (hprojection : Obs.condEnt P (fun ω =>
      singleIntercept (complexVector (v (slope ω))) (Q (point ω))) particle ≤ E)
    {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) :
    ∃ R Z : I → ℂ, (∀ i, ‖R i‖ = 1) ∧ (∀ i, ‖Z i‖ ≤ 2) ∧
      t * (3 * Obs.condEnt P point particle - Obs.ent P point -
        6 * Obs.mutInf P point slope - 3 * E -
        (6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441) - 4 * Real.log K * t) ≤
        2 * Real.log K * (∑ ω,
          if |((v (slope ω) - Z (point ω)) * R (point ω)).im| ≤ 16 * δ then P ω else 0) := by
  classical
  let pairObs := fun ω => (point ω, slope ω)
  let q : I → J → ℝ := fun i j => Obs.push P pairObs (i, j)
  let μ : I → ℝ := fun i => ∑ j, q i j
  have hq (i : I) (j : J) : 0 ≤ q i j := Obs.push_nonneg hP pairObs (i, j)
  have hrow (i : I) : (∑ j, q i j) = μ i := rfl
  have hμ1 : (∑ i, μ i) = 1 := by
    change (∑ i, ∑ j, Obs.push P pairObs (i, j)) = 1
    rw [← Fintype.sum_prod_type, Obs.sum_push, hP1]
  have hμentropy : massEntropy μ = Obs.ent P point := by
    have hh := obs_ent_table_fst q
    change Obs.ent (Obs.push P pairObs) Prod.fst = massEntropy μ at hh
    rw [Obs.ent_push] at hh
    exact hh.symm
  have hinformation : tableInformation q = Obs.mutInf P point slope := by
    rw [← obs_mutInf_table]
    change Obs.mutInf (Obs.push P pairObs) Prod.fst Prod.snd = _
    exact Obs.mutInf_push P pairObs Prod.fst Prod.snd
  have hqzero (i : I) (hi : i ∉ S) (j : J) : q i j = 0 := by
    change (∑ ω, if pairObs ω = (i, j) then P ω else 0) = 0
    apply sum_eq_zero
    intro ω hω
    by_cases he : pairObs ω = (i, j)
    · have hp0 : P ω = 0 := by
        apply le_antisymm _ (hP ω)
        by_contra h
        have hp : 0 < P ω := lt_of_not_ge h
        have hmem := hsupport ω hp
        have hx : point ω = i := congrArg Prod.fst he
        exact hi (hx ▸ hmem)
      simp [he, hp0]
    · simp [he]
  have hcap (js : Fin 3 → J)
      (hjs : 0 < fiberMass (Function.uncurry (replicaLaw q μ 3)) Prod.snd js) :
      Obs.ent (Obs.condLaw (Function.uncurry (replicaLaw q μ 3)) Prod.snd js)
        (fun iv => Q iv.1) ≤ Real.log K := by
    let R := Function.uncurry (replicaLaw q μ 3)
    have hμ (i : I) : 0 ≤ μ i := sum_nonneg fun j _ => hq i j
    have hR (iv : I × (Fin 3 → J)) : 0 ≤ R iv :=
      replicaLaw_nonneg q μ 3 hq hμ iv.1 iv.2
    apply Obs.ent_le_log_of_card (Obs.condLaw_nonneg hR Prod.snd js)
      (Obs.sum_condLaw (P := R) Prod.snd hjs.ne')
    calc
      _ ≤ ((S.image Q).card : ℝ) := by
        exact_mod_cast card_le_card (show
          (univ.filter (fun iv => 0 < Obs.condLaw R Prod.snd js iv)).image
            (fun iv => Q iv.1) ⊆ S.image Q from by
          intro x hx
          obtain ⟨iv, hiv, rfl⟩ := mem_image.mp hx
          apply mem_image.mpr
          refine ⟨iv.1, ?_, rfl⟩
          by_contra hi
          have hμ0 : μ iv.1 = 0 := by simp [μ, hqzero iv.1 hi]
          have hR0 : R iv = 0 := by
            change replicaLaw q μ 3 iv.1 iv.2 = 0
            simp [replicaLaw, hμ0]
          have hpos := (mem_filter.mp hiv).2
          simp [Obs.condLaw, hR0] at hpos)
      _ ≤ K := hcard
  have hproj := Obs.projection_entropy_upper P hP hP1 point slope particle
    (fun ω => singleIntercept (complexVector (v (slope ω))) (Q (point ω))) hslope
    (fun ω ω' h => by
      have h₁ : point ω' = point ω := congrArg Prod.fst h
      have h₂ : slope ω' = slope ω := congrArg Prod.snd h
      rw [h₁, h₂])
  have hproj' : Obs.condEnt (Function.uncurry q)
      (fun iv => singleIntercept (complexVector (v iv.2)) (Q iv.1)) Prod.snd ≤
        massEntropy μ - Obs.condEnt P point particle + E := by
    change Obs.condEnt (Obs.push P pairObs)
      (fun iv => singleIntercept (complexVector (v iv.2)) (Q iv.1)) Prod.snd ≤ _
    rw [Obs.condEnt_push, hμentropy]
    exact hproj.trans (add_le_add le_rfl hprojection)
  obtain ⟨R, Z, hR, hZ, hmass⟩ := star_strip_mass q μ Q hQ v hv hq hrow hμ1
    hδ hδ1 ht (Real.log K) (Obs.condEnt P point particle) E
    (Real.log_nonneg hK) hcap hproj'
  refine ⟨R, Z, hR, hZ, ?_⟩
  rw [hμentropy, hinformation] at hmass
  have hmassEq : (∑ i, ∑ j,
      if |((v j - Z i) * R i).im| ≤ 16 * δ then q i j else 0) =
      ∑ ω, if |((v (slope ω) - Z (point ω)) * R (point ω)).im| ≤ 16 * δ then P ω else 0 := by
    have hh := Obs.push_sum_mul P pairObs (fun ij : I × J =>
      if |((v ij.2 - Z ij.1) * R ij.1).im| ≤ 16 * δ then 1 else 0)
    rw [Fintype.sum_prod_type] at hh
    simpa only [mul_ite, mul_one, mul_zero, q] using hh
  rwa [hmassEq] at hmass

end Submission.Obl.br3_isotropic_uniform_rate_gap
