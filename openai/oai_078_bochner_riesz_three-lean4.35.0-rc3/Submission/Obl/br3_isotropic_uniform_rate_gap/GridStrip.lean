import Submission.Obl.br3_isotropic_uniform_rate_gap.ConditionalStrip
import Submission.Obl.br3_isotropic_uniform_rate_gap.AnchoredPrefixes
import Submission.Obl.br3_isotropic_uniform_rate_gap.VelocityRepresentatives
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open scoped Classical

/-- The parent of an integer child-grid point. -/
def gridParent {d : ℕ} (M : ℕ) (x : Fin d → ℤ) : Fin d → ℤ := fun j => x j / (M : ℤ)

theorem gridParent_prefix {d M : ℕ} (hM : 0 < M) (k : ℕ) (x : Fin d → ℝ) :
    gridParent M (vectorPrefix M (k + 1) x) = vectorPrefix M k x := by
  funext j
  change scalarPrefix M (k + 1) (x j) / (M : ℤ) = scalarPrefix M k (x j)
  simpa only [Nat.add_sub_cancel_left, pow_one] using
    scalarPrefix_div hM (show k ≤ k + 1 by omega) (x j)

/-- One anchored grid block supplies strips with a quantitative retained-mass
bound.  No regular time profile or uniformity of the weights is assumed. -/
theorem grid_strip_mass {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (c : Ω → ℝ) (w : Ω → Fin 2 → ℝ)
    (V : T → ℂ) (A : T → Fin 2 → ℝ) (hV : ∀ t, ‖V t‖ ≤ 2)
    {M : ℕ} (hM : 0 < M) (k : ℕ) (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (herror : ∀ ω, 0 < P ω → ∀ j,
      |w ω j - (A (particle ω) j + c ω * complexVector (V (particle ω)) j)| ≤ e)
    (hbudget : e * (M : ℝ) ^ (k + 1) ≤ C)
    {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) :
    let child := fun ω => vectorPrefix M (k + 1) (anchoredPoint c w ω)
    let parent := fun ω => vectorPrefix M k (anchoredPoint c w ω)
    let bin := fun ω => vectorPrefix M 1 (complexVector (V (particle ω)))
    ∃ R Z : (Fin 3 → ℤ) → ℂ, (∀ x, ‖R x‖ = 1) ∧ (∀ x, ‖Z x‖ ≤ 2) ∧
      t * (3 * Obs.condEnt P child (fun ω => (particle ω, parent ω)) -
        Obs.condEnt P child parent - 6 * Obs.condMutInf P child bin parent -
        6 * Real.log (18 + 4 * C) - (6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441) -
        12 * Real.log M * t) ≤
      6 * Real.log M * (∑ ω,
        if |((V (particle ω) - Z (child ω)) * R (child ω)).im| ≤ 16 * δ + 2 / (M : ℝ)
        then P ω else 0) := by
  classical
  intro child parent bin
  obtain ⟨rep, hrep, herr⟩ := exists_velocity_representatives V hV M
  let I := ↥(univ.image child)
  let J := ↥(univ.image bin)
  let point : Ω → I := Obs.rangeObservation child
  let slope : Ω → J := Obs.rangeObservation bin
  let Q : I → Fin 3 → ℤ := Subtype.val
  let v : J → ℂ := fun j => rep j.val
  let S : (Fin 3 → ℤ) → Finset I := fun b => univ.filter (fun i => gridParent M i.val = b)
  have hparent (ω : Ω) : gridParent M (child ω) = parent ω :=
    gridParent_prefix hM k (anchoredPoint c w ω)
  have hsupport (b : Fin 3 → ℤ) (ω : Ω) (hω : 0 < Obs.condLaw P parent b ω) : point ω ∈ S b := by
    have hb : parent ω = b := by
      by_contra hn
      simp [Obs.condLaw, hn] at hω
    apply mem_filter.mpr
    exact ⟨mem_univ _, (hparent ω).trans hb⟩
  have hcard (b : Fin 3 → ℤ) : (((S b).image Q).card : ℝ) ≤ (M : ℝ) ^ 3 := by
    have hsub : (S b).image Q ⊆ (univ.filter (fun ω => parent ω = b)).image child := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨ω, hω, hiω⟩ := mem_image.mp i.property
      refine mem_image.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, ?_⟩, hiω⟩
      calc
        parent ω = gridParent M (child ω) := (hparent ω).symm
        _ = gridParent M i.val := congrArg (gridParent M) hiω
        _ = b := (mem_filter.mp hi).2
    have hc := (card_le_card hsub).trans
      (vectorPrefix_branching hM k univ (anchoredPoint c w) b)
    exact_mod_cast hc
  have hslope (ω ω' : Ω) (h : particle ω' = particle ω) : slope ω' = slope ω := by
    apply Subtype.ext
    change bin ω' = bin ω
    change vectorPrefix M 1 (complexVector (V (particle ω'))) =
      vectorPrefix M 1 (complexVector (V (particle ω)))
    rw [h]
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hMr
  have hprojection (b : Fin 3 → ℤ) (hb : 0 < fiberMass P parent b) :
      Obs.condEnt (Obs.condLaw P parent b) (fun ω =>
        singleIntercept (complexVector (v (slope ω))) (Q (point ω))) particle ≤
          2 * Real.log (18 + 4 * C) := by
    have hp := Obs.condLaw_nonneg hP parent b
    have hp1 := Obs.sum_condLaw (P := P) parent hb.ne'
    have hcoord (a : T) (j : Fin 2) :
        |complexVector (rep (vectorPrefix M 1 (complexVector (V a)))) j| ≤ 2 := by
      fin_cases j
      · exact (Complex.abs_re_le_norm _).trans (hrep _)
      · exact (Complex.abs_im_le_norm _).trans (hrep _)
    have hh := anchored_intercept_condEnt_le (Obs.condLaw P parent b) hp hp1
      particle c w (fun a => complexVector (V a)) A
      (fun a => complexVector (rep (vectorPrefix M 1 (complexVector (V a))))) M k e C he hC
      hcoord herr (fun ω hω j => herror ω ((condLaw_pos_iff P parent b hb ω).mp hω).2 j) hbudget
    rw [condEnt_condLaw_pair_base P parent b] at hh
    exact hh
  obtain ⟨R₀, Z₀, hR₀, hZ₀, hmass⟩ := conditional_observation_strip_mass
    P hP hP1 point slope particle parent Q Subtype.val_injective v (fun j => hrep j.val)
    hslope S hsupport ((M : ℝ) ^ 3) (2 * Real.log (18 + 4 * C)) hK hcard
    hprojection hδ hδ1 ht
  have hpiff (ω ω' : Ω) : point ω' = point ω ↔ child ω' = child ω :=
    Obs.rangeObservation_eq_iff child ω' ω
  have hsiff (ω ω' : Ω) : slope ω' = slope ω ↔ bin ω' = bin ω :=
    Obs.rangeObservation_eq_iff bin ω' ω
  rw [Obs.condEnt_congr P point child _ _ hpiff (fun _ _ => Iff.rfl),
    Obs.condEnt_congr P point child parent parent hpiff (fun _ _ => Iff.rfl),
    Obs.condMutInf_congr P point child slope bin parent parent hpiff hsiff (fun _ _ => Iff.rfl),
    Real.log_pow] at hmass
  let R : (Fin 3 → ℤ) → ℂ := fun x =>
    if hx : x ∈ univ.image child then R₀ (gridParent M x) ⟨x, hx⟩ else 1
  let Z : (Fin 3 → ℤ) → ℂ := fun x =>
    if hx : x ∈ univ.image child then Z₀ (gridParent M x) ⟨x, hx⟩ else 0
  have hR (x : Fin 3 → ℤ) : ‖R x‖ = 1 := by
    dsimp only [R]
    split_ifs with hx
    · exact hR₀ _ _
    · exact norm_one
  have hZ (x : Fin 3 → ℤ) : ‖Z x‖ ≤ 2 := by
    dsimp only [Z]
    split_ifs with hx
    · exact hZ₀ _ _
    · norm_num
  have hReval (ω : Ω) : R (child ω) = R₀ (parent ω) (point ω) := by
    simp only [R, dif_pos (mem_image_of_mem child (mem_univ ω)), hparent]
    rfl
  have hZeval (ω : Ω) : Z (child ω) = Z₀ (parent ω) (point ω) := by
    simp only [Z, dif_pos (mem_image_of_mem child (mem_univ ω)), hparent]
    rfl
  have htransfer : (∑ ω,
      if |((v (slope ω) - Z₀ (parent ω) (point ω)) * R₀ (parent ω) (point ω)).im| ≤ 16 * δ
      then P ω else 0) ≤ (∑ ω,
      if |((V (particle ω) - Z (child ω)) * R (child ω)).im| ≤ 16 * δ + 2 / (M : ℝ)
      then P ω else 0) := by
    apply sum_le_sum
    intro ω hω
    by_cases hs : |((v (slope ω) - Z₀ (parent ω) (point ω)) * R₀ (parent ω) (point ω)).im| ≤ 16 * δ
    · have he := velocity_rep_norm_error hM (herr (particle ω))
      have hh := strip_of_representative (hR₀ (parent ω) (point ω)) he hs
      rw [hReval, hZeval]
      simp only [if_pos hs, if_pos hh]
      exact le_rfl
    · rw [if_neg hs]
      exact ite_nonneg (hP ω) (le_refl 0)
  refine ⟨R, Z, hR, hZ, ?_⟩
  have hh := mul_le_mul_of_nonneg_left htransfer
    (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) (Real.log_nonneg hMr))
  nlinarith only [hmass, hh]

end Submission.Obl.br3_isotropic_uniform_rate_gap
