import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates
import Submission.Obl.k4_physical_parent_potential_candidates.LaneB.PotentialJets

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

def originalRowConstant (q : ℕ) (hq : 2 ≤ q) : ℝ :=
  Classical.choose (Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows.normalized_quadratic_fit q hq)

def pureJetConstant (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : ℝ :=
  Classical.choose (Submission.Obl.k4_physical_parent_potential_candidates.exists_polynomial_fit_directional_jet_bound q n) *
    originalRowConstant q hq

theorem pureJetConstant_pos (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : 0 < pureJetConstant q hq n :=
  mul_pos
    (Classical.choose_spec (Submission.Obl.k4_physical_parent_potential_candidates.exists_polynomial_fit_directional_jet_bound q n)).1
    (Classical.choose_spec (Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows.normalized_quadratic_fit q hq)).1

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Genuine diagonal multilinear jets of every atlas potential are small
along its actual original trajectories, at every native time. -/
theorem AtlasData.Valid.native_pure_jet
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (n : ℕ) (hn : 3 ≤ n) (b : Fin d.C₂) (l : Ln) (hl : l ∈ d.A₂ b)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |iteratedFDeriv ℝ n
      (fun x : P3 => eval (fun i => x i)
        (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)))
      (WithLp.toLp 2 (TrajectoryPlaneTemplates.nativeBase (d.frameOf T j b) l τ))
      (fun _ => WithLp.toLp 2 (TrajectoryPlaneTemplates.nativeDirection (d.frameOf T j b) l))| ≤
        pureJetConstant q hq n * d.originalFitError Nk r T α e := by
  have hb := hd.2.2.2.2.2.2.2.2.1 b
  let Fr := d.frameOf T j b
  let Pn := NormalizedPotentialTests.normPotential Fr (d.P₂ b)
  let a := TrajectoryPlaneTemplates.nativeBase Fr l τ
  let u := TrajectoryPlaneTemplates.nativeDirection Fr l
  have hq0 : 0 < Fr.q := by dsimp [Fr, AtlasData.frameOf]; positivity
  have hfit : ∀ t ∈ Icc Fr.t₀ (Fr.t₀ + Fr.q),
      |eval (Submission.Lib.K4PotentialPlaneMenus.point l t) (R (d.Χ b)) -
        eval (fun a : Fin 3 => Submission.Lib.K4PotentialPlaneMenus.point l t a.castSucc) (d.P₂ b) -
          (eval (Submission.Lib.K4PotentialPlaneMenus.point l Fr.t₀) (R (d.Χ b)) -
            eval (fun a : Fin 3 => Submission.Lib.K4PotentialPlaneMenus.point l Fr.t₀ a.castSucc) (d.P₂ b))| ≤
        d.originalFitError Nk r T α e := by
    intro t ht
    have hend : Fr.t₀ + Fr.q = ((j (d.Χ b) : ℝ) + 1) / (2 : ℝ)^T d.i := by
      dsimp only [Fr, AtlasData.frameOf]
      ring
    rw [hend] at ht
    exact hb.2.2.2.2.2.2.2.2 l hl t ht
  have hE : 0 ≤ d.originalFitError Nk r T α e := (abs_nonneg _).trans
    (hfit Fr.t₀ ⟨le_rfl, le_add_of_nonneg_right hq0.le⟩)
  have hrow := (Classical.choose_spec
    (Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows.normalized_quadratic_fit q hq)).2
  obtain ⟨fit, hfitdeg, hfitbound⟩ := hrow Fr hq0 (isUnit_iff_ne_zero.mpr hb.2.1.1)
    (R (d.Χ b)) (d.P₂ b) hb.2.1.2.2.2.2.1 hb.2.2.2.2.2.2.1 l _
    (d.originalFitError Nk r T α e) hE hfit τ hτ
  have hder := (Classical.choose_spec
    (Submission.Obl.k4_physical_parent_potential_candidates.exists_polynomial_fit_directional_jet_bound q n)).2
  have hj := hder Pn ((NormalizedPotentialTests.normPotential_degree _ _).trans hb.2.2.2.2.2.2.1)
    fit (hfitdeg.trans hq) (hfitdeg.trans_lt (by omega)) a u 1
    (originalRowConstant q hq * d.originalFitError Nk r T α e) (by norm_num)
    (mul_nonneg (by exact (Classical.choose_spec
      (Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows.normalized_quadratic_fit q hq)).1.le) hE)
    (fun s hs => by
      simpa only [div_one, a, u, Pn, originalRowConstant] using hfitbound s ⟨by linarith [hs.1], hs.2⟩)
    0 (by norm_num)
  rw [Submission.Obl.k4_physical_parent_potential_candidates.PotentialJets.iteratedFDeriv_eq_formal]
  simpa only [WithLp.ofLp_toLp, zero_mul, add_zero, div_one, pureJetConstant,
    originalRowConstant, mul_assoc] using hj

end
end Submission.Obl.k4_profile_adapted_degree_reduction
