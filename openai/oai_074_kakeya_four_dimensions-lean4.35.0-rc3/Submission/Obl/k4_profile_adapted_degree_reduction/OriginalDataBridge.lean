import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAncestry
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitudeCell

/-! Definitional bridges to the accepted original-source library. Every
world, line prior, assignment, counted set, polynomial and list is retained. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalDataBridge

open MeasureTheory

noncomputable section
set_option autoImplicit false

def atlas {W : ℕ} (p : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalPath W)
    (a : AtlasData W p.C) :
    Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p where
  level := a.i
  gain := a.β
  n := a.C₂
  original := a.Χ
  center := a.c₂
  velocity := a.u₂
  frame := a.Q₂
  assigned := a.A₂
  counted := a.F₂
  potential := a.P₂
  lists := a.lst₂

theorem atlas_valid {Nk L : ℝ} {W m Mf Df q : ℕ}
    {p : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalPath W}
    {a : AtlasData W p.C} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {s : ℕ → ℝ}
    {gain α e : ℝ} {H : Fin W → Set Ev}
    (ha : a.Valid Nk L W ω ν E B m s p.r p.T p.nw gain p.κ Mf Df q α e p.C
      p.lev p.world p.bin p.test p.assigned p.counted H) :
    (atlas p a).Valid Nk L ω ν E B m s gain Mf Df q α e H := ha

def problem (N K : ℕ → ℝ) (L d : ℝ) (W : ℕ → ℕ)
    (ω : (k : ℕ) → Fin (W k) → ℝ) (ν : (k : ℕ) → Fin (W k) → Measure Ln)
    (E : (k : ℕ) → Fin (W k) → Set Ev) (P : (k : ℕ) → Fin (W k) → Po)
    (B : (k : ℕ) → Fin (W k) → ℝ) (f : ℝ → ℝ)
    (g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal)
    (G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal) :
    Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ProblemData where
  N := N
  K := K
  L := L
  d := d
  W := W
  ω := ω
  ν := ν
  E := E
  P := P
  B := B
  f := f
  g := g
  G := G

theorem problem_valid {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ} {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev} {P : (k : ℕ) → Fin (W k) → Po}
    {B : (k : ℕ) → Fin (W k) → ℝ} {f : ℝ → ℝ}
    {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}
    (hp : pb N K L d S η W ω ν E P B f g G) :
    (problem N K L d W ω ν E P B f g G).Valid S η := hp

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalDataBridge
