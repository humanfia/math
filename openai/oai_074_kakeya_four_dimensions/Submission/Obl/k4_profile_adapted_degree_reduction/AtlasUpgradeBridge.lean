import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasReplacement
import Submission.Lib.K4PotentialAtlasUpgrade.CoherentAtlasUpgrade

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace UpgradeBridge

/-- The literal original path fields, re-packaged for the accepted geometric
upgrade library. No path assumption is changed or added. -/
def path {W C : ℕ} (r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (κ : ℝ)
    (lev par : Fin C → ℕ) (parent : Fin C → Fin C) (γ : Fin C → Fin W)
    (c u : Fin C → P2) (Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ)
    (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev)
    (lst : ℕ → Fin W → Ob → Finset (Fin C)) :
    Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.OriginalPath W where
  r := r
  T := T
  nw := nw
  κ := κ
  C := C
  lev := lev
  par := parent
  world := γ
  bin := par
  center := c
  velocity := u
  frame := Q
  test := R
  assigned := A
  counted := F
  lists := lst

/-- Every frozen original path supplies the minimal original geometric
certificate used by the accepted strip upgrade. -/
theorem geometry {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ} {κ₁ : ℝ}
    {m : ℕ} {s : ℕ → ℝ} {δ₀ σ κ : ℝ} {Mp Dp C : ℕ}
    {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev j : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst) :
    (path r T nw κ lev j par γ c u Q R A F lst).Geometry Nk Mp Dp B E := by
  refine ⟨hpath.1,fun b => (hpath.2.2.2.2.2.2.2 b).2.1,fun b => ?_⟩
  have hb := (hpath.2.2.2.2.2.2.2 b).2.2
  rcases hb with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,True.intro⟩

/-- Preserve every actual atlas field when entering the accepted library. -/
def atlas {W C : ℕ} (p : Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.OriginalPath W)
    (hC : p.C = C) (d : AtlasData W C) :
    Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.AtlasData p where
  level := d.i
  gain := d.β
  n := d.C₂
  original := fun i => Fin.cast hC.symm (d.Χ i)
  center := d.c₂
  velocity := d.u₂
  frame := d.Q₂
  assigned := d.A₂
  counted := d.F₂
  potential := d.P₂
  lists := d.lst₂

def fromAtlas {W : ℕ} {p : Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.OriginalPath W}
    (a : Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.AtlasData p) : AtlasData W p.C where
  i := a.level
  β := a.gain
  C₂ := a.n
  Χ := a.original
  c₂ := a.center
  u₂ := a.velocity
  Q₂ := a.frame
  A₂ := a.assigned
  F₂ := a.counted
  P₂ := a.potential
  lst₂ := a.lists

theorem valid_to_library {Nk L : ℝ} {W C Mf Df q m : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln} {E : Fin W → Set Ev} {B : Fin W → ℝ}
    {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ α e : ℝ}
    {lev j : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)} {H : Fin W → Set Ev} {d : AtlasData W C}
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H) :
    (atlas (path r T nw κ lev j par γ c u Q R A F lst) rfl d).Valid
      Nk L ω ν E B m s gain Mf Df q α e H := hd

theorem valid_from_library {Nk L : ℝ} {W Mf Df q m : ℕ}
    {p : Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.OriginalPath W}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln} {E : Fin W → Set Ev} {B : Fin W → ℝ}
    {s : ℕ → ℝ} {gain α e : ℝ} {H : Fin W → Set Ev}
    {a : Submission.Lib.K4PotentialAtlasUpgrade.Quadratic.AtlasData p}
    (ha : a.Valid Nk L ω ν E B m s gain Mf Df q α e H) :
    (fromAtlas a).Valid Nk L W ω ν E B m s p.r p.T p.nw gain p.κ Mf Df q α e p.C
      p.lev p.world p.bin p.test p.assigned p.counted H := ha

end UpgradeBridge
end
end Submission.Obl.k4_profile_adapted_degree_reduction
