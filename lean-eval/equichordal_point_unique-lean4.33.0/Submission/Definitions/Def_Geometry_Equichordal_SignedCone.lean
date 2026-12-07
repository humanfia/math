import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation

namespace Geometry.Equichordal

structure HomogeneousTriple where
  x : ℂ
  y : ℂ
  z : ℂ
structure SignedHomogeneousTuple extends HomogeneousTriple where
  radial : ℂ
def HomogeneousTriple.toVector (p : HomogeneousTriple) : Fin 3 → ℂ :=
  ![p.x, p.y, p.z]
def scaleTriple (a : ℂ) (p : HomogeneousTriple) : HomogeneousTriple :=
  { x := a*p.x, y := a*p.y, z := a*p.z }
def signedConeEquation (b : ℂ) (p : SignedHomogeneousTuple) : Prop :=
  p.radial^2 = (p.x-b*p.z)^2 + p.y^2
def signedConeOutput (b : ℂ)
    (p : SignedHomogeneousTuple) : HomogeneousTriple :=
  { x := -p.x*p.radial + p.z*(p.x-b*p.z)
    y := p.y*(p.z-p.radial)
    z := p.radial*p.z }
def isotropicSign (σ : Bool) : ℂ := if σ then Complex.I else -Complex.I
def chartAu (u : ℂ) : ℂ := 1+u^2
def chartBu (u : ℂ) : ℂ := 1-u^2
inductive ResolutionChartKind
  | radiusZeroU | radiusZeroR | radiusOneU | radiusOneE
def resolutionSignedTuple (b : ℂ) (σ : Bool)
    (kind : ResolutionChartKind) (u lam : ℂ) : SignedHomogeneousTuple :=
  match kind with
  | .radiusZeroU =>
      { x := 2*b+lam*chartAu u, y := isotropicSign σ*lam*chartBu u,
        z := 2, radial := 2*u*lam }
  | .radiusZeroR =>
      { x := 1+2*b*lam+u^2*lam^2,
        y := isotropicSign σ*(1-u^2*lam^2),
        z := 2*lam, radial := 2*u*lam }
  | .radiusOneU =>
      { x := 2*b*u+(1-u*lam)*chartAu u,
        y := isotropicSign σ*(1-u*lam)*chartBu u,
        z := 2*u, radial := 2*u*(1-u*lam) }
  | .radiusOneE =>
      { x := 2*b*u*lam+(1-u)*(1+u^2*lam^2),
        y := isotropicSign σ*(1-u)*(1-u^2*lam^2),
        z := 2*u*lam, radial := 2*u*(1-u)*lam }
def resolutionOutputTuple (b : ℂ) (σ : Bool)
    (kind : ResolutionChartKind) (u lam : ℂ) : HomogeneousTriple :=
  match kind with
  | .radiusZeroU =>
      { x := (1-u*lam)*chartAu u-2*b*u,
        y := isotropicSign σ*(1-u*lam)*chartBu u, z := 2*u }
  | .radiusZeroR =>
      { x := (1-u)*(1+u^2*lam^2)-2*b*u*lam,
        y := isotropicSign σ*(1-u)*(1-u^2*lam^2), z := 2*u*lam }
  | .radiusOneU =>
      { x := -2*b+lam*chartAu u,
        y := isotropicSign σ*lam*chartBu u, z := 2 }
  | .radiusOneE =>
      { x := 1-2*b*lam+u^2*lam^2,
        y := isotropicSign σ*(1-u^2*lam^2), z := 2*lam }
def resolutionReesScalar (kind : ResolutionChartKind)
    (u lam : ℂ) : ℂ :=
  match kind with
  | .radiusZeroU => 2*lam
  | .radiusZeroR => 2*lam
  | .radiusOneU => 2*(1-u*lam)*u^2
  | .radiusOneE => 2*(1-u)*u^2*lam
def a1AffineEquation (p : ℂ × ℂ × ℂ) : ℂ :=
  p.2.1^2 - p.1*p.2.2
noncomputable def radialInfinitySignedTuple
    (b t theta : ℂ) : SignedHomogeneousTuple :=
  let s := theta / (theta - 1)
  let d := (t + t⁻¹) / 2
  let v := (t - t⁻¹) / (2 * Complex.I)
  { x := b*s+d, y := v, z := s, radial := 1 }
noncomputable def radialInfinityOutputTuple
    (b t theta : ℂ) : HomogeneousTriple :=
  let s := theta / (theta - 1)
  let d := (t + t⁻¹) / 2
  let v := (t - t⁻¹) / (2 * Complex.I)
  { x := -b*s+(s-1)*d, y := (s-1)*v, z := s }

def cartesianCircleForm (p q : Fin 3 → ℂ) : ℂ :=
  (p 0 * q 2 + q 0 * p 2)^2 +
    (p 1 * q 2 + q 1 * p 2)^2 - (p 2 * q 2)^2

def cartesianCrossForm (b : ℂ) (p q : Fin 3 → ℂ) : ℂ :=
  p 0 * q 1 - p 1 * q 0 - b * (p 1 * q 2 + q 1 * p 2)

def CartesianHomogeneousEquationsOn (b : ℂ) (p q : Fin 3 → ℂ) : Prop :=
  cartesianCircleForm p q = 0 ∧ cartesianCrossForm b p q = 0

def HomogeneousTriple.Nonzero (p : HomogeneousTriple) : Prop := p.toVector ≠ 0

def SignedHomogeneousTuple.Nonzero (p : SignedHomogeneousTuple) : Prop :=
  p.toHomogeneousTriple.Nonzero

end Geometry.Equichordal
