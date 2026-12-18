-- Adapted from: here:root
-- My earlier x0050 work, StripModel.lean and StripSymbol.lean.
import Submission.Lib.CliffordSquare.Polynomial

/-! # Two-sided bounds for the nonlinear principal part -/

open Submission.Lib.CliffordAngular.Angular (Jet)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSquare
open Set
abbrev I := Icc (0 : ℝ) 1

structure Symbol where
  ss : ℝ
  sx : ℝ
  xx : ℝ

def Symbol.val (m : Symbol) (u v : ℝ) := m.ss*u^2+2*m.sx*u*v+m.xx*v^2

def symbol (k s x y v w : ℝ) : Symbol :=
  let f := h s y
  ⟨s^2*k*f^2*N s x y w,
    -2*s^2*k*x*(1-x)*f^2*w*v,
    16*x*(1-x)*f*P k s x y v⟩

def coeff (c l s x : ℝ) (p : Jet) :=
  symbol (K c l s) s x p.y (p.y+2*s*p.a) (p.y+4*x*p.b)

def rest (c l s x y u b : ℝ) :=
  expand (K c l s) (D c l s) (H c l s) s x y (y+2*s*u) b (-y+4*s*u) b b

theorem principal (c l s x : ℝ) (p : Jet) :
    let M := coeff c l s x p
    eqn c l s x p = M.ss*p.c + M.sx*p.d + M.xx*p.e + rest c l s x p.y p.a p.b := by
  simp only [coeff,symbol,eqn,expand,rest]
  ring

def diagonal (k s x y u t : ℝ) := h s y * s^2*k*u^2 + 16*x*(1-x)*t^2

theorem lower_square (k s x y v w u t : ℝ) :
    (symbol k s x y v w).val u t =
      h s y * gap s x y * diagonal k s x y u t +
      s*k*(1-x)*h s y ^ 2 * (s*w*u - 2*x*v*t)^2 := by
  simp only [Symbol.val,symbol,N,P,diagonal]
  ring

theorem upper_square (k s x y v w u t : ℝ) :
    mass k s x y v w * diagonal k s x y u t =
      (symbol k s x y v w).val u t +
      s*x*h s y * (k*s*h s y*v*u/2 + 4*(1-x)*w*t)^2 := by
  simp only [Symbol.val,symbol,N,P,mass,diagonal]
  ring

theorem determinant (k s x y v w : ℝ) :
    let M := symbol k s x y v w
    M.ss*M.xx-M.sx^2 =
      16*s^2*k*x*(1-x)*h s y^2*gap s x y*mass k s x y v w := by
  simp only [symbol,N,P,mass]
  ring

variable {c l s x y k : ℝ}

theorem h_pos (hs : s ∈ I) (y : ℝ) : 0 < h s y := by
  have h0 := hs.1
  unfold h
  positivity

theorem compare (hk : 0 ≤ k) (hs : s ∈ I) (hx : x ∈ I) (y v w u t : ℝ) :
    h s y * gap s x y * diagonal k s x y u t ≤ (symbol k s x y v w).val u t ∧
    (symbol k s x y v w).val u t ≤ mass k s x y v w * diagonal k s x y u t := by
  have h0 := hs.1
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr hx.2
  have hp := h_pos hs y
  constructor
  · rw [lower_square]
    exact le_add_of_nonneg_right (by positivity)
  · rw [upper_square]
    exact le_add_of_nonneg_right (by positivity)

end Submission.Lib.CliffordSquare
