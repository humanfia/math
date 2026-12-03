-- Adapted from this LOT tree, obligation o084 (br3_gevrey_unit_population_moment),
-- session x0326, branch x0326, commit 9fd7d1a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/Systems.lean
-- (itself adapted from o060 session x0229, commit 6748492, as noted below).
-- Only the namespace and the module paths were changed.
import Submission.Obl.br3_packet_preliminary_rate.Interface

-- Adapted from this tree's obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- branch x0229, commit 6748492, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Systems.lean
-- (session x0229). Only the namespace and the module paths were changed.

/-!
# Packet systems, endpoint laws, scores and the growth statement

This file fixes the objects of the packet growth argument (paper, Sections 9-11) in
the finite-synthesis setting of o060.

* A `PacketSystem` has a precision `ε`, a frequency `lam` (Planck depth
  `H_P = log lam / log (1/ε)`), a duration `t`, a phase `(σ, ζ, Φ)`, a root synthesis
  (atoms at time `1/2`, scale `ρ₀ = lam^(-1/2)`, coefficients `co`) and a finite family
  of observation sites at depth `t` (time `c`, velocity center `W`, position `Y`,
  window `ψ`, scale `ρ_t = ε^((H_P - t)/2)`).
* Time boxes at depth `t` are the dyadic intervals of length `2^(-n_t)`,
  `n_t = ⌈t log₂ (1/ε)⌉`; these are nested across depths and lie in `[0,1]`.
* An aperture records a time box, an orientation, a velocity rectangle of widths
  `ε^b, ε^a` and a rectangle of widths `ε^(b+t), ε^(a+t)` for the position transported
  to the box center, with `0 ≤ b ≤ a ≤ (H_P - t)/2`.  (The horizon `L` of the paper is
  `H_P` throughout; this is preserved by localization.)
* The score of a finite law on sites and apertures is
  `H(O) + ½ H(O|D) + (3/2) E log m_O + (ℓ/2) E w_γ(D)` in natural units.
* `PacketGrowth γ β`: for every class of bounds and `ν > 0` there is a precision
  threshold below which every endpoint score is at most `(K + (β + ν) t) ℓ`, for every
  `K` bounding the coefficient root scores (`RootBoundedS`).

The main theorem needs `PacketGrowth γ (γ/2 + ν)` for every `ν > 0`; see `Growth.lean`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators

/-- Phase hypotheses with a general sequence `A` of bounds for the derivatives of
`(v, p) ↦ ∂_p ζ(v, p)`. -/
def PhaseClass (a₀ a₁ : ℝ) (A : ℕ → ℝ) (σ : ℝ) (ζ : E2 → E2 → E2)
    (Φ : ℝ → E2 → E2 → ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) ∧
  (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
    σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
  (∀ (k : ℕ) (q : E2 × E2),
    ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A k) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

/-- The bounds defining a class of packet systems. -/
structure ClassBounds where
  /-- lower ellipticity -/
  a₀ : ℝ
  /-- upper ellipticity -/
  a₁ : ℝ
  /-- bounds for the derivatives of `∂_p ζ` -/
  A : ℕ → ℝ
  /-- radius bound for centers and window supports -/
  R : ℝ
  /-- bounds for the derivatives of windows -/
  M : ℕ → ℝ
  /-- number of colors of the separation colorings -/
  J : ℕ
  /-- range of the Planck depth -/
  Hlo : ℝ
  /-- range of the Planck depth -/
  Hhi : ℝ
  /-- lower bound for the duration -/
  tlo : ℝ

/-- Nondegenerate class bounds. -/
def ClassBounds.Valid (B : ClassBounds) : Prop :=
  0 < B.a₀ ∧ 0 < B.tlo ∧ B.tlo ≤ B.Hlo ∧ B.Hlo ≤ B.Hhi ∧ 1 ≤ B.R ∧ 0 < B.J ∧
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k, B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3

/-- A packet system: precision, frequency, duration, phase, root synthesis and
observation sites. -/
structure PacketSystem where
  /-- precision -/
  ε : ℝ
  /-- frequency -/
  lam : ℝ
  /-- duration (depth of the observation sites) -/
  t : ℝ
  /-- sign of the phase -/
  σ : ℝ
  /-- gradient map -/
  ζ : E2 → E2 → E2
  /-- phase -/
  Φ : ℝ → E2 → E2 → ℝ
  /-- number of root atoms -/
  n : ℕ
  /-- velocity centers of the atoms -/
  V : Fin n → E2
  /-- position centers of the atoms (at the root time `1/2`) -/
  X : Fin n → E2
  /-- windows of the atoms -/
  η : Fin n → E2 → ℂ
  /-- coefficients of the atoms -/
  co : Fin n → ℂ
  /-- colors of the atoms -/
  col : Fin n → ℕ
  /-- number of observation sites -/
  m : ℕ
  /-- times of the sites -/
  c : Fin m → ℝ
  /-- velocity centers of the sites -/
  W : Fin m → E2
  /-- positions of the sites (at their own times) -/
  Y : Fin m → E2
  /-- windows of the sites -/
  ψ : Fin m → E2 → ℂ
  /-- colors of the sites -/
  scol : Fin m → ℕ

/-- An endpoint aperture: time box, orientation, rectangle centers and depths. -/
structure Aperture where
  /-- index of the time box -/
  k : ℤ
  /-- orientation -/
  U : E2 →ₗᵢ[ℝ] E2
  /-- center of the velocity rectangle -/
  z : E2
  /-- center of the position rectangle -/
  w : E2
  /-- smaller depth (long side `ε^b`) -/
  b : ℝ
  /-- larger depth (short side `ε^a`) -/
  a : ℝ

namespace PacketSystem

variable (S : PacketSystem)

/-- `ℓ = log (1/ε)`. -/
noncomputable def ℓ : ℝ := Real.log (1 / S.ε)

/-- The Planck depth `H_P = log lam / ℓ`. -/
noncomputable def HP : ℝ := Real.log S.lam / S.ℓ

/-- The root scale `ρ₀ = lam^(-1/2)`. -/
noncomputable def ρ0 : ℝ := S.lam ^ (-(1 : ℝ) / 2)

/-- The velocity scale at depth `t`: `ρ_t = lam^(-1/2) ε^(-t/2) = ε^((H_P - t)/2)`. -/
noncomputable def ρt : ℝ := S.lam ^ (-(1 : ℝ) / 2) * S.ε ^ (-(S.t / 2))

/-- The position scale at depth `t`: `σ_t = (lam ρ_t)⁻¹ = lam^(-1/2) ε^(t/2)`. -/
noncomputable def σt : ℝ := S.lam ^ (-(1 : ℝ) / 2) * S.ε ^ (S.t / 2)

/-- The dyadic exponent of the time boxes at depth `t`. -/
noncomputable def nt : ℕ := ⌈S.t * Real.logb 2 (1 / S.ε)⌉₊

/-- The time box (index) of a time in `[0,1]`; the last box is closed. -/
noncomputable def box (x : ℝ) : ℤ := min ⌊x * 2 ^ S.nt⌋ (2 ^ S.nt - 1)

/-- The center of a time box. -/
noncomputable def boxCenter (k : ℤ) : ℝ := ((k : ℝ) + 1 / 2) / 2 ^ S.nt

/-- The root synthesis. -/
noncomputable def input : E2 → ℂ := synth S.lam S.ρ0 S.Φ S.V S.X S.η S.co

/-- The pairing of a site with an input `f`, normalized by `ρ_t⁻¹`. -/
noncomputable def pairing (O : Fin S.m) (f : E2 → ℂ) : ℂ :=
  ((S.ρt⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
    S.ψ O (S.ρt⁻¹ • (v - S.W O)) * f v

/-- The mass of a site: the squared pairing with the root synthesis. -/
noncomputable def mass (O : Fin S.m) : ℝ := ‖S.pairing O S.input‖ ^ 2

/-- The position of a site transported to the center of its time box. -/
noncomputable def refPos (O : Fin S.m) : E2 :=
  S.Y O + (S.boxCenter (S.box (S.c O)) - S.c O) • S.W O

/-- Membership of a system in the class with bounds `B`. -/
def InClass (B : ClassBounds) : Prop :=
  0 < S.ε ∧ S.ε < 1 ∧ 1 < S.lam ∧ B.Hlo ≤ S.HP ∧ S.HP ≤ B.Hhi ∧ B.tlo ≤ S.t ∧ S.t ≤ S.HP ∧
  PhaseClass B.a₀ B.a₁ B.A S.σ S.ζ S.Φ ∧
  (∀ i, S.col i < B.J) ∧
  (∀ i j, i ≠ j → S.col i = S.col j → S.ρ0 ≤ ‖S.V i - S.V j‖ ∨ S.ρ0 ≤ ‖S.X i - S.X j‖) ∧
  (∀ i, ‖S.V i‖ ≤ B.R ∧ ‖S.X i‖ ≤ B.R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.η i) ∧
    (∀ v, S.η i v ≠ 0 → ‖v‖ ≤ B.R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (S.η i) v‖ ≤ B.M k) ∧
  (∀ O, S.scol O < B.J) ∧
  (∀ O O', O ≠ O' → S.scol O = S.scol O' → S.box (S.c O) = S.box (S.c O') →
    S.ρt ≤ ‖S.W O - S.W O'‖ ∨ S.σt ≤ ‖S.refPos O - S.refPos O'‖) ∧
  (∀ O, S.c O ∈ Set.Icc 0 1 ∧ ‖S.W O‖ ≤ B.R ∧ ‖S.Y O‖ ≤ B.R ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.ψ O) ∧ (∀ v, S.ψ O v ≠ 0 → ‖v‖ ≤ B.R) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k (S.ψ O) v‖ ≤ B.M k)

/-- Admissible endpoint aperture depths. -/
def Admissible (D : Aperture) : Prop := 0 ≤ D.b ∧ D.b ≤ D.a ∧ D.a ≤ (S.HP - S.t) / 2

/-- Compatibility of a site with an aperture. -/
def Compat (O : Fin S.m) (D : Aperture) : Prop :=
  S.box (S.c O) = D.k ∧ InRect D.U D.z (S.ε ^ D.b) (S.ε ^ D.a) (S.W O) ∧
    InRect D.U D.w (S.ε ^ (D.b + S.t)) (S.ε ^ (D.a + S.t)) (S.refPos O)

/-- An endpoint law: a finite probability table on sites and aperture labels, supported
on admissible compatible pairs with positive mass. -/
def EndpointLaw {k : ℕ} (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) : Prop :=
  (∀ O j, 0 ≤ π O j) ∧ (∑ O, ∑ j, π O j) = 1 ∧
    ∀ O j, 0 < π O j → S.Admissible (D j) ∧ S.Compat O (D j) ∧ 0 < S.mass O

/-- The endpoint score in natural units:
`H(O) + ½ H(O|D) + (3/2) E log m_O + (ℓ/2) E w_γ(D)`. -/
noncomputable def scoreNat (γ : ℝ) {k : ℕ} (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) : ℝ :=
  (∑ O, Real.negMulLog (∑ j, π O j)) +
    (1 / 2 : ℝ) * (∑ O, ∑ j, π O j * Real.log ((∑ O', π O' j) / π O j)) +
    (3 / 2 : ℝ) * (∑ O, ∑ j, π O j * Real.log (S.mass O)) +
    (S.ℓ / 2) * (∑ O, ∑ j, π O j * apWeight γ (D j).b (D j).a)

/-- `K` (in units of `ℓ`) bounds every coefficient root score and the norm option. -/
def RootBoundedS (γ K : ℝ) : Prop :=
  (∀ (k : ℕ) (q : Fin S.n → Fin k → ℝ) (U : Fin k → (E2 →ₗᵢ[ℝ] E2)) (z w : Fin k → E2)
      (b a : Fin k → ℝ),
      (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j) = 1 →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2) →
      (∀ i j, 0 < q i j → S.co i ≠ 0 ∧
        InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
        InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) →
      rootScoreNat q S.co γ S.ℓ b a ≤ K * S.ℓ) ∧
  (3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2) ≤ K * S.ℓ

end PacketSystem

/-- **Packet growth at rate `β`.**  For every class and every `ν > 0` there is a
precision threshold below which the endpoint score of every system of the class is at
most `K + (β + ν) t` (in units of `ℓ`), for every coefficient root bound `K`. -/
def PacketGrowth (γ β : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ ν : ℝ, 0 < ν → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ → ∀ K : ℝ, S.RootBoundedS γ K →
    ∀ (k : ℕ) (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture), S.EndpointLaw π D →
    S.scoreNat γ π D ≤ (K + (β + ν) * S.t) * S.ℓ

end Submission.Obl.br3_packet_preliminary_rate
