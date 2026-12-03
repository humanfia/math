/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticDefs.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnalyticDefs.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0379, commit 0d4e209c639bc053dd5d9470399f9563b10056cf.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/Defs.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Mathlib

/-!
# Interface of the analytic assembly for o103

Written by session x0379 for o103 (`br3_critical_aspect_plane_certificate`),
from the supplied paper (Sections 6–8) and the frozen statements of o079 and
o103.  Mathlib only.

* `PlaneTheorem` is the frozen statement of o079
  (`Submission.br3_characteristic_plane_affine_decomposition`), written as a
  proposition.  o103 has no such hypothesis and o079 is not accepted yet, so
  the assembly takes it as an argument; once o079 is accepted its theorem
  closes this argument.
* `ClockSetting m` is a sorted-clock presentation of the four certificate
  clocks `0, 1, m, 1+m` to which o079 applies (strictly increasing clocks).
  For `m ≠ 1` it is a permutation of the four rates; for `m = 1` the two
  middle rates are grouped, and each certificate middle rate is half of the
  grouped rate.
* `PlaneData γ β m σ` is everything the finite construction has to deliver:
  a Lipschitz information profile with o079's hypotheses on the depth domain,
  the path `b`, the time profile `S`, the root level `τ`, the obstacle and
  contact relations, the X-prefix gain at the path, and the rate rules at
  affine blow-up points.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open MeasureTheory Filter Topology

/-- The frozen statement of o079, verbatim. -/
def PlaneTheorem : Prop :=
  ∀ n:ℕ,2 ≤ n → ∀ c:Fin n → ℝ,StrictMono c → ∀ E:Finset (Fin n × Fin n),(∀ e ∈ E,e.1 < e.2) → ∀ d:Fin (n+1) → ℝ,(∀ j,0 ≤ d j) → ∀ (K:NNReal) (f:(Fin (n+1) → ℝ) → ℝ),LipschitzWith K f → ∀ (C:Set (Fin (n+1) → ℝ)),C = ({z | ∀ j k:Fin n,(j,k) ∈ E → z k.castSucc - z j.castSucc ≤ (c k - c j)*z (Fin.last n)}) → ∀ (Dm:Set (Fin (n+1) → ℝ)),Dm = ({z | z ∈ C ∧ z (Fin.last n) ∈ Set.Ioo (0:ℝ) 1}) → ∀ (W:Set (ℝ × ℝ)),W = ({q | q.2 ∈ Set.Ioo (0:ℝ) 1}) → ∀ (P:(ℝ × ℝ) → Fin (n+1) → ℝ),P = (fun q => Fin.snoc (fun j => q.1+c j*q.2) q.2) → (∀ (z:Fin (n+1) → ℝ) (j:Fin (n+1)) (t:ℝ),z ∈ Dm → 0 ≤ t → z+t • Pi.single j 1 ∈ Dm → 0 ≤ f (z+t • Pi.single j 1) - f z ∧ f (z+t • Pi.single j 1) - f z ≤ d j*t) → (∀ (z:Fin (n+1) → ℝ) (j k:Fin (n+1)) (t s:ℝ),j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm → z+t • Pi.single j 1 ∈ Dm → z+s • Pi.single k 1 ∈ Dm → z+t • Pi.single j 1+s • Pi.single k 1 ∈ Dm → f (z+t • Pi.single j 1+s • Pi.single k 1) - f (z+t • Pi.single j 1) - f (z+s • Pi.single k 1)+f z ≤ 0) → ∃ (a:Fin n → (ℝ × ℝ) → ℝ) (D:(ℝ × ℝ) → ℝ) (ν:Fin n → Fin n → MeasureTheory.Measure (ℝ × ℝ)) (σ:Fin n → MeasureTheory.Measure (ℝ × ℝ)) (h:ℕ → ℝ),(∀ j,Measurable (a j)) ∧ Measurable D ∧ (∀ j q,0 ≤ a j q ∧ a j q ≤ d j.castSucc) ∧ (∀ q,0 ≤ D q ∧ D q ≤ d (Fin.last n)) ∧ (∀ j k,ν j k = ν k j) ∧ (∀ j,ν j j = 0) ∧ (∀ j k (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → ν j k Q < ⊤) ∧ (∀ j (Q:Set (ℝ × ℝ)),IsCompact Q → Q ⊆ W → σ j Q < ⊤) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,f (P q)*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j,a j q)*φ q) ∧ (∫ q,f (P q)*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j,c j*a j q)+D q)*φ q) ∧ (∀ j,(∫ q,a j q*(fderiv ℝ φ q) (-c j,1)) = (∫ q,φ q ∂σ j)+∑ k,(c k - c j)*(∫ q,φ q ∂ν j k)) ∧ (∫ q,D q*(fderiv ℝ φ q) (1,0)) = ∑ j,∫ q,φ q ∂σ j) ∧ (∀ l,0 < h l) ∧ Filter.Tendsto h Filter.atTop (nhds (0:ℝ)) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,∀ R ε:ℝ,0 < R → 0 < ε → ∀ᶠ l in Filter.atTop,∀ ξ:Fin (n+1) → ℝ,ξ ∈ C → ‖ξ‖ ≤ R → |(f (P q+h l • ξ) - f (P q)) / h l - ((∑ j,a j q*ξ j.castSucc)+D q*ξ (Fin.last n))| ≤ ε)

/-- The four certificate clocks `0, 1, m, 1+m`. -/
def certClock (m : ℝ) : Fin 4 → ℝ := ![0, 1, m, 1 + m]

/-- The open strip of label times. -/
def strip : Set (ℝ × ℝ) := {q | q.2 ∈ Set.Ioo (0:ℝ) 1}

/-- A presentation of the certificate clocks by strictly increasing clocks,
to which o079 applies.  Certificate rate `j` is `ω j` times sorted rate `ι j`. -/
structure ClockSetting (m : ℝ) where
  n : ℕ
  two_le : 2 ≤ n
  c : Fin n → ℝ
  mono : StrictMono c
  E : Finset (Fin n × Fin n)
  E_lt : ∀ e ∈ E, e.1 < e.2
  d : Fin (n + 1) → ℝ
  d_nonneg : ∀ j, 0 ≤ d j
  ι : Fin 4 → Fin n
  ω : Fin 4 → ℝ
  clock : ∀ j, c (ι j) = certClock m j
  weight_sum : ∀ k, ∑ j ∈ Finset.univ.filter (fun j => ι j = k), ω j = 1
  weight_nonneg : ∀ j, 0 ≤ ω j
  weight_cap : ∀ j, ω j * d (ι j).castSucc ≤ 1
  first : ((ι 0 : Fin n) : ℕ) = 0
  first_weight : ω 0 = 1
  last : ((ι 3 : Fin n) : ℕ) = n - 1
  last_weight : ω 3 = 1

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

/-- The cone of admissible displacements (o079's `C`). -/
def cone : Set (Fin (σ.n + 1) → ℝ) :=
  {z | ∀ j k : Fin σ.n, (j, k) ∈ σ.E →
    z k.castSucc - z j.castSucc ≤ (σ.c k - σ.c j) * z (Fin.last σ.n)}

/-- The depth domain with label time in `(0,1)` (o079's `Dm`). -/
def domain : Set (Fin (σ.n + 1) → ℝ) :=
  {z | z ∈ σ.cone ∧ z (Fin.last σ.n) ∈ Set.Ioo (0:ℝ) 1}

/-- The characteristic plane (o079's `P`). -/
noncomputable def plane (q : ℝ × ℝ) : Fin (σ.n + 1) → ℝ :=
  Fin.snoc (fun j => q.1 + σ.c j * q.2) q.2

/-- The certificate rates read off a sorted gradient. -/
def certRate (A : Fin σ.n → ℝ) (j : Fin 4) : ℝ := σ.ω j * A (σ.ι j)

end ClockSetting

/-- An affine blow-up of `f` at `z` with gradient `(a, D)` along a sequence of
positive scales tending to zero, uniformly on bounded parts of the cone
(the form of o079's last conclusion). -/
def IsBlowup {m : ℝ} (σ : ClockSetting m) (f : (Fin (σ.n + 1) → ℝ) → ℝ)
    (z : Fin (σ.n + 1) → ℝ) (a : Fin σ.n → ℝ) (D : ℝ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ l, 0 < h l) ∧ Tendsto h atTop (𝓝 0) ∧
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in atTop, ∀ ξ : Fin (σ.n + 1) → ℝ,
      ξ ∈ σ.cone → ‖ξ‖ ≤ R →
      |(f (z + h l • ξ) - f z) / h l - ((∑ j, a j * ξ j.castSucc) + D * ξ (Fin.last σ.n))| ≤ ε

/-- The four closure inequalities of the frozen certificate, for certificate
rates `a` (in the order `x, y, w, z`) and time rate `s`. -/
def ClosureIneqs (m s : ℝ) (a : Fin 4 → ℝ) : Prop :=
  ∀ x z B F : ℝ, x = a 0 → z = a 3 → B = (∑ j, a j) - 2 →
    F = (∑ j, certClock m j * a j) - m →
    (0 < x → z < 1 → 1 + s ≤ F - (1 + m) / 2 * B) ∧
    (0 < x → 1 + s ≤ F + (1 + m) * (1 - z)) ∧
    (z < 1 → 1 + s ≤ F - (1 + m) * B + (1 + m) * x) ∧
    (0 < x → z < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ (1 + m) / 2 →
      1 + s ≤ F - v * B + ((1 + m) - v) * (1 - z))

/-- Everything the finite construction supplies to the analytic assembly. -/
structure PlaneData (γ β m : ℝ) (σ : ClockSetting m) where
  /-- Lipschitz constant of the profile. -/
  K : NNReal
  /-- The limiting information profile, extended to the whole space. -/
  f : (Fin (σ.n + 1) → ℝ) → ℝ
  lip : LipschitzWith K f
  /-- Coordinate increments: nonnegative and bounded by the capacities. -/
  inc : ∀ (z : Fin (σ.n + 1) → ℝ) (j : Fin (σ.n + 1)) (t : ℝ), z ∈ σ.domain → 0 ≤ t →
    z + t • Pi.single j 1 ∈ σ.domain →
    0 ≤ f (z + t • Pi.single j 1) - f z ∧ f (z + t • Pi.single j 1) - f z ≤ σ.d j * t
  /-- Nonpositive mixed rectangle differences. -/
  mix : ∀ (z : Fin (σ.n + 1) → ℝ) (j k : Fin (σ.n + 1)) (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s →
    z ∈ σ.domain → z + t • Pi.single j 1 ∈ σ.domain → z + s • Pi.single k 1 ∈ σ.domain →
    z + t • Pi.single j 1 + s • Pi.single k 1 ∈ σ.domain →
    f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
      f (z + s • Pi.single k 1) + f z ≤ 0
  /-- Lipschitz constant of the path and the time profile. -/
  Kp : NNReal
  /-- The contact path `i = b(u)`. -/
  b : ℝ → ℝ
  /-- The limiting time profile. -/
  S : ℝ → ℝ
  lip_b : LipschitzWith Kp b
  lip_S : LipschitzWith Kp S
  /-- The limiting root level. -/
  τ : ℝ
  b_range : ∀ u ∈ Set.Ioo (0:ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m
  deriv_ae : ∀ᵐ u ∂volume.restrict (Set.Ioo (0:ℝ) 1),
    0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv S u ∧ deriv S u ≤ 1
  /-- The universal rate bound on matched apertures. -/
  obstacle : ∀ q ∈ strip, 0 ≤ q.1 → q.1 + (1 + m) * q.2 ≤ 1 + m →
    2 * q.1 + (1 - γ) * m * q.2 + 2 * S q.2 - β * q.2 ≤ f (σ.plane q) - τ
  /-- Saturation on the path. -/
  contact : ∀ u ∈ Set.Ioo (0:ℝ) 1,
    f (σ.plane (b u, u)) - τ = 2 * b u + (1 - γ) * m * u + 2 * S u - β * u
  /-- The X-prefix gain at every path point. -/
  xgain : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∃ μ : ℝ, 0 < μ ∧ ∀ d : ℝ, 0 ≤ d → d ≤ μ →
    γ * d ≤ f (σ.plane (b u, u) + d • Pi.single (σ.ι 0).castSucc 1) - f (σ.plane (b u, u))
  /-- The rate rules at affine blow-up points of the strict aperture region. -/
  rates : ∀ᵐ q ∂volume.restrict strip, 0 < q.1 → q.1 + (1 + m) * q.2 < 1 + m →
    ∀ (a : Fin σ.n → ℝ) (D : ℝ), IsBlowup σ f (σ.plane q) a D →
      ClosureIneqs m (deriv S q.2) (σ.certRate a)

/-- The conclusion of o103 after its existential quantifiers, verbatim. -/
def Certificate (γ β m L : ℝ) (c : Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (K : NNReal)
    (a : Fin 4 → (ℝ × ℝ) → ℝ) (D Φ : (ℝ × ℝ) → ℝ) (b S : ℝ → ℝ) : Prop :=
  LipschitzWith K Φ ∧ LipschitzWith K b ∧ LipschitzWith K S ∧ (∀ j,Measurable (a j)) ∧ Measurable D ∧ (∃ M:ℝ,∀ q,(∀ j,0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) ∧ (∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q,Φ q*(fderiv ℝ φ q) (1,0)) = -(∫ q,(∑ j,a j q)*φ q) ∧ (∫ q,Φ q*(fderiv ℝ φ q) (0,1)) = -(∫ q,((∑ j,c j*a j q)+D q)*φ q) ∧ ((∀ q,0 ≤ φ q) → (∫ q,a 3 q*(fderiv ℝ φ q) (-L,1)) ≤ (∫ q,D q*(fderiv ℝ φ q) (1,0)))) ∧ (∀ Q:Set (ℝ × ℝ),IsCompact Q → Q ⊆ W → ∃ M:ℝ,∀ φ:(ℝ × ℝ) → ℝ,ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q,|φ q| ≤ 1) → (∀ j,|(∫ q,a j q*(fderiv ℝ φ q) (-c j,1))| ≤ M) ∧ |(∫ q,D q*(fderiv ℝ φ q) (1,0))| ≤ M) ∧ (∀ u ∈ Set.Ioo (0:ℝ) 1,0 ≤ b u ∧ b u+L*u ≤ L) ∧ (∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1),0 ≤ -deriv b u ∧ -deriv b u ≤ L ∧ 0 < deriv S u ∧ deriv S u ≤ 1) ∧ (∀ q ∈ W,0 ≤ q.1 → q.1+L*q.2 ≤ L → 2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ Φ q) ∧ (∀ u ∈ Set.Ioo (0:ℝ) 1,Φ (b u,u) = 2*b u+(1-γ)*m*u+2*S u-β*u) ∧ (∀ᵐ q ∂MeasureTheory.volume.restrict W,0 < q.1 → q.1+L*q.2 < L → ∀ x z s B F:ℝ,x = a 0 q → z = a 3 q → s = deriv S q.2 → B = (∑ j,a j q)-2 → F = (∑ j,c j*a j q)-m → (0 < x → z < 1 → 1+s ≤ F-L/2*B) ∧ (0 < x → 1+s ≤ F+L*(1-z)) ∧ (z < 1 → 1+s ≤ F-L*B+L*x) ∧ (0 < x → z < 1 → ∀ v:ℝ,0 ≤ v → v ≤ L/2 → 1+s ≤ F-v*B+(L-v)*(1-z))) ∧ (∀ l:ℝ,0 < l → l < min 1 m → ∀ u ∈ Set.Ioo (0:ℝ) 1,∃ e:ℝ,0 < e ∧ e < u ∧ ∀ᵐ h ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) e),γ*l*h ≤ ∫ i in Set.Icc (b u) (b u+l*h),a 0 (i,u-h))

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
