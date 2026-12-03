/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Composition.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o133, session x0476, branch x0476
at af0f2896985e6bdce002d543f8a78aa79a492903, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Global/Composition.lean.
The model is imported from accepted o110; these are the inherited finite
composition and selection calculations. The physical contracts are not asserted.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Basic

/-!
# The composition contract (paper, Proposition 10.1)

`CompositionData T` records what finite composition at one cut produces for an
endpoint test `T` (system at duration `t`, law, root bound `K`): a finite law `p`
on geometric localizers `J` (with their tags), and for each `J`

* a local test `loc J` (the retained winning superposition, rescaled; duration
  `t - r`, same precision),
* the whole and retained class sizes `Nall J ≥ N J ≥ 1`, the coefficient mass
  bin `m J > 0` and the cap-maximum bin `g J`.

All depths are in units of `ℓ = log (1/ε)`; `log_ε x = log x / ℓ`.
With `A J = log_ε N + (3/2) log_ε m + g/2` and
`K* = H(J) + b* + E[log_ε Nall + (3/2) log_ε m + g/2]`, the contract
`IsRel` (a cut at `r = t - d > 0`) asserts, up to the error `R`:

1. the local root comparison `K_J ≤ A_J + R` (rootBound of the local test);
2. the score split `P_t ≤ H(J) + b* + E P_J + R`;
3. an earlier test of the same input at duration `r` on the whole classes with
   score `≥ K* - R`, and one on the retained classes with score
   `≥ K* - (3/2) E log_ε (Nall/N) - R`.

`IsRoot` is the same at `r = 0`, where the earlier tests are coefficient-root
tests of the input; the retained one uses only smaller depths `≥ b*`.
`IsoData` (cuts with `b* = 0`) adds the isotropic facts used by the
non-forced boundary alternative, and `OffBoundary` the local transport bound of
Lemma 10.3.  These are statements about actual tests; nothing here is assumed
about the rate.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

/-- The output of finite composition for one endpoint test. -/
structure CompositionData (T : ScoreTest) where
  /-- number of (tagged) localizers -/
  nJ : ℕ
  /-- the localizer marginal -/
  p : Fin nJ → ℝ
  /-- the local tests -/
  loc : Fin nJ → ScoreTest
  /-- whole class sizes -/
  Nall : Fin nJ → ℝ
  /-- retained class sizes -/
  N : Fin nJ → ℝ
  /-- coefficient mass bins -/
  m : Fin nJ → ℝ
  /-- cap maximum bins -/
  g : Fin nJ → ℝ

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

/-- `H(J)` in units of `ℓ`. -/
noncomputable def Hloc : ℝ := (∑ J, Real.negMulLog (C.p J)) / T.system.ℓ

/-- `A_J = log_ε N + (3/2) log_ε m + g/2`. -/
noncomputable def A (J : Fin C.nJ) : ℝ :=
  Real.log (C.N J) / T.system.ℓ + (3 / 2 : ℝ) * (Real.log (C.m J) / T.system.ℓ) + C.g J / 2

/-- The whole-class value `log_ε Nall + (3/2) log_ε m + g/2`. -/
noncomputable def Aall (J : Fin C.nJ) : ℝ :=
  Real.log (C.Nall J) / T.system.ℓ + (3 / 2 : ℝ) * (Real.log (C.m J) / T.system.ℓ) + C.g J / 2

/-- `d₁(J) = log_ε (Nall/N)`. -/
noncomputable def d1 (J : Fin C.nJ) : ℝ := C.Aall J - C.A J

/-- `K*_r = H(J) + b* + E[Aall]`. -/
noncomputable def Kstar (bstar : ℝ) : ℝ := C.Hloc + bstar + ∑ J, C.p J * C.Aall J

/-- The common part of the contract at any cut. -/
def IsBase (γ : ℝ) (B' : ClassBounds) (d bstar R : ℝ) : Prop :=
  (∀ J, 0 ≤ C.p J) ∧ (∑ J, C.p J) = 1 ∧
  (∀ J, 0 < C.p J →
    (C.loc J).Valid B' γ ∧ (C.loc J).system.t = d ∧ (C.loc J).system.ε = T.system.ε ∧
    1 ≤ C.N J ∧ C.N J ≤ C.Nall J ∧ 0 < C.m J ∧ (C.loc J).rootBound ≤ C.A J + R) ∧
  T.nscore γ ≤ C.Hloc + bstar + (∑ J, C.p J * (C.loc J).nscore γ) + R

/-- Composition at a cut `r = t - d > 0`: earlier tests of the same input at duration
`r`, in the class `Bₑ`, on the whole and on the retained classes. -/
def IsRel (γ : ℝ) (B' Bₑ : ClassBounds) (d bstar R : ℝ) : Prop :=
  C.IsBase γ B' d bstar R ∧
  (∃ Tall : ScoreTest, Tall.Valid Bₑ γ ∧ (PacketSystem.SameInput T.system) Tall.system ∧
    Tall.system.t = T.system.t - d ∧ Tall.rootBound = T.rootBound ∧
    C.Kstar bstar - R ≤ Tall.nscore γ) ∧
  (∃ Tret : ScoreTest, Tret.Valid Bₑ γ ∧ (PacketSystem.SameInput T.system) Tret.system ∧
    Tret.system.t = T.system.t - d ∧ Tret.rootBound = T.rootBound ∧
    C.Kstar bstar - (3 / 2 : ℝ) * (∑ J, C.p J * C.d1 J) - R ≤ Tret.nscore γ)

/-- Composition down to the root `r = 0`: the earlier tests are coefficient-root
tests of the input; the retained one uses only smaller depths at least `b*`. -/
def IsRoot (γ : ℝ) (B' : ClassBounds) (bstar R : ℝ) : Prop :=
  C.IsBase γ B' T.system.t bstar R ∧
  (∃ Q : RootTest T.system, Q.Valid ∧ C.Kstar bstar - R ≤ Q.score γ / T.system.ℓ) ∧
  (∃ Q : RootTest T.system, Q.Valid ∧ Q.WidthsGe bstar ∧
    C.Kstar bstar - (3 / 2 : ℝ) * (∑ J, C.p J * C.d1 J) - R ≤ Q.score γ / T.system.ℓ)

/-- The isotropic facts at a cut with `b* = 0` (paper, proof of Proposition 10.4):
with `v = u_r = (H_P - r)/2`, every cap maximum is at least `2v - R`; nearly
isotropic local root tests obey the near-isotropic bound; and there is an exact
isotropic earlier test (all apertures of width `u_r`) on the retained classes. -/
def IsoData (γ : ℝ) (Bₑ : ClassBounds) (d R : ℝ) : Prop :=
  let v := (T.system.HP - (T.system.t - d)) / 2
  (∀ J, 0 < C.p J → 2 * v - R ≤ C.g J) ∧
  (∀ J, 0 < C.p J → ∀ α : ℝ, 0 ≤ α → ∀ Q : RootTest (C.loc J).system, Q.Valid →
    Q.WidthsGe (v - α) →
    Q.score γ / T.system.ℓ ≤
      Real.log (C.N J) / T.system.ℓ + (3 / 2 : ℝ) * (Real.log (C.m J) / T.system.ℓ) +
        v + 2 * α + R) ∧
  (∃ Tiso : ScoreTest, Tiso.Valid Bₑ γ ∧ (PacketSystem.SameInput T.system) Tiso.system ∧
    Tiso.system.t = T.system.t - d ∧ Tiso.rootBound = T.rootBound ∧
    (∀ O j, 0 < Tiso.law O j → (Tiso.aperture j).b = v ∧ (Tiso.aperture j).a = v) ∧
    C.Hloc + (∑ J, C.p J * (Real.log (C.N J) / T.system.ℓ +
        (3 / 2 : ℝ) * (Real.log (C.m J) / T.system.ℓ) + v)) - R ≤ Tiso.nscore γ)

/-- The local transport bound of Lemma 10.3 for an off-boundary cut of duration
`d = 2h`: every local score is at most `A_J + γ d / 2 + R`. In the contract it is
asserted for fixed-shape laws (`b ∈ [b*, b* + R]`, `a ∈ [a*, a* + R]`) with
`a* + d + 2R ≤ u_r`, and it uses the positive transport hypothesis. -/
def OffBoundary (γ d R : ℝ) : Prop :=
  ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤ C.A J + γ * d / 2 + R

end CompositionData

/-- **Composition contract at positive cuts.** For every valid class, local
duration `d > 0` and earlier lower bound `rmin > 0`, and every error `R > 0`,
there are enlarged classes and a precision threshold such that every test of the
class whose labels have smaller depth at least `b*` admits composition data. -/
def CompositionRelContract (γ : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ d : ℝ, 0 < d → ∀ rmin : ℝ, 0 < rmin →
    ∀ R : ℝ, 0 < R →
    ∃ B' Bₑ : ClassBounds, B'.Valid ∧ Bₑ.Valid ∧ B'.tlo ≤ d ∧ Bₑ.tlo ≤ rmin ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ bstar : ℝ, 0 ≤ bstar → ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - d →
      (∀ O j, 0 < T.law O j → bstar ≤ (T.aperture j).b) →
      ∃ C : CompositionData T, C.IsRel γ B' Bₑ d bstar R ∧
        (bstar = 0 → C.IsoData γ Bₑ d R) ∧
        (∀ astar : ℝ, (∀ O j, 0 < T.law O j → (T.aperture j).b ≤ bstar + R ∧
            astar ≤ (T.aperture j).a ∧ (T.aperture j).a ≤ astar + R) →
          astar + d + 2 * R ≤ (T.system.HP - (T.system.t - d)) / 2 →
          C.OffBoundary γ d R)

/-- **Composition contract down to the root.** -/
def CompositionRootContract (γ : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ R : ℝ, 0 < R →
    ∃ B' : ClassBounds, B'.Valid ∧ B'.tlo ≤ B.tlo ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ bstar : ℝ, 0 ≤ bstar → ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      (∀ O j, 0 < T.law O j → bstar ≤ (T.aperture j).b) →
      ∃ C : CompositionData T, C.IsRoot γ B' bstar R

end Submission.Obl.br3_critical_packet_forced_root_reduction
