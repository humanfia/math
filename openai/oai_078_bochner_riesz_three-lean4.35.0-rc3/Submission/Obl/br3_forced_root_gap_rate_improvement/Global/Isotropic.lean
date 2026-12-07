-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Global/Isotropic.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Isotropic.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.RootGapBridge
import Submission.Obl.br3_forced_root_gap_rate_improvement.CapExcess

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

/-- Actual coefficient and scale facts exposed by a physical composition.
Only an upper error in the local Planck depth is needed by the cap argument. -/
def RootGeometry (d bstar R : ℝ) : Prop :=
  ∀ J, 0 < C.p J →
    (C.loc J).system.HP ≤ T.system.HP - (T.system.t - d) - 2 * bstar + R ∧
    ((Finset.univ.filter (fun i => (C.loc J).system.co i ≠ 0)).card : ℝ) ≤ C.N J ∧
    ∀ i, (C.loc J).system.co i ≠ 0 → ‖(C.loc J).system.co i‖ ^ 2 ≤ C.m J

/-- An isotropic cap bound is averaged only on the current localizer law.
There is no expectation over growing outer-row values. -/
theorem Kstar_sub_retention_le_isotropic {γ : ℝ} {B' : ClassBounds}
    {d R ζ : ℝ} (hbase : C.IsBase γ B' d 0 R)
    (hcap : ∀ J, 0 < C.p J → C.g J ≤
      T.system.HP - (T.system.t - d) + ζ) :
    C.Kstar 0 - (∑ J, C.p J * C.d1 J) ≤
      C.Hloc + (∑ J, C.p J * (Real.log (C.N J) / T.system.ℓ +
        (3 / 2 : ℝ) * (Real.log (C.m J) / T.system.ℓ) +
        (T.system.HP - (T.system.t - d)) / 2)) + ζ / 2 := by
  let F := fun J => Real.log (C.N J) / T.system.ℓ +
    (3 / 2 : ℝ) * (Real.log (C.m J) / T.system.ℓ) +
    (T.system.HP - (T.system.t - d)) / 2
  have hmon := C.sum_p_mul_le hbase (fun J => C.A J) (fun J => F J + ζ / 2)
    (fun J hJ => by dsimp [A, F]; linarith [hcap J hJ])
  have hsum : (∑ J, C.p J * (F J + ζ / 2)) =
      (∑ J, C.p J * F J) + ζ / 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hbase.2.1]
    ring
  have hid : (∑ J, C.p J * C.Aall J) - (∑ J, C.p J * C.d1 J) =
      ∑ J, C.p J * C.A J := by
    simp_rw [d1, mul_sub, Finset.sum_sub_distrib]
    ring
  unfold Kstar
  dsimp [F] at hmon hsum
  linarith

/-- Exact isotropic earlier tests preserve saturation when the cap maximum
is close to the isotropic value. The retained-count loss cancels before
estimating the deficit. -/
theorem isotropic_earlier_deficit_le {γ β ν d R ζ : ℝ} {B' Bₑ : ClassBounds}
    (hrel : C.IsRel γ B' Bₑ d 0 R) (hiso : C.IsoData γ Bₑ d R)
    (hlocal : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤
      (C.loc J).rootBound + (β + ν) * d)
    (hcap : ∀ J, 0 < C.p J → C.g J ≤
      T.system.HP - (T.system.t - d) + ζ) :
    ∃ Tiso : ScoreTest, Tiso.Valid Bₑ γ ∧ PacketSystem.SameInput T.system Tiso.system ∧
      Tiso.system.t = T.system.t - d ∧ Tiso.rootBound = T.rootBound ∧
      (∀ O j, 0 < Tiso.law O j →
        (Tiso.aperture j).b = (T.system.HP - (T.system.t - d)) / 2 ∧
        (Tiso.aperture j).a = (T.system.HP - (T.system.t - d)) / 2) ∧
      Tiso.deficit γ β ≤ T.deficit γ β + ν * d + 3 * R + ζ / 2 := by
  have hloc : ∀ J, 0 < C.p J →
      (C.loc J).nscore γ ≤ C.A J + (β + ν) * d + R := by
    intro J hJ
    have h1 := hlocal J hJ
    have h2 := (hrel.1.2.2.1 J hJ).2.2.2.2.2.2
    linarith
  have hP := C.nscore_le_Kstar_sub hrel.1 hloc
  have hmean := C.Kstar_sub_retention_le_isotropic hrel.1 hcap
  obtain ⟨Tiso, hTiso, hsame, ht, hK, hshape, hlow⟩ := hiso.2.2
  refine ⟨Tiso, hTiso, hsame, ht, hK, hshape, ?_⟩
  unfold ScoreTest.deficit
  rw [ht, hK]
  linarith

end CompositionData

/-- In the absence of a forced array, every sufficiently saturated local
system with a near-sharp root comparison has cap maximum near the isotropic
value. The outer accuracy is fixed before the class and all localizers. -/
theorem no_forced_composition_cap_threshold {γ β ζ D : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hG : PacketGrowth γ β)
    (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ B' : ClassBounds, B'.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (C : CompositionData T) (d R : ℝ),
        T.system.ε < ε₀ → C.IsBase γ B' d 0 R → C.RootGeometry d 0 R →
        d ≤ D → R ≤ ζ / 2 → ∀ J, 0 < C.p J →
        (C.loc J).deficit γ β ≤ η * d →
        C.A J ≤ (C.loc J).rootBound + ζ / 64 →
        C.g J < T.system.HP - (T.system.t - d) + ζ := by
  obtain ⟨η, hη, hclasses⟩ := no_forced_cap_excess_of_supplied_comparison hnot hG hγ
    (show 0 < ζ / 2 by positivity) hD
  refine ⟨η, hη, ?_⟩
  intro B' hB'
  obtain ⟨ε₀, hε₀, hcap⟩ := hclasses B' hB'
  refine ⟨ε₀, hε₀, ?_⟩
  intro T C d R hε hbase hgeom hd hR J hJ hsat hcompare
  obtain ⟨hvalid, ht, heps, hN, -, hm, -⟩ := hbase.2.2.1 J hJ
  obtain ⟨hHP, hpop, hmass⟩ := hgeom J hJ
  have hℓeq : (C.loc J).system.ℓ = T.system.ℓ := by
    unfold PacketSystem.ℓ
    rw [heps]
  have hℓ : 0 < T.system.ℓ := hℓeq ▸ PacketSystem.ℓ_pos_of_inClass hvalid.1
  have hcap' := hcap (C.loc J) (C.N J) (C.m J) (C.g J) (ζ / 64) hvalid
    (by simpa only [heps] using hε) (by simpa only [ht] using hd)
    (by simpa only [ht] using hsat) (by linarith) (by linarith) hm hpop hmass
  have hid : C.A J * T.system.ℓ = Real.log (C.N J) +
      (3 / 2 : ℝ) * Real.log (C.m J) + (T.system.ℓ / 2) * C.g J := by
    unfold CompositionData.A
    field_simp
    <;> ring
  have hmul := mul_le_mul_of_nonneg_right hcompare hℓ.le
  rw [hid] at hmul
  have hroot : Real.log (C.N J) + (3 / 2 : ℝ) * Real.log (C.m J) +
      ((C.loc J).system.ℓ / 2) * C.g J ≤
      (C.loc J).rootBound * (C.loc J).system.ℓ + (ζ / 64) * (C.loc J).system.ℓ := by
    rw [hℓeq]
    nlinarith
  have hg := hcap' hroot
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
