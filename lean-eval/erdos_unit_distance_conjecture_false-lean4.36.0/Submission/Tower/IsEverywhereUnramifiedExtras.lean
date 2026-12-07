/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Defs/IsEverywhereUnramifiedExtras.lean`.
-/

import Submission.Tower.IsEverywhereUnramified
import Mathlib.RingTheory.Flat.TorsionFree

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField

theorem IsEverywhereUnramified.of_local
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M]
    (h_finite : ∀ (𝔭 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 M)),
        𝔭.IsPrime → 𝔭 ≠ ⊥ →
        𝔓 ∈ 𝔭.primesOver (𝓞 M) →
        𝔓.ramificationIdx (𝓞 F) = 1)
    (h_real : ∀ w : NumberField.InfinitePlace F, w.IsReal →
      ∀ w' : NumberField.InfinitePlace M,
        w'.comap (algebraMap F M) = w → w'.IsReal) :
    IsEverywhereUnramified F M :=
  ⟨h_finite, h_real⟩

theorem IsEverywhereUnramified.unramified_at_finite
    {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] (h : IsEverywhereUnramified F M)
    (𝔭 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 M))
    (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    (h𝔓 : 𝔓 ∈ 𝔭.primesOver (𝓞 M)) :
    𝔓.ramificationIdx (𝓞 F) = 1 :=
  h.1 𝔭 𝔓 hp hne h𝔓

theorem IsEverywhereUnramified.real_lifts_real
    {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] (h : IsEverywhereUnramified F M) :
    ∀ w : NumberField.InfinitePlace F, w.IsReal →
      ∀ w' : NumberField.InfinitePlace M,
        w'.comap (algebraMap F M) = w → w'.IsReal :=
  h.2

theorem IsEverywhereUnramified.transport_finite {F M N : Type}
    [Field F] [Field M] [Field N] [NumberField F] [NumberField M]
    [NumberField N] [Algebra F M] [Algebra F N]
    (e : M ≃ₐ[F] N) (h : IsEverywhereUnramified F M) :
    ∀ (𝔭 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 N)),
      𝔭.IsPrime → 𝔭 ≠ ⊥ →
      𝔓 ∈ 𝔭.primesOver (𝓞 N) →
      𝔓.ramificationIdx (𝓞 F) = 1 := by
  let eO : (𝓞 M) ≃ₐ[𝓞 F] (𝓞 N) := NumberField.RingOfIntegers.mapAlgEquiv e
  intro 𝔭 𝔓 hp hne h𝔓
  letI : 𝔓.IsPrime := h𝔓.1
  letI : 𝔓.LiesOver 𝔭 := h𝔓.2
  have hcomap : 𝔓.comap eO ∈ 𝔭.primesOver (𝓞 M) := by
    change (𝔓.comap eO).IsPrime ∧ (𝔓.comap eO).LiesOver 𝔭
    refine ⟨inferInstance, ?_⟩
    exact Ideal.comap_liesOver (Q := 𝔓) (p := 𝔭) eO
  have hram : (𝔓.comap eO).ramificationIdx (𝓞 F) = 1 :=
    h.unramified_at_finite 𝔭 (𝔓.comap eO) hp hne hcomap
  calc
    𝔓.ramificationIdx (𝓞 F)
        = 𝔭.ramificationIdx' 𝔓 :=
          (Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 𝔓 hne).symm
    _ = 𝔭.ramificationIdx' (𝔓.comap eO) := by
          symm
          exact Ideal.ramificationIdx'_comap_eq 𝔭 eO 𝔓
    _ = (𝔓.comap eO).ramificationIdx (𝓞 F) :=
          Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 (𝔓.comap eO) hne
    _ = 1 := hram

theorem IsEverywhereUnramified.transport_real {F M N : Type}
    [Field F] [Field M] [Field N] [NumberField F] [NumberField M]
    [NumberField N] [Algebra F M] [Algebra F N]
    (e : M ≃ₐ[F] N) (h : IsEverywhereUnramified F M) :
    ∀ w : NumberField.InfinitePlace F, w.IsReal →
      ∀ w' : NumberField.InfinitePlace N,
        w'.comap (algebraMap F N) = w → w'.IsReal := by
  intro w hw w' hw'
  let v : NumberField.InfinitePlace M := w'.comap (e : M →+* N)
  have hvcomap : v.comap (algebraMap F M) = w := by
    dsimp [v]
    rw [← NumberField.InfinitePlace.comap_comp]
    change w'.comap ((e.toAlgHom : M →+* N).comp (algebraMap F M)) = w
    rw [AlgHom.comp_algebraMap]
    exact hw'
  have hvreal : v.IsReal := h.real_lifts_real w hw v hvcomap
  exact (NumberField.InfinitePlace.isReal_comap_iff e.toRingEquiv).mp hvreal

theorem IsEverywhereUnramified.transport {F M N : Type}
    [Field F] [Field M] [Field N] [NumberField F] [NumberField M]
    [NumberField N] [Algebra F M] [Algebra F N]
    (e : M ≃ₐ[F] N) (h : IsEverywhereUnramified F M) :
    IsEverywhereUnramified F N :=
  IsEverywhereUnramified.of_local F N
    (IsEverywhereUnramified.transport_finite e h)
    (IsEverywhereUnramified.transport_real e h)

theorem IsEverywhereUnramified.descend
    {F : Type} [Field F] [NumberField F]
    {M : Type} [Field M] [NumberField M] [Algebra F M]
    {L : Type} [Field L] [NumberField L] [Algebra F L]
    [Algebra L M] [IsScalarTower F L M]
    (hM : IsEverywhereUnramified F M) :
    IsEverywhereUnramified F L := by
  rcases hM with ⟨hfinM, hinfM⟩
  refine IsEverywhereUnramified.of_local F L ?_ ?_
  · intro 𝔭 𝔓 hp hne hP
    letI : 𝔭.IsPrime := hp
    let P' : 𝔭.primesOver (𝓞 L) := ⟨𝔓, hP⟩
    letI : 𝔓.IsPrime := Ideal.primesOver.isPrime 𝔭 P'
    letI : 𝔓.LiesOver 𝔭 := Ideal.primesOver.liesOver 𝔭 P'
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := 𝓞 L) (S := 𝓞 M) 𝔓
    letI : (Q : Ideal (𝓞 M)).LiesOver 𝔓 := Ideal.primesOver.liesOver 𝔓 Q
    letI : (Q : Ideal (𝓞 M)).LiesOver 𝔭 :=
      Ideal.LiesOver.trans (𝔓 := (Q : Ideal (𝓞 M))) (P := 𝔓) (p := 𝔭)
    have hQmem : (Q : Ideal (𝓞 M)) ∈ 𝔭.primesOver (𝓞 M) :=
      (Ideal.primesOver.mk 𝔭 (Q : Ideal (𝓞 M))).2
    have hQe : (Q : Ideal (𝓞 M)).ramificationIdx (𝓞 F) = 1 :=
      hfinM 𝔭 (Q : Ideal (𝓞 M)) hp hne hQmem
    have hdiv : 𝔓.ramificationIdx (𝓞 F) ∣
        (Q : Ideal (𝓞 M)).ramificationIdx (𝓞 F) :=
      Ideal.ramificationIdx_below_dvd 𝔓 (Q : Ideal (𝓞 M))
    rw [hQe] at hdiv
    exact Nat.dvd_one.mp hdiv
  · intro w hw w' hw'
    obtain ⟨w'', hw''⟩ :=
      NumberField.InfinitePlace.comap_surjective (k := L) (K := M) w'
    have hw''F : (w''.comap (algebraMap L M)).comap (algebraMap F L) =
        w'.comap (algebraMap F L) := by
      simpa using congrArg (fun x => x.comap (algebraMap F L)) hw''
    have hwM : w''.comap (algebraMap F M) = w := by
      calc
        w''.comap (algebraMap F M)
            = w''.comap ((algebraMap L M).comp (algebraMap F L)) := by
              rw [IsScalarTower.algebraMap_eq F L M]
        _ = (w''.comap (algebraMap L M)).comap (algebraMap F L) := by
              rw [NumberField.InfinitePlace.comap_comp]
        _ = w'.comap (algebraMap F L) := hw''F
        _ = w := hw'
    have hw''real : w''.IsReal := hinfM w hw w'' hwM
    have hw'real : (w''.comap (algebraMap L M)).IsReal :=
      NumberField.InfinitePlace.IsReal.comap (algebraMap L M) hw''real
    simpa [hw''] using hw'real

theorem IsEverywhereUnramified.descend_intermediateField
    {F : Type} [Field F] [NumberField F]
    {A : Type} [Field A] [Algebra F A]
    {L M : IntermediateField F A}
    [NumberField L] [NumberField M]
    (hLM : L ≤ M)
    (hM : IsEverywhereUnramified F M) :
    IsEverywhereUnramified F L := by
  letI : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  haveI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' rfl
  exact IsEverywhereUnramified.descend (L := (L : Type _))
    (M := (M : Type _)) hM

/-- Everywhere-unramified extensions are transitive in a scalar tower. -/
theorem IsEverywhereUnramified.trans
    {F L M : Type}
    [Field F] [NumberField F]
    [Field L] [NumberField L]
    [Field M] [NumberField M]
    [Algebra F L] [Algebra L M] [Algebra F M]
    [IsScalarTower F L M]
    (hFL : IsEverywhereUnramified F L)
    (hLM : IsEverywhereUnramified L M) :
    IsEverywhereUnramified F M := by
  refine IsEverywhereUnramified.of_local F M ?_ ?_
  · intro p P hp hp0 hP
    letI : p.IsPrime := hp
    letI : P.IsPrime := hP.1
    letI : P.LiesOver p := hP.2
    let q : Ideal (NumberField.RingOfIntegers L) :=
      P.under (NumberField.RingOfIntegers L)
    letI : P.LiesOver q := by
      dsimp [q]
      exact Ideal.over_under P
    letI : q.IsPrime := by
      dsimp [q]
      exact Ideal.IsPrime.under (NumberField.RingOfIntegers L) P
    letI : q.LiesOver p := by
      dsimp [q]
      exact Ideal.under_liesOver_of_liesOver
        (B := NumberField.RingOfIntegers L) (𝔓 := P) (p := p)
    have hqmem : q ∈ p.primesOver (NumberField.RingOfIntegers L) :=
      ⟨inferInstance, inferInstance⟩
    have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 hqmem
    have hPqmem : P ∈ q.primesOver (NumberField.RingOfIntegers M) :=
      ⟨inferInstance, inferInstance⟩
    have hq : q.ramificationIdx (NumberField.RingOfIntegers F) = 1 :=
      hFL.unramified_at_finite p q hp hp0 hqmem
    have hPq : P.ramificationIdx (NumberField.RingOfIntegers L) = 1 :=
      hLM.unramified_at_finite q P inferInstance hq0 hPqmem
    rw [Ideal.ramificationIdx_tower
      (R := NumberField.RingOfIntegers F)
      (S := NumberField.RingOfIntegers L)
      (T := NumberField.RingOfIntegers M)
      (q := q) (r := P), hq, hPq, one_mul]
  · intro w hw wM hwM
    let wL : NumberField.InfinitePlace L :=
      wM.comap (algebraMap L M)
    have hwL : wL.comap (algebraMap F L) = w := by
      dsimp [wL]
      rw [← NumberField.InfinitePlace.comap_comp,
        ← IsScalarTower.algebraMap_eq F L M]
      exact hwM
    have hwLreal : wL.IsReal :=
      hFL.real_lifts_real w hw wL hwL
    exact hLM.real_lifts_real wL hwLreal wM rfl

end Submission.Tower
