/-
The construction in this file is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ClassFieldTheory/Witness.lean`.  It is purely an infinite-Galois and
profinite-group construction; no class-field-theory or relation-rank
assumption is used.
-/

import Submission.Tower.EverywhereUnramifiedFiniteStage
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false

namespace Submission.Tower

open NumberField

/-- A nested sequence of finite Galois stages cut out by an infinite
pro-`p` quotient of the maximal everywhere-unramified pro-`p` group. -/
structure ProPTowerFromQuotient
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (Q : ProPQuotient p (MaxUnramifiedProPGaloisGroup F p)) where
  L : ℕ → Type
  [field_L : ∀ j, Field (L j)]
  [charZero_L : ∀ j, CharZero (L j)]
  [numField_L : ∀ j, NumberField (L j)]
  [algebra_F_L : ∀ j, Algebra F (L j)]
  [isGalois_F_L : ∀ j, IsGalois F (L j)]
  base_iso : Nonempty ((L 0) ≃ₐ[ℚ] F)
  step : ∀ j, (L j) →+* (L (j + 1))
  step_compat : ∀ j,
    (step j).comp (algebraMap F (L j)) = algebraMap F (L (j + 1))
  unramified : ∀ j, IsEverywhereUnramified F (L j)
  pgroup_gal : ∀ j, IsPGroup p ((L j) ≃ₐ[F] (L j))
  quotientMap : ∀ j, Q.Q →* ((L j) ≃ₐ[F] (L j))
  quotientMap_surj : ∀ j, Function.Surjective (quotientMap j)
  quotientMap_compat :
    ∀ j (𝔭 : Ideal (𝓞 F)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
      ((quotientMap j)
          (Q.map (splittingDetectorAt F p 𝔭 hp hne)) = 1) ↔
        ∀ (𝔓 : Ideal (𝓞 (L j))),
          𝔓 ∈ 𝔭.primesOver (𝓞 (L j)) → 𝔓.inertiaDeg (𝓞 F) = 1
  degree_tendsto :
    Filter.Tendsto (fun j ↦ Module.finrank ℚ (L j))
      Filter.atTop Filter.atTop

attribute [instance] ProPTowerFromQuotient.field_L
  ProPTowerFromQuotient.charZero_L ProPTowerFromQuotient.numField_L
  ProPTowerFromQuotient.algebra_F_L ProPTowerFromQuotient.isGalois_F_L

/-- An infinite profinite group admits a descending chain of open normal
subgroups whose finite quotient cardinalities tend to infinity. -/
theorem exists_openNormalChain_card_tendsto
    (Q₀ : Type) [Group Q₀] [TopologicalSpace Q₀]
    [IsTopologicalGroup Q₀] [T2Space Q₀] [CompactSpace Q₀]
    [TotallyDisconnectedSpace Q₀] [Infinite Q₀] :
    ∃ U : ℕ → OpenNormalSubgroup Q₀,
      (U 0 : Subgroup Q₀) = ⊤ ∧
      (∀ j, U (j + 1) ≤ U j) ∧
      Filter.Tendsto
        (fun j ↦ Nat.card (Q₀ ⧸ (U j).toSubgroup))
        Filter.atTop Filter.atTop := by
  classical
  let e : ℕ ↪ Q₀ := Infinite.natEmbedding Q₀
  let bad : ℕ → Finset Q₀ := fun n ↦
    ((((Finset.univ : Finset (Fin (n + 1))).product Finset.univ).filter
      (fun q : Fin (n + 1) × Fin (n + 1) ↦ q.1 ≠ q.2)).image
      (fun q ↦ (e q.1)⁻¹ * e q.2))
  have hbad_one : ∀ n, (1 : Q₀) ∉ bad n := by
    intro n h₁
    rcases Finset.mem_image.mp h₁ with ⟨q, hq, hq₁⟩
    have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    have heq : e q.1 = e q.2 := inv_mul_eq_one.mp hq₁
    exact hqne (Fin.ext (e.injective heq))
  let H : ℕ → OpenNormalSubgroup Q₀ := fun n ↦
    Classical.choose <|
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (U := (bad n : Set Q₀)ᶜ)
        ((bad n).isClosed.isOpen_compl)
        (by simpa using hbad_one n)
  have hHsub : ∀ n, ((H n : Set Q₀) ⊆ (bad n : Set Q₀)ᶜ) := by
    intro n
    exact Classical.choose_spec <|
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (U := (bad n : Set Q₀)ᶜ)
        ((bad n).isClosed.isOpen_compl)
        (by simpa using hbad_one n)
  let topON : OpenNormalSubgroup Q₀ :=
    { toOpenSubgroup := ⊤
      isNormal' := Subgroup.normal_top }
  let U : ℕ → OpenNormalSubgroup Q₀ :=
    Nat.rec topON (fun n Uₙ ↦ Uₙ ⊓ H n)
  have hsize : ∀ n,
      n + 1 ≤ Nat.card (Q₀ ⧸ (U (n + 1)).toSubgroup) := by
    intro n
    let f : Fin (n + 1) → Q₀ ⧸ (U (n + 1)).toSubgroup :=
      fun i ↦ QuotientGroup.mk (e i)
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hmemU : (e i)⁻¹ * e j ∈ (U (n + 1) : Subgroup Q₀) :=
        QuotientGroup.eq.mp hij
      have hmemH : (e i)⁻¹ * e j ∈ (H n : Subgroup Q₀) := by
        have hle : U (n + 1) ≤ H n := by
          change Nat.rec topON (fun n Uₙ ↦ Uₙ ⊓ H n) n ⊓ H n ≤ H n
          exact inf_le_right
        exact hle hmemU
      have hnotbad : (e i)⁻¹ * e j ∉ bad n := by
        simpa using hHsub n hmemH
      have hbadmem : (e i)⁻¹ * e j ∈ bad n := by
        apply Finset.mem_image.mpr
        refine ⟨(i, j), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨by simp, hne⟩
      exact hnotbad hbadmem
    simpa [f, Nat.card_fin] using Nat.card_le_card_of_injective f hf
  have hbound : ∀ j,
      j ≤ Nat.card (Q₀ ⧸ (U j).toSubgroup) := by
    intro j
    cases j with
    | zero => exact Nat.zero_le _
    | succ n => exact hsize n
  refine ⟨U, ?_, ?_, ?_⟩
  · change (topON : Subgroup Q₀) = ⊤
    rfl
  · intro j
    cases j with
    | zero =>
        change topON ⊓ H 0 ≤ topON
        exact inf_le_left
    | succ n =>
        change
          Nat.rec topON (fun n Uₙ ↦ Uₙ ⊓ H n) (n + 1) ⊓ H (n + 1) ≤
            Nat.rec topON (fun n Uₙ ↦ Uₙ ⊓ H n) (n + 1)
        exact inf_le_left
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, ?_⟩
    intro a ha
    exact ha.trans (hbound a)

/-- An infinite profinite pro-`p` quotient of the maximal unramified
pro-`p` Galois group cuts out a nested tower of finite everywhere-unramified
Galois `p`-extensions whose absolute degrees tend to infinity. -/
theorem infiniteQuotient_gives_tower
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (Q : ProPQuotient p (MaxUnramifiedProPGaloisGroup F p))
    (_hQ_infinite : Infinite Q.Q) :
    Nonempty (ProPTowerFromQuotient F p Q) := by
  classical
  let K := maximalUnramifiedProPF F p
  haveI : IsGalois F K :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  obtain ⟨U, hU0, hUmono, hUtendsto⟩ :=
    exists_openNormalChain_card_tendsto Q.Q
  let N : ℕ → Subgroup (Gal(K/F)) :=
    fun j => (U j : Subgroup Q.Q).comap Q.map
  have hNnormal : ∀ j, (N j).Normal := by
    intro j
    dsimp [N]
    infer_instance
  have hNopen : ∀ j, IsOpen (N j : Set (Gal(K/F))) := by
    intro j
    let V : OpenSubgroup (Gal(K/F)) :=
      OpenSubgroup.comap Q.map Q.continuous (U j).toOpenSubgroup
    simpa [N, V, OpenSubgroup.toSubgroup_comap] using V.isOpen
  let H : ℕ → ClosedSubgroup (Gal(K/F)) := fun j =>
    { toSubgroup := N j
      isClosed' := Subgroup.isClosed_of_isOpen (N j) (hNopen j) }
  let L : ℕ → IntermediateField F K := fun j =>
    IntermediateField.fixedField
      ((H j : ClosedSubgroup (Gal(K/F))) : Subgroup (Gal(K/F)))
  have hLfix :
      ∀ j, ((L j).fixingSubgroup : Subgroup (Gal(K/F))) = N j := by
    intro j
    simpa [L, H] using
      (InfiniteGalois.fixingSubgroup_fixedField
        (k := F) (K := K) (H j))
  have hLfin_gal :
      ∀ j, FiniteDimensional F (L j) ∧ IsGalois F (L j) := by
    intro j
    have hopen :
        IsOpen
          (((L j).fixingSubgroup : Subgroup (Gal(K/F))) :
            Set (Gal(K/F))) := by
      rw [hLfix j]
      exact hNopen j
    have hnormal :
        ((L j).fixingSubgroup : Subgroup (Gal(K/F))).Normal := by
      rw [hLfix j]
      exact hNnormal j
    exact
      (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois
        (k := F) (K := K) (L := L j)).1 ⟨hopen, hnormal⟩
  have hLfd : ∀ j, FiniteDimensional F (L j) :=
    fun j => (hLfin_gal j).1
  have hLgalois : ∀ j, IsGalois F (L j) :=
    fun j => (hLfin_gal j).2
  have hLnum : ∀ j, NumberField (L j) := by
    intro j
    letI : FiniteDimensional F (L j) := hLfd j
    letI : Module.Finite F (L j) := hLfd j
    exact NumberField.of_module_finite F (L j)
  have hphi_surj :
      ∀ j, Function.Surjective
        (((QuotientGroup.mk' (U j : Subgroup Q.Q)).comp Q.map) :
          Gal(K/F) →* (Q.Q ⧸ (U j : Subgroup Q.Q))) := by
    intro j q
    rcases
        (QuotientGroup.mk'_surjective
          (N := (U j : Subgroup Q.Q))) q with ⟨x, rfl⟩
    rcases Q.surjective x with ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  have hNker :
      ∀ j, N j =
        (((QuotientGroup.mk' (U j : Subgroup Q.Q)).comp Q.map) :
          Gal(K/F) →* (Q.Q ⧸ (U j : Subgroup Q.Q))).ker := by
    intro j
    change
      (U j : Subgroup Q.Q).comap Q.map =
        ((QuotientGroup.mk' (U j : Subgroup Q.Q)).comp Q.map).ker
    rw [← MonoidHom.comap_ker
      (QuotientGroup.mk' (U j : Subgroup Q.Q)) Q.map,
      QuotientGroup.ker_mk']
  let hquot_equiv :
      ∀ j, (Q.Q ⧸ (U j : Subgroup Q.Q)) ≃*
        (Gal(K/F) ⧸ N j) := by
    intro j
    exact
      (QuotientGroup.liftEquiv
        (N j) (hphi_surj j) (hNker j)).symm
  have hq :
      ∀ j (σ : Gal(K/F)),
        hquot_equiv j
            ((Q.map σ : Q.Q) : Q.Q ⧸ (U j : Subgroup Q.Q)) =
          (σ : Gal(K/F) ⧸ N j) := by
    intro j σ
    apply
      (MulEquiv.symm_apply_eq
        (QuotientGroup.liftEquiv
          (N j) (hphi_surj j) (hNker j))).2
    rfl
  have hLmono : ∀ j, L j ≤ L (j + 1) := by
    intro j
    apply IntermediateField.fixedField_le
    exact Subgroup.comap_mono (hUmono j)
  have hN0 : N 0 = ⊤ := by
    ext σ
    simp [N, hU0]
  have hL0 : L 0 = ⊥ := by
    simpa [L, H, hN0] using
      (InfiniteGalois.fixedField_bot (k := F) (K := K))
  let hquot_aut_equiv :
      ∀ j, (Q.Q ⧸ (U j : Subgroup Q.Q)) ≃*
        ((L j) ≃ₐ[F] (L j)) := by
    intro j
    haveI : (H j).Normal := by
      change (N j).Normal
      exact hNnormal j
    exact
      (hquot_equiv j).trans
        (InfiniteGalois.normalAutEquivQuotient
          (k := F) (K := K) (H j))
  let quotientMap :
      ∀ j, Q.Q →* ((L j) ≃ₐ[F] (L j)) := fun j =>
    (hquot_aut_equiv j).toMonoidHom.comp
      (QuotientGroup.mk' (U j : Subgroup Q.Q))
  have hquotientMap_surj :
      ∀ j, Function.Surjective (quotientMap j) := by
    intro j τ
    rcases
        (QuotientGroup.mk'_surjective
          (N := (U j : Subgroup Q.Q))
          ((hquot_aut_equiv j).symm τ)) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change
      hquot_aut_equiv j
          ((x : Q.Q ⧸ (U j : Subgroup Q.Q))) = τ
    simpa using congrArg (hquot_aut_equiv j) hx
  have hpgroup_gal :
      ∀ j, IsPGroup p ((L j) ≃ₐ[F] (L j)) := by
    intro j
    have hqpg :
        IsPGroup p (Q.Q ⧸ (U j : Subgroup Q.Q)) :=
      Q.isProP (U j : Subgroup Q.Q) (U j).toOpenSubgroup.isOpen
    exact IsPGroup.of_equiv hqpg (hquot_aut_equiv j)
  have hquotientMap_apply :
      ∀ j (σ : Gal(K/F)),
        quotientMap j (Q.map σ) =
          AlgEquiv.restrictNormalHom (L j) σ := by
    intro j σ
    haveI : (H j).Normal := by
      change (N j).Normal
      exact hNnormal j
    change
      InfiniteGalois.normalAutEquivQuotient
          (k := F) (K := K) (H j)
          (hquot_equiv j
            ((Q.map σ : Q.Q) :
              Q.Q ⧸ (U j : Subgroup Q.Q))) = _
    rw [hq j σ]
    simpa using
      (InfiniteGalois.normalAutEquivQuotient_apply
        (k := F) (K := K) (H := H j) σ)
  have hunramified :
      ∀ j, IsEverywhereUnramified F (L j) := by
    intro j
    letI : FiniteDimensional F (L j) := hLfd j
    letI : NumberField (L j) := hLnum j
    letI : IsGalois F (L j) := hLgalois j
    exact
      finite_galois_subextension_of_maximalUnramified_isEverywhereUnramified
        F p (L j)
  have hbase_iso : Nonempty ((L 0) ≃ₐ[ℚ] F) := by
    refine
      ⟨((hL0.symm ▸
          (IntermediateField.botEquiv F K)) :
          (L 0) ≃ₐ[F] F).restrictScalars ℚ⟩
  have hstep_compat :
      ∀ j,
        ((IntermediateField.inclusion (hLmono j)).toRingHom.comp
            (algebraMap F (L j)) =
          algebraMap F (L (j + 1))) := by
    intro j
    ext x
    rfl
  have hcard_eq_finrankF :
      ∀ j,
        Nat.card (Q.Q ⧸ (U j : Subgroup Q.Q)) =
          Module.finrank F (L j) := by
    intro j
    letI : FiniteDimensional F (L j) := hLfd j
    letI : IsGalois F (L j) := hLgalois j
    calc
      Nat.card (Q.Q ⧸ (U j : Subgroup Q.Q)) =
          Nat.card ((L j) ≃ₐ[F] (L j)) := by
            exact Nat.card_congr (hquot_aut_equiv j).toEquiv
      _ = Module.finrank F (L j) := by
            simpa using IsGalois.card_aut_eq_finrank F (L j)
  have hdeg_tendsto_F :
      Filter.Tendsto
        (fun j => Module.finrank F (L j))
        Filter.atTop Filter.atTop := by
    convert hUtendsto using 1
    ext j
    exact (hcard_eq_finrankF j).symm
  have hdegree_tendsto :
      Filter.Tendsto
        (fun j => Module.finrank ℚ (L j))
        Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono
      (f := fun j => Module.finrank F (L j))
    · intro j
      letI : NumberField (L j) := hLnum j
      exact
        Module.finrank_top_le_finrank_of_isScalarTower
          ℚ F (L j)
    · exact hdeg_tendsto_F
  refine
    ⟨{ L := fun j => L j
       field_L := fun _ => inferInstance
       charZero_L := fun j => by
         letI : NumberField (L j) := hLnum j
         infer_instance
       numField_L := hLnum
       algebra_F_L := fun _ => inferInstance
       isGalois_F_L := hLgalois
       base_iso := hbase_iso
       step := fun j =>
         (IntermediateField.inclusion (hLmono j)).toRingHom
       step_compat := hstep_compat
       unramified := hunramified
       pgroup_gal := hpgroup_gal
       quotientMap := quotientMap
       quotientMap_surj := hquotientMap_surj
       quotientMap_compat := by
         intro j 𝔭 hp hne
         rw [hquotientMap_apply j
           (splittingDetectorAt F p 𝔭 hp hne)]
         letI : FiniteDimensional F (L j) := hLfd j
         letI : IsGalois F (L j) := hLgalois j
         letI : NumberField (L j) := hLnum j
         exact
           splittingDetectorAt_spec F p 𝔭 hp hne
             (L j) (hpgroup_gal j)
       degree_tendsto := hdegree_tendsto }⟩

end Submission.Tower
