import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.FloorStart
import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalFloorAt

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- Values of a label outside the positive sample support do not affect
its finite marginal, even when the label alphabet is infinite. -/
theorem fiberMass_congr_positive {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (x y : Ω → A)
    (hxy : ∀ ω, 0 < p ω → x ω = y ω) (a : A) :
    fiberMass p x a = fiberMass p y a := by
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  rcases (hp ω).eq_or_lt with hz | hω
  · simp [← hz]
  · rw [hxy ω hω]

/-- Restricting unused physical rows preserves the entire incoming
geometric credit. The inverse site map is constructed on the SAME sample;
all old keys, frames and stochastic aperture labels are kept. -/
theorem HasGeometricCredit.restrictPhysicalFloorAt {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) {power k η h C : ℝ} (hfloor : T.HasOutputFloorAt power)
    (hc : HasGeometricCredit T k η h C) :
    HasGeometricCredit (T.restrictPhysicalFloorAt power) k η h C := by
  obtain ⟨Ω, hΩ, x, j, Key, hKey, key, keyGeo, frame, hphys, hframe,
    hgeo, hangle, htag, hpoint⟩ := hc
  have hxFloor (ω : Ω) (hω : 0 < x.probability ω) :
      T.system.ε ^ power * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass (x.site ω) := by
    apply hfloor (x.site ω) (x.label ω)
    rw [← hphys]
    exact (Submission.Lib.BR3Homogenization.FiniteObservations.table_pos_iff
      x.nonneg x.site x.label (x.site ω) (x.label ω)).mpr ⟨ω, rfl, rfl, hω⟩
  obtain ⟨y, hprob, hlabel, hsite, htable⟩ := x.exists_restrictPhysicalFloorAt power hxFloor
  let ι := Cut.fiberObservation (physicalFloorTagAt T.system power) true
  have hnew (ω : Ω) (hω : 0 < y.probability ω) : ι (y.site ω) = x.site ω := by
    exact hsite ω (by rwa [hprob] at hω)
  have hbin (ω : Ω) (hω : 0 < y.probability ω) :
      normalBin (frame (key ω)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
        ((T.restrictPhysicalFloorAt power).system.W (y.site ω)) =
      normalBin (frame (key ω)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
        (T.system.W (x.site ω)) := by
    change normalBin _ _ (T.system.W (ι (y.site ω))) = _
    rw [hnew ω hω]
  refine ⟨Ω, hΩ, y, j, Key, hKey, key, keyGeo, frame, ?_, hframe, ?_, ?_, ?_, ?_⟩
  · change y.physicalTable = fun O a => T.law (ι O) a
    rw [htable, hphys]
  · intro ω hω
    change keyGeo (key ω) = PacketSystem.bufferedKey T.system C T.system.t
      ((T.system.HP - T.system.t) / 2 - h) j (T.system.c (ι (y.site ω)))
      (T.system.W (ι (y.site ω))) (T.system.Y (ι (y.site ω)))
    rw [hnew ω hω]
    exact hgeo ω (by rwa [hprob] at hω)
  · intro ω hω
    change |(apertureFrame (T.aperture (y.label ω)) / frame (key ω)).im| ≤ C * T.system.ε ^ h
    rw [hlabel]
    exact hangle ω (by rwa [hprob] at hω)
  · intro ω₀
    change (((Finset.univ.filter fun ω => 0 < y.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) ≤ C * T.system.ε ^ (-η)
    rw [hprob]
    exact htag ω₀
  · intro ω hω
    change fiberMass y.probability
      (fun v => (normalBin (frame (key v)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
        ((T.restrictPhysicalFloorAt power).system.W (y.site v)), key v))
      (normalBin (frame (key ω)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
        ((T.restrictPhysicalFloorAt power).system.W (y.site ω)), key ω) ≤
      T.system.ε ^ (k - η) * fiberMass y.probability key (key ω)
    rw [fiberMass_congr_positive y.probability y.nonneg
      (fun v => (normalBin (frame (key v)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
        ((T.restrictPhysicalFloorAt power).system.W (y.site v)), key v))
      (fun v => (normalBin (frame (key v)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
        (T.system.W (x.site v)), key v))
      (fun v hv => Prod.ext (hbin v hv) rfl), hbin ω hω, hprob]
    exact hpoint ω (by rwa [hprob] at hω)

/-- Near saturation with incoming geometric credit yields an actual
all-row-floor physical state. The class, source synthesis, duration and
root certificate are preserved; the error in credit grows by the chosen
eta, and the score deficit has a fixed factor independent of the class. -/
theorem exists_physical_floor_geometric_test {γ β δ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδβ : δ ≤ β / 6) (hη : 0 < η) (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ δ * T.system.t → ∀ k α h C : ℝ, 0 ≤ C →
      HasGeometricCredit T k α h C →
      ∃ U : ScoreTest, U.Valid B γ ∧ PacketSystem.SameInput T.system U.system ∧
        U.system.t = T.system.t ∧ U.system.ε = T.system.ε ∧ U.rootBound = T.rootBound ∧
        U.HasPhysicalFloorAt (4 * B.Hhi + 4) ∧
        U.deficit γ β ≤ 12 * δ * T.system.t ∧ HasGeometricCredit U k (α + η) h C := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := exists_floor_law hγ0 hγ1 hG hδ hδβ hη B hB
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε hdef k α h C hC hc
  obtain ⟨Ω, hΩ, x, j, Key, hKey, key, keyGeo, frame, hphys, hframe,
    hgeo, hangle, htag, hpoint⟩ := hc
  let fine : Ω → ℤ := fun ω => normalBin (frame (key ω))
    (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site ω))
  obtain ⟨y, hysite, hylabel, hsupport, hydef, hycredit⟩ :=
    H T hT hε hdef Ω x hphys key fine k α hpoint
  let Ty := y.toTest T.rootBound
  have hTy : Ty.Valid B γ := y.toTest_valid hT.1 hT.2.1
  have hfloor : Ty.HasOutputFloorAt (4 * B.Hhi + 4) := by
    intro O a ha
    obtain ⟨ω, hO, _, hω⟩ :=
      (Submission.Lib.BR3Homogenization.FiniteObservations.table_pos_iff y.nonneg
        y.site y.label O a).mp ha
    change T.system.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O
    rw [← hO, hysite]
    exact (hsupport ω hω).2
  have hcredit : HasGeometricCredit Ty k (α + η) h C := by
    refine ⟨Ω, hΩ, y, j, Key, hKey, key, keyGeo, frame, rfl, hframe, ?_, ?_, ?_, ?_⟩
    · intro ω hω
      change keyGeo (key ω) = PacketSystem.bufferedKey T.system C T.system.t
        ((T.system.HP - T.system.t) / 2 - h) j (T.system.c (y.site ω))
        (T.system.W (y.site ω)) (T.system.Y (y.site ω))
      rw [hysite]
      exact hgeo ω (hsupport ω hω).1
    · intro ω hω
      change |(apertureFrame (T.aperture (y.label ω)) / frame (key ω)).im| ≤ C * T.system.ε ^ h
      rw [hylabel]
      exact hangle ω (hsupport ω hω).1
    · intro ω₀
      have hsub : ((Finset.univ.filter fun ω => 0 < y.probability ω ∧
          keyGeo (key ω) = keyGeo (key ω₀)).image key) ⊆
          ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
            keyGeo (key ω) = keyGeo (key ω₀)).image key) := by
        intro a ha
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
        have hh := Finset.mem_filter.mp hω
        exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hsupport ω hh.2.1).1, hh.2.2⟩, rfl⟩
      have hcard : (((Finset.univ.filter fun ω => 0 < y.probability ω ∧
          keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) ≤
          (((Finset.univ.filter fun ω => 0 < x.probability ω ∧
          keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hle : (((Finset.univ.filter fun ω => 0 < y.probability ω ∧
          keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) ≤
          C * T.system.ε ^ (-α) :=
        hcard.trans (htag ω₀)
      exact hle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT.1.1 hT.1.2.1.le (by linarith)) hC)
    · intro ω hω
      change fiberMass y.probability
        (fun v => (normalBin (frame (key v))
          (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (y.site v)), key v))
        (normalBin (frame (key ω)) (T.system.ε ^ ((T.system.HP - T.system.t) / 2))
          (T.system.W (y.site ω)), key ω) ≤
        T.system.ε ^ (k - (α + η)) * fiberMass y.probability key (key ω)
      rw [hysite]
      exact hycredit ω hω
  let U := Ty.restrictPhysicalFloorAt (4 * B.Hhi + 4)
  refine ⟨U, ScoreTest.valid_restrictPhysicalFloorAt hTy hfloor,
    ScoreTest.sameInput_restrictPhysicalFloorAt Ty _, rfl, rfl, rfl,
    ScoreTest.hasPhysicalFloor_restrictPhysicalFloorAt Ty _, ?_,
    hcredit.restrictPhysicalFloorAt hTy hfloor⟩
  rw [ScoreTest.deficit_restrictPhysicalFloorAt hTy hfloor]
  exact hydef

/-- The same all-row floor construction without incoming credit. -/
theorem exists_physical_floor_test {γ β δ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδβ : δ ≤ β / 6) (hη : 0 < η) (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ δ * T.system.t →
      ∃ U : ScoreTest, U.Valid B γ ∧ PacketSystem.SameInput T.system U.system ∧
        U.system.t = T.system.t ∧ U.system.ε = T.system.ε ∧ U.rootBound = T.rootBound ∧
        U.HasPhysicalFloorAt (4 * B.Hhi + 4) ∧ U.deficit γ β ≤ 12 * δ * T.system.t := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := exists_floor_law hγ0 hγ1 hG hδ hδβ hη B hB
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε hdef
  let x := ofEndpointLaw hT.2.2
  obtain ⟨y, hysite, hylabel, hsupport, hydef, _⟩ := H T hT hε hdef _ x
    (ofEndpointLaw_physicalTable hT.2.2) (fun _ => ()) (fun _ => ()) 0 0
    (fun ω _ => by simp [fiberMass])
  let Ty := y.toTest T.rootBound
  have hTy : Ty.Valid B γ := y.toTest_valid hT.1 hT.2.1
  have hfloor : Ty.HasOutputFloorAt (4 * B.Hhi + 4) := by
    intro O a ha
    obtain ⟨ω, hO, _, hω⟩ :=
      (Submission.Lib.BR3Homogenization.FiniteObservations.table_pos_iff y.nonneg
        y.site y.label O a).mp ha
    change T.system.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O
    rw [← hO, hysite]
    exact (hsupport ω hω).2
  let U := Ty.restrictPhysicalFloorAt (4 * B.Hhi + 4)
  refine ⟨U, ScoreTest.valid_restrictPhysicalFloorAt hTy hfloor,
    ScoreTest.sameInput_restrictPhysicalFloorAt Ty _, rfl, rfl, rfl,
    ScoreTest.hasPhysicalFloor_restrictPhysicalFloorAt Ty _, ?_⟩
  rw [ScoreTest.deficit_restrictPhysicalFloorAt hTy hfloor]
  exact hydef

/-- A literal all-row-floor test for either kind of chain state. The
precision threshold precedes the test and every incoming credit value. -/
theorem exists_physical_floor_credit_test {γ β δ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδβ : δ ≤ β / 6) (hη : 0 < η) (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ δ * T.system.t → ∀ k α h C : ℝ, 0 ≤ C →
      HasCredit T k α h C →
      ∃ U : ScoreTest, U.Valid B γ ∧ PacketSystem.SameInput T.system U.system ∧
        U.system.t = T.system.t ∧ U.system.ε = T.system.ε ∧ U.rootBound = T.rootBound ∧
        U.HasPhysicalFloorAt (4 * B.Hhi + 4) ∧
        U.deficit γ β ≤ 12 * δ * T.system.t ∧ HasCredit U k (α + η) h C := by
  obtain ⟨εg, hεg, Hg⟩ := exists_physical_floor_geometric_test hγ0 hγ1 hG hδ hδβ hη B hB
  obtain ⟨εn, hεn, Hn⟩ := exists_physical_floor_test hγ0 hγ1 hG hδ hδβ hη B hB
  refine ⟨min εg εn, lt_min hεg hεn, ?_⟩
  intro T hT hε hdef k α h C hC hc
  rcases hc with hk | hc
  · obtain ⟨U, hU, hsame, ht, he, hK, hf, hd⟩ := Hn T hT
      (hε.trans_le (min_le_right _ _)) hdef
    exact ⟨U, hU, hsame, ht, he, hK, hf, hd, Or.inl hk⟩
  · obtain ⟨U, hU, hsame, ht, he, hK, hf, hd, hg⟩ := Hg T hT
      (hε.trans_le (min_le_left _ _)) hdef k α h C hC hc
    exact ⟨U, hU, hsame, ht, he, hK, hf, hd, Or.inr hg⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
