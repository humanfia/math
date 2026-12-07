import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicRetention
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicGeometry

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- A full finite physical law together with its actual incoming
isotropic grid labels. The physical score still uses only `x`. -/
structure IsotropicSample (S : PacketSystem) {n : ℕ} (D : Fin n → Aperture)
    (Ω P W : Type) [Fintype Ω] [Fintype P] [Fintype W] (k α h C : ℝ) where
  x : ExtendedLaw S D Ω
  coarse : Ω → P
  fine : Ω → W
  index : W → Fin 2 → ℤ
  anchor : P → ℝ
  vcenter : P → E2
  xcenter : P → E2
  index_injective : Function.Injective index
  absolute_bin : ∀ ω, 0 < x.probability ω → ∀ j,
    index (fine ω) j = ⌊S.W (x.site ω) j / S.ε ^ ((S.HP - S.t) / 2)⌋
  geometry : ∀ ω, 0 < x.probability ω →
    |anchor (coarse ω) - S.c (x.site ω)| ≤ C * S.ε ^ S.t ∧
    ‖S.W (x.site ω) - vcenter (coarse ω)‖ ≤ C * S.ε ^ ((S.HP - S.t) / 2 - h) ∧
    ‖S.Y (x.site ω) + (anchor (coarse ω) - S.c (x.site ω)) • S.W (x.site ω) -
      xcenter (coarse ω)‖ ≤ C * S.ε ^ ((S.HP - S.t) / 2 + S.t - h)
  credit : ∀ ω, 0 < x.probability ω →
    fiberMass x.probability (fun v => (fine v, coarse v)) (fine ω, coarse ω) ≤
      S.ε ^ (k - α) * fiberMass x.probability coarse (coarse ω)

theorem IsotropicGeometricCredit.exists_sample {T : ScoreTest} {k α h C : ℝ}
    (hc : IsotropicGeometricCredit T k α h C) :
    ∃ (Ω P W : Type) (_ : Fintype Ω) (_ : Fintype P) (_ : Fintype W)
      (s : IsotropicSample T.system T.aperture Ω P W k α h C), s.x.physicalTable = T.law := by
  obtain ⟨Ω, _, P, W, _, _, _, x, coarse, fine, index, anchor, vc, xc,
    hphysical, hinj, hbin, hgeo, hpoint⟩ := hc
  exact ⟨Ω, P, W, inferInstance, inferInstance, inferInstance,
    ⟨x, coarse, fine, index, anchor, vc, xc, hinj, hbin, hgeo, hpoint⟩, hphysical⟩

namespace IsotropicSample

variable {S : PacketSystem} {n : ℕ} {D : Fin n → Aperture}
  {Ω P W : Type} [Fintype Ω] [Fintype P] [Fintype W] {k α h C : ℝ}
  (s : IsotropicSample S D Ω P W k α h C)

/-- Lowering the exponent only weakens the pointwise credit bound. -/
noncomputable def weaken {k' α' : ℝ} (he : 0 < S.ε) (he1 : S.ε ≤ 1)
    (hexp : k' - α' ≤ k - α) : IsotropicSample S D Ω P W k' α' h C := by
  classical
  refine { s with credit := ?_ }
  intro ω hω
  have hm : 0 ≤ fiberMass s.x.probability s.coarse (s.coarse ω) := by
    unfold fiberMass
    exact Finset.sum_nonneg fun v _ => by
      split_ifs <;> first | exact s.x.nonneg v | exact le_rfl
  exact (s.credit ω hω).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge he he1 hexp) hm)

theorem toCredit (K : ℝ) : IsotropicGeometricCredit (s.x.toTest K) k α h C := by
  classical
  have hsum : 0 < ∑ ω, s.x.probability ω := by rw [s.x.total]; norm_num
  obtain ⟨ω, -, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => s.x.nonneg ω)).mp hsum
  letI : Nonempty W := ⟨s.fine ω⟩
  exact ⟨Ω, inferInstance, P, W, inferInstance, inferInstance, inferInstance,
    s.x, s.coarse, s.fine, s.index, s.anchor, s.vcenter, s.xcenter, rfl,
    s.index_injective, s.absolute_bin, s.geometry, s.credit⟩

/-- Condition a full sample, keeping its geometric observables exactly.
The incoming credit estimate is supplied by the proved retention theorem. -/
noncomputable def condition (event : Ω → Prop) [DecidablePred event]
    (hevent : 0 < s.x.eventMass event) {k' α' : ℝ}
    (hpoint : ∀ ω, 0 < (s.x.condition event hevent).probability ω →
      fiberMass (s.x.condition event hevent).probability (fun v => (s.fine v, s.coarse v))
          (s.fine ω, s.coarse ω) ≤ S.ε ^ (k' - α') *
        fiberMass (s.x.condition event hevent).probability s.coarse (s.coarse ω)) :
    IsotropicSample S D Ω P W k' α' h C where
  x := s.x.condition event hevent
  coarse := s.coarse
  fine := s.fine
  index := s.index
  anchor := s.anchor
  vcenter := s.vcenter
  xcenter := s.xcenter
  index_injective := s.index_injective
  absolute_bin ω hω := s.absolute_bin ω (s.x.condition_support event hevent hω).2
  geometry ω hω := s.geometry ω (s.x.condition_support event hevent hω).2
  credit := hpoint

/-- Delete the unused below-floor physical rows without deleting any
auxiliary sample coordinates or changing their incoming credit. -/
theorem exists_restrictPhysicalFloor (B : ClassBounds)
    (hfloor : ∀ ω, 0 < s.x.probability ω →
      S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (s.x.site ω)) :
    ∃ s' : IsotropicSample (Cut.PacketSystem.fiberSystem S (physicalFloorTag S B) true)
      D Ω P W k α h C,
      s'.x.probability = s.x.probability ∧ s'.x.label = s.x.label ∧
      (∀ ω, 0 < s.x.probability ω →
        Cut.fiberObservation (physicalFloorTag S B) true (s'.x.site ω) = s.x.site ω) ∧
      (∀ K : ℝ, s'.x.toTest K = (s.x.toTest K).restrictPhysicalFloor B) := by
  classical
  obtain ⟨y, hprob, hlabel, hrecover, htable⟩ := s.x.exists_restrictPhysicalFloor B hfloor
  have hpos (ω : Ω) (hω : 0 < y.probability ω) : 0 < s.x.probability ω := by
    rwa [hprob] at hω
  let s' : IsotropicSample (Cut.PacketSystem.fiberSystem S (physicalFloorTag S B) true)
      D Ω P W k α h C := {
    x := y
    coarse := s.coarse
    fine := s.fine
    index := s.index
    anchor := s.anchor
    vcenter := s.vcenter
    xcenter := s.xcenter
    index_injective := s.index_injective
    absolute_bin := fun ω hω j => by
      change s.index (s.fine ω) j =
        ⌊S.W (Cut.fiberObservation (physicalFloorTag S B) true (y.site ω)) j /
          S.ε ^ ((S.HP - S.t) / 2)⌋
      rw [hrecover ω (hpos ω hω)]
      exact s.absolute_bin ω (hpos ω hω) j
    geometry := fun ω hω => by
      change |s.anchor (s.coarse ω) -
          S.c (Cut.fiberObservation (physicalFloorTag S B) true (y.site ω))| ≤ C * S.ε ^ S.t ∧
        ‖S.W (Cut.fiberObservation (physicalFloorTag S B) true (y.site ω)) - s.vcenter (s.coarse ω)‖ ≤
          C * S.ε ^ ((S.HP - S.t) / 2 - h) ∧
        ‖S.Y (Cut.fiberObservation (physicalFloorTag S B) true (y.site ω)) +
            (s.anchor (s.coarse ω) - S.c
              (Cut.fiberObservation (physicalFloorTag S B) true (y.site ω))) •
                S.W (Cut.fiberObservation (physicalFloorTag S B) true (y.site ω)) -
                  s.xcenter (s.coarse ω)‖ ≤ C * S.ε ^ ((S.HP - S.t) / 2 + S.t - h)
      rw [hrecover ω (hpos ω hω)]
      exact s.geometry ω (hpos ω hω)
    credit := fun ω hω => by
      rw [hprob] at hω ⊢
      exact s.credit ω hω }
  refine ⟨s', hprob, hlabel, hrecover, ?_⟩
  intro K
  change ⟨Cut.PacketSystem.fiberSystem S (physicalFloorTag S B) true, K, n, y.physicalTable, D⟩ =
    (s.x.toTest K).restrictPhysicalFloor B
  rw [htable]
  rfl

end IsotropicSample

end Submission.Obl.br3_critical_packet_forced_root_reduction
