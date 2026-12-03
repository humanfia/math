import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicRetention
import Submission.Obl.br3_critical_packet_forced_root_reduction.EndpointSample
import Submission.Obl.br3_critical_packet_forced_root_reduction.RestrictSample

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- Nonpositive credit can also be represented by actual geometric
labels: take the physical site itself as the coarse label. -/
theorem isotropicGeometry_of_nonpos {T : ScoreTest} {B : ClassBounds}
    {γ k η h C : ℝ} (hT : T.Valid B γ) (hk : k ≤ 0) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    IsotropicGeometricCredit T k η h C := by
  classical
  let x := ExtendedLaw.ofEndpointLaw hT.2.2
  let bin : Fin T.system.m → Fin 2 → ℤ := fun O j =>
    ⌊T.system.W O j / T.system.ε ^ ((T.system.HP - T.system.t) / 2)⌋
  let bins := Finset.univ.image bin
  let W := {w // w ∈ bins}
  let fine : (Fin T.system.m × Fin T.labels) → W :=
    fun ω => ⟨bin ω.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsum : 0 < ∑ ω, x.probability ω := by rw [x.total]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => x.nonneg ω)).mp hsum
  letI : Nonempty W := ⟨fine ω₀⟩
  have hε : 0 ≤ T.system.ε := hT.1.1.le
  refine ⟨_, inferInstance, Fin T.system.m, W, inferInstance, inferInstance, inferInstance,
    x, Prod.fst, fine, Subtype.val, T.system.c, T.system.W, T.system.Y,
    ExtendedLaw.ofEndpointLaw_physicalTable hT.2.2, Subtype.val_injective,
    fun _ _ _ => rfl, ?_, ?_⟩
  · intro ω _
    simp only [x, ExtendedLaw.ofEndpointLaw, sub_self, norm_zero, zero_smul, add_zero,
      abs_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · intro ω _
    have hone : 1 ≤ T.system.ε ^ (k - η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT.1.1 hT.1.2.1.le (by linarith)
    have hmass : 0 ≤ fiberMass x.probability Prod.fst ω.1 := by
      unfold fiberMass
      exact Finset.sum_nonneg (fun v _ => by split_ifs; exact x.nonneg v; exact le_rfl)
    have hjoint : fiberMass x.probability (fun v => (fine v, v.1)) (fine ω, ω.1) ≤
        fiberMass x.probability Prod.fst ω.1 := by
      unfold fiberMass
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : v.1 = ω.1 <;> by_cases hf : fine v = fine ω <;>
        simp [hv, hf, x.nonneg v, Prod.mk.injEq]
    exact hjoint.trans (le_mul_of_one_le_left hmass hone)

theorem HasIsotropicCredit.geometry {T : ScoreTest} {B : ClassBounds}
    {γ k η h C : ℝ} (hT : T.Valid B γ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hc : HasIsotropicCredit T k η h C) : IsotropicGeometricCredit T k η h C := by
  rcases hc with hk | hc
  · exact isotropicGeometry_of_nonpos hT hk hη hC
  · exact hc

/-- Deleting unused below-floor physical sites preserves the incoming
credit law and all its absolute geometric labels on the same carrier. -/
theorem IsotropicGeometricCredit.restrictPhysicalFloor {T : ScoreTest}
    {B : ClassBounds} {k η h C : ℝ} (hfloor : T.HasOutputFloor B)
    (hc : IsotropicGeometricCredit T k η h C) :
    IsotropicGeometricCredit (T.restrictPhysicalFloor B) k η h C := by
  classical
  obtain ⟨Ω, _, P, W, _, _, _, x, coarse, fine, index, anchor, vc, xc,
    hphysical, hinj, hbin, hgeom, hpoint⟩ := hc
  have hfloor' (ω : Ω) (hω : 0 < x.probability ω) :
      T.system.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖T.system.co i‖ ^ 2) ≤
        T.system.mass (x.site ω) := by
    apply hfloor (x.site ω) (x.label ω)
    rw [← hphysical]
    exact Submission.Lib.BR3PacketFinite.Information.fiber_mass_pos
      x.probability x.nonneg (fun v => (x.site v, x.label v)) ω hω
  obtain ⟨y, hprob, hlabel, hrecover, htable⟩ := x.exists_restrictPhysicalFloor B hfloor'
  refine ⟨Ω, inferInstance, P, W, inferInstance, inferInstance, inferInstance,
    y, coarse, fine, index, anchor, vc, xc, ?_, hinj, ?_, ?_, ?_⟩
  · refine htable.trans ?_
    funext O a
    rw [hphysical]
    rfl
  · intro ω hω j
    have hxω : 0 < x.probability ω := by rwa [hprob] at hω
    change index (fine ω) j =
      ⌊T.system.W (Cut.fiberObservation (physicalFloorTag T.system B) true (y.site ω)) j /
        T.system.ε ^ ((T.system.HP - T.system.t) / 2)⌋
    rw [hrecover ω hxω]
    exact hbin ω hxω j
  · intro ω hω
    have hxω : 0 < x.probability ω := by rwa [hprob] at hω
    change |anchor (coarse ω) -
        T.system.c (Cut.fiberObservation (physicalFloorTag T.system B) true (y.site ω))| ≤
          C * T.system.ε ^ T.system.t ∧
      ‖T.system.W (Cut.fiberObservation (physicalFloorTag T.system B) true (y.site ω)) -
        vc (coarse ω)‖ ≤ C * T.system.ε ^ ((T.system.HP - T.system.t) / 2 - h) ∧
      ‖T.system.Y (Cut.fiberObservation (physicalFloorTag T.system B) true (y.site ω)) +
          (anchor (coarse ω) - T.system.c
            (Cut.fiberObservation (physicalFloorTag T.system B) true (y.site ω))) •
              T.system.W (Cut.fiberObservation (physicalFloorTag T.system B) true (y.site ω)) -
                xc (coarse ω)‖ ≤
        C * T.system.ε ^ ((T.system.HP - T.system.t) / 2 + T.system.t - h)
    simp only [hrecover ω hxω]
    exact hgeom ω hxω
  · intro ω hω
    rw [hprob] at hω ⊢
    exact hpoint ω hω

end Submission.Obl.br3_critical_packet_forced_root_reduction
