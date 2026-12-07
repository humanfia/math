import Submission.Rado.PerronEnvelope

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace CoordinateDiskData.ChartwiseSubharmonicOn

variable {u : X → ℝ} {s : Set X}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem of_locally_max_harmonic (huContinuous : Continuous u)
    (hlocal : ∀ x ∈ s, ∃ f g : X → ℝ,
      HarmonicAt (inChart f x) (chartAt ℂ x x) ∧
      HarmonicAt (inChart g x) (chartAt ℂ x x) ∧
      u =ᶠ[𝓝 x] fun y => Max.max (f y) (g y)) :
    CoordinateDiskData.ChartwiseSubharmonicOn u s := by
  refine ⟨huContinuous, ?_⟩
  intro disk hdisk h hcontinuous hharmonic hboundary
  let q : X → ℝ := fun x => u x - h x
  have hqContinuous : Continuous q := huContinuous.sub hcontinuous
  intro x hx
  by_contra hxle
  have hxpos : 0 < q x := by
    dsimp [q]
    linarith
  obtain ⟨p, hpDisk, hpmax⟩ :=
    disk.isCompact_closedDisk.exists_isMaxOn ⟨x, hx⟩ hqContinuous.continuousOn
  have hqp_pos : 0 < q p := hxpos.trans_le (hpmax hx)
  have hpOpen : p ∈ disk.openDisk := by
    by_contra hp
    have hpBoundary := disk.closedDisk_sdiff_openDisk_subset_boundaryCircle ⟨hpDisk, hp⟩
    have := hboundary p hpBoundary
    dsimp [q] at hqp_pos
    linarith
  let A : Set X := disk.closedDisk ∩ {y | q y = q p}
  have hpA : p ∈ A := ⟨hpDisk, rfl⟩
  have hAClosed : IsClosed A :=
    disk.isClosed_closedDisk.inter (isClosed_eq hqContinuous continuous_const)
  have hAOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyOpen : y ∈ disk.openDisk := by
      by_contra hyNot
      have hyBoundary :=
        disk.closedDisk_sdiff_openDisk_subset_boundaryCircle ⟨hy.1, hyNot⟩
      have hyNonpos := hboundary y hyBoundary
      have hyPos : 0 < q y := by rw [hy.2]; exact hqp_pos
      dsimp [q] at hyPos
      linarith
    have hqLocalMax : IsLocalMax q y := by
      filter_upwards [disk.isOpen_openDisk.eventually_mem hyOpen] with z hz
      rw [hy.2]
      exact hpmax ⟨hz.1, ball_subset_closedBall hz.2⟩
    obtain ⟨f, g, hf, hg, hueq⟩ := hlocal y (hdisk ⟨hyOpen.1, ball_subset_closedBall hyOpen.2⟩)
    have hueq_y : u y = Max.max (f y) (g y) := hueq.self_of_nhds
    have hh := hharmonic y hyOpen
    have hconst : q =ᶠ[𝓝 y] fun _ => q y := by
      rcases le_total (g y) (f y) with hgf | hfg
      · have hbranchMax : IsLocalMax (fun z => f z - h z) y := by
          filter_upwards [hqLocalMax, hueq] with z hz hzu
          calc
            f z - h z ≤ u z - h z := sub_le_sub_right (by rw [hzu]; exact le_max_left _ _) _
            _ ≤ u y - h y := hz
            _ = f y - h y := by rw [hueq_y, max_eq_left hgf]
        have hbranchHarmonic :
            ChartwiseHarmonicOn (fun z => f z - h z) ({y} : Set X) := by
          intro z hz
          rw [mem_singleton_iff.mp hz]
          change HarmonicAt (inChart f y - inChart h y) (chartAt ℂ y y)
          exact hf.sub hh
        have hbranchConst := hbranchHarmonic.eventuallyEq_const_of_isLocalMax
          (mem_singleton y) hbranchMax
        filter_upwards [hqLocalMax, hueq, hbranchConst] with z hz hzu hzconst
        apply le_antisymm hz
        dsimp [q]
        calc
          u y - h y = f y - h y := by rw [hueq_y, max_eq_left hgf]
          _ = f z - h z := hzconst.symm
          _ ≤ u z - h z := sub_le_sub_right (by rw [hzu]; exact le_max_left _ _) _
      · have hbranchMax : IsLocalMax (fun z => g z - h z) y := by
          filter_upwards [hqLocalMax, hueq] with z hz hzu
          calc
            g z - h z ≤ u z - h z := sub_le_sub_right (by rw [hzu]; exact le_max_right _ _) _
            _ ≤ u y - h y := hz
            _ = g y - h y := by rw [hueq_y, max_eq_right hfg]
        have hbranchHarmonic :
            ChartwiseHarmonicOn (fun z => g z - h z) ({y} : Set X) := by
          intro z hz
          rw [mem_singleton_iff.mp hz]
          change HarmonicAt (inChart g y - inChart h y) (chartAt ℂ y y)
          exact hg.sub hh
        have hbranchConst := hbranchHarmonic.eventuallyEq_const_of_isLocalMax
          (mem_singleton y) hbranchMax
        filter_upwards [hqLocalMax, hueq, hbranchConst] with z hz hzu hzconst
        apply le_antisymm hz
        dsimp [q]
        calc
          u y - h y = g y - h y := by rw [hueq_y, max_eq_right hfg]
          _ = g z - h z := hzconst.symm
          _ ≤ u z - h z := sub_le_sub_right (by rw [hzu]; exact le_max_right _ _) _
    filter_upwards [disk.isOpen_openDisk.eventually_mem hyOpen, hconst] with z hz hzconst
    exact ⟨⟨hz.1, ball_subset_closedBall hz.2⟩, hzconst.trans hy.2⟩
  have hAClopen : IsClopen A := ⟨hAClosed, hAOpen⟩
  have hAUniv : A = Set.univ := hAClopen.eq_univ ⟨p, hpA⟩
  exact disk.closedDisk_ne_univ (Set.Subset.antisymm (subset_univ _) (by
    rw [← hAUniv]
    exact inter_subset_left))

end CoordinateDiskData.ChartwiseSubharmonicOn

end
end Submission.Rado
