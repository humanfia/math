import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SmoothCurves
import Submission.Obl.jordan_biholomorph_uniform_continuity.Janiszewski

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open jordan_biholomorph_uniform_continuity

/-- Attach finitely many compact continua through external accesses to a common
exterior region, obtaining a closed connected cut with bounded complement. -/
lemma closed_cut_of_finite_attachments {ι : Type*} [Fintype ι]
    {K P S : Set ℂ} (hK : IsCompact K) (hc : IsConnected Kᶜ)
    (A : ι → Set ℂ) (p : ι → ℂ)
    (hAcomp : ∀ i, IsCompact (A i)) (hAconn : ∀ i, IsConnected (A i))
    (hpA : ∀ i, p i ∈ A i) (hpS : ∀ i, p i ∈ S)
    (hAJ : ∀ i, A i ∩ frontier K ⊆ S) (hPA : P ⊆ ⋃ i, A i)
    (haccess : ∀ i, ∃ B : Set ℂ, IsCompact B ∧ IsConnected B ∧ p i ∈ B ∧
      (∃ q ∈ B, q ∉ K) ∧ B ∩ K ⊆ {p i}) :
    ∃ T : Set ℂ, IsClosed T ∧ IsConnected T ∧ Bornology.IsBounded Tᶜ ∧
      P ⊆ T ∧ T ∩ frontier K ⊆ S := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let v : ℂ := (|R| + 1 : ℝ)
  have hvR : v ∉ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, not_le, v, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have hvK : v ∉ K := fun hv => hvR (ball_subset_closedBall (hR hv))
  let H := closure (closedBall (0 : ℂ) R)ᶜ
  have hHcomp : IsClosed H := isClosed_closure
  have hHconn : IsConnected H := (isPathConnected_compl_closedBall (0 : ℂ) R).isConnected.closure
  have hvH : v ∈ H := subset_closure hvR
  have hHK : H ⊆ Kᶜ := by
    have hnorm : H ⊆ {w : ℂ | R ≤ ‖w‖} := by
      apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
      intro w hw
      exact (show R < ‖w‖ from by simpa using hw).le
    intro w hw hwK
    have hb : ‖w‖ < R := by simpa using hR hwK
    exact not_lt_of_ge (hnorm hw) hb
  choose B hBcomp hBconn hpB hq hBK using haccess
  choose q hqB hqK using hq
  let γ (i : ι) : FlatCurve Kᶜ (q i) v :=
    Classical.choice (exists_flatCurve hK.isClosed.isOpen_compl hc.isPreconnected (hqK i) hvK)
  let Q (i : ι) := (γ i).path '' Icc 0 (γ i).length
  have hQcomp (i : ι) : IsCompact (Q i) := isCompact_Icc.image (γ i).smooth.continuous
  have hQconn (i : ι) : IsConnected (Q i) :=
    (isConnected_Icc (γ i).length_pos.le).image _ (γ i).smooth.continuous.continuousOn
  have hqQ (i : ι) : q i ∈ Q i :=
    ⟨0, ⟨le_rfl, (γ i).length_pos.le⟩, (γ i).source 0 le_rfl⟩
  have hvQ (i : ι) : v ∈ Q i :=
    ⟨(γ i).length, ⟨(γ i).length_pos.le, le_rfl⟩, (γ i).target _ le_rfl⟩
  have hQK (i : ι) : Q i ⊆ Kᶜ := by
    rintro _ ⟨t, _, rfl⟩
    exact (γ i).maps t
  let C (i : ι) := (A i ∪ B i) ∪ Q i
  have hCcomp (i : ι) : IsCompact (C i) := (hAcomp i |>.union (hBcomp i)).union (hQcomp i)
  have hCconn (i : ι) : IsConnected (C i) := by
    exact ((hAconn i).union ⟨p i, hpA i, hpB i⟩ (hBconn i)).union
      ⟨q i, Or.inr (hqB i), hqQ i⟩ (hQconn i)
  have hvC (i : ι) : v ∈ C i := Or.inr (hvQ i)
  let T := H ∪ ⋃ i, C i
  have hTconn : IsConnected T := by
    refine ⟨⟨v, Or.inl hvH⟩, isPreconnected_of_forall v ?_⟩
    intro w hw
    rcases hw with hw | hw
    · exact ⟨H, subset_union_left, hvH, hw, hHconn.isPreconnected⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact ⟨C i, (subset_iUnion C i).trans subset_union_right, hvC i, hi,
        (hCconn i).isPreconnected⟩
  refine ⟨T, hHcomp.union (isCompact_iUnion hCcomp).isClosed, hTconn, ?_, ?_, ?_⟩
  · apply (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
    intro w hw
    by_contra hn
    exact hw (Or.inl (subset_closure hn))
  · intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hPA hw)
    exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl (Or.inl hi)⟩)
  · rintro w ⟨hw, hwJ⟩
    rcases hw with hw | hw
    · exact False.elim (hHK hw (hK.isClosed.frontier_subset hwJ))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      rcases hi with (hi | hi) | hi
      · exact hAJ i ⟨hi, hwJ⟩
      · have heq : w = p i := hBK i ⟨hi, hK.isClosed.frontier_subset hwJ⟩
        exact heq ▸ hpS i
      · exact False.elim (hQK i hi (hK.isClosed.frontier_subset hwJ))

end Submission.Obl.repelling_equator_orbit_meets_basin
