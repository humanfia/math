import Submission.Obl.br3_rw_degree_controlled_collision_localization.LocalWitness
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Assembly
import Submission.Obl.br3_rw_degree_controlled_collision_localization.ScaleBounds

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

/-- The actual cell witness has one fixed absolute loss constant. -/
theorem cellWitnessProperty_100 {s d : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hd : 0 < d) (hd2 : d < 2) : CellWitnessProperty s d 100 := by
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := cell_witness_of_bounds hs hs1.le hd hd2.le hε
  obtain ⟨D₁, hD₁, hbounds⟩ := exists_zoomBounds hs.le hε
  refine ⟨min D₀ (min D₁ (1 / 4)), lt_min hD₀ (lt_min hD₁ (by norm_num)), ?_⟩
  intro ρ a h η hρ ha hscale hah hhD hη hsource P m T hC hLP hLT i Γ hpop hcoll hunion
  have hh : 0 < h := by
    by_contra hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hn)
    rw [← hscale] at hn'
    exact (not_lt_of_ge hn') hρ
  have hhD₀ : h < D₀ := hhD.trans_le (min_le_left _ _)
  have hhD₁ : h < D₁ := hhD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh4 : h ≤ 1 / 4 :=
    (hhD.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hb : ZoomBounds ρ η h s ε := hbounds ρ η h hρ hh hhD₁ hsource
  simpa only [neg_mul] using
    hlocal ρ a h η Γ hρ ha hah hh hhD₀ hh4 hscale hη hb P m T i
      hC hLP hLT hpop hcoll hunion

theorem complete_statement : Statement :=
  statement_of_cellWitness (fun _s _d hs hs1 hd hd2 =>
    ⟨100, by norm_num, cellWitnessProperty_100 hs hs1 hd hd2⟩)

end Submission.Obl.br3_rw_degree_controlled_collision_localization
