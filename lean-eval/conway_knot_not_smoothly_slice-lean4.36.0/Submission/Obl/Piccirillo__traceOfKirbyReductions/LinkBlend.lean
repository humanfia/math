import Submission.Obl.Piccirillo__traceOfKirbyReductions.LabelDisplacement
import Submission.Lib.MarkedHandles

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Function Metric LeanEval.KnotTheory
open Submission.Lib.MarkedHandles Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval NNReal ContDiff

noncomputable section

/-- A simultaneous straight interpolation through finitely many disjoint
projected embedded circles extends to an ambient topological identification. -/
theorem projected_link_blend_isotopy {ι : Type*} [Finite ι] {f g : ι → ℝ → R3}
    (fc : ∀ i, Continuous (f i)) (gc : ∀ i, Continuous (g i))
    (fp : ∀ i, Periodic (f i) period) (gp : ∀ i, Periodic (g i) period)
    (lip : ∀ i, LocallyLipschitz (g i-f i))
    (inj : ∀ (t : I) i, InjOn (blend t (f i) (g i)) (Ico 0 period))
    (lower : ∀ (t : I) i a, a ∈ Ico 0 period → ∃ r > 0, ∃ m > 0, ∃ L,
      ProjectionBound (blend t (f i) (g i)) (ball a r) L m)
    (apart : ∀ t : I, Pairwise fun i j =>
      Disjoint (range (blend t (f i) (g i))) (range (blend t (f j) (g j)))) :
    ∃ Φ : TopAmbientIsotopy, ∀ i s, Φ.H 1 (f i s) = g i s := by
  let q (t : I) (i : ι) := blend t (f i) (g i)
  let P (t s : I) := ∃ Φ : TopAmbientIsotopy, ∀ i u, Φ.H 1 (q t i u) = q s i u
  have local_move (t : I) : ∀ᶠ s in 𝓝 t, P t s := by
    have qc (i) : Continuous (q t i) := by unfold q blend; fun_prop (disch := assumption)
    have qp (i) := blend_periodic (fp i) (gp i) t
    choose d c hc move using fun i => extend_projected_displacement (qc i) (qp i) (inj t i)
      (lower t i) (show Periodic (g i-f i) period from fun s => by
        change g i (s+_) - f i (s+_) = _; rw [gp i s,fp i s]; rfl) (lip i)
    have ck (i) : IsCompact (range (q t i)) := by
      rw [← (qp i).image_Icc (mul_pos two_pos Real.pi_pos) 0]
      exact isCompact_Icc.image (qc i)
    obtain ⟨D,C,hD,agree⟩ := extend_disjoint_fields (fun i => range (q t i)) d ck (apart t) hc
    have act (i) (s) : D (q t i s) = g i s - f i s :=
      (agree i (mem_range_self s)).trans (move i s)
    have cc : Continuous (fun s : I => |(s:ℝ)-(t:ℝ)| * (C:ℝ)) := by fun_prop
    filter_upwards [cc.continuousAt.eventually_lt continuousAt_const
      (show |(t:ℝ)-(t:ℝ)| * (C:ℝ) < 1/2 by simp)] with s small
    let w (x : R3) := ((s:ℝ)-(t:ℝ)) • D x
    have hw : LipschitzWith (1/2 : ℝ≥0) w := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (((s:ℝ)-(t:ℝ)) • D x) (((s:ℝ)-(t:ℝ)) • D y) ≤ _
      rw [dist_smul₀,Real.norm_eq_abs]
      calc
        _ ≤ |(s:ℝ)-(t:ℝ)| * ((C:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hD.dist_le_mul x y) (abs_nonneg _)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by simpa using small.le) dist_nonneg
    obtain ⟨Φ,mv⟩ := Submission.Obl.Piccirillo__inscribedPolygonRoundings.ambient_displacement w hw
    refine ⟨Φ,fun i u => ?_⟩
    rw [show Φ.H 1 (q t i u) = q t i u + w (q t i u) by simpa using mv 1 (q t i u)]
    dsimp only [w]
    rw [act]
    change (f i u+(t:ℝ) • (g i u-f i u)) + ((s:ℝ)-(t:ℝ)) • (g i u-f i u) = f i u+(s:ℝ) • (g i u-f i u)
    rw [sub_smul]; abel
  have all_times (t s : I) : P t s := by
    apply isPreconnected_univ.induction₂ P (fun z _ => (local_move z).filter_mono nhdsWithin_le_nhds) _ _
      (mem_univ t) (mem_univ s)
    · rintro u v w _ _ _ ⟨Φ,hΦ⟩ ⟨Ψ,hΨ⟩
      exact ⟨compIsotopy Ψ Φ,fun i a => (congrArg (Ψ.H 1) (hΦ i a)).trans (hΨ i a)⟩
    · rintro u v _ _ ⟨Φ,hΦ⟩
      exact ⟨invIsotopy Φ,fun i a => (congrArg (Φ.Hinv 1) (hΦ i a).symm).trans (Φ.inv_left 1 _)⟩
  obtain ⟨Φ,action⟩ := all_times 0 1
  exact ⟨Φ,fun i s => by simpa [q,blend] using action i s⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
