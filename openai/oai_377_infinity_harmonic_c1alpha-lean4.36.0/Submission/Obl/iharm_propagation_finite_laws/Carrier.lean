import Mathlib
import Submission.Obl.iharm_fit_compactness.Basic

namespace Submission.Obl.iharm_propagation_finite_laws

open Set
open iharm_fit_compactness (Fit)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fit_iff_fixed {C r : ℝ} {v : E × ℝ → ℝ} {z : E × ℝ} {p : E} {a : ℝ} :
    Fit C v z.1 z.2 r p a ↔
      ∀ (u : E) (l : ℝ), |l| ≤ r → ‖u‖ ≤ r →
        |v (z.1 + (u + l • p), z.2 + l) - v z - inner ℝ p (u + l • p) -
          (a - ‖p‖ ^ 2 / 2) * l| ≤ C * r := by
  constructor
  · intro h u l hl hu
    exact h _ _ hl (by simpa using hu)
  · intro h u l hl hu
    simpa using h (u - l • p) l hl hu

theorem isClosed_fit {C r : ℝ} {v : E × ℝ → ℝ} (hv : Continuous v) :
    IsClosed {q : (E × ℝ) × E × ℝ | Fit C v q.1.1 q.1.2 r q.2.1 q.2.2} := by
  simp only [fit_iff_fixed, ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun l =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  apply isClosed_le _ continuous_const
  fun_prop

def pointBox (B : ℝ) : Set (E × ℝ) :=
  {z | ‖z.1‖ ≤ B ∧ 0 ≤ z.2 ∧ z.2 ≤ B}

def markBox (C B r G : ℝ) (v : E × ℝ → ℝ) : Set ((E × ℝ) × E × ℝ) :=
  {q | ‖q.1.1‖ ≤ B ∧ r ≤ q.1.2 ∧ q.1.2 ≤ B ∧ ‖q.2.1‖ ≤ G ∧
    |q.2.2| ≤ G ∧ Fit C v q.1.1 q.1.2 r q.2.1 q.2.2}

theorem isCompact_pointBox [FiniteDimensional ℝ E] (B : ℝ) :
    IsCompact (pointBox (E := E) B) := by
  apply (isCompact_closedBall (0 : E × ℝ) B).of_isClosed_subset
  · exact (isClosed_le (continuous_fst.norm) continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff]
    exact ⟨hz.1, abs_le.mpr ⟨by linarith only [hz.1, norm_nonneg z.1, hz.2.1], hz.2.2⟩⟩

theorem isCompact_markBox [FiniteDimensional ℝ E] {C B r G : ℝ}
    {v : E × ℝ → ℝ} (hv : Continuous v) (hr : 0 ≤ r) :
    IsCompact (markBox C B r G v) := by
  refine IsCompact.of_isClosed_subset ((isCompact_pointBox (E := E) B).prod
    ((isCompact_closedBall (0 : E) G).prod (isCompact_Icc : IsCompact (Icc (-G) G)))) ?_ ?_
  · exact (isClosed_le (f := fun q : (E × ℝ) × E × ℝ => ‖q.1.1‖) (g := fun _ : (E × ℝ) × E × ℝ => B)
        (continuous_fst.fst.norm) (continuous_const)).inter
      ((isClosed_le (f := fun _ : (E × ℝ) × E × ℝ => r) (g := fun q : (E × ℝ) × E × ℝ => q.1.2)
        (continuous_const) (continuous_fst.snd)).inter
      ((isClosed_le (f := fun q : (E × ℝ) × E × ℝ => q.1.2) (g := fun _ : (E × ℝ) × E × ℝ => B)
        (continuous_fst.snd) (continuous_const)).inter
      ((isClosed_le (f := fun q : (E × ℝ) × E × ℝ => ‖q.2.1‖) (g := fun _ : (E × ℝ) × E × ℝ => G)
        (continuous_snd.fst.norm) (continuous_const)).inter
      ((isClosed_le (f := fun q : (E × ℝ) × E × ℝ => |q.2.2|) (g := fun _ : (E × ℝ) × E × ℝ => G)
        (continuous_snd.snd.abs) (continuous_const)).inter (isClosed_fit hv)))))
  · intro q hq
    exact ⟨⟨hq.1, hr.trans hq.2.1, hq.2.2.1⟩,
      by simpa using hq.2.2.2.1, abs_le.mp hq.2.2.2.2.1⟩

def carrier (C B : ℝ) (r G : ℕ → ℝ) (v : E × ℝ → ℝ) :
    Set ((E × ℝ) × Bool × (ℕ → (E × ℝ) × E × ℝ)) :=
  pointBox B ×ˢ (univ ×ˢ Set.pi univ (fun j => markBox C B (r j) (G j) v))

theorem isCompact_carrier [FiniteDimensional ℝ E] {C B : ℝ} {r G : ℕ → ℝ}
    {v : E × ℝ → ℝ} (hv : Continuous v) (hr : ∀ j, 0 ≤ r j) :
    IsCompact (carrier C B r G v) := by
  apply (isCompact_pointBox B).prod (isCompact_univ.prod _)
  exact isCompact_univ_pi fun j => isCompact_markBox hv (hr j)

end Submission.Obl.iharm_propagation_finite_laws
