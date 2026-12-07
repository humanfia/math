-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Atoms.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.Synthesis
import Submission.Obl.br3_restricted_root_packet_bounds.RootGram

namespace Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory Finset
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds (IsRootPhase)

open br3_restricted_root_packet_bounds.GramDecay

/-- The fixed support and derivative bounds for a model window. -/
def IsModelWindow (R : ℝ) (M : ℕ → ℝ) (η : Plane → ℂ) : Prop :=
  ContDiff ℝ ∞ η ∧ (∀ v, η v ≠ 0 → ‖v‖ ≤ R) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k η v‖ ≤ M k

/-- A normalized synthesis atom, with the sign used in the frozen model. -/
noncomputable def modelAtom (Φ : ℝ → Plane → Plane → ℝ) (lam c ρ : ℝ)
    (V X : Plane) (η : Plane → ℂ) (v : Plane) : ℂ :=
  (ρ⁻¹ : ℂ) * η (ρ⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ c X v : ℝ) : ℂ)))

/-- The explicit finite root synthesis, anchored at time `1/2`. -/
noncomputable def modelSynthesis {n : ℕ} (Φ : ℝ → Plane → Plane → ℝ)
    (lam ρ : ℝ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
    (co : Fin n → ℂ) (v : Plane) : ℂ :=
  ∑ i, co i * modelAtom Φ lam (1 / 2) ρ (V i) (X i) (η i) v

theorem modelAtom_eq_packet (Φ : ℝ → Plane → Plane → ℝ) (lam c ρ : ℝ)
    (V X : Plane) (η : Plane → ℂ) :
    modelAtom Φ lam c ρ V X η = Packet.packet Φ lam c ρ V X (fun v => conj (η v)) := by
  funext v
  simp only [modelAtom, Packet.packet, Complex.conj_conj]
  ring

theorem IsModelWindow.conj {R : ℝ} {M : ℕ → ℝ} {η : Plane → ℂ}
    (hη : IsModelWindow R M η) : IsModelWindow R M (fun v => conj (η v)) := by
  refine ⟨Complex.conjCLE.contDiff.comp hη.1, ?_, ?_⟩
  · intro v hv
    apply hη.2.1 v
    intro hzero
    exact hv (by simp [hzero])
  · intro k v
    have h := Complex.conjLIE.norm_iteratedFDeriv_comp_left η v k
    exact (h.trans_le (hη.2.2 k v))

theorem memLp_modelAtom {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V X : Plane)
    {R : ℝ} {M : ℕ → ℝ} {η : Plane → ℂ} (hη : IsModelWindow R M η) (p : ENNReal) :
    MemLp (modelAtom Φ lam c ρ V X η) p volume := by
  rw [modelAtom_eq_packet]
  exact Packet.memLp_packet hc hgrad lam hρ V X hη.conj.1.continuous hη.conj.2.1 p

theorem memLp_modelSynthesis {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (V X : Fin n → Plane)
    (η : Fin n → Plane → ℂ) (co : Fin n → ℂ) {R : ℝ} {M : ℕ → ℝ}
    (hη : ∀ i, IsModelWindow R M (η i)) (p : ENNReal) :
    MemLp (modelSynthesis Φ lam ρ V X η co) p volume := by
  exact memLp_finsetSum univ fun i _ =>
    (memLp_modelAtom (by constructor <;> norm_num) hgrad lam hρ (V i) (X i) (hη i) p).const_mul (co i)

/-- The function-level finite synthesis agrees with Hilbert-space synthesis. -/
theorem toLp_modelSynthesis {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (V X : Fin n → Plane)
    (η : Fin n → Plane → ℂ) (co : Fin n → ℂ) {R : ℝ} {M : ℕ → ℝ}
    (hη : ∀ i, IsModelWindow R M (η i)) :
    (memLp_modelSynthesis hgrad lam hρ V X η co hη 2).toLp _ =
      ∑ i, co i • Packet.packetLp (c := (1 / 2 : ℝ)) (by constructor <;> norm_num) hgrad lam hρ
        (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1 := by
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp (c := (1 / 2 : ℝ)) (by constructor <;> norm_num) hgrad lam hρ
      (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1
  apply Lp.ext
  refine (memLp_modelSynthesis hgrad lam hρ V X η co hη 2).coeFn_toLp.trans ?_
  refine ((Lp.coeFn_fun_finsetSum univ (fun i => co i • P i)).trans ?_).symm
  have hP (i : Fin n) :
      (co i • P i : Lp ℂ 2 (volume : Measure Plane)) =ᵐ[volume]
        fun v => co i * modelAtom Φ lam (1 / 2) ρ (V i) (X i) (η i) v := by
    refine (Lp.coeFn_smul (co i) (P i)).trans ?_
    have heq := (Packet.memLp_packet (c := (1 / 2 : ℝ)) (by constructor <;> norm_num)
      hgrad lam hρ (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1 2).coeFn_toLp
    filter_upwards [heq] with v hv
    change co i * P i v = _
    rw [show P i v = Packet.packet Φ lam (1 / 2) ρ (V i) (X i)
      (fun v => conj (η i v)) v from hv, ← modelAtom_eq_packet]
  have hsum := eventuallyEq_sum (s := (univ : Finset (Fin n))) (fun i _ => hP i)
  filter_upwards [hsum] with v hv
  simpa only [Finset.sum_apply, modelSynthesis] using hv

end Submission.Obl.br3_packet_preliminary_rate
