-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/ScaleAtoms.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.ScaleBessel

namespace Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory Finset
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds (IsRootPhase)
open br3_restricted_root_packet_bounds.GramDecay

/-- Synthesis at an arbitrary time anchor. -/
noncomputable def scaleSynthesis {n : ℕ} (Φ : ℝ → Plane → Plane → ℝ)
    (lam c ρ : ℝ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
    (co : Fin n → ℂ) (v : Plane) : ℂ :=
  ∑ i, co i * modelAtom Φ lam c ρ (V i) (X i) (η i) v

theorem memLp_scaleSynthesis {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (V X : Fin n → Plane) (η : Fin n → Plane → ℂ) (co : Fin n → ℂ)
    {R : ℝ} {M : ℕ → ℝ} (hη : ∀ i, IsModelWindow R M (η i)) (p : ENNReal) :
    MemLp (scaleSynthesis Φ lam c ρ V X η co) p volume :=
  memLp_finsetSum univ fun i _ =>
    (memLp_modelAtom hc hgrad lam hρ (V i) (X i) (hη i) p).const_mul (co i)

theorem toLp_scaleSynthesis {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (V X : Fin n → Plane) (η : Fin n → Plane → ℂ) (co : Fin n → ℂ)
    {R : ℝ} {M : ℕ → ℝ} (hη : ∀ i, IsModelWindow R M (η i)) :
    (memLp_scaleSynthesis hgrad hc lam hρ V X η co hη 2).toLp _ =
      ∑ i, co i • Packet.packetLp hc hgrad lam hρ
        (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1 := by
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hgrad lam hρ (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1
  apply Lp.ext
  refine (memLp_scaleSynthesis hgrad hc lam hρ V X η co hη 2).coeFn_toLp.trans ?_
  refine ((Lp.coeFn_fun_finsetSum univ (fun i => co i • P i)).trans ?_).symm
  have hP (i : Fin n) :
      (co i • P i : Lp ℂ 2 (volume : Measure Plane)) =ᵐ[volume]
        fun v => co i * modelAtom Φ lam c ρ (V i) (X i) (η i) v := by
    refine (Lp.coeFn_smul (co i) (P i)).trans ?_
    have heq := (Packet.memLp_packet hc hgrad lam hρ
      (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1 2).coeFn_toLp
    filter_upwards [heq] with v hv
    change co i * P i v = _
    rw [show P i v = Packet.packet Φ lam c ρ (V i) (X i)
      (fun v => conj (η i v)) v from hv, ← modelAtom_eq_packet]
  have hsum := eventuallyEq_sum (s := (univ : Finset (Fin n))) (fun i _ => hP i)
  filter_upwards [hsum] with v hv
  simpa only [Finset.sum_apply, scaleSynthesis] using hv

/-- Synthesis Bessel at arbitrary natural scales and arbitrary time anchor. -/
theorem exists_scale_synthesis_bound (R a₀ a₁ A : ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (J : ℕ) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ (lam * ρ)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, IsModelWindow R M (η i)) →
      (eLpNorm (scaleSynthesis Φ lam c ρ V X η co) 2 volume).toReal ^ 2 ≤
        C * ∑ i, ‖co i‖ ^ 2 := by
  obtain ⟨C, hC, hRows⟩ := exists_natural_scale_packet_rows R a₀ a₁ A hR ha₀ hA J M
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X η co col hsep hη
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hPhase.2.2.2.2.2 lam hρ (V i) (X i) (hη i).conj.1.continuous (hη i).conj.2.1
  have hRows' : ∀ i, ∑ j, ‖inner ℂ (P i) (P j)‖ ≤ C :=
    hRows lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X
      (fun i v => conj (η i v)) col hsep (fun i => (hη i).conj)
  have hb := Submission.Lib.BR3Packet.packet_synthesis_bessel P hC hRows' (WithLp.toLp 2 co)
  calc
    _ = ‖(memLp_scaleSynthesis hPhase.2.2.2.2.2 hc lam hρ V X η co hη 2).toLp _‖ ^ 2 := by
      rw [Lp.norm_toLp]
    _ = ‖∑ i, co i • P i‖ ^ 2 := by
      rw [toLp_scaleSynthesis hPhase.2.2.2.2.2 hc lam hρ V X η co hη]
    _ ≤ _ := hb

end Submission.Obl.br3_packet_preliminary_rate
