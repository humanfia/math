-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/EntropyChain.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/EntropyChain.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.RetainedPencilEntropy
import Submission.Lib.BR3PacketFinite.InformationRepayment

/-!
The tube insertion works on any current probability law. Its chart may
stop at an intermediate point prefix. Ordinary windows before and after
that prefix are retained by the same information chain.

The tube decomposition is adapted from this LOT tree's o157/x0782,
TubeChain.lean, commit a4e524d1. That file records its basis as accepted
o207 (x0608) and BR3PacketFinite.Information. Here the uniform incidence
law is replaced by an arbitrary law, and the information of the point
prefix is kept for subsequent outer windows.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

section AbstractChain

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

local instance chainPairMSC : MeasurableSingletonClass (Ω × Ω) :=
  Prod.instMeasurableSingletonClass

local instance chainTripleMSC : MeasurableSingletonClass ((Ω × Ω) × Ω) :=
  Prod.instMeasurableSingletonClass

/-- Insert the actual tube chart inside a single conditional information
window. The point observation `Q` may be an intermediate prefix. -/
theorem tube_information_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Λ Q X₀ G Xt : Ω → Ω)
    (fG : Ω × Ω → Ω) (hG : ∀ ω, G ω = fG (Λ ω, X₀ ω))
    (ft : Ω × (Ω × Ω) → Ω) (ht : ∀ ω, Xt ω = ft (Q ω, (G ω, X₀ ω))) :
    information μ G Q X₀ + information μ Xt Λ (fun ω => (G ω, X₀ ω)) ≤
      information μ Λ Q X₀ := by
  have hm (A : Ω → Ω) : Measurable A := Measurable.of_discrete
  have hpair : information μ Q (fun ω => (G ω, Λ ω)) X₀ =
      information μ Q Λ X₀ := by
    have e₁ : entropy μ (fun ω => ((G ω, Λ ω), X₀ ω)) =
        entropy μ (fun ω => (Λ ω, X₀ ω)) := by
      exact entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
        (fun p => (p.1.2, p.2)) (fun p => ((fG p, p.1), p.2))
        (fun _ => rfl) (fun ω => by simp [hG ω])
    have e₂ : entropy μ (fun ω => (Q ω, (G ω, Λ ω), X₀ ω)) =
        entropy μ (fun ω => (Q ω, Λ ω, X₀ ω)) := by
      exact entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
        (fun p => (p.1, p.2.1.2, p.2.2))
        (fun p => (p.1, (fG (p.2.1, p.2.2), p.2.1), p.2.2))
        (fun _ => rfl) (fun ω => by simp [hG ω])
    unfold information
    rw [e₁, e₂]
  have hc := information_chain μ (hm Q) (hm G) (hm Λ) (hm X₀)
  rw [hpair] at hc
  have hd := information_comp_le μ (hm Q) (hm Λ)
    ((hm G).prodMk (hm X₀)) (hm Xt) ft ht
  rw [information_symm μ (hm Q) (hm Λ) (hm X₀),
    information_symm μ (hm Q) (hm G) (hm X₀)] at hc
  linarith only [hc, hd]

/-- The exact collision cost of chart point quantization, on the
current law. -/
theorem conditional_chart_entropy_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q Xt : Ω → Ω) {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (z : Ω → Z)
    (ft : Ω × Z → Ω) (ht : ∀ ω, Xt ω = ft (Q ω, z ω)) :
    conditional μ Xt z = conditional μ Q z -
      conditional μ Q (fun ω => (Xt ω, z ω)) := by
  have hp : conditional μ (fun ω => (Q ω, Xt ω)) z = conditional μ Q z := by
    unfold conditional
    congr 1
    exact entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun p => (p.1.1, p.2)) (fun p => ((p.1, ft p), p.2))
      (fun _ => rfl) (fun ω => by simp [ht ω])
  have hc := conditional_chain μ (X := Q) (Y := Xt) (Z := z)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [hp] at hc
  linarith only [hc]

end AbstractChain

section IncidenceChain

variable {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
  [Nonempty (IΩ P T)]

local instance incidenceChainPairMSC : MeasurableSingletonClass (IΩ P T × IΩ P T) :=
  Prod.instMeasurableSingletonClass

/-- The line entropy is bounded by the original union under any law
on the original incidence space. -/
theorem entropy_original_line_le (μ : Measure (IΩ P T)) :
    entropy μ (lineLab P T) ≤ Real.log ((P.biUnion T).card : ℝ) := by
  have he : univ.image (fun ω : IΩ P T => ω.1.2) = P.biUnion T := by
    classical
    ext l
    constructor
    · rintro hl
      obtain ⟨ω, _, rfl⟩ := mem_image.mp hl
      have hω := mem_incPairs.mp ω.2
      exact mem_biUnion.mpr ⟨ω.1.1, hω.1, hω.2⟩
    · intro hl
      obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl
      exact mem_image.mpr ⟨⟨(x, l), mem_incPairs.mpr ⟨hx, hlx⟩⟩, mem_univ _, rfl⟩
  simpa only [he, lineLab] using entropy_lab_le μ (fun ω : IΩ P T => ω.1.2)

/-- Arbitrary valid lower bounds on the windows, including a localized
tube insertion, add on the retained law. Only one global `log K` loss
is paid for the full original pencil entropy. -/
theorem retained_log_union_ge (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (pt : ℕ → IΩ P T → IΩ P T) (J : ℕ)
    (f : ℕ → IΩ P T → IΩ P T)
    (hf : ∀ i < J, ∀ ω, pt i ω = f i (pt (i + 1) ω))
    (fP : IΩ P T → IΩ P T)
    (hPdet : ∀ ω, pt J ω = fP (pointLab P T ω))
    (W : ℕ → ℝ)
    (hW : ∀ i < J, W i ≤
      information (tableMeasure q) (lineLab P T) (pt (i + 1)) (pt i)) :
    Real.log (m : ℝ) - Real.log K + ∑ i ∈ range J, W i ≤
      Real.log ((P.biUnion T).card : ℝ) := by
  have := tableMeasure_probability q hq hq1
  have hcond := (retained_full_pencil_entropy hP hm hT q hq hq1 hK hdom).1
  have he := entropy_original_line_le (P := P) (T := T) (tableMeasure q)
  have hc := mutual_ge_sum_windows' (tableMeasure q) (Λ := lineLab P T)
    Measurable.of_discrete pt (fun _ => Measurable.of_discrete)
    (fun _ => lineLab P T) (fun _ => Measurable.of_discrete) J f hf
    (fun _ v => v.1) (fun _ _ _ => rfl)
  have hsum := sum_le_sum (s := range J) (fun i hi => hW i (mem_range.mp hi))
  have hdp := mutual_comp_le (tableMeasure q)
    (Λ := lineLab P T) (Y := pointLab P T) (Z := pt J)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete fP hPdet
  rw [entropy_eq_conditional_add_mutual (tableMeasure q) (lineLab P T) (pointLab P T)] at he
  linarith only [hcond, he, hc, hsum, hdp]

end IncidenceChain

end Submission.Obl.br3_ren_wang.Narrow
