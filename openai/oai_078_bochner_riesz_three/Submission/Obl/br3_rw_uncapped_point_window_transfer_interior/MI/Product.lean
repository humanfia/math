/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Product.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowTerm

/-!
# The multiscale product inequality for incidence counts

For points `P` with pencils of common size `m` and nested exact-regular point
levels `lev 0 ≤ lev 1 ≤ … ≤ lev J`, if every window `(lev i, lev (i+1))` has
per-cell bad mass at most `β i` at logarithmic threshold `Lr i ≥ 0`, then

  `log m + ∑ i < J, (Lr i * (1 - β i) - 1) ≤ log #(P.biUnion T)`.

This is the exact coarse/fine multiplication: no uniformity of coarse
multiplicities or coherence of coarse pencils is used.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (cell)
open scoped Classical

/-- Mutual information is nonnegative. -/
theorem mutual_nonneg {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [Fintype S] [Fintype T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → S} {B : Ω → T}
    (hA : Measurable A) (hB : Measurable B) : 0 ≤ mutualInformation μ A B := by
  rw [mutual_eq_information_unit μ hA hB]
  exact information_nonneg μ hA hB measurable_const

/-- The chain without a constant coarsest label. -/
theorem mutual_ge_sum_windows' {Ω S U V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace V]
    [Fintype S] [Fintype U] [Fintype V]
    [MeasurableSingletonClass S] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} (hΛ : Measurable Λ) (pt : ℕ → Ω → U) (hpt : ∀ i, Measurable (pt i))
    (g : ℕ → Ω → V) (hg : ∀ i, Measurable (g i)) (J : ℕ)
    (f : ℕ → U → U) (hf : ∀ i < J, ∀ ω, pt i ω = f i (pt (i + 1) ω))
    (φ : ℕ → S × U → V) (hφ : ∀ i < J, ∀ ω, g i ω = φ i (Λ ω, pt i ω)) :
    ∑ i ∈ Finset.range J, information μ (g i) (pt (i + 1)) (pt i) ≤
      mutualInformation μ Λ (pt J) := by
  have htel : ∀ K, K ≤ J → ∑ i ∈ Finset.range K, information μ Λ (pt (i + 1)) (pt i) +
      mutualInformation μ Λ (pt 0) = mutualInformation μ Λ (pt K) := by
    intro K hK
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih (by omega),
        information_eq_mutual_sub μ hΛ (hpt (K + 1)) (hpt K) (f K) (hf K (by omega))]
      ring
  have h0 := mutual_nonneg μ hΛ (hpt 0)
  have hle : ∑ i ∈ Finset.range J, information μ (g i) (pt (i + 1)) (pt i) ≤
      ∑ i ∈ Finset.range J, information μ Λ (pt (i + 1)) (pt i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact information_comp_le μ hΛ (hpt (i + 1)) (hpt i) (hg i) (φ i)
      (hφ i (Finset.mem_range.mp hi))
  have := htel J le_rfl
  linarith

variable {N : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The level labels are nested. -/
theorem cLab_nested [Nonempty (IΩ P T)] {a b : ℕ} (hab : a ≤ b) (ω : IΩ P T) :
    cLab N a P T ω = cLab N a P T (cLab N b P T ω) := by
  unfold cLab
  rw [lab_eq_iff]
  have h := lab_key (fun ω : IΩ P T => blockGrid N b ω.1.1) ω
  exact (blockGrid_coarse_of_fine hab h).symm

/-- The level label is a function of the point label. -/
theorem cLab_of_point [Nonempty (IΩ P T)] (a : ℕ) (ω : IΩ P T) :
    cLab N a P T ω = cLab N a P T (pointLab P T ω) := by
  unfold cLab pointLab
  rw [lab_eq_iff]
  have h := lab_key (fun ω : IΩ P T => ω.1.1) ω
  rw [h]

/-- The window line label is a function of the line label and the parent cell label. -/
theorem gLab_eq [Nonempty (IΩ P T)] (a b : ℕ) (ω : IΩ P T) :
    gLab N a b P T ω = Function.invFun (fun ω : IΩ P T => (blockGrid N a ω.1.1,
      wline N a b ω.1.1 ω.1.2))
      (blockGrid N a (cLab N a P T ω).1.1,
        wline N a b (cLab N a P T ω).1.1 (lineLab P T ω).1.2) := by
  have hc := lab_key (fun ω : IΩ P T => blockGrid N a ω.1.1) ω
  have hl := lab_key (fun ω : IΩ P T => ω.1.2) ω
  unfold gLab lab
  congr 1
  change (blockGrid N a ω.1.1, wline N a b ω.1.1 ω.1.2) =
    (blockGrid N a (cLab N a P T ω).1.1, wline N a b (cLab N a P T ω).1.1 (lineLab P T ω).1.2)
  unfold cLab lineLab
  rw [hc, hl, wline_congr hc]

/-- The multiscale product inequality. -/
theorem log_union_ge (hP : P.Nonempty) (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m)
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (hreg : ∀ i < J, RegAt N (lev (i + 1)) P) (Lr β : ℕ → ℝ) (hLr : ∀ i < J, 0 ≤ Lr i)
    (hβ : ∀ i < J, ∀ x₀ ∈ P,
      ∑ y ∈ wY N (lev i) (lev (i + 1)) P x₀,
        ∑ L ∈ (wSp N (lev i) (lev (i + 1)) P T x₀ y).filter (fun L =>
          Real.exp (-Lr i) * wν N (lev i) (lev (i + 1)) P T m x₀ y L <
            νbar (wY N (lev i) (lev (i + 1)) P x₀) (wSp N (lev i) (lev (i + 1)) P T x₀)
              (wν N (lev i) (lev (i + 1)) P T m x₀) L),
          wν N (lev i) (lev (i + 1)) P T m x₀ y L ≤
        β i * (wY N (lev i) (lev (i + 1)) P x₀).card) :
    Real.log m + ∑ i ∈ Finset.range J, (Lr i * (1 - β i) - 1) ≤
      Real.log ((P.biUnion T).card) := by
  haveI := incΩ_nonempty hP hm hT
  haveI := incLaw_prob hP hm hT
  set μ := incLaw P T m
  have hE := entropy_line_le (P := P) (T := T) (m := m)
  rw [entropy_eq_conditional_add_mutual μ (lineLab P T) (pointLab P T),
    conditional_line_point hP hm hT] at hE
  -- the point label determines the finest level label
  have hMI : mutualInformation μ (lineLab P T) (cLab N (lev J) P T) ≤
      mutualInformation μ (lineLab P T) (pointLab P T) :=
    mutual_comp_le μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      (cLab N (lev J) P T) (fun ω => cLab_of_point (lev J) ω)
  -- the chain over the windows
  have hchain := mutual_ge_sum_windows' μ (Λ := lineLab P T) Measurable.of_discrete
    (fun i => cLab N (lev i) P T) (fun _ => Measurable.of_discrete)
    (fun i => gLab N (lev i) (lev (i + 1)) P T) (fun _ => Measurable.of_discrete) J
    (fun i => cLab N (lev i) P T) (fun i hi ω => cLab_nested (hmono i hi) ω)
    (fun i q => Function.invFun (fun ω : IΩ P T => (blockGrid N (lev i) ω.1.1,
      wline N (lev i) (lev (i + 1)) ω.1.1 ω.1.2))
      (blockGrid N (lev i) q.2.1.1, wline N (lev i) (lev (i + 1)) q.2.1.1 q.1.1.2))
    (fun i _ ω => gLab_eq (lev i) (lev (i + 1)) ω)
  -- every window term is large
  have hwin : ∀ i ∈ Finset.range J, Lr i * (1 - β i) - 1 ≤
      information μ (gLab N (lev i) (lev (i + 1)) P T) (cLab N (lev (i + 1)) P T)
        (cLab N (lev i) P T) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact window_information_ge (hmono i hi') hP hm hT (hreg i hi') (hLr i hi') (hβ i hi')
  have hsum := Finset.sum_le_sum hwin
  linarith

/-- The product inequality with the per-cell bad mass supplied by weighted
configurations and cardinality bounds on every window. -/
theorem log_union_ge_of_windows (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m)
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (hreg : ∀ i < J, RegAt N (lev (i + 1)) P)
    (A K s d X θ δ η' : ℕ → ℝ) (Jl : ℕ → ℕ)
    (Extra : ℕ → Finset Plane → Prop)
    (hExtra_mono : ∀ i < J, ∀ A' B', A' ⊆ B' → Extra i B' → Extra i A')
    (hX : ∀ i < J, ∀ (P' : Finset Plane) (m' : ℕ) (T' : Plane → Finset Plane),
      Adm (wmesh N (lev i) (lev (i + 1))) (η' i) (K i) (s i) (d i) P' m' T' → Extra i P' →
        X i * m' ≤ ((P'.biUnion T').card : ℝ))
    (hW : ∀ i < J, ∀ x₀ ∈ P, WCfg (wmesh N (lev i) (lev (i + 1))) (A i) (K i) (s i) (d i)
      (wY N (lev i) (lev (i + 1)) P x₀) (wSp N (lev i) (lev (i + 1)) P T x₀)
      (wν N (lev i) (lev (i + 1)) P T m x₀))
    (hWex : ∀ i < J, ∀ x₀ ∈ P, Extra i (wY N (lev i) (lev (i + 1)) P x₀))
    (hθ : ∀ i < J, 0 < θ i) (hθ1 : ∀ i < J, θ i ≤ 1) (hδ : ∀ i < J, 0 < δ i)
    (hδη : ∀ i < J, 4 / δ i * A i ≤ wmesh N (lev i) (lev (i + 1)) ^ (-η' i))
    (hδX : ∀ i < J, 4 < δ i * X i * θ i) :
    Real.log m + ∑ i ∈ Finset.range J, (Real.log (1 / θ i) *
        (1 - (Jl i * δ i + 36 / wmesh N (lev i) (lev (i + 1)) ^ 2 * (1 / 2 : ℝ) ^ Jl i)) - 1) ≤
      Real.log ((P.biUnion T).card) := by
  have hσpos : ∀ i, 0 < wmesh N (lev i) (lev (i + 1)) := fun i => by
    unfold wmesh
    have := Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos N (lev (i + 1) - lev i)
    positivity
  have hσ1 : ∀ i, wmesh N (lev i) (lev (i + 1)) ≤ 1 := fun i => by
    unfold wmesh Submission.Obl.br3_rw_multiscale_of_expansion.mesh
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (N * (lev (i + 1) - lev i)) := one_le_pow₀ (by norm_num)
    rw [div_div, div_le_one (by positivity)]
    nlinarith
  apply log_union_ge hP hm hT J lev hmono hreg (fun i => Real.log (1 / θ i))
    (fun i => Jl i * δ i + 36 / wmesh N (lev i) (lev (i + 1)) ^ 2 * (1 / 2 : ℝ) ^ Jl i)
  · intro i hi
    exact Real.log_nonneg (by rw [one_div, one_le_inv₀ (hθ i hi)]; exact hθ1 i hi)
  · intro i hi x₀ hx₀
    have hexp : Real.exp (-Real.log (1 / θ i)) = θ i := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log (hθ i hi)]
    simp only [hexp]
    exact bad_mass_le (hσpos i) (hσ1 i) (hθ i hi) (hδ i hi) (Extra i) (hExtra_mono i hi)
      (hX i hi) (hW i hi x₀ hx₀) (hWex i hi x₀ hx₀) (hδη i hi) (hδX i hi) (Jl i)

/-- Windows without a usable estimate cost at most one each. -/
theorem trivial_bad_mass {N a b : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) {x₀ : Plane} (θ : ℝ) :
    ∑ y ∈ wY N a b P x₀, ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
        θ * wν N a b P T m x₀ y L < νbar (wY N a b P x₀) (wSp N a b P T x₀)
          (wν N a b P T m x₀) L), wν N a b P T m x₀ y L ≤ 1 * (wY N a b P x₀).card := by
  rw [one_mul, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro y hy
  rw [Nat.cast_one, ← sum_wν hm hT hy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun L _ _ => wν_nonneg _ _ _ _ _ _ _ _ _)

/-- The product inequality where only some windows carry an estimate. -/
theorem log_union_ge_mixed (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m)
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (hreg : ∀ i < J, RegAt N (lev (i + 1)) P) (good : ℕ → Prop) [DecidablePred good]
    (Lr β : ℕ → ℝ) (hLr : ∀ i < J, good i → 0 ≤ Lr i)
    (hβ : ∀ i < J, good i → ∀ x₀ ∈ P,
      ∑ y ∈ wY N (lev i) (lev (i + 1)) P x₀,
        ∑ L ∈ (wSp N (lev i) (lev (i + 1)) P T x₀ y).filter (fun L =>
          Real.exp (-Lr i) * wν N (lev i) (lev (i + 1)) P T m x₀ y L <
            νbar (wY N (lev i) (lev (i + 1)) P x₀) (wSp N (lev i) (lev (i + 1)) P T x₀)
              (wν N (lev i) (lev (i + 1)) P T m x₀) L),
          wν N (lev i) (lev (i + 1)) P T m x₀ y L ≤
        β i * (wY N (lev i) (lev (i + 1)) P x₀).card) :
    Real.log m + ∑ i ∈ Finset.range J, (if good i then Lr i * (1 - β i) else 0) - J ≤
      Real.log ((P.biUnion T).card) := by
  have h := log_union_ge (N := N) hP hm hT J lev hmono hreg
    (fun i => if good i then Lr i else 0) (fun i => if good i then β i else 1)
    (fun i hi => by split_ifs with hg; exact hLr i hi hg; exact le_rfl)
    (fun i hi x₀ hx₀ => by
      by_cases hg : good i
      · simp only [hg, ite_true]
        exact hβ i hi hg x₀ hx₀
      · simp only [hg, ite_false]
        exact trivial_bad_mass hm hT _)
  have hsum : ∑ i ∈ Finset.range J, ((if good i then Lr i else 0) *
      (1 - (if good i then β i else 1)) - 1) =
      ∑ i ∈ Finset.range J, (if good i then Lr i * (1 - β i) else 0) - J := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    · simp
  rw [hsum] at h
  linarith

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
