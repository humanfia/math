import Submission.Obl.k4_matched_pair_representative_realization.Assignments
import Submission.Obl.k4_matched_pair_representative_realization.GeometricFormat
import Submission.Obl.k4_matched_pair_representative_realization.FiniteAtlas
import Submission.Lib.K4RepresentativeAssembly.WitnessAssembly

/-!
The deterministic last step of representative realization. After anchors, source
bins and common source times have been selected, the output uses only old
source sections, polynomial geometric cuts, original incidences and old list
fibers. This module verifies the exact frozen rough-atlas fields.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Set MeasureTheory MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Lib.K4RepresentativeAssembly (composedList)

variable {N L a κ : ℝ} {W M D T : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Traj}
    {E : Fin W → Set (Traj × ℝ)} {B : Fin W → ℝ}

def sourcePacket (pd : PairedData N W ω ν E B L a M D κ T) (s : Fin pd.m) :
    Fin W × Fin (2 ^ T) := (pd.γ (pd.frame s), pd.j (pd.frame s))

def framePacket (pd : PairedData N W ω ν E B L a M D κ T) (f : Fin pd.J) :
    Fin W × Fin (2 ^ T) := (pd.γ f, pd.j f)

noncomputable def outputAssignment {ι : Type*}
    (pd : PairedData N W ω ν E B L a M D κ T) (frame : ι → Fin pd.J)
    (tag : Fin pd.m → Option ι) (time : (Fin W × Fin (2 ^ T)) → ℝ)
    (R : ι → MvPolynomial (Fin 4) ℝ) (κ' loss : ℝ) (b : ι) : Set Traj :=
  frozenSources pd.S (sourcePacket pd) time tag b ∩
    geometryCut (R b) (κ' * δ N L * N ^ loss)
      (κ' * B (pd.γ (frame b)) * N ^ loss)
      (((pd.j (frame b) : ℕ) : ℝ) / (2 : ℝ) ^ T)
      ((((pd.j (frame b) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ T)
      (time (framePacket pd (frame b)))
      ((B (pd.γ (frame b))) ^ 2 / (κ' * N ^ loss))

noncomputable def outputEvent {ι : Type*} [DecidableEq ι]
    (pd : PairedData N W ω ν E B L a M D κ T) (frame : ι → Fin pd.J)
    (tag : Fin pd.m → Option ι) (time : (Fin W × Fin (2 ^ T)) → ℝ)
    (R : ι → MvPolynomial (Fin 4) ℝ) (κ' loss : ℝ)
    (compat : Fin pd.m → Finset ι) (b : ι) : Set (Traj × ℝ) :=
  ((E (pd.γ (frame b)) ∩
    {p | p.1 ∈ outputAssignment pd frame tag time R κ' loss b}) ∩
    {p | p.2 ∈ block T (pd.j (frame b) : ℕ)}) ∩
    {p | b ∈ composedList
      (pd.lst (pd.γ (frame b)) (obs (B (pd.γ (frame b))) (δ N L) p)) compat}

lemma block_endpoints_lt (T : ℕ) (j : ℝ) :
    j / (2 : ℝ) ^ T < (j + 1) / (2 : ℝ) ^ T := by
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)

/-- Original source support and the transverse bound persist under the final
geometric cut. The source time in this statement is shared by the entire packet. -/
lemma outputAssignment_source {ι : Type*}
    (pd : PairedData N W ω ν E B L a M D κ T) (frame : ι → Fin pd.J)
    (tag : Fin pd.m → Option ι) (time : (Fin W × Fin (2 ^ T)) → ℝ)
    (R : ι → MvPolynomial (Fin 4) ℝ) (κ' loss : ℝ)
    (htag : ∀ s b, tag s = some b → pd.frame s = frame b)
    {b : ι} {l : Traj} (hl : l ∈ outputAssignment pd frame tag time R κ' loss b) :
    (l.1 : ℝ) ≤ N ^ M ∧ (∀ d, |l.2 d| ≤ N ^ M) ∧
      time (framePacket pd (frame b)) ∈ block T (pd.j (frame b) : ℕ) ∧
      ∀ t ∈ block T (pd.j (frame b) : ℕ),
        ‖Matrix.toEuclideanLin (pd.Q (frame b))⁻¹
          (y l t - pd.c (frame b) - t • pd.u (frame b))‖ ≤ κ := by
  obtain ⟨s, hs, hls⟩ := (mem_frozenSources _ _ _ _ _ _).mp hl.1
  have hf := htag s b hs
  obtain ⟨_, hindex, hcoeff, htime, hline⟩ := (pd.S_ok s).2.2 _ hls
  refine ⟨hindex, hcoeff, ?_, ?_⟩
  · simpa only [sourcePacket, framePacket, hf] using htime
  · intro t ht
    have ht' : t ∈ block T (pd.j (pd.frame s) : ℕ) := by simpa only [hf] using ht
    simpa only [hf] using (hline t ht').1

/-- All non-measure fields of the final atlas, including fixed format, follow
from the static choices and their original-law coverage estimate. -/
theorem roughAt_of_frozen_output {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Mb Me De M' D' : ℕ} {κ' loss : ℝ}
    (pd : PairedData N W ω ν E B L a M D κ T)
    (facts : IndexFacts N W ω ν E B Mb Me De)
    (frame : ι → Fin pd.J) (tag : Fin pd.m → Option ι)
    (time : (Fin W × Fin (2 ^ T)) → ℝ) (R : ι → MvPolynomial (Fin 4) ℝ)
    (compat : Fin pd.m → Finset ι)
    (htag : ∀ s b, tag s = some b → pd.frame s = frame b)
    (hκ : 1 ≤ κ) (hκ' : κ ≤ κ') (hM : M ≤ M')
    (hD : D ≤ D') (hDe : De ≤ D') (h4 : 4 ≤ D')
    (hformat : N ^ Me + 2 * (pd.m : ℝ) * N ^ M + 52 ≤ N ^ M')
    (hcard : (Fintype.card ι : ℝ) ≤ N ^ M')
    (hR : ∀ b, (R b).totalDegree ≤ 2 ∧ ∀ d, |(R b).coeff d| ≤ N ^ M')
    (hcurv : ∀ b l t,
      |eval (x l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (R b)))| ≤
        κ' * (B (pd.γ (frame b))) ^ 2 / δ N L)
    (hlst : ∀ w o, ((composedList (pd.lst w o) compat).card : ℝ) ≤ κ')
    (hcover : ENNReal.ofReal κ'⁻¹ ≤
      ∑ b, ENNReal.ofReal (ω (pd.γ (frame b))) *
        ((ν (pd.γ (frame b))).prod volume)
          (outputEvent pd frame tag time R κ' loss compat b)) :
    RoughAt N W ω ν E B L loss M' D' κ' T := by
  classical
  let A := outputAssignment pd frame tag time R κ' loss
  let F := outputEvent pd frame tag time R κ' loss compat
  let lst := fun w o => composedList (pd.lst w o) compat
  have hN0 : 0 ≤ N := (by norm_num : (0 : ℝ) ≤ 2).trans facts.two_le
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 2).trans facts.two_le
  have hNM : N ^ M ≤ N ^ M' := pow_le_pow_right₀ hN1 hM
  have hAformat : (pd.m : ℝ) * N ^ M + 50 ≤ N ^ M' := by
    have : 0 ≤ N ^ Me := by positivity
    have : 0 ≤ (pd.m : ℝ) * N ^ M := by positivity
    linarith
  have hAraw (b : ι) (i : ℕ) :
      fmt 6 ((pd.m : ℝ) * N ^ M + 50) (max D 4) {z | (i, z) ∈ A b} := by
    exact fmt_inter
      (fmt_frozenSources pd.S (sourcePacket pd) time tag (by positivity)
        (fun s i => (pd.S_ok s).2.1 i) b i)
      (fmt_geometryCut (R b) (hR b).1 i _ _ _ _ _ _ (block_endpoints_lt T _).le)
  have hAmeas (b : ι) : MeasurableSet (A b) := by
    exact (measurableSet_frozenSources pd.S (fun s => (pd.S_ok s).1)
      (sourcePacket pd) time tag b).inter
      (measurableSet_geometryCut (R b) (hR b).1 _ _ _ _ _ _ (block_endpoints_lt T _).le)
  have hLmeas (w : Fin W) (b : ι) :
      MeasurableSet {p | b ∈ lst w (obs (B w) (δ N L) p)} :=
    Submission.Lib.K4RepresentativeAssembly.measurableSet_composedList_membership
      (fun p => pd.lst w (obs (B w) (δ N L) p)) compat
      (fun s => (pd.lst_fmt w s).1) b
  have hLfmt (w : Fin W) (b : ι) (i : ℕ) :
      fmt 7 ((pd.m : ℝ) * N ^ M) D
        {r : Fin 7 → ℝ | b ∈ lst w
          (obs (B w) (δ N L) ((i, fun z : Fin 6 => r z.castSucc), r 6))} :=
    Submission.Lib.K4RepresentativeAssembly.fmt_composedList_membership
      (fun r => pd.lst w (obs (B w) (δ N L)
        ((i, fun z : Fin 6 => r z.castSucc), r 6))) compat (by positivity)
      (fun s => (pd.lst_fmt w s).2 i) b
  apply roughAt_of_finite (pd.γ ∘ frame) (pd.j ∘ frame) (pd.c ∘ frame)
    (pd.u ∘ frame) (pd.Q ∘ frame) R A F lst hcard
  · intro b b' hne hw hj
    apply Disjoint.mono inter_subset_left inter_subset_left
    apply frozenSources_disjoint pd.S (sourcePacket pd) time tag
      (fun b => framePacket pd (frame b))
      (fun s b hs => by simp only [sourcePacket, framePacket, htag s b hs])
      (fun s t hne hp => pd.S_disj s t hne (congrArg Prod.fst hp) (congrArg Prod.snd hp)) hne
    exact Prod.ext hw hj
  · exact hlst
  · intro b
    have hfr := pd.frame_ok (frame b)
    refine ⟨hfr.1, hfr.2.1.trans hNM, hfr.2.2.1.trans hNM,
      hfr.2.2.2.trans (div_le_div_of_nonneg_right hκ' (by positivity)),
      (hR b).1, (hR b).2, hAmeas b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((facts.E_meas _).inter ((hAmeas b).preimage measurable_fst)).inter
        (measurableSet_Icc.preimage measurable_snd)).inter (hLmeas _ b)
    · intro i
      refine ⟨fmt_mono (hAraw b i) hAformat (max_le hD h4), ?_⟩
      have hf := fmt_inter
        (fmt_inter (fmt_inter (facts.E_fmt (pd.γ (frame b)) i)
          (fmt_cylinder (hAraw b i)))
          (fmt_time_mem_Icc (((pd.j (frame b) : ℕ) : ℝ) / (2 : ℝ) ^ T)
            ((((pd.j (frame b) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ T)))
        (hLfmt (pd.γ (frame b)) b i)
      have hbudget : ((N ^ Me + ((pd.m : ℝ) * N ^ M + 50)) + 2) +
          (pd.m : ℝ) * N ^ M ≤ N ^ M' := by linarith
      exact fmt_mono hf hbudget (by omega)
    · intro l hl
      obtain ⟨hindex, hcoeff, _, hline⟩ :=
        outputAssignment_source pd frame tag time R κ' loss htag hl
      refine ⟨hindex.trans hNM, fun d => (hcoeff d).trans hNM, ?_⟩
      intro t ht
      exact ⟨(hline t ht).trans hκ', (hl.2.1.1 t ht),
        (hl.2.1.2 t ht), hcurv b l t⟩
    · intro p hp
      exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2⟩
    · intro l hl
      have ht := (outputAssignment_source pd frame tag time R κ' loss htag hl).2.2.1
      exact ⟨time (framePacket pd (frame b)), ht, hl.2.2⟩
    · intro p hp
      exact hp.2
  · exact hcover

end Submission.Obl.k4_matched_pair_representative_realization
