/-
Adapted from: here:o107
Session x0735, ReferenceEventCaps.lean.
The original reference-floor and padded mesh constructors are imported.
-/
import Submission.Lib.K4ReferenceMeshPreparation.ReferenceFloors

/-! Original-reference localization for an arbitrary family of test events.
The spatial mesh range and the family of external tests are independent. -/

namespace Submission.Lib.K4ReferenceMeshPreparation

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- A single reference-floor deletion controls every external test on
every spatial mesh. In particular, fine spatial caps do not require a
palette or a history numerator at the fine spatial exponent. -/
theorem native_event_caps_after_record_reference_pruning
    {Ω ι Λ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (N K C d T L δ : ℝ) (hN : 1 < N) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hδ : 0 < δ)
    (ν μ : Measure Ω) (hμ : μ ≤ ν)
    (x : Ω → Fin 4 → ℝ) (hx : Measurable x) (P : MvPolynomial (Fin 4) ℝ)
    (H : ι → Set Ω) (hH : ∀ i, MeasurableSet (H i))
    (hdisj : Pairwise (fun i j => AEDisjoint ν (H i) (H j)))
    (w : ι → ℝ≥0∞) (hcover : ∀ᵐ p ∂μ, ∃ i, p ∈ H i)
    (hdiam : ∀ i p, p ∈ H i → ∀ p', p' ∈ H i →
      (∀ j : Fin 3, |x p j.castSucc-x p' j.castSucc| ≤ L*N^(-T)) ∧
        |eval (x p) P-eval (x p') P| ≤ L*N^(-T))
    (test : Λ → Set Ω) (β : Λ → ℝ≥0∞)
    (hrecord : ∀ i t, μ (H i ∩ test t) ≤ ENNReal.ofReal C*w i*β t)
    (hpure : ∀ r s, T⁻¹ ≤ r → r ≤ T → 0 ≤ s → s ≤ T →
      ∀ q, ν {p | nativeSignalCell N r s x P p = q} ≤
        ENNReal.ofReal (K*N^(-3*r-d*s))) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ Gᶜ ≤ ENNReal.ofReal δ*∑ i, w i ∧
      ∀ r s, T⁻¹ ≤ r → r ≤ T → 0 ≤ s → s ≤ T → ∀ t q a,
        (μ.restrict G) {p |
          Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
            (fun i : Fin 3 => x p i.castSucc) = q ∧
          ⌊eval (x p) P/N^(-s)⌋ = a ∧ p ∈ test t} ≤
            ENNReal.ofReal ((C/δ)*(Nat.ceil ((4*L+6)^4) : ℝ)*K*N^(-3*r-d*s))*β t := by
  classical
  obtain ⟨G,hG,hloss,hrecord'⟩ := exists_record_reference_restriction
    ν μ hμ H hH w C δ hδ test β hrecord
  refine ⟨G,hG,hloss,?_⟩
  intro r s hrl hrh hs0 hsh t q a
  have hN0 : 0 < N := by linarith
  have hr : N^(-T) ≤ N^(-r) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  have hs : N^(-T) ≤ N^(-s) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  have hdiam' : ∀ i p, p ∈ H i → ∀ p', p' ∈ H i →
      (∀ j : Fin 3, |x p j.castSucc-x p' j.castSucc| ≤ L*N^(-r)) ∧
        |eval (x p) P-eval (x p') P| ≤ L*N^(-s) := by
    intro i p hp p' hp'
    obtain ⟨hb,hv⟩ := hdiam i p hp p' hp'
    exact ⟨fun j => (hb j).trans (mul_le_mul_of_nonneg_left hr hL),
      hv.trans (mul_le_mul_of_nonneg_left hs hL)⟩
  obtain ⟨options,padding,_,hpad,hoptions,_,hlocal⟩ :=
    native_record_cell_menus N r s L hN0 hL x P H hdiam'
  let M := Nat.ceil ((4*L+6)^4)
  have hcard (q' : NativeSignalCell) : (padding q').card ≤ M := by
    have h : ((padding q').card : ℝ) ≤ M := (hpad q').trans (Nat.le_ceil _)
    exact_mod_cast h
  have hstate (q' : NativeSignalCell) :
      MeasurableSet {p | nativeSignalCell N r s x P p = q'} :=
    measurableSet_eq_fun (measurable_nativeSignalCell N r s x hx P) measurable_const
  have hcap := localized_reference_mesh_event_cap ν (μ.restrict G)
    (nativeSignalCell N r s x P) hstate H hH hdisj options (fun i => ν (H i))
    (fun _ => le_rfl) (nativeSignalCell N r s x P) padding M hcard
    (fun i q' hq' => Filter.Eventually.of_forall (fun p hp => hlocal i q' hq' p hp))
    (ENNReal.ofReal (K*N^(-3*r-d*s))) (hpure r s hrl hrh hs0 hsh)
    (ENNReal.ofReal (C/δ)) (β t) (test t)
    (hcover.filter_mono (ae_mono Measure.restrict_le_self))
    (fun i => Filter.Eventually.of_forall (fun p hp => hoptions i p hp))
    (fun i => hrecord' i t) (q,a)
  have hcoeff : ENNReal.ofReal (C/δ)*(M : ℝ≥0∞)*
      ENNReal.ofReal (K*N^(-3*r-d*s)) =
      ENNReal.ofReal ((C/δ)*(M : ℝ)*K*N^(-3*r-d*s)) := by
    rw [← ENNReal.ofReal_natCast M,
      ← ENNReal.ofReal_mul (div_nonneg hC hδ.le),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hC hδ.le) (Nat.cast_nonneg M))]
    congr 1
    ring
  have hset : {p | nativeSignalCell N r s x P p = (q,a)} ∩ test t =
      {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
        (fun i : Fin 3 => x p i.castSucc) = q ∧
          ⌊eval (x p) P/N^(-s)⌋ = a ∧ p ∈ test t} := by
    ext p
    simp only [mem_inter_iff,mem_ofPred_eq,nativeSignalCell,Prod.mk.injEq,and_assoc]
  rw [hset,hcoeff] at hcap
  exact hcap

end

end Submission.Lib.K4ReferenceMeshPreparation
