/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Incidence.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Chain
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Pointwise
import Submission.Lib.BR3Incidence

/-!
# The uniform incidence law

For points `P` and pencils `T x` of common size `m`, the incidence pairs carry the
uniform law. Labels are pushed into the sample space itself through canonical
representatives (`lab`), so all of them have a finite alphabet with measurable
singletons. The line label has entropy at most `log #(P.biUnion T)`, and its
conditional entropy given the point label is exactly `log m`; hence

  `log #(P.biUnion T) ≥ log m + mutualInformation Λ X`.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)

/-- Canonical representative of the fibre of a key function. -/
noncomputable def lab {Ω K : Type*} [Nonempty Ω] (κ : Ω → K) : Ω → Ω :=
  fun ω => Function.invFun κ (κ ω)

theorem lab_key {Ω K : Type*} [Nonempty Ω] (κ : Ω → K) (ω : Ω) : κ (lab κ ω) = κ ω :=
  Function.invFun_eq ⟨ω, rfl⟩

theorem lab_eq_iff {Ω K : Type*} [Nonempty Ω] (κ : Ω → K) (ω ω' : Ω) :
    lab κ ω = lab κ ω' ↔ κ ω = κ ω' := by
  constructor
  · intro h
    rw [← lab_key κ ω, ← lab_key κ ω', h]
  · intro h
    simp only [lab, h]

/-- The incidence pairs. -/
noncomputable def incPairs (P : Finset Plane) (T : Plane → Finset Plane) :
    Finset (Plane × Plane) :=
  P.biUnion (fun x => (T x).image (fun l => (x, l)))

theorem mem_incPairs {P : Finset Plane} {T : Plane → Finset Plane} {q : Plane × Plane} :
    q ∈ incPairs P T ↔ q.1 ∈ P ∧ q.2 ∈ T q.1 := by
  unfold incPairs
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, l, hl, rfl⟩
    exact ⟨hx, hl⟩
  · intro h
    exact ⟨q.1, h.1, q.2, h.2, rfl⟩

/-- A count of incidence pairs, grouped by their point. -/
theorem card_filter_incPairs (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane × Plane → Prop) [DecidablePred f] :
    ((incPairs P T).filter f).card = ∑ x ∈ P, ((T x).filter (fun l => f (x, l))).card := by
  unfold incPairs
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.filter_image, Finset.card_image_of_injective]
    intro l l' h
    exact (Prod.mk.inj h).2
  · intro x _ x' _ hxx'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_image] at hq hq'
    obtain ⟨⟨l, _, rfl⟩, _⟩ := hq
    obtain ⟨⟨l', _, hl'⟩, _⟩ := hq'
    exact hxx' (Prod.mk.inj hl').1.symm

theorem card_incPairs {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hT : ∀ x ∈ P, (T x).card = m) : (incPairs P T).card = P.card * m := by
  have h := card_filter_incPairs P T (fun _ => True)
  simp only [Finset.filter_const, if_true] at h
  rw [h, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul]

section Law

variable {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The incidence sample space. -/
abbrev IΩ (P : Finset Plane) (T : Plane → Finset Plane) := ↥(incPairs P T)

/-- The uniform weight. -/
noncomputable def unif (P : Finset Plane) (m : ℕ) : ℝ := 1 / ((P.card : ℝ) * m)

theorem unif_pos (hP : P.Nonempty) (hm : 0 < m) : 0 < unif P m := by
  unfold unif
  have : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

theorem sum_unif (hP : P.Nonempty) (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) :
    ∑ _ω : IΩ P T, unif P m = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_incPairs hT, nsmul_eq_mul,
    unif]
  have : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  field_simp

/-- The mass of the fibre of a key through `ω`, for the uniform law. -/
theorem fiberMass_uniform {K S : Type*} [DecidableEq K] (κ : Plane × Plane → K)
    (L : IΩ P T → S)
    (hL : ∀ ω ω' : IΩ P T, L ω' = L ω ↔ κ ω'.1 = κ ω.1) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m) L (L ω) =
      ((incPairs P T).filter (fun q => κ q = κ ω.1)).card * unif P m := by
  unfold fiberMass
  simp_rw [hL ω]
  rw [Finset.sum_coe_sort (incPairs P T)
    (fun q => if κ q = κ ω.1 then unif P m else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

end Law

section Global

variable {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The uniform incidence law. -/
noncomputable def incLaw (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ) :
    Measure (IΩ P T) :=
  tableMeasure (fun _ : IΩ P T => unif P m)

theorem incLaw_prob (hP : P.Nonempty) (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) :
    IsProbabilityMeasure (incLaw P T m) :=
  tableMeasure_probability _ (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT)

theorem incΩ_nonempty (hP : P.Nonempty) (hm : 0 < m) (hT : ∀ x ∈ P, (T x).card = m) :
    Nonempty (IΩ P T) := by
  obtain ⟨x, hx⟩ := hP
  have : (T x).Nonempty := Finset.card_pos.mp (by rw [hT x hx]; exact hm)
  obtain ⟨l, hl⟩ := this
  exact ⟨⟨(x, l), mem_incPairs.mpr ⟨hx, hl⟩⟩⟩

/-- The entropy of a canonical label is at most the log of the number of key values. -/
theorem entropy_lab_le {Ω K : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] [DecidableEq K] (μ : Measure Ω) (κ : Ω → K) :
    entropy μ (lab κ) ≤ Real.log ((Finset.univ.image κ).card) := by
  classical
  have h1 : entropy μ (lab κ) ≤ Real.log ((Finset.univ.image (lab κ)).card) := by
    unfold entropy
    apply ProbabilityTheory.measureEntropy_le_log_card_of_mem
    rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
    convert measure_empty (μ := μ)
    ext ω
    simp
  have h2 : (Finset.univ.image (lab κ)).card ≤ (Finset.univ.image κ).card := by
    have : Finset.univ.image (lab κ) = (Finset.univ.image κ).image (Function.invFun κ) := by
      rw [Finset.image_image]
      rfl
    rw [this]
    exact Finset.card_image_le
  rcases Nat.eq_zero_or_pos (Finset.univ.image (lab κ)).card with h0 | hpos
  · rw [h0] at h1
    simp only [CharP.cast_eq_zero, Real.log_zero] at h1
    exact h1.trans (Real.log_natCast_nonneg _)
  · exact h1.trans (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h2))

/-- The point and line labels of the incidence law. -/
noncomputable def lineLab (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)] :
    IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => ω.1.2)

noncomputable def pointLab (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] : IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => ω.1.1)

theorem entropy_line_le [Nonempty (IΩ P T)] :
    entropy (incLaw P T m) (lineLab P T) ≤ Real.log ((P.biUnion T).card) := by
  have h := entropy_lab_le (incLaw P T m) (fun ω : IΩ P T => ω.1.2)
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos ((Finset.univ.image (fun ω : IΩ P T => ω.1.2)).card) with h0 | hpos
  · rw [h0]
    simp only [CharP.cast_eq_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · apply Real.log_le_log (by exact_mod_cast hpos.lt)
    have hsub : Finset.univ.image (fun ω : IΩ P T => ω.1.2) ⊆ P.biUnion T := by
      intro l hl
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hl
      have := mem_incPairs.mp ω.2
      exact Finset.mem_biUnion.mpr ⟨ω.1.1, this.1, this.2⟩
    exact_mod_cast Finset.card_le_card hsub

/-- Uniform pencils have conditional entropy exactly `log m` given the point. -/
theorem conditional_line_point [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) :
    conditional (incLaw P T m) (lineLab P T) (pointLab P T) = Real.log m := by
  unfold incLaw
  rw [conditional_table_eq_sum _ (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT)]
  have hX : ∀ ω : IΩ P T, fiberMass (fun _ => unif P m) (pointLab P T) (pointLab P T ω) =
      m * unif P m := by
    intro ω
    rw [fiberMass_uniform (fun q => q.1) (pointLab P T)
      (fun ω ω' => lab_eq_iff _ ω' ω) ω]
    congr 1
    have h := card_filter_incPairs P T (fun q => q.1 = ω.1.1)
    rw [h]
    have hω := mem_incPairs.mp ω.2
    rw [Finset.sum_eq_single ω.1.1]
    · simp [hT _ hω.1]
    · intro x _ hx
      simp [hx]
    · intro h'
      exact absurd hω.1 h'
  have hXL : ∀ ω : IΩ P T, fiberMass (fun _ => unif P m)
      (fun v => (lineLab P T v, pointLab P T v)) ((lineLab P T ω, pointLab P T ω)) =
      unif P m := by
    intro ω
    rw [fiberMass_uniform (fun q => q) (fun v => (lineLab P T v, pointLab P T v)) _ ω]
    · have hω := ω.2
      have hcard : ((incPairs P T).filter (fun q => q = ω.1)).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨ω.1, by ext q; simp [Finset.mem_filter]; intro h; rw [h]; exact hω⟩
      simp only [hcard, Nat.cast_one, one_mul]
    · intro ω₁ ω₂
      simp only [lineLab, pointLab, Prod.mk.injEq, lab_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · intro h
        exact ⟨by rw [h], by rw [h]⟩
  simp_rw [hX, hXL]
  have hu := unif_pos hP hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.log_mul hm'.ne' hu.ne', ← Finset.sum_mul]
  rw [sum_unif hP hm hT]
  ring

end Global

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
