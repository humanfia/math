import Submission.P2M.Context_28435075f69943f2a2668789900c093f
import ChallengeDeps
                                                 

open Metric Set Topology

theorem _root_.P2M_Sol_35d79f31652e4c7596e69d349282ace4.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {P v : E}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hv : v ≠ 0) :
    ∃ α β : ℝ, α < 0 ∧ 0 < β ∧
      (∀ t, P + t • v ∈ K ↔ t ∈ Set.Icc α β) ∧
      (∀ t, P + t • v ∈ interior K ↔ t ∈ Set.Ioo α β) ∧
      (∀ t, P + t • v ∈ frontier K ↔ t = α ∨ t = β) := by
  let φ : ℝ → E := fun t => P + t • v
  let S : Set ℝ := φ ⁻¹' K
  have hφ_closed : IsClosedEmbedding φ := by
    have hsmul : IsClosedEmbedding (fun t : ℝ => t • v) :=
      isClosedEmbedding_smul_left hv
    have hadd : IsClosedEmbedding (Homeomorph.addLeft P) :=
      (Homeomorph.addLeft P).isClosedEmbedding
    have heq : φ = (Homeomorph.addLeft P) ∘ (fun t : ℝ => t • v) := by
      funext t
      rfl
    rw [heq]
    exact hadd.comp hsmul
  have hScompact : IsCompact S := hφ_closed.isProperMap.isCompact_preimage hK
  have hSconvex : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change P + (a * x + b * y) • v ∈ K
    have hxy := hconv hx hy ha hb hab
    change a • (P + x • v) + b • (P + y • v) ∈ K at hxy
    have heq : P + (a * x + b * y) • v =
        a • (P + x • v) + b • (P + y • v) := by
      calc
        P + (a * x + b * y) • v =
            (a + b) • P + (a * x + b * y) • v := by rw [hab, one_smul]
        _ = a • (P + x • v) + b • (P + y • v) := by module
    rw [heq]
    exact hxy
  have hSnonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    change P + 0 • v ∈ K
    simpa using interior_subset hP
  have hSconnected : IsConnected S := hSconvex.isConnected hSnonempty
  let α : ℝ := sInf S
  let β : ℝ := sSup S
  have hSinterval : S = Set.Icc α β := by
    exact eq_Icc_of_connected_compact hSconnected hScompact
  have hφcontinuous : Continuous φ := hφ_closed.continuous
  have hSintOpen : IsOpen (φ ⁻¹' interior K) := isOpen_interior.preimage hφcontinuous
  have hzeroInt : (0 : ℝ) ∈ φ ⁻¹' interior K := by
    simpa [φ] using hP
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hSintOpen 0 hzeroInt
  have hposInt : ε / 2 ∈ φ ⁻¹' interior K := by
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero]
    rw [abs_of_pos (half_pos hε)]
    linarith
  have hnegInt : -(ε / 2) ∈ φ ⁻¹' interior K := by
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero]
    rw [abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hposS : ε / 2 ∈ S := by
    change φ (ε / 2) ∈ K
    exact interior_subset hposInt
  have hnegS : -(ε / 2) ∈ S := by
    change φ (-(ε / 2)) ∈ K
    exact interior_subset hnegInt
  have hαneg : α < 0 := by
    have := (Set.ext_iff.mp hSinterval (-(ε / 2))).mp hnegS
    exact lt_of_le_of_lt this.1 (by linarith)
  have hβpos : 0 < β := by
    have := (Set.ext_iff.mp hSinterval (ε / 2)).mp hposS
    exact lt_of_lt_of_le (by linarith) this.2
  have hsection : ∀ t, P + t • v ∈ K ↔ t ∈ Set.Icc α β := by
    intro t
    change t ∈ S ↔ _
    rw [hSinterval]
  have hinterior : ∀ t, P + t • v ∈ interior K ↔ t ∈ Set.Ioo α β := by
    intro t
    constructor
    · intro ht
      have htS : t ∈ S := by
        change φ t ∈ K
        exact interior_subset ht
      have htIcc : t ∈ Set.Icc α β := (hsection t).mp htS
      have hαne : α ≠ t := by
        intro htEq
        have hopen := Metric.isOpen_iff.1 hSintOpen t ht
        obtain ⟨δ, hδ, hδsub⟩ := hopen
        have hout : t - δ / 2 ∈ φ ⁻¹' interior K := by
          apply hδsub
          rw [Metric.mem_ball, Real.dist_eq]
          rw [show t - δ / 2 - t = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ)]
          linarith
        have houtS : t - δ / 2 ∈ S := by
          change φ (t - δ / 2) ∈ K
          exact interior_subset hout
        have houtIcc := (hsection _).mp houtS
        rw [← htEq] at houtIcc
        have hhalf := half_pos hδ
        exact (not_lt_of_ge houtIcc.1) (sub_lt_self α hhalf)
      have hβne : t ≠ β := by
        intro htEq
        have hopen := Metric.isOpen_iff.1 hSintOpen t ht
        obtain ⟨δ, hδ, hδsub⟩ := hopen
        have hout : t + δ / 2 ∈ φ ⁻¹' interior K := by
          apply hδsub
          rw [Metric.mem_ball, Real.dist_eq]
          simp only [add_sub_cancel_left]
          rw [abs_of_pos (half_pos hδ)]
          linarith
        have houtS : t + δ / 2 ∈ S := by
          change φ (t + δ / 2) ∈ K
          exact interior_subset hout
        have houtIcc := (hsection _).mp houtS
        rw [htEq] at houtIcc
        have hhalf := half_pos hδ
        exact (not_lt_of_ge houtIcc.2) (lt_add_of_pos_right β hhalf)
      exact ⟨lt_of_le_of_ne htIcc.1 hαne,
        lt_of_le_of_ne htIcc.2 hβne⟩
    · rintro ⟨hαt, htβ⟩
      by_cases ht0 : t = 0
      · simpa [ht0] using hP
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hαmem : P + α • v ∈ K :=
          (hsection α).mpr ⟨le_rfl, hαneg.le.trans hβpos.le⟩
        have hratioPos : 0 < t / α := div_pos_of_neg_of_neg htneg hαneg
        have hratioLt : t / α < 1 := (div_lt_one_of_neg hαneg).2 hαt
        have hcombo := hconv.combo_interior_self_mem_interior hP hαmem
          (sub_pos.mpr hratioLt) hratioPos.le
          (show (1 - t / α) + t / α = 1 by ring)
        have heq : (1 - t / α) • P + (t / α) • (P + α • v) =
            P + t • v := by
          rw [smul_add, ← add_assoc, ← add_smul]
          simp only [sub_add_cancel, one_smul, smul_smul]
          rw [div_mul_cancel₀ t hαneg.ne]
        rw [← heq]
        exact hcombo
      · have hβmem : P + β • v ∈ K :=
          (hsection β).mpr ⟨hαneg.le.trans hβpos.le, le_rfl⟩
        have hratioPos : 0 < t / β := div_pos htpos hβpos
        have hratioLt : t / β < 1 := (div_lt_one hβpos).2 htβ
        have hcombo := hconv.combo_interior_self_mem_interior hP hβmem
          (sub_pos.mpr hratioLt) hratioPos.le
          (show (1 - t / β) + t / β = 1 by ring)
        have heq : (1 - t / β) • P + (t / β) • (P + β • v) =
            P + t • v := by
          rw [smul_add, ← add_assoc, ← add_smul]
          simp only [sub_add_cancel, one_smul, smul_smul]
          rw [div_mul_cancel₀ t hβpos.ne']
        rw [← heq]
        exact hcombo
  refine ⟨α, β, hαneg, hβpos, hsection, hinterior, ?_⟩
  intro t
  rw [frontier, hK.isClosed.closure_eq]
  change (P + t • v ∈ K ∧ P + t • v ∉ interior K) ↔ _
  rw [hsection, hinterior]
  constructor
  · rintro ⟨⟨hαt, htβ⟩, hnot⟩
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with htα | hβt
    · exact Or.inl (le_antisymm htα hαt)
    · exact Or.inr (le_antisymm htβ hβt)
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, hαneg.le.trans hβpos.le⟩, by simp⟩
    · exact ⟨⟨hαneg.le.trans hβpos.le, le_rfl⟩, by simp⟩


