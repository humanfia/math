import Submission.Obl.br3_cartesian_projection_chart.Assemble

namespace Submission.Obl.br3_cartesian_projection_chart

set_option linter.unusedVariables false

/-- The bounded projective chart interface used in the quantitative closure. -/
def ChartSelection : Prop :=
  ∀ δ s M k : ℝ, 0 < δ → 0 < s → s ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ M →
  ∀ a₀ a₁ : ℝ, a₀ ∈ Set.Icc (0 : ℝ) 1 → a₁ ∈ Set.Icc (0 : ℝ) 1 → s ≤ |a₁ - a₀| →
  ∀ T : Finset ℝ, T.Nonempty → (∀ a ∈ T, a ∈ Set.Icc (0 : ℝ) 1) →
    (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((T.filter (fun a => |a - y| ≤ r)).card : ℝ) ≤ M * r ^ k * T.card) →
  ∃ b₀ b₁ ε : ℝ, ((b₀ = a₀ ∧ b₁ = a₁) ∨ (b₀ = a₁ ∧ b₁ = a₀)) ∧ (ε = 1 ∨ ε = -1) ∧
  ∃ (C : Finset ℝ) (τ : ℝ → ℝ), C.Nonempty ∧ (∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((C.filter (fun c => |c - y| ≤ r)).card : ℝ) ≤ 8 * M / s * r ^ k * C.card) ∧
    ∀ c ∈ C, τ c ∈ T ∧ ∀ F : Finset Plane,
      (((F.image (fun x => (bin δ b₀ x, ε * bin δ b₁ x))).image
        (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ) ≤
        6 * (F.image (fun x => ⌊proj (τ c) x / δ⌋)).card

theorem projection_chart_of_selection (hchart : ChartSelection) : ∀ t k : ℝ, 0 < t → t < 2 → 0 < k → k ≤ 1 → ∀ η D : ℝ, 0 < η → 0 < D → ∃ σ d : ℝ, 0 < σ ∧ 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) → δ ^ (-t) ≤ (P.card : ℝ) → ∀ a0 a1 : ℝ, a0 ∈ Set.Icc (0 : ℝ) 1 → a1 ∈ Set.Icc (0 : ℝ) 1 → δ ^ σ ≤ |a1-a0| → ∀ R : Finset (EuclideanSpace ℝ (Fin 2)), R ⊆ P → (∀ b ∈ ({a0,a1} : Finset ℝ), ((R.image (fun x => δ * (Int.floor ((x 1-b*x 0)/δ) : ℝ))).card : ℝ) ≤ δ ^ (-t/2-σ) ∧ ∀ y r : ℝ, δ ≤ r → r ≤ 1 → (((R.image (fun x => δ * (Int.floor ((x 1-b*x 0)/δ) : ℝ))).filter (fun x => |x-y| ≤ r)).card : ℝ) ≤ δ ^ (-t/2-σ) * r ^ (k/16)) → ∀ T : Finset ℝ, T.Nonempty → (∀ a ∈ T, a ∈ Set.Icc (0 : ℝ) 1) → (∀ y r : ℝ, δ ≤ r → r ≤ 1 → ((T.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤ δ ^ (-σ) * r ^ k * T.card) → ∀ F : ℝ → Finset (EuclideanSpace ℝ (Fin 2)), (∀ a ∈ T, F a ⊆ R ∧ δ ^ σ * P.card ≤ ((F a).card : ℝ) ∧ (((F a).image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) < δ ^ (-t/2-σ)) → ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ∃ A B C : Finset ℝ, C.Nonempty ∧ (∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ U ∈ ({A,B} : Finset (Finset ℝ)), U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ρ ≤ |x-y|) ∧ ρ ^ (η-t/2) ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ ρ ^ (-t/2-η)) ∧ (∀ U ∈ ({A,B,C} : Finset (Finset ℝ)), ∀ y r : ℝ, ρ ≤ r → r ≤ 1 → ((U.filter (fun x => |x-y| ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (k/64) * U.card) ∧ ∃ G : ℝ → Finset (ℝ × ℝ), ∀ c ∈ C, G c ⊆ A.product B ∧ ρ ^ η * A.card * B.card ≤ ((G c).card : ℝ) ∧ (((G c).image (fun x => ⌊(x.1+c*x.2)/ρ⌋)).card : ℝ) < ρ ^ (-η) * A.card := by
  classical
  intro t k ht ht2 hk hk1 η D hη hD
  let σ : ℝ := η / 100
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨d₀, hd₀, hsmall⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_le_rpow_neg (K := 1024) hσ
  refine ⟨σ, min D (min 1 d₀), hσ, lt_min hD (lt_min zero_lt_one hd₀), ?_⟩
  intro δ hδ hδd P hsep hsize a₀ a₁ ha₀ ha₁ htrans R hRP hR T hT hTI hTnc F hF
  have hδD : δ < D := lt_of_lt_of_le hδd (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδd ((min_le_right _ _).trans (min_le_left _ _))).le
  have hδd₀ : δ < d₀ := lt_of_lt_of_le hδd ((min_le_right _ _).trans (min_le_right _ _))
  have hconst : 1024 ≤ δ ^ (-σ) := hsmall δ hδ hδd₀
  have hs : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ _
  have hs1 : δ ^ σ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hσ.le
  have hM : 1 ≤ δ ^ (-σ) := le_trans (by norm_num) hconst
  obtain ⟨b₀, b₁, ε, hswap, he, C, τ, hC, hCI, hCnc, hchartF⟩ :=
    hchart δ (δ ^ σ) (δ ^ (-σ)) k hδ hs hs1 hk hk1 hM a₀ a₁ ha₀ ha₁ htrans T hT hTI hTnc
  have hb₀ : b₀ ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha₀
    · exact ha₁
  have hbtrans : δ ^ σ ≤ |b₁ - b₀| := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact htrans
    · simpa only [abs_sub_comm] using htrans
  have hε : |ε| = 1 := by rcases he with rfl | rfl <;> norm_num
  have hRb : ∀ b ∈ ({b₀, b₁} : Finset ℝ),
      ((R.image (bin δ b)).card : ℝ) ≤ δ ^ (-t / 2 - σ) ∧
      ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
        (((R.image (bin δ b)).filter (fun x => |x-y| ≤ r)).card : ℝ) ≤
          δ ^ (-t / 2 - σ) * r ^ (k / 16) := by
    intro b hb
    apply hR b
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · simpa only [Finset.pair_comm] using hb
  have hCnc' : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((C.filter (fun c => |c-y| ≤ r)).card : ℝ) ≤
        1024 * δ ^ (-σ) / δ ^ σ * r ^ k * C.card := by
    intro y r hr hr1
    have hr0 : 0 < r := hδ.trans_le hr
    apply (hCnc y r hr hr1).trans
    gcongr
    norm_num
  have hbins : ∀ c ∈ C,
      ((((F (τ c)).image (fun x => (bin δ b₀ x, ε * bin δ b₁ x))).image
        (fun z => ⌊(z.1 + c * z.2) / δ⌋)).card : ℝ) ≤
        1024 * ((F (τ c)).image (fun x => ⌊proj (τ c) x / δ⌋)).card := by
    intro c hc
    exact ((hchartF c hc).2 (F (τ c))).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  obtain ⟨A, B, hAB, hABC, G, hG⟩ :=
    cartesian_of_chart hδ hδ1 hσ.le (show 7 * σ ≤ η by dsimp [σ]; linarith)
      hk.le hconst P R hsep hsize hRP hb₀ hbtrans hε hRb T C τ F hC hCI hCnc'
      (fun c hc => (hchartF c hc).1) hF hbins
  exact ⟨δ, hδ, hδD, A, B, C, hC, hCI, hAB, hABC, G, hG⟩

end Submission.Obl.br3_cartesian_projection_chart
