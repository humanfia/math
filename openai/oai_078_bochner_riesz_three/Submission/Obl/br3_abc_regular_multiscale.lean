import Mathlib
import ChallengeDeps
import Submission.Obl.br3_weighted_integer_tree_inverse
import Submission.Obl.br3_regular_dilate_tree_spread
import Submission.Obl.br3_regular_common_graph_convolution
import Submission.Obl.br3_abc_regular_multiscale.Assembly

theorem Submission.br3_abc_regular_multiscale : (∀ t k : ℝ, 0 < t → t < 2 → 0 < k → k ≤ min 1 t → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) → δ ^ (-t) ≤ (P.card : ℝ) → (P.card : ℝ) ≤ δ ^ (-t-h) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), δ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * P.card) → ∀ S : Finset ℝ, S.Nonempty → (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y|) → (∀ x r : ℝ, δ ≤ r → r ≤ 1 → ((S.filter (fun y => |y-x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * S.card) → ∃ a ∈ S, ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P → δ ^ e * P.card ≤ (Q.card : ℝ) → δ ^ (-t/2-e) ≤ ((Q.image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ)) → ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h : ℝ, 0 < e ∧ 0 < h ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 0 < N → N₀ ≤ N → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ δ / 4 → δ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (h-b) ≤ (B.card : ℝ) → (B.card : ℝ) ≤ δ ^ (-b-h) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((A.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * A.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((B.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) → (∀ U ∈ ({A, B} : Finset (Finset ℝ)), ∀ k : ℕ, k ≤ n → ∀ x ∈ U, ∀ y ∈ U, (U.filter (fun z => ⌊(2 : ℝ) ^ (N * k) * z⌋ = ⌊(2 : ℝ) ^ (N * k) * x⌋)).card = (U.filter (fun z => ⌊(2 : ℝ) ^ (N * k) * z⌋ = ⌊(2 : ℝ) ^ (N * k) * y⌋)).card) → ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B → δ ^ e * A.card * B.card ≤ (H.card : ℝ) → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + c*p.2)/δ⌋)).card : ℝ) := by
  classical
  intro _ a b g hb hba ha hg hg1
  let a₁ := (a + min 1 (b+g))/2
  have haa₁ : a < a₁ := by
    dsimp [a₁]
    have : a < min 1 (b+g) := lt_min ha (by linarith)
    linarith
  have ha₁1 : a₁ < 1 := by
    dsimp [a₁]
    have := min_le_left (1 : ℝ) (b+g)
    linarith
  have ha₁bg : a₁-b < g := by
    dsimp [a₁]
    have := min_le_right (1 : ℝ) (b+g)
    linarith
  obtain ⟨σ, H, hσ, hσ1, hH, K, R, hK, hR, hspread⟩ :=
    Submission.br3_regular_dilate_tree_spread a₁ b g hb (hba.trans haa₁.le)
      ha₁1 ha₁bg hg1
  have hη : 0 < H/10 := by positivity
  obtain ⟨R₁, hprep⟩ := Submission.br3_regular_common_graph_convolution (H/10) hη
  let r := max R R₁
  have hr : 0 < r := lt_of_lt_of_le hR (le_max_left _ _)
  obtain ⟨m₀, hspread⟩ := hspread r (le_max_left _ _)
  obtain ⟨m, hm, hmm₀, ε, hε, l₀, hinverse⟩ :=
    Submission.br3_weighted_integer_tree_inverse σ hσ hσ1 m₀
  obtain ⟨Ds, hDs, hspread⟩ := hspread m hm hmm₀
  let τ := min ε (min (H/10) (a₁-a))/2
  have hmin : 0 < min ε (min (H/10) (a₁-a)) :=
    lt_min hε (lt_min hη (sub_pos.mpr haa₁))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτmin : τ ≤ min ε (min (H/10) (a₁-a)) := by dsimp [τ]; linarith
  have hτε : τ ≤ ε := hτmin.trans (min_le_left _ _)
  have hτH : τ ≤ H/10 :=
    hτmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτa : τ ≤ a₁-a :=
    hτmin.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, Dg, he, _heτ, hDg, hprep⟩ :=
    hprep r hr (le_max_right _ _) K hK τ hτ
  let D := min Ds (min Dg (1 / (2 : ℝ) ^ (m*l₀)))
  have hD : 0 < D := lt_min hDs (lt_min hDg (by positivity))
  refine ⟨e, H/10, he, hη, 1, ?_⟩
  intro N _ _
  refine ⟨D, hD, ?_⟩
  intro δ hδ hδD n _ _ A B C hA hB hC hsets hAc _ _ _ hBF hCF _
  have hδ1 : δ < 1 := hδD.trans_le (min_le_right _ _)
  have hδDs : δ < Ds :=
    (hδD.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hδDg : δ < Dg :=
    (hδD.trans_le (min_le_left _ _)).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hδsmall : δ < 1 / (2 : ℝ) ^ (m*l₀) :=
    (hδD.trans_le (min_le_left _ _)).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  by_contra hbad
  push Not at hbad
  obtain ⟨B', C', hB'B, hC'C, hB', hC', hBret, hCret, hreg, htuples⟩ :=
    hprep δ hδ (lt_min hδDg hδ1) A B C hA hB hC hsets hbad
  have hBgood := hsets B (by simp)
  have hCgood := hsets C (by simp)
  have hselected : ∀ U ∈ ({B', C'} : Finset (Finset ℝ)),
      (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · exact ⟨fun x hx => hBgood.1 x (hB'B hx),
        fun x hx y hy hne => hBgood.2 x (hB'B hx) y (hB'B hy) hne⟩
    · exact ⟨fun x hx => hCgood.1 x (hC'C hx),
        fun x hx y hy hne => hCgood.2 x (hC'C hx) y (hC'C hy) hne⟩
  have hBF' := Submission.Obl.br3_abc_regular_multiscale.subset_frostman
    hδ hδ1.le hB'B hBret (show H/10+H/10 ≤ H by linarith) hBF
  have hCF' := Submission.Obl.br3_abc_regular_multiscale.subset_frostman
    hδ hδ1.le hC'C hCret (show H/10+(H/10+τ) ≤ H by linarith) hCF
  obtain ⟨c₀, hc₀, c, hc, hspread⟩ :=
    hspread δ hδ (lt_min hδDs hδ1) B' C' hB' hC' hselected hreg hBF' hCF'
  obtain ⟨X, S, ν, hX, hXcard, hXrange, hSrange, hν, hνsum, hlaw, henergy⟩ :=
    htuples c₀ hc₀ c hc
  have hL : 1 ≤ 10*((K : ℝ)+1) := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  obtain ⟨l, hll₀, hscale, hprev⟩ :=
    Submission.Obl.br3_abc_regular_multiscale.exists_integer_scale
      hδ hδ1 hL hm hδsmall
  have hXbound : ∀ x ∈ X, |(x : ℝ)| ≤ (2 : ℝ) ^ (m*l) := by
    intro x hx
    apply (hXrange x hx).trans
    apply (div_le_iff₀ hδ).mpr
    nlinarith [show (0 : ℝ) ≤ K by positivity]
  have hSbound : ∀ z ∈ S, |(z : ℝ)| ≤ (2 : ℝ) ^ (m*l) := by
    intro z hz
    apply (hSrange z hz).trans
    apply (div_le_iff₀ hδ).mpr
    nlinarith [show (0 : ℝ) ≤ K by positivity]
  have hthreshold := Submission.Obl.br3_abc_regular_multiscale.inverse_threshold_le
    hδ hδ1.le hε.le hτε hL hscale
  have henergy' := (mul_le_mul_of_nonneg_right hthreshold
    (Nat.cast_nonneg X.card)).trans henergy
  obtain ⟨T, _hTS, hmass, s, J, hJ, hJsize, hbranch⟩ :=
    hinverse l hll₀ X S hX hXbound hSbound ν hν hνsum henergy'
  have hXsmall : (X.card : ℝ) ≤ δ ^ (-a₁) := by
    calc
      (X.card : ℝ) ≤ δ ^ (-τ) * A.card := hXcard
      _ ≤ δ ^ (-τ) * δ ^ (-a) :=
        mul_le_mul_of_nonneg_left hAc (Real.rpow_nonneg hδ.le _)
      _ = δ ^ (-τ + -a) := (Real.rpow_add hδ _ _).symm
      _ ≤ δ ^ (-a₁) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  exact (not_lt_of_ge hmass)
    (hspread ν hlaw l hscale hprev T s J hJ (hJsize.trans hXsmall) hbranch)
