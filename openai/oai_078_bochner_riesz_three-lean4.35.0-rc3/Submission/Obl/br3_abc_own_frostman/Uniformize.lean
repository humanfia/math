import Submission.Obl.br3_abc_uniform_bad_relations
import Submission.Obl.br3_abc_regular_multiscale
import Submission.Obl.br3_bourgain_subset_projection
import Submission.Obl.br3_rw_regularize.Scales

namespace Submission.Obl.br3_abc_own_frostman

/-- Subsets preserve the box and separation hypotheses. -/
private theorem box_sep_mono {δ : ℝ} {X A : Finset ℝ} (hXA : X ⊆ A)
    (hA : (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|)) :
    (∀ x ∈ X, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ |x - y|) :=
  ⟨fun x hx => hA.1 x (hXA hx),
    fun x hx y hy hne => hA.2 x (hXA hx) y (hXA hy) hne⟩

/-- A retained fraction costs precisely its reciprocal in normalized counts. -/
private theorem selected_frostman {δ σ h H t : ℝ} {V W : Finset ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbudget : h + σ ≤ H)
    (hWV : W ⊆ V) (hsize : δ ^ σ * V.card ≤ (W.card : ℝ))
    (hV : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((V.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ t * V.card) :
    ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((W.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-H) * r ^ t * W.card := by
  classical
  have hinv : δ ^ (-σ) * δ ^ σ = 1 := by
    rw [← Real.rpow_add hδ]
    simp
  have hcard : (V.card : ℝ) ≤ δ ^ (-σ) * W.card := by
    calc
      (V.card : ℝ) = δ ^ (-σ) * (δ ^ σ * V.card) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ δ ^ (-σ) * W.card :=
        mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg hδ.le _)
  intro z r hδr hr1
  have hcount : (W.filter (fun y => |y-z| ≤ r)).card ≤
      (V.filter (fun y => |y-z| ≤ r)).card := Finset.card_le_card (by
    intro y hy
    exact Finset.mem_filter.mpr ⟨hWV (Finset.mem_filter.mp hy).1,
      (Finset.mem_filter.mp hy).2⟩)
  have hr : 0 ≤ r := hδ.le.trans hδr
  calc
    ((W.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤
        ((V.filter (fun y => |y-z| ≤ r)).card : ℝ) := by exact_mod_cast hcount
    _ ≤ δ ^ (-h) * r ^ t * V.card := hV z r hδr hr1
    _ ≤ δ ^ (-h) * r ^ t * (δ ^ (-σ) * W.card) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = δ ^ (-(h+σ)) * r ^ t * W.card := by
      rw [show -(h+σ) = -h + -σ by ring, Real.rpow_add hδ]
      ring
    _ ≤ δ ^ (-H) * r ^ t * W.card := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr _)
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

/-- The simultaneous finite selection upgrades regular ABC to arbitrary
coordinate sets, provided both coordinates satisfy the b-Frostman bound. -/
theorem regularization_upgrade : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) → (B.card : ℝ) ≤ δ ^ (-b-h) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((A.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * A.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((B.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) → ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B → δ ^ e * A.card * B.card ≤ (H.card : ℝ) → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + c*p.2)/δ⌋)).card : ℝ) := by
  classical
  intro a b g hb hba ha habg hg
  obtain ⟨E, H, hE, hH, N₁, hcore⟩ :=
    Submission.br3_abc_regular_multiscale Submission.br3_bourgain_subset_projection
      a b g hb hba ha habg hg
  let σ : ℝ := min E H / 4
  let u : ℝ := σ / 20
  let h : ℝ := H / 4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hσE : 4 * σ ≤ E := by dsimp [σ]; linarith [min_le_left E H]
  have hσH : 4 * σ ≤ H := by dsimp [σ]; linarith [min_le_right E H]
  have huσ : u ≤ σ / 10 := by dsimp [u]; linarith
  have hgain : u + σ ≤ E := by dsimp [u]; linarith
  have hbudget : h + σ ≤ H := by dsimp [h]; linarith
  have hhH : h ≤ H := by dsimp [h]; linarith
  have hσH' : σ ≤ H := by linarith
  obtain ⟨N₂, hselect⟩ := Submission.br3_abc_uniform_bad_relations σ hσ
  let N : ℕ := max (max N₁ N₂) 1
  have hN : 0 < N := by dsimp [N]; omega
  have hN₁ : N₁ ≤ N := by dsimp [N]; omega
  have hN₂ : N₂ ≤ N := by dsimp [N]; omega
  obtain ⟨D₁, hD₁, hcore⟩ := hcore N hN hN₁
  obtain ⟨D₂, hD₂, hselect⟩ := hselect N hN hN₂
  refine ⟨u, h, min 1 (min D₁ D₂), hu, hh,
    lt_min (by norm_num) (lt_min hD₁ hD₂), ?_⟩
  intro δ hδ hδD A B C hA hB hC hABC hAc hBlo hBhi hAF hBF hCF
  have hδ1 : δ < 1 := hδD.trans_le (min_le_left _ _)
  have hδD₁ : δ < min D₁ 1 := lt_min
    (hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hδ1
  have hδD₂ : δ < min D₂ 1 := lt_min
    (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hδ1
  obtain ⟨n, _, hnlo, hnhi⟩ :=
    Submission.Obl.br3_rw_regularize.exists_block_scale N hN δ hδ (by linarith)
  by_contra hgood
  have hbad : ∀ c : ℝ, ∃ F : Finset (ℝ × ℝ), c ∈ C →
      F ⊆ A.product B ∧ δ ^ u * A.card * B.card ≤ (F.card : ℝ) ∧
      ((F.image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card : ℝ) < δ ^ (-u) * A.card := by
    intro c
    by_cases hc : c ∈ C
    · have hnot : ¬ (∀ F : Finset (ℝ × ℝ), F ⊆ A.product B →
          δ ^ u * A.card * B.card ≤ (F.card : ℝ) → δ ^ (-u) * A.card ≤
          ((F.image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card : ℝ)) :=
        fun h => hgood ⟨c, hc, h⟩
      push Not at hnot
      obtain ⟨F, hsub, hlarge, hsmall⟩ := hnot
      exact ⟨F, fun _ => ⟨hsub, hlarge, hsmall⟩⟩
    · exact ⟨∅, fun h => (hc h).elim⟩
  choose F hF using hbad
  have hAB : ∀ U ∈ ({A, B} : Finset (Finset ℝ)),
      (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> apply hABC <;> simp
  obtain ⟨X, Y, Z, hXA, hYB, hZC, hX, hY, hZ,
      hXcard, hYcard, hZcard, hreg, hrel⟩ :=
    hselect δ hδ hδD₂ n hnlo hnhi u hu huσ A B C hA hB hC hAB F
      (fun c hc => ⟨(hF c hc).1, (hF c hc).2.1⟩)
  have hXYZ : ∀ U ∈ ({X, Y, Z} : Finset (Finset ℝ)),
      (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact box_sep_mono hXA (hABC A (by simp))
    · exact box_sep_mono hYB (hABC B (by simp))
    · exact box_sep_mono hZC (hABC C (by simp))
  have hXupper : (X.card : ℝ) ≤ δ ^ (-a) := by
    have hXAcard : (X.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hXA
    exact hXAcard.trans hAc
  have hYlower : δ ^ (H-b) ≤ (Y.card : ℝ) := by
    calc
      δ ^ (H-b) ≤ δ ^ (σ-b) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      _ = δ ^ σ * δ ^ (-b) := by rw [← Real.rpow_add hδ]; rfl
      _ ≤ δ ^ σ * B.card :=
        mul_le_mul_of_nonneg_left hBlo (Real.rpow_nonneg hδ.le _)
      _ ≤ (Y.card : ℝ) := hYcard
  have hYupper : (Y.card : ℝ) ≤ δ ^ (-b-H) := by
    calc
      (Y.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hYB
      _ ≤ δ ^ (-b-h) := hBhi
      _ ≤ δ ^ (-b-H) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  obtain ⟨c, hcZ, hc⟩ := hcore δ hδ hδD₁ n hnlo hnhi X Y Z hX hY hZ
    hXYZ hXupper hYlower hYupper
    (selected_frostman hδ hδ1.le hbudget hXA hXcard hAF)
    (selected_frostman hδ hδ1.le hbudget hYB hYcard hBF)
    (selected_frostman hδ hδ1.le hbudget hZC hZcard hCF) hreg
  let K : Finset (ℝ × ℝ) := F c ∩ X.product Y
  have hKlarge : δ ^ E * X.card * Y.card ≤ (K.card : ℝ) := by
    calc
      _ ≤ δ ^ (u+σ) * X.card * Y.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hgain)
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ (K.card : ℝ) := hrel c hcZ
  have hlower := hc K Finset.inter_subset_right hKlarge
  have himage : (K.image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card ≤
      ((F c).image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card :=
    Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_left)
  have hscale : δ ^ (-u) * A.card ≤ δ ^ (-E) * X.card := by
    calc
      _ ≤ δ ^ (σ-E) * A.card := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (Nat.cast_nonneg _)
      _ = δ ^ (-E) * (δ ^ σ * A.card) := by
        rw [← mul_assoc, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ (-E) * X.card :=
        mul_le_mul_of_nonneg_left hXcard (Real.rpow_nonneg hδ.le _)
  have hsmall := (hF c (hZC hcZ)).2.2
  have himage' : ((K.image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card : ℝ) ≤
      (((F c).image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card : ℝ) := by exact_mod_cast himage
  exact (not_lt_of_ge (hscale.trans (hlower.trans himage'))) hsmall

end Submission.Obl.br3_abc_own_frostman
