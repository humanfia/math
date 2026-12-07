import Submission.Obl.k4_general_parent_projected_layers.GroupGeometry
import Submission.Obl.k4_general_parent_projected_layers.FiniteSupport
import Submission.Obl.k4_row_cell_regularization.Palette

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory
open Submission.Lib.K4MovingMeshBoxes
open Submission.Obl.k4_horizontal_supercritical_three_projections.Parent

noncomputable section

/-- All coefficient groups a true packet can meet at one fixed velocity bin. -/
def packetGroups (c : Fin 5 → ℝ) (K q g chi t₀ : ℝ) (beta : ℤ) :
    Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  (intervalBins chi (c 0 + t₀ * (c 1 - (beta : ℝ) * chi)) (8 * K ^ 2 * q)).biUnion
    fun p => ((intervalBins g (c 2 + c 4 * ((p : ℝ) * chi)) (8 * K ^ 2 * g)) ×ˢ
      (intervalBins g (c 3 + c 4 * ((beta : ℝ) * chi)) (8 * K ^ 2 * g))).image
        fun gamma => (![beta, p], ![gamma.1, gamma.2])

theorem mem_packetGroups {c : Fin 5 → ℝ} {b : Fin 6 → ℝ}
    {K q g chi t t₀ : ℝ} {tag gamma : Fin 2 → ℤ}
    (hK : 1 ≤ K) (hq1 : q ≤ 1) (hg : 0 < g) (hc : 0 < chi)
    (hcq : chi ≤ q) (hc1 : chi ≤ 1) (hcg : chi ≤ g)
    (ht : t ∈ Icc (0 : ℝ) 1) (htt₀ : |t - t₀| ≤ q)
    (hb₃ : |b 3| ≤ K) (hc₁ : |c 1| ≤ K) (hc₄ : |c 4| ≤ K)
    (hf : baseFit c K q g b t) (hb : group b chi g tag gamma) :
    (tag, gamma) ∈ packetGroups c K q g chi t₀ (tag 0) := by
  have hp := group_major_intercept_center hK hc hcq hc1 ht htt₀ hb₃ hc₁ hf hb
  have hγ₀ := group_intercept_center hK hq1 hg hc hcg ht hc₄ hf hb
  have hγ₁ := group_slope_center hK hg hc hcg hc₄ hf hb
  have tag_eq : (![tag 0, tag 1] : Fin 2 → ℤ) = tag := by ext i; fin_cases i <;> rfl
  have gamma_eq : (![gamma 0, gamma 1] : Fin 2 → ℤ) = gamma := by ext i; fin_cases i <;> rfl
  refine Finset.mem_biUnion.mpr ⟨tag 1, ?_, ?_⟩
  · simpa [hc.ne'] using mem_intervalBins hc hp
  · apply Finset.mem_image.mpr
    refine ⟨(gamma 0, gamma 1), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor
      · convert mem_intervalBins hg hγ₀ using 1 <;> simp [hg.ne']
      · convert mem_intervalBins hg hγ₁ using 1 <;> simp [hg.ne']
    · exact Prod.ext tag_eq gamma_eq

/-- Counting a true packet's projected groups costs one major width, with no
inverse power of the transverse width. -/
theorem card_packetGroups (c : Fin 5 → ℝ) {K q g chi t₀ : ℝ} (beta : ℤ)
    (hK : 1 ≤ K) (hg : 0 < g) (hc : 0 < chi) (hcq : chi ≤ q) :
    ((packetGroups c K q g chi t₀ beta).card : ℝ) ≤ 16384 * K ^ 6 * q / chi := by
  classical
  have hq : 0 < q := hc.trans_le hcq
  have hK0 : 0 ≤ K := by linarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have htrans (a : ℝ) : ((intervalBins g a (8 * K ^ 2 * g)).card : ℝ) ≤ 21 * K ^ 2 := by
    have H := card_intervalBins hg (by positivity : 0 ≤ 8 * K ^ 2 * g) a
    have heq : 2 * (8 * K ^ 2 * g) / g + 5 = 16 * K ^ 2 + 5 := by field_simp <;> ring
    rw [heq] at H
    linarith
  have hmajor : ((intervalBins chi (c 0 + t₀ * (c 1 - (beta : ℝ) * chi))
      (8 * K ^ 2 * q)).card : ℝ) ≤ 21 * K ^ 2 * q / chi := by
    apply (card_intervalBins hc (by positivity) _).trans
    apply (le_div_iff₀ hc).mpr
    have hscale : chi ≤ K ^ 2 * q := hcq.trans (by nlinarith [mul_le_mul_of_nonneg_right hK2 hq.le])
    field_simp
    nlinarith
  have hper (p : ℤ) :
      ((((intervalBins g (c 2 + c 4 * ((p : ℝ) * chi)) (8 * K ^ 2 * g)) ×ˢ
        (intervalBins g (c 3 + c 4 * ((beta : ℝ) * chi)) (8 * K ^ 2 * g))).image
          fun gamma : ℤ × ℤ => (![beta, p], ![gamma.1, gamma.2])).card : ℝ) ≤
      (21 * K ^ 2) ^ 2 := by
    calc
      _ ≤ (((intervalBins g (c 2 + c 4 * ((p : ℝ) * chi)) (8 * K ^ 2 * g)) ×ˢ
          (intervalBins g (c 3 + c 4 * ((beta : ℝ) * chi)) (8 * K ^ 2 * g))).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      _ = ((intervalBins g (c 2 + c 4 * ((p : ℝ) * chi)) (8 * K ^ 2 * g)).card : ℝ) *
          ((intervalBins g (c 3 + c 4 * ((beta : ℝ) * chi)) (8 * K ^ 2 * g)).card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
      _ ≤ (21 * K ^ 2) * (21 * K ^ 2) :=
        mul_le_mul (htrans _) (htrans _) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ intervalBins chi (c 0 + t₀ * (c 1 - (beta : ℝ) * chi)) (8 * K ^ 2 * q),
        ((((intervalBins g (c 2 + c 4 * ((p : ℝ) * chi)) (8 * K ^ 2 * g)) ×ˢ
          (intervalBins g (c 3 + c 4 * ((beta : ℝ) * chi)) (8 * K ^ 2 * g))).image
            fun gamma : ℤ × ℤ => (![beta, p], ![gamma.1, gamma.2])).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ intervalBins chi (c 0 + t₀ * (c 1 - (beta : ℝ) * chi)) (8 * K ^ 2 * q),
        (21 * K ^ 2) ^ 2 := Finset.sum_le_sum fun p _ => hper p
    _ = ((intervalBins chi (c 0 + t₀ * (c 1 - (beta : ℝ) * chi))
        (8 * K ^ 2 * q)).card : ℝ) * (21 * K ^ 2) ^ 2 := by simp
    _ ≤ (21 * K ^ 2 * q / chi) * (21 * K ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hmajor (sq_nonneg _)
    _ ≤ 16384 * K ^ 6 * q / chi := by
      have hpos : 0 ≤ K ^ 6 * q / chi := by positivity
      have heq : (21 * K ^ 2 * q / chi) * (21 * K ^ 2) ^ 2 =
          9261 * (K ^ 6 * q / chi) := by ring
      rw [heq]
      convert mul_le_mul_of_nonneg_right (by norm_num : (9261 : ℝ) ≤ 16384) hpos using 1 <;> ring

/-- Scalar base cells met by a fixed packet and projected group. -/
def packetCells (c : Fin 5 → ℝ) (K q g chi sigma t₀ : ℝ)
    (tag gamma : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  ((intervalBins sigma t₀ q) ×ˢ
    (intervalBins sigma (stripCenter c chi g t₀ tag gamma) (16 * K ^ 2 * q))).image
      fun z => ![z.1, z.2]

theorem mem_packetCells {c : Fin 5 → ℝ} {b : Fin 6 → ℝ}
    {K q g chi sigma t t₀ : ℝ} {tag gamma : Fin 2 → ℤ}
    (hK : 1 ≤ K) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g)
    (hc : 0 < chi) (hs : 0 < sigma) (hcqg : chi ≤ q * g)
    (ht : t ∈ Icc (0 : ℝ) 1) (htt₀ : |t - t₀| ≤ q)
    (hc₄ : |c 4| ≤ K) (hf : baseFit c K q g b t)
    (hb : group b chi g tag gamma) :
    projectedCell sigma g ((gamma 0 : ℝ) * g) ((gamma 1 : ℝ) * g) b t ∈
      packetCells c K q g chi sigma t₀ tag gamma := by
  refine Finset.mem_image.mpr ⟨(⌊t / sigma⌋,
    ⌊((b 1 + t * b 4 - (gamma 0 : ℝ) * g - t * ((gamma 1 : ℝ) * g)) / g) / sigma⌋),
      ?_, rfl⟩
  exact Finset.mem_product.mpr ⟨mem_intervalBins hs htt₀,
    mem_intervalBins hs (group_normalized_strip hK hq hq1 hg hc hcqg ht htt₀ hc₄ hf hb)⟩

theorem card_packetCells (c : Fin 5 → ℝ) {K q g chi sigma t₀ : ℝ}
    (tag gamma : Fin 2 → ℤ) (hK : 1 ≤ K) (hq : 0 < q) (hs : 0 < sigma)
    (hsq : sigma ≤ q) :
    ((packetCells c K q g chi sigma t₀ tag gamma).card : ℝ) * sigma ^ 2 ≤
      512 * K ^ 2 * q ^ 2 := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have ht : ((intervalBins sigma t₀ q).card : ℝ) ≤ 7 * q / sigma := by
    apply (card_intervalBins hs hq.le _).trans
    apply (le_div_iff₀ hs).mpr
    field_simp
    linarith
  have hy : ((intervalBins sigma (stripCenter c chi g t₀ tag gamma)
      (16 * K ^ 2 * q)).card : ℝ) ≤ 37 * K ^ 2 * q / sigma := by
    apply (card_intervalBins hs (by positivity) _).trans
    apply (le_div_iff₀ hs).mpr
    have hsK : sigma ≤ K ^ 2 * q := hsq.trans (by nlinarith [mul_le_mul_of_nonneg_right hK2 hq.le])
    field_simp
    nlinarith
  calc
    _ ≤ (((intervalBins sigma t₀ q) ×ˢ
        (intervalBins sigma (stripCenter c chi g t₀ tag gamma) (16 * K ^ 2 * q))).card : ℝ) *
        sigma ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le) (sq_nonneg _)
    _ = ((intervalBins sigma t₀ q).card : ℝ) *
        ((intervalBins sigma (stripCenter c chi g t₀ tag gamma) (16 * K ^ 2 * q)).card : ℝ) *
        sigma ^ 2 := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (7 * q / sigma) * (37 * K ^ 2 * q / sigma) * sigma ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul ht hy (by positivity) (by positivity)
    _ = 259 * K ^ 2 * q ^ 2 := by field_simp <;> ring
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg q)]

/-- A member of a packet menu carries the original velocity tag of that menu. -/
theorem packetGroups_tag {c : Fin 5 → ℝ} {K q g chi t₀ : ℝ} {beta : ℤ}
    {h : (Fin 2 → ℤ) × (Fin 2 → ℤ)} (hh : h ∈ packetGroups c K q g chi t₀ beta) :
    h.1 0 = beta := by
  obtain ⟨p, hp, hh⟩ := Finset.mem_biUnion.mp hh
  obtain ⟨gamma, hgamma, rfl⟩ := Finset.mem_image.mp hh
  rfl

/-- Summing a packet's support over all projected groups uses the original
palette probability; the fine major mesh cancels from its cost. -/
theorem weighted_packet_groups (π : Measure ℝ) [IsProbabilityMeasure π]
    (c : Fin 5 → ℝ) {K q g chi t₀ B : ℝ}
    (hK : 1 ≤ K) (hg : 0 < g) (hc : 0 < chi) (hcq : chi ≤ q) (hB : 0 ≤ B)
    (V : Finset ℤ) (S : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)))
    (cost : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → ℝ)
    (hS : ∀ h ∈ S, h.1 0 ∈ V ∧ h ∈ packetGroups c K q g chi t₀ (h.1 0))
    (hcost : ∀ h ∈ S, cost h ≤ B) :
    (∑ h ∈ S, (chi * g * Submission.Obl.k4_row_cell_regularization.binWeight π chi (h.1 0)) * cost h) ≤
      16384 * K ^ 6 * q * g * B := by
  classical
  have hq : 0 < q := hc.trans_le hcq
  have hsubset : S ⊆ V.biUnion (packetGroups c K q g chi t₀) := by
    intro h hh
    exact Finset.mem_biUnion.mpr ⟨h.1 0, (hS h hh).1, (hS h hh).2⟩
  have H := tagged_menu_sum_bound S V (packetGroups c K q g chi t₀) (fun h => h.1 0)
    (Submission.Obl.k4_row_cell_regularization.binWeight π chi)
    (Submission.Obl.k4_row_cell_regularization.binWeight_nonneg π chi) cost hB
    (by positivity : 0 ≤ 16384 * K ^ 6 * q / chi) hsubset
    (fun beta _ h hh => packetGroups_tag hh)
    (fun beta _ => card_packetGroups c beta hK hg hc hcq) hcost
    (Submission.Obl.k4_row_cell_regularization.sum_binWeight_le_one hc π V)
  calc
    _ = (chi * g) * ∑ h ∈ S,
        Submission.Obl.k4_row_cell_regularization.binWeight π chi (h.1 0) * cost h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ (chi * g) * (B * (16384 * K ^ 6 * q / chi)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by field_simp <;> ring

end

end Submission.Obl.k4_general_parent_projected_layers
