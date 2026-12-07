import Submission.Obl.br3_weighted_graph_separation.Cells

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset
open scoped Classical

private theorem sum_cellWeight_mul {X C : Type*} [DecidableEq C]
    (Y P : Finset X) (c : X → C) (μ f : X → ℝ) :
    (∑ x ∈ P, br3_weighted_graph_separation.cellWeight Y c μ x * f x) =
      ∑ y ∈ Y, μ y * ∑ x ∈ P.filter (fun x => c x = c y), f x := by
  classical
  simp only [br3_weighted_graph_separation.cellWeight,
    br3_weighted_graph_separation.cellMass, sum_mul, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  by_cases h : c y = c x <;> simp [h, eq_comm, mul_comm]

/-- Transfer averaged incidences through a bounded refinement of a finite partition.
The output weight is the full original mass of its old cell. Representatives are
chosen using the joint score, so they need not be good for every parameter. -/
theorem transport_cells {X C D I : Type*} [DecidableEq C] [DecidableEq D]
    (Y P : Finset X) (K : Finset I) (c : X → C) (d : X → D)
    (μ : X → ℝ) (ω : I → ℝ) (G H : I → X → Prop) (N : ℝ)
    (hYP : Y ⊆ P) (hμ : ∀ y ∈ Y, 0 ≤ μ y) (hω : ∀ k ∈ K, 0 ≤ ω k)
    (hN : 0 < N)
    (hcount : ∀ j : C, (((P.filter (fun x => c x = j)).image d).card : ℝ) ≤ N)
    (hG : ∀ k ∈ K, ∀ y ∈ Y, G k y → ∃ x ∈ P, c x = c y ∧ H k x)
    (hH : ∀ k : I, ∀ x y : X, d x = d y → (H k x ↔ H k y)) :
    ∃ T : Finset X, T ⊆ P ∧ Set.InjOn c (T : Set X) ∧ T.image c = P.image c ∧
      (∑ k ∈ K, ω k * ∑ y ∈ Y.filter (G k), μ y) ≤
        N * ∑ k ∈ K, ω k * ∑ x ∈ T.filter (H k),
          br3_weighted_graph_separation.cellWeight Y c μ x := by
  classical
  obtain ⟨R, hRP, hRinj, hRcover, -⟩ :=
    br3_weighted_graph_separation.select_cells P (fun x => (c x, d x))
      (fun _ => 0) (fun _ => 0) (by simp)
  have hRcount (j : C) : ((R.filter (fun x => c x = j)).card : ℝ) ≤ N := by
    have hinj : Set.InjOn d (↑(R.filter (fun x => c x = j)) : Set X) := by
      intro x hx y hy hxy
      obtain ⟨hxR, hxj⟩ := mem_filter.mp hx
      obtain ⟨hyR, hyj⟩ := mem_filter.mp hy
      exact hRinj hxR hyR (Prod.ext (hxj.trans hyj.symm) hxy)
    calc
      ((R.filter (fun x => c x = j)).card : ℝ) =
          (((R.filter (fun x => c x = j)).image d).card : ℝ) := by
            rw [card_image_of_injOn hinj]
      _ ≤ (((P.filter (fun x => c x = j)).image d).card : ℝ) := by
        exact_mod_cast card_le_card (image_subset_image (filter_subset_filter _ hRP))
      _ ≤ N := hcount j
  have hRgood (k : I) (hk : k ∈ K) (y : X) (hy : y ∈ Y) (hgy : G k y) :
      ∃ x ∈ R.filter (fun x => c x = c y), H k x := by
    obtain ⟨z, hz, hczy, hHz⟩ := hG k hk y hy hgy
    have hz' : (c z, d z) ∈ R.image (fun x => (c x, d x)) := by
      rw [hRcover]
      exact mem_image_of_mem _ hz
    obtain ⟨x, hx, heq⟩ := mem_image.mp hz'
    exact ⟨x, mem_filter.mpr ⟨hx, (congrArg Prod.fst heq).trans hczy⟩,
      (hH k x z (congrArg Prod.snd heq)).mpr hHz⟩
  let score : X → ℝ := fun x => ∑ k ∈ K.filter (fun k => H k x), ω k
  have hscore (x : X) : 0 ≤ score x :=
    sum_nonneg fun k hk => hω k (mem_filter.mp hk).1
  have hpoint (y : X) (hy : y ∈ Y) :
      (∑ k ∈ K.filter (fun k => G k y), ω k) ≤
        ∑ x ∈ R.filter (fun x => c x = c y), score x := by
    rw [sum_filter]
    calc
      _ ≤ ∑ k ∈ K, ∑ x ∈ R.filter (fun x => c x = c y),
          if H k x then ω k else 0 := by
        apply sum_le_sum
        intro k hk
        by_cases hg : G k y
        · obtain ⟨x, hx, hHx⟩ := hRgood k hk y hy hg
          simp only [hg, ↓reduceIte]
          calc
            ω k = (if H k x then ω k else 0) := by simp [hHx]
            _ ≤ ∑ z ∈ R.filter (fun x => c x = c y), if H k z then ω k else 0 :=
              single_le_sum (f := fun z => if H k z then ω k else 0)
                (fun z hz => by split <;> simp_all [hω k hk]) hx
        · simp only [hg, ↓reduceIte]
          exact sum_nonneg fun z hz => by split <;> simp_all [hω k hk]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        exact (sum_filter _ _).symm
  let w : X → ℝ := fun x => br3_weighted_graph_separation.cellWeight Y c μ x / N
  have hw (x : X) : 0 ≤ w x := div_nonneg
    (br3_weighted_graph_separation.cellWeight_nonneg Y c μ hμ x) hN.le
  obtain ⟨T, hTR, hTinj, hTcover, hselect⟩ :=
    br3_weighted_graph_separation.select_cells R c w score (fun x _ => hw x)
  have hweight (x : X) :
      br3_weighted_graph_separation.cellWeight R c w x ≤
        br3_weighted_graph_separation.cellWeight Y c μ x := by
    let m := br3_weighted_graph_separation.cellWeight Y c μ x
    have hm : 0 ≤ m := br3_weighted_graph_separation.cellWeight_nonneg Y c μ hμ x
    change (∑ y ∈ R.filter (fun y => c y = c x), w y) ≤ m
    have heq : ∀ y ∈ R.filter (fun y => c y = c x), w y = m / N := by
      intro y hy
      dsimp [w, m, br3_weighted_graph_separation.cellWeight]
      rw [(mem_filter.mp hy).2]
    rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, ← mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hRcount (c x)) hm]
  have hleft :
      (∑ k ∈ K, ω k * ∑ y ∈ Y.filter (G k), μ y) ≤
        N * ∑ x ∈ R, w x * score x := by
    calc
      _ = ∑ y ∈ Y, μ y * ∑ k ∈ K.filter (fun k => G k y), ω k := by
        simp only [sum_filter, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        apply sum_congr rfl
        intro k hk
        by_cases hg : G k y <;> simp [hg, mul_comm]
      _ ≤ ∑ y ∈ Y, μ y * ∑ x ∈ R.filter (fun x => c x = c y), score x :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpoint y hy) (hμ y hy)
      _ = ∑ x ∈ R, br3_weighted_graph_separation.cellWeight Y c μ x * score x :=
        (sum_cellWeight_mul Y R c μ score).symm
      _ = N * ∑ x ∈ R, w x * score x := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        dsimp [w]
        field_simp
  refine ⟨T, hTR.trans hRP, hTinj, ?_, ?_⟩
  · rw [hTcover]
    have heq : (R.image (fun x => (c x, d x))).image Prod.fst = R.image c := by
      rw [image_image]; rfl
    have heq' : (P.image (fun x => (c x, d x))).image Prod.fst = P.image c := by
      rw [image_image]; rfl
    rw [← heq, hRcover, heq']
  · calc
      _ ≤ N * ∑ x ∈ R, w x * score x := hleft
      _ ≤ N * ∑ x ∈ T, br3_weighted_graph_separation.cellWeight R c w x * score x :=
        mul_le_mul_of_nonneg_left hselect hN.le
      _ ≤ N * ∑ x ∈ T, br3_weighted_graph_separation.cellWeight Y c μ x * score x :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_right (hweight x) (hscore x)) hN.le
      _ = _ := by
        congr 1
        simp only [score, sum_filter, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k hk
        apply sum_congr rfl
        intro x hx
        by_cases hg : H k x <;> simp [hg, mul_comm]


/-- Choose a side of the base direction by its averaged score. -/
theorem choose_sign {I : Type*} (K : Finset I) (u : ℝ) (v f : I → ℝ) :
    ∃ (σ : ℝ) (K₀ : Finset I), (σ = 1 ∨ σ = -1) ∧ K₀ ⊆ K ∧
      (∀ k ∈ K₀, σ * (v k-u) ≤ 0) ∧
      (∑ k ∈ K, f k) / 2 ≤ ∑ k ∈ K₀, f k := by
  classical
  have heq := sum_filter_add_sum_filter_not K (fun k => v k ≤ u) f
  by_cases h : (∑ k ∈ K, f k) / 2 ≤ ∑ k ∈ K.filter (fun k => v k ≤ u), f k
  · refine ⟨1, K.filter (fun k => v k ≤ u), Or.inl rfl, filter_subset _ _, ?_, h⟩
    intro k hk
    simp only [one_mul]
    exact sub_nonpos.mpr (mem_filter.mp hk).2
  · refine ⟨-1, K.filter (fun k => ¬v k ≤ u), Or.inr rfl, filter_subset _ _, ?_, ?_⟩
    · intro k hk
      have hh := lt_of_not_ge (mem_filter.mp hk).2
      nlinarith
    · linarith

/-- Exchange the two sums of a weighted finite relation. -/
theorem sum_weighted_relation {X I : Type*} (Y : Finset X) (K : Finset I)
    (μ : X → ℝ) (ω : I → ℝ) (H : I → X → Prop) :
    (∑ k ∈ K, ω k * ∑ x ∈ Y.filter (H k), μ x) =
      ∑ x ∈ Y, μ x * ∑ k ∈ K.filter (fun k => H k x), ω k := by
  classical
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro k hk
  by_cases h : H k x <;> simp [h, mul_comm]

/-- Select one class by joint mass. Its actual spatial mass is at least its
joint mass, since the direction law has mass at most one. -/
theorem select_joint_class {X I C : Type*} [DecidableEq C]
    (T : Finset X) (K : Finset I) (ν : X → ℝ) (ω : I → ℝ)
    (c : X → C) (H : I → X → Prop) {q B : ℝ}
    (hν : ∀ x ∈ T, 0 ≤ ν x) (hprob : (∑ x ∈ T, ν x) = 1)
    (hω : ∀ k ∈ K, 0 ≤ ω k) (hωsum : (∑ k ∈ K, ω k) ≤ 1)
    (hq : 0 < q) (hB : 0 < B) (hcount : ((T.image c).card : ℝ) ≤ B)
    (hjoint : q ≤ ∑ k ∈ K, ω k * ∑ x ∈ T.filter (H k), ν x) :
    ∃ i ∈ T.image c,
      q/B ≤ ∑ k ∈ K, ω k * ∑ x ∈ (T.filter (fun x => c x = i)).filter (H k), ν x ∧
      q/B ≤ ∑ x ∈ T.filter (fun x => c x = i), ν x := by
  classical
  let score : X → ℝ := fun x => ∑ k ∈ K.filter (fun k => H k x), ω k
  have hscore (x : X) : score x ≤ 1 := by
    apply le_trans _ hωsum
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k hk _ => hω k hk)
  have hT : T.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hprob
  have hbudget : (T.image c).card • (q/B) ≤ ∑ x ∈ T, ν x * score x := by
    rw [nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right hcount (div_nonneg hq.le hB.le)
    rw [mul_div_cancel₀ q hB.ne'] at h
    have hj := hjoint
    rw [sum_weighted_relation] at hj
    exact h.trans hj
  obtain ⟨i, hi, hmass⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (fun x hx => mem_image_of_mem c hx) (hT.image c) hbudget
  have heq : (∑ x ∈ T.filter (fun x => c x = i), ν x * score x) =
      ∑ k ∈ K, ω k * ∑ x ∈ (T.filter (fun x => c x = i)).filter (H k), ν x := by
    exact (sum_weighted_relation _ K ν ω H).symm
  refine ⟨i, hi, ?_, ?_⟩
  · rwa [← heq]
  · apply hmass.trans
    exact sum_le_sum fun x hx => by
      have hh := mul_le_mul_of_nonneg_left (hscore x) (hν x (mem_filter.mp hx).1)
      simpa only [mul_one] using hh

end Submission.Obl.br3_averaged_raw_chart_normalization
