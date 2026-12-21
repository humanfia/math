import Submission.Obl.k4_physical_parent_potential_candidates.LaneB.GraphNormalization

namespace Submission.Obl.k4_physical_parent_potential_candidates.Analytic

open Set MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace ClockCore

def box (R a b : ℝ) : Set Base :=
  (WithLp.ofLp : Base → (Fin 3 → ℝ)) ⁻¹' Icc ![a,-R,-R] ![b,R,R]

theorem measurable_box (R a b : ℝ) : MeasurableSet (box R a b) := by
  apply measurableSet_Icc.preimage
  exact measurable_pi_iff.mpr fun i =>
    (PiLp.continuous_apply 2 (fun _:Fin 3 => ℝ) i).measurable

theorem mem_box (R a b : ℝ) (x:Base) :
    x ∈ box R a b ↔ a ≤ x 0 ∧ x 0 ≤ b ∧ |x 1| ≤ R ∧ |x 2| ≤ R := by
  simp only [box, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.forall_fin_zero, and_true, abs_le]
  tauto

theorem volume_box {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) :
    volume (box R a b) = ENNReal.ofReal ((b-a)*(2*R)^2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    (measurable_box R a b).nullMeasurableSet]
  change volume (Icc (![a,-R,-R]:Fin 3 → ℝ) ![b,R,R]) = _
  rw [Real.volume_Icc_pi]
  rw [Fin.prod_univ_three]
  change ENNReal.ofReal (b-a)*ENNReal.ofReal (R-(-R))*ENNReal.ofReal (R-(-R)) = _
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hab) (by linarith))]
  congr 1
  ring

/-- Keep exactly those time code cells lying inside the clock interior. -/
def goodCodes (ε α : ℝ) : Set ℤ := {k | α ≤ ε*(k:ℝ) ∧ ε*((k:ℝ)+1) ≤ 1-α}

theorem floor_cell_bounds {ε t : ℝ} (hε : 0 < ε) :
    ε*(⌊t/ε⌋:ℝ) ≤ t ∧ t < ε*((⌊t/ε⌋:ℝ)+1) := by
  have hl := Int.floor_le (t/ε)
  have hu := Int.lt_floor_add_one (t/ε)
  rw [le_div_iff₀ hε] at hl
  rw [div_lt_iff₀ hε] at hu
  constructor <;> nlinarith only [hl,hu]

theorem good_time {ε α t : ℝ} (hε : 0 < ε) (hg : ⌊t/ε⌋ ∈ goodCodes ε α) :
    α ≤ t ∧ t ≤ 1-α := by
  obtain ⟨hl,hu⟩ := floor_cell_bounds (t:=t) hε
  exact ⟨hg.1.trans hl, hu.le.trans hg.2⟩

theorem bad_time {ε α t : ℝ} (hε : 0 < ε) (hg : ⌊t/ε⌋ ∉ goodCodes ε α) :
    t ≤ α+ε ∨ 1-α-ε ≤ t := by
  obtain ⟨hl,hu⟩ := floor_cell_bounds (t:=t) hε
  simp only [goodCodes, mem_setOf_eq, not_and_or, not_le] at hg
  rcases hg with hg|hg
  · left
    nlinarith only [hu,hg]
  · right
    nlinarith only [hl,hg]

/-- A density ceiling removes the old clock endpoints at fixed polynomial
cost while keeping whole original fine time classes. -/
theorem clock_core {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Set X) (hG : MeasurableSet G) (hfin : μ G ≠ ⊤)
    (z : X → Base) (_hz : Measurable z) (code : X → ℤ) (hcode : Measurable code)
    {A R ε α : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hε : 0 < ε) (hα : 0 ≤ α)
    (hcompat : ∀ e ∈ G, code e = ⌊z e 0/ε⌋)
    (hsupport : ∀ e ∈ G, 0 ≤ z e 0 ∧ z e 0 ≤ 1 ∧ ‖z e‖ ≤ R)
    (hdom : ∀ U : Set Base, MeasurableSet U →
      μ (G ∩ z ⁻¹' U) ≤ ENNReal.ofReal A*μ G*volume U)
    (hsmall : 16*A*(α+ε)*R^2 ≤ 1) :
    MeasurableSet (G ∩ code ⁻¹' goodCodes ε α) ∧
    μ G ≤ 2*μ (G ∩ code ⁻¹' goodCodes ε α) ∧
    ∀ e ∈ G ∩ code ⁻¹' goodCodes ε α, α ≤ z e 0 ∧ z e 0 ≤ 1-α := by
  let U := G ∩ code ⁻¹' goodCodes ε α
  have hUm : MeasurableSet U := hG.inter (hcode (Set.to_countable _).measurableSet)
  let V := box R 0 (α+ε) ∪ box R (1-α-ε) 1
  have hVm : MeasurableSet V := (measurable_box _ _ _).union (measurable_box _ _ _)
  have hVvol : volume V ≤ ENNReal.ofReal (8*(α+ε)*R^2) := by
    apply (measure_union_le _ _).trans
    rw [volume_box hR (by positivity), volume_box hR (by linarith)]
    have he : 1-(1-α-ε) = α+ε := by ring
    rw [sub_zero, he, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have hcover : G ⊆ U ∪ (G ∩ z ⁻¹' V) := by
    intro e he
    by_cases hg : code e ∈ goodCodes ε α
    · exact Or.inl ⟨he,hg⟩
    · refine Or.inr ⟨he,?_⟩
      have hn : ⌊z e 0/ε⌋ ∉ goodCodes ε α := by rwa [← hcompat e he]
      obtain ⟨hlo,hhi,hnorm⟩ := hsupport e he
      have hx1 : |z e 1| ≤ R := (PiLp.norm_apply_le _ _).trans hnorm
      have hx2 : |z e 2| ≤ R := (PiLp.norm_apply_le _ _).trans hnorm
      rcases bad_time hε hn with hh|hh
      · exact Or.inl ((mem_box _ _ _ _).mpr ⟨hlo,hh,hx1,hx2⟩)
      · exact Or.inr ((mem_box _ _ _ _).mpr ⟨hh,hhi,hx1,hx2⟩)
  have hbad : μ (G ∩ z ⁻¹' V) ≤ ENNReal.ofReal (1/2:ℝ)*μ G := by
    calc _ ≤ ENNReal.ofReal A*μ G*volume V := hdom V hVm
      _ ≤ ENNReal.ofReal A*μ G*ENNReal.ofReal (8*(α+ε)*R^2) :=
        mul_le_mul' le_rfl hVvol
      _ = ENNReal.ofReal (8*A*(α+ε)*R^2)*μ G := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul hA]
        congr 2
        ring
      _ ≤ ENNReal.ofReal (1/2:ℝ)*μ G := by
        apply mul_le_mul' ?_ le_rfl
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [hsmall]
  have hmass : μ G ≤ μ U+ENNReal.ofReal (1/2:ℝ)*μ G :=
    ((measure_mono hcover).trans (measure_union_le _ _)).trans (add_le_add le_rfl hbad)
  have hUf : μ U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hhalff : ENNReal.ofReal (1/2:ℝ)*μ G ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hmreal : (μ G).toReal ≤ (μ U).toReal+(1/2:ℝ)*(μ G).toReal := by
    have hh := (ENNReal.toReal_le_toReal hfin (ENNReal.add_ne_top.mpr ⟨hUf,hhalff⟩)).mpr hmass
    simpa only [ENNReal.toReal_add hUf hhalff, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] using hh
  refine ⟨hUm,?_,?_⟩
  · apply (ENNReal.toReal_le_toReal hfin (ENNReal.mul_ne_top (by norm_num) hUf)).mp
    rw [ENNReal.toReal_mul]
    norm_num only [ENNReal.toReal_ofNat]
    linarith
  · intro e he
    apply good_time hε
    rw [← hcompat e he.1]
    exact he.2

/-- Restricting to a union of complete original state classes preserves
every conditional test ratio on unions of those same original classes. -/
theorem code_restriction_bound {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I]
    (μ : Measure X) (code : X → I) (hcode : Measurable code)
    (J : Set I) (test : Set X) (htest : MeasurableSet test) (κ : ℝ≥0∞)
    (hb : ∀ L : Set I, μ (code ⁻¹' L ∩ test) ≤ κ*μ (code ⁻¹' L)) :
    ∀ L : Set I, (μ.restrict (code ⁻¹' J)) (code ⁻¹' L ∩ test) ≤
      κ*(μ.restrict (code ⁻¹' J)) (code ⁻¹' L) := by
  intro L
  have hL : MeasurableSet (code ⁻¹' L) := hcode (Set.to_countable _).measurableSet
  rw [Measure.restrict_apply (hL.inter htest), Measure.restrict_apply hL]
  have he : (code ⁻¹' L ∩ test) ∩ code ⁻¹' J = code ⁻¹' (L ∩ J) ∩ test := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    tauto
  rw [he, ← preimage_inter]
  exact hb (L ∩ J)

/-- A normalized interior clock point has a symmetric ordinary-time
window of length twice the clock scale times its margin. -/
theorem time_window {h t0 t α : ℝ} (hh : 0 < h)
    (hlo : α ≤ (t-t0)/h) (hhi : (t-t0)/h ≤ 1-α)
    (s : ℝ) (hs : |s-t| ≤ α*h) : s ∈ Icc t0 (t0+h) := by
  have hl := (le_div_iff₀ hh).mp hlo
  have hu := (div_le_iff₀ hh).mp hhi
  have hd := abs_le.mp hs
  constructor <;> nlinarith only [hl,hu,hd.1,hd.2]

theorem smallness_of_margin {A R ε : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hε : ε ≤ (32*A*R^2)⁻¹) :
    16*A*((32*A*R^2)⁻¹+ε)*R^2 ≤ 1 := by
  calc _ ≤ 16*A*(2*(32*A*R^2)⁻¹)*R^2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith only [hε]) (by positivity)) (sq_nonneg R)
    _ = 1 := by field_simp; ring

end ClockCore

end

end Submission.Obl.k4_physical_parent_potential_candidates.Analytic
