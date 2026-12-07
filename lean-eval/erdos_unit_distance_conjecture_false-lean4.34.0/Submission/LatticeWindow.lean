import Submission.Averaging

/-!
# Finite windows in translated full lattices

This file turns the periodized indicators from `Submission.Averaging` into
the actual finite point and directed-translation counts used by the geometric
amplifier.
-/

open Metric Set
open Submission.Averaging
open scoped Classical ENNReal

namespace Submission.LatticeWindow

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The points of a translated lattice lying in a closed radius-`R` ball. -/
noncomputable def latticeWindowSet (L : Submodule ℤ E) (a : E) (R : ℝ) : Set E :=
  Set.range (fun l : L => a + (l : E)) ∩ closedBall (0 : E) R

theorem latticeWindowSet_finite (L : Submodule ℤ E) [DiscreteTopology L]
    (a : E) (R : ℝ) : (latticeWindowSet L a R).Finite := by
  let s : Set E := Set.range (fun l : L => a + (l : E))
  have hs_discrete : IsDiscrete s := by
    let τ : E → E := fun z => a + z
    have hτ : Topology.IsEmbedding τ := by
      refine Topology.IsEmbedding.of_leftInverse
        (f := fun z : E => z - a) (g := τ) ?_ ?_ ?_
      · intro z
        simp [τ, sub_eq_add_neg, add_assoc]
      · fun_prop
      · fun_prop
    have hs_emb : Topology.IsEmbedding (fun l : L => a + (l : E)) := by
      change Topology.IsEmbedding (τ ∘ (Subtype.val : L → E))
      exact hτ.comp Topology.IsEmbedding.subtypeVal
    simpa [s] using
      (Topology.IsInducing.isDiscrete_range hs_emb.isInducing)
  have hs_closed : IsClosed s := by
    have hLclosed : IsClosed (X := E) L :=
      @AddSubgroup.isClosed_of_discrete _ _ _ _ _ L.toAddSubgroup
        (inferInstanceAs (DiscreteTopology L))
    have hs_eq : s = (fun z : E => z - a) ⁻¹' (L : Set E) := by
      ext z
      constructor
      · rintro ⟨l, rfl⟩
        simp [sub_eq_add_neg, add_assoc]
      · intro hz
        refine ⟨⟨z - a, hz⟩, ?_⟩
        simp [sub_eq_add_neg]
    rw [hs_eq]
    exact hLclosed.preimage (continuous_id.sub continuous_const)
  have hbounded : Bornology.IsBounded (closedBall (0 : E) R) :=
    Metric.isBounded_closedBall
  have hfin := Metric.finite_isBounded_inter_isClosed hs_discrete hbounded hs_closed
  simpa [latticeWindowSet, s, Set.inter_comm] using hfin

/-- Finset form of `latticeWindowSet`. -/
noncomputable def latticeWindow (L : Submodule ℤ E) [DiscreteTopology L]
    (a : E) (R : ℝ) : Finset E :=
  (latticeWindowSet_finite L a R).toFinset

@[simp] theorem mem_latticeWindow (L : Submodule ℤ E) [DiscreteTopology L]
    (a x : E) (R : ℝ) :
    x ∈ latticeWindow L a R ↔
      (∃ l : L, a + (l : E) = x) ∧ x ∈ closedBall (0 : E) R := by
  simp [latticeWindow, latticeWindowSet]

private def translateEmbedding (L : Submodule ℤ E) (a : E) : L ↪ E where
  toFun l := a + (l : E)
  inj' _x _y h := Subtype.ext (add_left_cancel h)

theorem latticeParameterSet_finite (L : Submodule ℤ E) [DiscreteTopology L]
    (a : E) (R : ℝ) :
    {l : L | a + (l : E) ∈ closedBall (0 : E) R}.Finite := by
  let T : Set L := {l : L | a + (l : E) ∈ closedBall (0 : E) R}
  have hpre : T = (translateEmbedding L a) ⁻¹' latticeWindowSet L a R := by
    ext l
    constructor
    · intro hl
      exact ⟨⟨l, rfl⟩, hl⟩
    · rintro ⟨⟨l', heq⟩, hball⟩
      have hll : l' = l := (translateEmbedding L a).injective heq
      subst l'
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      change ‖a + (l : E)‖ ≤ R at hball
      change a + (l : E) ∈ closedBall (0 : E) R
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hball
  change T.Finite
  rw [hpre]
  exact (latticeWindowSet_finite L a R).preimage_embedding
    (translateEmbedding L a)

theorem latticeParameterSet_ncard_eq_window_card
    (L : Submodule ℤ E) [DiscreteTopology L] (a : E) (R : ℝ) :
    {l : L | a + (l : E) ∈ closedBall (0 : E) R}.ncard =
      (latticeWindow L a R).card := by
  let T : Set L := {l : L | a + (l : E) ∈ closedBall (0 : E) R}
  let e : L → E := fun l => a + (l : E)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (add_left_cancel h)
  have himage : e '' T = latticeWindowSet L a R := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, rfl⟩, hl⟩
    · rintro ⟨⟨l, rfl⟩, hl⟩
      exact ⟨l, hl, rfl⟩
  calc
    {l : L | a + (l : E) ∈ closedBall (0 : E) R}.ncard = T.ncard := rfl
    _ = (e '' T).ncard := (Set.ncard_image_of_injective T he).symm
    _ = (latticeWindowSet L a R).ncard := by rw [himage]
    _ = (latticeWindow L a R).card := by
      unfold latticeWindow
      exact Set.ncard_eq_toFinset_card _ (latticeWindowSet_finite L a R)

/-- The periodized indicator of the ball is exactly the cardinality of the
finite translated-lattice window. -/
theorem periodizedIndicator_closedBall_eq_window_card
    (L : Submodule ℤ E) [DiscreteTopology L] (a : E) (R : ℝ) :
    periodizedIndicator L (closedBall (0 : E) R) a =
      (latticeWindow L a R).card := by
  have hset : {l : L | l +ᵥ a ∈ closedBall (0 : E) R} =
      {l : L | a + (l : E) ∈ closedBall (0 : E) R} := by
    ext l
    change (l : E) + a ∈ closedBall (0 : E) R ↔
      a + (l : E) ∈ closedBall (0 : E) R
    rw [add_comm]
  calc
    periodizedIndicator L (closedBall (0 : E) R) a =
        ({l : L | l +ᵥ a ∈ closedBall (0 : E) R}.ncard : ENNReal) :=
      periodizedIndicator_eq_ncard _ _ (by
        rw [hset]
        exact latticeParameterSet_finite L a R)
    _ = (latticeWindow L a R).card := by
      rw [hset]
      exact_mod_cast latticeParameterSet_ncard_eq_window_card L a R

/-- The set whose periodization counts starting points for translation by
`u` inside a radius-`R` window. -/
noncomputable def overlapSet (R : ℝ) (u : E) : Set E :=
  closedBall (0 : E) R ∩ {x | x + u ∈ closedBall (0 : E) R}

theorem shiftedParameterSet_ncard_eq_filter_card
    (L : Submodule ℤ E) [DiscreteTopology L] (a : E) (R : ℝ) (u : L) :
    {l : L | a + (l : E) ∈ closedBall (0 : E) R ∧
      a + (l : E) + (u : E) ∈ closedBall (0 : E) R}.ncard =
      ((latticeWindow L a R).filter
        (fun x => x + (u : E) ∈ latticeWindow L a R)).card := by
  classical
  let S : Set L := {l : L | a + (l : E) ∈ closedBall (0 : E) R ∧
    a + (l : E) + (u : E) ∈ closedBall (0 : E) R}
  let T : Set E := {x | x ∈ latticeWindow L a R ∧
    x + (u : E) ∈ latticeWindow L a R}
  let F : Finset E := (latticeWindow L a R).filter
    (fun x => x + (u : E) ∈ latticeWindow L a R)
  let f : L → E := fun l => a + (l : E)
  have hbij : Set.BijOn f S T := by
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      constructor
      · rw [mem_latticeWindow]
        exact ⟨⟨l, rfl⟩, hl.1⟩
      · rw [mem_latticeWindow]
        refine ⟨⟨l + u, ?_⟩, hl.2⟩
        simp [f, add_assoc]
    · intro l₁ _hl₁ l₂ _hl₂ heq
      exact Subtype.ext (add_left_cancel heq)
    · intro x hx
      change x ∈ latticeWindow L a R ∧
        x + (u : E) ∈ latticeWindow L a R at hx
      obtain ⟨⟨l, heq⟩, hball⟩ :=
        (mem_latticeWindow L a x R).mp hx.1
      subst x
      refine ⟨l, ⟨hball, ?_⟩, rfl⟩
      exact (mem_latticeWindow L a (a + (l : E) + (u : E)) R).mp hx.2 |>.2
  have hT : T = (F : Set E) := by
    ext x
    simp [T, F]
  calc
    {l : L | a + (l : E) ∈ closedBall (0 : E) R ∧
        a + (l : E) + (u : E) ∈ closedBall (0 : E) R}.ncard = S.ncard := rfl
    _ = T.ncard := hbij.ncard_eq
    _ = (F : Set E).ncard := by rw [hT]
    _ = F.card := Set.ncard_coe_finset F
    _ = ((latticeWindow L a R).filter
        (fun x => x + (u : E) ∈ latticeWindow L a R)).card := rfl

/-- Each periodized overlap indicator is exactly one filtered directed
translation count in the finite lattice window. -/
theorem periodizedIndicator_overlap_eq_filter_card
    (L : Submodule ℤ E) [DiscreteTopology L] (a : E) (R : ℝ) (u : L) :
    periodizedIndicator L (overlapSet R (u : E)) a =
      ((latticeWindow L a R).filter
        (fun x => x + (u : E) ∈ latticeWindow L a R)).card := by
  let T : Set L := {l : L | a + (l : E) ∈ closedBall (0 : E) R ∧
    a + (l : E) + (u : E) ∈ closedBall (0 : E) R}
  have hset : {l : L | l +ᵥ a ∈ overlapSet R (u : E)} = T := by
    ext l
    simp only [overlapSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change ((l : E) + a ∈ closedBall (0 : E) R ∧
      (l : E) + a + (u : E) ∈ closedBall (0 : E) R) ↔
      (a + (l : E) ∈ closedBall (0 : E) R ∧
        a + (l : E) + (u : E) ∈ closedBall (0 : E) R)
    rw [add_comm (l : E) a]
  have hTfinite : T.Finite :=
    (latticeParameterSet_finite L a R).subset fun _l hl => hl.1
  calc
    periodizedIndicator L (overlapSet R (u : E)) a =
        ({l : L | l +ᵥ a ∈ overlapSet R (u : E)}.ncard : ENNReal) :=
      periodizedIndicator_eq_ncard _ _ (by rw [hset]; exact hTfinite)
    _ = T.ncard := by rw [hset]
    _ = ((latticeWindow L a R).filter
        (fun x => x + (u : E) ∈ latticeWindow L a R)).card := by
      exact_mod_cast shiftedParameterSet_ncard_eq_filter_card L a R u

end

section ShiftWitnesses

/-- Directed pairs in `X` related by one fixed translation vector. -/
noncomputable def shiftWitnesses {E : Type*} [AddCommGroup E]
    (X : Finset E) (u : E) : Finset (X × X) :=
  Finset.univ.filter fun xy => (xy.2 : E) = (xy.1 : E) + u

@[simp] theorem mem_shiftWitnesses {E : Type*} [AddCommGroup E]
    (X : Finset E) (u : E) (xy : X × X) :
    xy ∈ shiftWitnesses X u ↔ (xy.2 : E) = (xy.1 : E) + u := by
  simp [shiftWitnesses]

theorem card_shiftWitnesses {E : Type*} [AddCommGroup E]
    (X : Finset E) (u : E) :
    (shiftWitnesses X u).card =
      (X.filter fun x => x + u ∈ X).card := by
  classical
  let S := X.filter fun x => x + u ∈ X
  have hcard : S.card = (shiftWitnesses X u).card := by
    apply Finset.card_bij
        (fun x hx =>
          (⟨⟨x, Finset.mem_filter.mp hx |>.1⟩,
            ⟨x + u, Finset.mem_filter.mp hx |>.2⟩⟩ : X × X))
    · intro x hx
      exact mem_shiftWitnesses X u _ |>.mpr rfl
    · intro x₁ hx₁ x₂ hx₂ heq
      exact congr_arg (fun z : X × X => (z.1 : E)) heq
    · intro xy hxy
      have heq := mem_shiftWitnesses X u xy |>.mp hxy
      refine ⟨(xy.1 : E), Finset.mem_filter.mpr ⟨xy.1.property, ?_⟩, ?_⟩
      · rw [← heq]
        exact xy.2.property
      · apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact heq.symm
  exact hcard.symm

/-- The union of the directed-pair finsets for a finite set of lattice
translations. -/
noncomputable def latticeShiftWitnesses {E : Type*} [AddCommGroup E]
    (L : Submodule ℤ E) (X : Finset E) (U : Finset L) : Finset (X × X) :=
  U.biUnion fun u => shiftWitnesses X (u : E)

@[simp] theorem mem_latticeShiftWitnesses {E : Type*} [AddCommGroup E]
    (L : Submodule ℤ E) (X : Finset E) (U : Finset L) (xy : X × X) :
    xy ∈ latticeShiftWitnesses L X U ↔
      ∃ u ∈ U, (xy.2 : E) = (xy.1 : E) + (u : E) := by
  simp [latticeShiftWitnesses]

theorem shiftWitnesses_disjoint {E : Type*} [AddCommGroup E]
    {L : Submodule ℤ E} (X : Finset E) {u v : L} (huv : u ≠ v) :
    Disjoint (shiftWitnesses X (u : E)) (shiftWitnesses X (v : E)) := by
  rw [Finset.disjoint_left]
  intro xy hxu hxv
  have hu := mem_shiftWitnesses X (u : E) xy |>.mp hxu
  have hv := mem_shiftWitnesses X (v : E) xy |>.mp hxv
  apply huv
  apply Subtype.ext
  exact add_left_cancel (hu.symm.trans hv)

/-- Different translation vectors give disjoint directed-pair finsets, so
the number of witnesses is exactly the sum of the filtered shift counts. -/
theorem card_latticeShiftWitnesses {E : Type*} [AddCommGroup E]
    (L : Submodule ℤ E) (X : Finset E) (U : Finset L) :
    (latticeShiftWitnesses L X U).card =
      ∑ u ∈ U, (X.filter fun x => x + (u : E) ∈ X).card := by
  classical
  rw [latticeShiftWitnesses, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u _hu
    exact card_shiftWitnesses X (u : E)
  · intro u _hu v _hv huv
    exact shiftWitnesses_disjoint X huv

/-- If each lattice translation has unit first coordinate, every packaged
directed witness does too. -/
theorem latticeShiftWitnesses_firstCoordinate_unit
    {f : ℕ} (hf : 0 < f) (L : Submodule ℤ (Fin f → ℂ))
    (X : Finset (Fin f → ℂ)) (U : Finset L)
    (hU : ∀ u ∈ U, ‖(u : Fin f → ℂ) ⟨0, hf⟩‖ = 1) :
    ∀ xy ∈ latticeShiftWitnesses L X U,
      dist ((xy.1 : Fin f → ℂ) ⟨0, hf⟩)
        ((xy.2 : Fin f → ℂ) ⟨0, hf⟩) = 1 := by
  intro xy hxy
  obtain ⟨u, hu, heq⟩ :=
    mem_latticeShiftWitnesses L X U xy |>.mp hxy
  rw [dist_eq_norm, heq]
  simp only [Pi.add_apply]
  calc
    ‖(xy.1 : Fin f → ℂ) ⟨0, hf⟩ -
        ((xy.1 : Fin f → ℂ) ⟨0, hf⟩ + (u : Fin f → ℂ) ⟨0, hf⟩)‖ =
        ‖(u : Fin f → ℂ) ⟨0, hf⟩‖ := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    _ = 1 := hU u hu

end ShiftWitnesses

section Averaging

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Real-valued overlap-volume lower bound obtained from the midpoint ball. -/
theorem volumeReal_overlapSet_lower_bound
    {R : ℝ} (hR : 1 / 2 < R) {u : E} (hu : ‖u‖ ≤ 1) :
    (R - 1 / 2) ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) ≤
      volume.real (overlapSet R u) := by
  have hbound := Submission.Geometry.haar_overlap_lower_bound volume hR hu
  have hleft_ne :
      ENNReal.ofReal ((R - 1 / 2) ^ Module.finrank ℝ E) *
          volume (ball (0 : E) 1) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hright_ne : volume (overlapSet R u) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    exact measure_closedBall_lt_top
  have hreal := (ENNReal.toReal_le_toReal hleft_ne hright_ne).2 hbound
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hR.le) _)] at hreal
  exact hreal

/-- An explicit radius whose midpoint-ball overlap loses only a fixed
exponential factor depending on `γ`. -/
noncomputable def averagingRadius (γ : ℝ) : ℝ :=
  1 / (2 * (1 - Real.exp (-γ / 8)))

theorem averagingRadius_gt_half {γ : ℝ} (hγ : 0 < γ) :
    1 / 2 < averagingRadius γ := by
  have hspos : 0 < Real.exp (-γ / 8) := Real.exp_pos _
  have hslt : Real.exp (-γ / 8) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hdpos : 0 < 2 * (1 - Real.exp (-γ / 8)) :=
    mul_pos (by norm_num) (sub_pos.mpr hslt)
  have hdlt : 2 * (1 - Real.exp (-γ / 8)) < 2 := by nlinarith
  exact one_div_lt_one_div_of_lt hdpos hdlt

theorem averagingRadius_sub_half {γ : ℝ} (hγ : 0 < γ) :
    averagingRadius γ - 1 / 2 =
      averagingRadius γ * Real.exp (-γ / 8) := by
  have hslt : Real.exp (-γ / 8) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hsne : 1 - Real.exp (-γ / 8) ≠ 0 := by positivity
  have halgebra (s : ℝ) (hs : 1 - s ≠ 0) :
      1 / (2 * (1 - s)) - 1 / 2 = (1 / (2 * (1 - s))) * s := by
    field_simp [hs]
    ring
  exact halgebra _ hsne

/-- The explicit radius gives the strict average advantage needed later:
if there are at least `exp (γ f)` translations, their midpoint balls beat
the threshold `exp (γ f / 2)` in real dimension `2f`. -/
theorem exponential_radius_gain
    {γ : ℝ} (hγ : 0 < γ) {f : ℕ} (hf : 0 < f)
    {m : ℝ} (hm : Real.exp (γ * f) ≤ m) :
    Real.exp (γ * f / 2) * averagingRadius γ ^ (2 * f) <
      m * (averagingRadius γ - 1 / 2) ^ (2 * f) := by
  let R := averagingRadius γ
  let s := Real.exp (-γ / 8)
  have hR : 0 < R := lt_trans (by norm_num) (averagingRadius_gt_half hγ)
  have hRhalf : 0 ≤ R - 1 / 2 :=
    (sub_pos.mpr (averagingRadius_gt_half hγ)).le
  have hs : 0 < s := Real.exp_pos _
  have hrs : R - 1 / 2 = R * s := averagingRadius_sub_half hγ
  have hspow : s ^ (2 * f) = Real.exp (-γ * f / 4) := by
    calc
      s ^ (2 * f) = Real.exp ((2 * f : ℕ) * (-γ / 8)) := by
        simpa [s] using (Real.exp_nat_mul (-γ / 8) (2 * f)).symm
      _ = Real.exp (-γ * f / 4) := by
        congr 1
        push_cast
        ring
  have hexp : Real.exp (γ * f / 2) < Real.exp (3 * γ * f / 4) := by
    apply Real.exp_lt_exp.mpr
    have hfreal : (0 : ℝ) < f := by exact_mod_cast hf
    nlinarith
  have hstrict :
      Real.exp (γ * f / 2) * R ^ (2 * f) <
        Real.exp (γ * f) * (R - 1 / 2) ^ (2 * f) := by
    rw [hrs, mul_pow, hspow]
    have heq : Real.exp (γ * f) * Real.exp (-γ * f / 4) =
        Real.exp (3 * γ * f / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (γ * f / 2) * R ^ (2 * f) <
          Real.exp (3 * γ * f / 4) * R ^ (2 * f) :=
        mul_lt_mul_of_pos_right hexp (pow_pos hR _)
      _ = Real.exp (γ * f) *
          (R ^ (2 * f) * Real.exp (-γ * f / 4)) := by
        rw [← heq]
        ring
  exact hstrict.trans_le
    (mul_le_mul_of_nonneg_right hm (pow_nonneg hRhalf _))

/-- Integrability of the point count on one fundamental domain. -/
theorem integrable_latticeWindow_card
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : ℝ) :
    Integrable (fun a => ((latticeWindow L a R).card : ℝ))
      (volume.restrict (zLatticeFundamentalDomain L)) := by
  have hbase := integrable_periodizedIndicator_toReal (G := L) volume
    (zLatticeFundamentalDomain L) (closedBall (0 : E) R)
    (zLattice_isAddFundamentalDomain L) measurableSet_closedBall
    (measure_closedBall_lt_top.ne)
  simpa only [periodizedIndicator_closedBall_eq_window_card, ENNReal.toReal_natCast]
    using hbase

/-- The average number of points in a translated lattice window equals the
volume of the window. -/
theorem integral_latticeWindow_card
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : ℝ) :
    ∫ a in zLatticeFundamentalDomain L,
        ((latticeWindow L a R).card : ℝ) ∂volume =
      volume.real (closedBall (0 : E) R) := by
  have hbase := integral_periodizedIndicator_toReal (G := L) volume
    (zLatticeFundamentalDomain L) (closedBall (0 : E) R)
    (zLattice_isAddFundamentalDomain L) measurableSet_closedBall
    (measure_closedBall_lt_top.ne)
  simpa only [periodizedIndicator_closedBall_eq_window_card, ENNReal.toReal_natCast]
    using hbase

/-- Integrability of a finite sum of directed translation counts. -/
theorem integrable_latticeWindow_shiftCount
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : ℝ) (U : Finset L) :
    Integrable (fun a =>
      ∑ u ∈ U, (((latticeWindow L a R).filter
        (fun x => x + (u : E) ∈ latticeWindow L a R)).card : ℝ))
      (volume.restrict (zLatticeFundamentalDomain L)) := by
  apply integrable_finsetSum U
  intro u _hu
  have hoverlap_meas : MeasurableSet (overlapSet R (u : E)) := by
    exact measurableSet_closedBall.inter
      (measurableSet_closedBall.preimage (measurable_id.add measurable_const))
  have hoverlap_finite : volume (overlapSet R (u : E)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    exact measure_closedBall_lt_top
  have hbase := integrable_periodizedIndicator_toReal (G := L) volume
    (zLatticeFundamentalDomain L) (overlapSet R (u : E))
    (zLattice_isAddFundamentalDomain L) hoverlap_meas hoverlap_finite
  simpa only [periodizedIndicator_overlap_eq_filter_card, ENNReal.toReal_natCast]
    using hbase

/-- The average sum of directed translation counts equals the sum of the
corresponding overlap volumes. -/
theorem integral_latticeWindow_shiftCount
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : ℝ) (U : Finset L) :
    ∫ a in zLatticeFundamentalDomain L,
        ∑ u ∈ U, (((latticeWindow L a R).filter
          (fun x => x + (u : E) ∈ latticeWindow L a R)).card : ℝ) ∂volume =
      ∑ u ∈ U, volume.real (overlapSet R (u : E)) := by
  have hoverlap_meas (u : L) : MeasurableSet (overlapSet R (u : E)) := by
    exact measurableSet_closedBall.inter
      (measurableSet_closedBall.preimage (measurable_id.add measurable_const))
  have hoverlap_finite (u : L) : volume (overlapSet R (u : E)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    exact measure_closedBall_lt_top
  have hbase := integral_finset_periodizedIndicator_toReal (G := L) volume
    (zLatticeFundamentalDomain L) U (fun u => overlapSet R (u : E))
    (zLattice_isAddFundamentalDomain L)
    (fun u _hu => hoverlap_meas u) (fun u _hu => hoverlap_finite u)
  simpa only [periodizedIndicator_overlap_eq_filter_card, ENNReal.toReal_natCast]
    using hbase

/-- If the sum of overlap volumes beats `c` times the window volume, one
translated lattice window has positive cardinality and at least the same
strict directed-edge advantage. -/
theorem exists_latticeWindow_with_many_shifts
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (R c : ℝ) (U : Finset L)
    (havg : c * volume.real (closedBall (0 : E) R) <
      ∑ u ∈ U, volume.real (overlapSet R (u : E))) :
    ∃ a : E, 0 < (latticeWindow L a R).card ∧
      c * (latticeWindow L a R).card <
        ∑ u ∈ U, (((latticeWindow L a R).filter
          (fun x => x + (u : E) ∈ latticeWindow L a R)).card : ℝ) := by
  let pointCount : E → ℝ := fun a => (latticeWindow L a R).card
  let edgeCount : E → ℝ := fun a =>
    ∑ u ∈ U, (((latticeWindow L a R).filter
      (fun x => x + (u : E) ∈ latticeWindow L a R)).card : ℝ)
  have hzero : ∀ a, pointCount a = 0 → edgeCount a = 0 := by
    intro a ha
    have hcard : (latticeWindow L a R).card = 0 := by
      change ((latticeWindow L a R).card : ℝ) = 0 at ha
      exact_mod_cast ha
    have hX : latticeWindow L a R = ∅ := Finset.card_eq_zero.mp hcard
    simp [edgeCount, hX]
  have havg' : c * ∫ a, pointCount a
        ∂(volume.restrict (zLatticeFundamentalDomain L)) <
      ∫ a, edgeCount a
        ∂(volume.restrict (zLatticeFundamentalDomain L)) := by
    dsimp [pointCount, edgeCount]
    rw [integral_latticeWindow_card L R,
      integral_latticeWindow_shiftCount L R U]
    exact havg
  obtain ⟨a, hpos, hedge⟩ :=
    Submission.Geometry.exists_pos_and_mul_lt_of_integral_mul_lt_measure
      (volume.restrict (zLatticeFundamentalDomain L)) pointCount edgeCount c
      (integrable_latticeWindow_card L R)
      (integrable_latticeWindow_shiftCount L R U)
      (fun _a => by positivity) hzero havg'
  refine ⟨a, ?_, ?_⟩
  · change (0 : ℝ) < ((latticeWindow L a R).card : ℝ) at hpos
    exact_mod_cast hpos
  · exact hedge

/-- Concrete midpoint-ball criterion for the strict average hypothesis in
`exists_latticeWindow_with_many_shifts`. -/
theorem exists_latticeWindow_with_many_shifts_of_card
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {R c : ℝ} (hR : 1 / 2 < R) (U : Finset L)
    (hU : ∀ u ∈ U, ‖(u : E)‖ ≤ 1)
    (hgain : c * R ^ Module.finrank ℝ E <
      (U.card : ℝ) * (R - 1 / 2) ^ Module.finrank ℝ E) :
    ∃ a : E, 0 < (latticeWindow L a R).card ∧
      c * (latticeWindow L a R).card <
        ∑ u ∈ U, (((latticeWindow L a R).filter
          (fun x => x + (u : E) ∈ latticeWindow L a R)).card : ℝ) := by
  have hunit : 0 < volume.real (ball (0 : E) 1) := by
    exact ENNReal.toReal_pos
      (ne_of_gt (measure_ball_pos volume (0 : E) zero_lt_one))
      measure_ball_lt_top.ne
  have hsum :
      (U.card : ℝ) *
          ((R - 1 / 2) ^ Module.finrank ℝ E *
            volume.real (ball (0 : E) 1)) ≤
        ∑ u ∈ U, volume.real (overlapSet R (u : E)) := by
    calc
      (U.card : ℝ) *
          ((R - 1 / 2) ^ Module.finrank ℝ E *
            volume.real (ball (0 : E) 1)) =
          ∑ u ∈ U,
            ((R - 1 / 2) ^ Module.finrank ℝ E *
              volume.real (ball (0 : E) 1)) := by simp
      _ ≤ ∑ u ∈ U, volume.real (overlapSet R (u : E)) := by
        exact Finset.sum_le_sum fun u hu =>
          volumeReal_overlapSet_lower_bound hR (hU u hu)
  apply exists_latticeWindow_with_many_shifts L R c U
  have hR0 : 0 ≤ R := by linarith
  rw [volume.addHaar_real_closedBall (0 : E) hR0]
  have hstrict := mul_lt_mul_of_pos_right hgain hunit
  calc
    c * (R ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1)) =
        (c * R ^ Module.finrank ℝ E) *
          volume.real (ball (0 : E) 1) := by ring
    _ < ((U.card : ℝ) * (R - 1 / 2) ^ Module.finrank ℝ E) *
        volume.real (ball (0 : E) 1) := hstrict
    _ = (U.card : ℝ) *
        ((R - 1 / 2) ^ Module.finrank ℝ E *
          volume.real (ball (0 : E) 1)) := by ring
    _ ≤ _ := hsum

/-- Complete fixed-level geometric amplifier.  Coordinatewise unit lattice
translations of exponential cardinality produce a nonempty bounded window
with exponentially many packaged directed unit witnesses. -/
theorem exists_window_witnesses
    {γ : ℝ} (hγ : 0 < γ) {f : ℕ} (hf : 0 < f)
    (L : Submodule ℤ (Fin f → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (U : Finset L)
    (hU : ∀ u ∈ U, ∀ i, ‖(u : Fin f → ℂ) i‖ = 1)
    (hcard : Real.exp (γ * f) ≤ U.card) :
    ∃ (X : Finset (Fin f → ℂ)) (E : Finset (X × X)),
      0 < X.card ∧
      (∀ x ∈ X, ‖x‖ ≤ averagingRadius γ) ∧
      (∀ x ∈ X, ∀ y ∈ X, x - y ∈ L) ∧
      Real.exp (γ * f / 2) * X.card < E.card ∧
      ∀ xy ∈ E,
        dist ((xy.1 : Fin f → ℂ) ⟨0, hf⟩)
          ((xy.2 : Fin f → ℂ) ⟨0, hf⟩) = 1 := by
  classical
  have hUnorm : ∀ u ∈ U, ‖(u : Fin f → ℂ)‖ ≤ 1 := by
    intro u hu
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [hU u hu i]
  have hgain := exponential_radius_gain hγ hf hcard
  have hgain' :
      Real.exp (γ * f / 2) *
          averagingRadius γ ^ Module.finrank ℝ (Fin f → ℂ) <
        (U.card : ℝ) *
          (averagingRadius γ - 1 / 2) ^ Module.finrank ℝ (Fin f → ℂ) := by
    simpa [Module.finrank_pi_fintype, mul_comm] using hgain
  obtain ⟨a, hpos, hedge⟩ :=
    exists_latticeWindow_with_many_shifts_of_card (E := Fin f → ℂ) L
      (averagingRadius_gt_half hγ) U hUnorm hgain'
  let X := latticeWindow L a (averagingRadius γ)
  let E := latticeShiftWitnesses L X U
  refine ⟨X, E, hpos, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := mem_latticeWindow L a x (averagingRadius γ) |>.mp hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx'.2
  · intro x hx y hy
    obtain ⟨⟨lx, hlx⟩, _hxball⟩ :=
      mem_latticeWindow L a x (averagingRadius γ) |>.mp hx
    obtain ⟨⟨ly, hly⟩, _hyball⟩ :=
      mem_latticeWindow L a y (averagingRadius γ) |>.mp hy
    rw [← hlx, ← hly]
    simpa [add_sub_add_left_eq_sub] using (lx - ly).property
  · change Real.exp (γ * f / 2) * (X.card : ℝ) <
      ((latticeShiftWitnesses L X U).card : ℝ)
    rw [card_latticeShiftWitnesses]
    simpa [X] using hedge
  · exact latticeShiftWitnesses_firstCoordinate_unit hf L X U
      (fun u hu => hU u hu ⟨0, hf⟩)

end Averaging

end Submission.LatticeWindow
