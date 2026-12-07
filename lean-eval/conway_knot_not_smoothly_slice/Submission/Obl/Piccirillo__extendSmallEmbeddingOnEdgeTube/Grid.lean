import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Handle

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change

abbrev Cell := (Fin 3 → ℤ) × Finset (Fin 3)

namespace Cell

def base (c : Cell) : E := fun i => c.1 i

def carrier (c : Cell) : Set E :=
  {x | ∀ i, c.base i ≤ x i ∧ x i ≤ c.base i + 1 ∧ (i ∈ c.2 → x i = c.base i)}

def middle (c : Cell) : Set E :=
  {x | ∀ i, if i ∈ c.2 then x i = c.base i else x i ∈ Ioo (c.base i) (c.base i+1)}

def dim (c : Cell) : ℕ := 3 - c.2.card
def center (c : Cell) : E := fun i => c.base i + if i ∈ c.2 then 0 else 1/2
def chart (c : Cell) : E ≃ₜ E := (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).trans
  (Homeomorph.addRight c.center)

theorem chart_apply (c : Cell) (u : E) i :
    c.chart u i = (1/2)*u i + (c.base i + if i ∈ c.2 then 0 else 1/2) := rfl

theorem plate_chart (c : Cell) : c.chart ⁻¹' c.carrier = plate c.2 1 := by
  ext u
  change (∀ i, _ ∧ _ ∧ _) ↔ u ∈ plane c.2 ∧ u ∈ closedBall 0 1
  simp only [chart_apply,mem_closedBall_zero_iff,pi_norm_le_iff_of_nonempty,Real.norm_eq_abs,abs_le]
  constructor
  · intro H
    constructor
    · intro i hi
      simpa [hi] using (H i).2.2 hi
    · intro i
      by_cases h : i ∈ c.2
      · have hh := (H i).2.2 h
        simp [h] at hh
        constructor <;> linarith
      · have hh := H i
        simp [h] at hh
        constructor <;> linarith [hh.1,hh.2]
  · rintro ⟨hp,hn⟩ i
    by_cases h : i ∈ c.2
    · simp [h,hp i h]
    · simp [h]
      constructor <;> linarith [(hn i).1,(hn i).2]

theorem middle_chart (c : Cell) : c.chart ⁻¹' c.middle = plateOpen c.2 := by
  ext u
  change (∀ i, ite _ _ _) ↔ u ∈ plane c.2 ∧ u ∈ ball 0 1
  simp only [chart_apply,mem_ball_zero_iff,pi_norm_lt_iff (by norm_num : (0:ℝ)<1),Real.norm_eq_abs,abs_lt]
  constructor
  · intro H
    constructor
    · intro i hi; simpa [hi] using H i
    · intro i
      by_cases h : i ∈ c.2
      · have hh := H i; simp [h] at hh; constructor <;> linarith
      · have hh := H i; simp [h,mem_Ioo] at hh; constructor <;> linarith [hh.1,hh.2]
  · rintro ⟨hp,hn⟩ i
    by_cases h : i ∈ c.2
    · simp [h,hp i h]
    · simp [h,mem_Ioo]; constructor <;> linarith [(hn i).1,(hn i).2]

theorem compact_carrier (c : Cell) : IsCompact c.carrier := by
  rw [← c.chart.image_preimage c.carrier,c.plate_chart]
  exact (compact_plate _ _).image c.chart.continuous

theorem le_three (c : Cell) : c.2.card ≤ 3 := Finset.card_le_univ _

theorem unique_cell {b c : Cell} {x : E} (h : x ∈ c.middle) (k : x ∈ b.carrier)
    (d : b.dim ≤ c.dim) : b = c := by
  have interior_coord {i} (hi : i ∉ c.2) : b.1 i = c.1 i ∧ i ∉ b.2 := by
    have hh := h i
    simp only [hi,ite_false,mem_Ioo,base] at hh
    obtain ⟨bl,br,bf⟩ := k i
    dsimp [base] at bl br bf
    have h₁ : (b.1 i : ℝ) < (c.1 i : ℝ) + 1 := bl.trans_lt hh.2
    have h₂ : (c.1 i : ℝ) < (b.1 i : ℝ) + 1 := hh.1.trans_le br
    have i₁ : b.1 i < c.1 i + 1 := by exact_mod_cast h₁
    have i₂ : c.1 i < b.1 i + 1 := by exact_mod_cast h₂
    have eq : b.1 i = c.1 i := by omega
    exact ⟨eq,fun hb => hh.1.ne' ((bf hb).trans (by rw [eq]))⟩
  have hs : b.2 ⊆ c.2 := fun i hb => by_contra fun hi => (interior_coord hi).2 hb
  have eq : b.2 = c.2 := Finset.eq_of_subset_of_card_le hs (by
    have := b.le_three; have := c.le_three; unfold dim at d; omega)
  exact Prod.ext (funext fun i => by
    by_cases hi : i ∈ c.2
    · have hc := h i
      simp only [hi,ite_true,base] at hc
      have hb := (k i).2.2 (eq ▸ hi)
      dsimp [base] at hb
      exact_mod_cast (hb.symm.trans hc)
    · exact (interior_coord hi).1) eq

theorem on_face {c : Cell} {x : E} (hx : x ∈ c.carrier) (hn : x ∉ c.middle) :
    ∃ b : Cell, b.dim < c.dim ∧ x ∈ b.carrier ∧ b.carrier ⊆ c.carrier := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hi' : i ∉ c.2 := fun h => hi (by simpa [h] using (hx i).2.2 h)
  simp only [hi',ite_false,mem_Ioo,not_and_or,not_lt] at hi
  have endpt : x i = c.base i ∨ x i = c.base i+1 :=
    hi.imp (fun hh => hh.antisymm (hx i).1) (fun hh => (hx i).2.1.antisymm hh)
  let m : ℤ := if x i = c.base i then c.1 i else c.1 i+1
  have hm : (m:ℝ) = x i := by rcases endpt with he|he <;> simp [m,he,base]
  let b : Cell := (Function.update c.1 i m,insert i c.2)
  have eq₁ : b.base i = x i := by simpa [b,base] using hm
  have eq₂ {j} (hj : j ≠ i) : b.base j = c.base j := by simp [b,base,hj]
  refine ⟨b,?_,?_,?_⟩
  · have hb := b.le_three
    change (insert i c.2).card ≤ 3 at hb
    simp [hi'] at hb
    simp [b,dim,hi']; omega
  · intro j
    by_cases h : j = i
    · subst j; simp [eq₁]
    · simpa [eq₂ h,b,h] using hx j
  · intro y hy j
    by_cases h : j = i
    · subst j
      have e := (hy i).2.2 (Finset.mem_insert_self ..)
      rw [eq₁] at e
      rw [e]
      exact hx i
    · simpa [eq₂ h,b,h] using hy j

/-- A bounded region contains only finitely many whole unit lattice cells. -/
theorem finite_inside {V : Set E} (hb : Bornology.IsBounded V) : {c : Cell | c.carrier ⊆ V}.Finite := by
  obtain ⟨r,hr,H⟩ := hb.subset_closedBall_lt 0 (0:E)
  obtain ⟨N,hN⟩ := exists_int_gt r
  let Z := Set.Icc (fun _ : Fin 3 => -N) (fun _ => N)
  apply ((Set.finite_Icc _ _ : Z.Finite).prod (Set.finite_univ (α := Finset (Fin 3)))).subset
  intro c hc
  refine ⟨?_,mem_univ _⟩
  have hn := mem_closedBall_zero_iff.mp (H (hc (show base c ∈ carrier c from
    fun i => ⟨le_rfl,by linarith,fun _ => rfl⟩)))
  have h (i : Fin 3) : |(c.1 i : ℝ)| ≤ r := (norm_le_pi_norm (base c) i).trans hn
  constructor <;> intro i
  · have hh : -(N:ℝ) ≤ c.1 i := by linarith [(abs_le.mp (h i)).1]
    exact_mod_cast hh
  · have hh : (c.1 i : ℝ) ≤ N := by linarith [(abs_le.mp (h i)).2]
    exact_mod_cast hh

end Cell
end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
