import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Submission.Overlap
import Submission.PrimeReciprocal

open Set

open scoped BigOperators

attribute [local irreducible] npowRec

namespace Submission.GCDGraph

noncomputable section

def exceptionalPrimeThreshold : ℝ := 18

def mediumPrimeBound : ℝ := 12

structure WeightedGraph where
  weight : ℕ → ℝ
  weight_nonneg : ∀ n, 0 ≤ weight n
  left : Finset ℕ
  right : Finset ℕ
  edges : Finset (ℕ × ℕ)
  edge_fst_mem : ∀ e ∈ edges, e.1 ∈ left
  edge_snd_mem : ∀ e ∈ edges, e.2 ∈ right

namespace WeightedGraph

@[ext] lemma ext {G H : WeightedGraph}
    (hweight : G.weight = H.weight) (hleft : G.left = H.left)
    (hright : G.right = H.right) (hedges : G.edges = H.edges) : G = H := by
  cases G
  cases H
  simp_all

def leftMass (G : WeightedGraph) : ℝ := ∑ v ∈ G.left, G.weight v

def rightMass (G : WeightedGraph) : ℝ := ∑ w ∈ G.right, G.weight w

def edgeMass (G : WeightedGraph) : ℝ :=
  ∑ e ∈ G.edges, G.weight e.1 * G.weight e.2

def density (G : WeightedGraph) : ℝ := G.edgeMass / (G.leftMass * G.rightMass)

def leftDegreeMass (G : WeightedGraph) (v : ℕ) : ℝ :=
  ∑ w ∈ G.right.filter fun w => (v, w) ∈ G.edges, G.weight w

def rightDegreeMass (G : WeightedGraph) (w : ℕ) : ℝ :=
  ∑ v ∈ G.left.filter fun v => (v, w) ∈ G.edges, G.weight v

def lowLeftVertices (G : WeightedGraph) (κ : ℝ) : Finset ℕ :=
  G.left.filter fun v => G.leftDegreeMass v < κ * G.rightMass

def highLeftVertices (G : WeightedGraph) (κ : ℝ) : Finset ℕ :=
  G.left.filter fun v => κ * G.rightMass ≤ G.leftDegreeMass v

def lowRightVertices (G : WeightedGraph) (κ : ℝ) : Finset ℕ :=
  G.right.filter fun w => G.rightDegreeMass w < κ * G.leftMass

def highRightVertices (G : WeightedGraph) (κ : ℝ) : Finset ℕ :=
  G.right.filter fun w => κ * G.leftMass ≤ G.rightDegreeMass w

def induced (G : WeightedGraph) (V W : Finset ℕ) : WeightedGraph where
  weight := G.weight
  weight_nonneg := G.weight_nonneg
  left := G.left ∩ V
  right := G.right ∩ W
  edges := G.edges.filter fun e => e.1 ∈ V ∧ e.2 ∈ W
  edge_fst_mem := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Finset.mem_inter.mpr ⟨G.edge_fst_mem e he'.1, he'.2.1⟩
  edge_snd_mem := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Finset.mem_inter.mpr ⟨G.edge_snd_mem e he'.1, he'.2.2⟩

def restrictEdges (G : WeightedGraph) (E : Finset (ℕ × ℕ)) : WeightedGraph where
  weight := G.weight
  weight_nonneg := G.weight_nonneg
  left := G.left
  right := G.right
  edges := G.edges ∩ E
  edge_fst_mem := by
    intro e he
    exact G.edge_fst_mem e (Finset.mem_inter.mp he).1
  edge_snd_mem := by
    intro e he
    exact G.edge_snd_mem e (Finset.mem_inter.mp he).1

@[simp] lemma restrictEdges_weight (G : WeightedGraph) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).weight = G.weight := rfl

@[simp] lemma restrictEdges_left (G : WeightedGraph) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).left = G.left := rfl

@[simp] lemma restrictEdges_right (G : WeightedGraph) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).right = G.right := rfl

@[simp] lemma restrictEdges_edges (G : WeightedGraph) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).edges = G.edges ∩ E := rfl

@[simp] lemma restrictEdges_leftMass (G : WeightedGraph) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).leftMass = G.leftMass := rfl

@[simp] lemma restrictEdges_rightMass (G : WeightedGraph) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).rightMass = G.rightMass := rfl

@[simp] lemma induced_self (G : WeightedGraph) : G.induced G.left G.right = G := by
  apply ext
  · rfl
  · exact Finset.inter_self _
  · exact Finset.inter_self _
  · apply Finset.filter_eq_self.mpr
    intro e he
    exact ⟨G.edge_fst_mem e he, G.edge_snd_mem e he⟩

lemma leftMass_nonneg (G : WeightedGraph) : 0 ≤ G.leftMass := by
  exact Finset.sum_nonneg fun v _ => G.weight_nonneg v

lemma rightMass_nonneg (G : WeightedGraph) : 0 ≤ G.rightMass := by
  exact Finset.sum_nonneg fun w _ => G.weight_nonneg w

lemma edgeMass_nonneg (G : WeightedGraph) : 0 ≤ G.edgeMass := by
  exact Finset.sum_nonneg fun e _ => mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)

lemma density_nonneg (G : WeightedGraph) : 0 ≤ G.density := by
  exact div_nonneg G.edgeMass_nonneg (mul_nonneg G.leftMass_nonneg G.rightMass_nonneg)

lemma leftDegreeMass_nonneg (G : WeightedGraph) (v : ℕ) : 0 ≤ G.leftDegreeMass v := by
  exact Finset.sum_nonneg fun w _ => G.weight_nonneg w

lemma rightDegreeMass_nonneg (G : WeightedGraph) (w : ℕ) : 0 ≤ G.rightDegreeMass w := by
  exact Finset.sum_nonneg fun v _ => G.weight_nonneg v

lemma sum_weight_lowLeft_le_leftMass (G : WeightedGraph) (κ : ℝ) :
    ∑ v ∈ G.lowLeftVertices κ, G.weight v ≤ G.leftMass := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    exact (Finset.mem_filter.mp hv).1
  · intro v hv hnot
    exact G.weight_nonneg v

lemma lowLeft_edgeMass_le (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∑ v ∈ G.lowLeftVertices κ, G.weight v * G.leftDegreeMass v ≤
      κ * G.leftMass * G.rightMass := by
  have hκR : 0 ≤ κ * G.rightMass := mul_nonneg hκ G.rightMass_nonneg
  calc
    ∑ v ∈ G.lowLeftVertices κ, G.weight v * G.leftDegreeMass v ≤
        ∑ v ∈ G.lowLeftVertices κ, G.weight v * (κ * G.rightMass) := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2.le (G.weight_nonneg v)
    _ = (∑ v ∈ G.lowLeftVertices κ, G.weight v) * (κ * G.rightMass) := by
      rw [Finset.sum_mul]
    _ ≤ G.leftMass * (κ * G.rightMass) :=
      mul_le_mul_of_nonneg_right (sum_weight_lowLeft_le_leftMass G κ) hκR
    _ = κ * G.leftMass * G.rightMass := by ring

lemma sum_weight_lowRight_le_rightMass (G : WeightedGraph) (κ : ℝ) :
    ∑ w ∈ G.lowRightVertices κ, G.weight w ≤ G.rightMass := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact (Finset.mem_filter.mp hw).1
  · intro w hw hnot
    exact G.weight_nonneg w

lemma lowRight_edgeMass_le (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∑ w ∈ G.lowRightVertices κ, G.weight w * G.rightDegreeMass w ≤
      κ * G.rightMass * G.leftMass := by
  have hκL : 0 ≤ κ * G.leftMass := mul_nonneg hκ G.leftMass_nonneg
  calc
    ∑ w ∈ G.lowRightVertices κ, G.weight w * G.rightDegreeMass w ≤
        ∑ w ∈ G.lowRightVertices κ, G.weight w * (κ * G.leftMass) := by
      apply Finset.sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2.le (G.weight_nonneg w)
    _ = (∑ w ∈ G.lowRightVertices κ, G.weight w) * (κ * G.leftMass) := by
      rw [Finset.sum_mul]
    _ ≤ G.rightMass * (κ * G.leftMass) :=
      mul_le_mul_of_nonneg_right (sum_weight_lowRight_le_rightMass G κ) hκL
    _ = κ * G.rightMass * G.leftMass := by ring

lemma edgeMass_eq_sum_leftDegreeMass (G : WeightedGraph) :
    G.edgeMass = ∑ v ∈ G.left, G.weight v * G.leftDegreeMass v := by
  classical
  have hedge_subset : G.edges ⊆ G.left ×ˢ G.right := by
    intro e he
    exact Finset.mem_product.mpr ⟨G.edge_fst_mem e he, G.edge_snd_mem e he⟩
  calc
    G.edgeMass = ∑ e ∈ G.edges, G.weight e.1 * G.weight e.2 := rfl
    _ = ∑ e ∈ G.left ×ˢ G.right,
        if e ∈ G.edges then G.weight e.1 * G.weight e.2 else 0 := by
      apply Finset.sum_subset_zero_on_sdiff hedge_subset
      · intro e he
        simp only [Finset.mem_sdiff] at he
        simp [he.2]
      · intro e he
        simp [he]
    _ = ∑ v ∈ G.left, ∑ w ∈ G.right,
        if (v, w) ∈ G.edges then G.weight v * G.weight w else 0 := by
      rw [Finset.sum_product]
    _ = ∑ v ∈ G.left, G.weight v * G.leftDegreeMass v := by
      apply Finset.sum_congr rfl
      intro v hv
      simp only [leftDegreeMass, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hedge : (v, w) ∈ G.edges <;> simp [hedge]

lemma edgeMass_eq_sum_rightDegreeMass (G : WeightedGraph) :
    G.edgeMass = ∑ w ∈ G.right, G.weight w * G.rightDegreeMass w := by
  classical
  have hedge_subset : G.edges ⊆ G.left ×ˢ G.right := by
    intro e he
    exact Finset.mem_product.mpr ⟨G.edge_fst_mem e he, G.edge_snd_mem e he⟩
  calc
    G.edgeMass = ∑ e ∈ G.edges, G.weight e.1 * G.weight e.2 := rfl
    _ = ∑ e ∈ G.left ×ˢ G.right,
        if e ∈ G.edges then G.weight e.1 * G.weight e.2 else 0 := by
      apply Finset.sum_subset_zero_on_sdiff hedge_subset
      · intro e he
        simp only [Finset.mem_sdiff] at he
        simp [he.2]
      · intro e he
        simp [he]
    _ = ∑ v ∈ G.left, ∑ w ∈ G.right,
        if (v, w) ∈ G.edges then G.weight v * G.weight w else 0 := by
      rw [Finset.sum_product]
    _ = ∑ w ∈ G.right, ∑ v ∈ G.left,
        if (v, w) ∈ G.edges then G.weight v * G.weight w else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ w ∈ G.right, G.weight w * G.rightDegreeMass w := by
      apply Finset.sum_congr rfl
      intro w hw
      simp only [rightDegreeMass, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hedge : (v, w) ∈ G.edges <;> simp [hedge, mul_comm]

lemma induced_left_edgeMass_eq (G : WeightedGraph) (V : Finset ℕ) :
    (G.induced V G.right).edgeMass =
      ∑ v ∈ G.left ∩ V, G.weight v * G.leftDegreeMass v := by
  rw [edgeMass_eq_sum_leftDegreeMass]
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  simp only [leftDegreeMass, induced]
  apply Finset.sum_congr
  · ext w
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hw, _⟩, hedge, _, _⟩
      exact ⟨hw, hedge⟩
    · rintro ⟨hw, hedge⟩
      exact ⟨⟨hw, hw⟩, hedge, (Finset.mem_inter.mp hv).2, hw⟩
  · intro w hw
    rfl

lemma induced_right_edgeMass_eq (G : WeightedGraph) (W : Finset ℕ) :
    (G.induced G.left W).edgeMass =
      ∑ w ∈ G.right ∩ W, G.weight w * G.rightDegreeMass w := by
  rw [edgeMass_eq_sum_rightDegreeMass]
  apply Finset.sum_congr rfl
  intro w hw
  congr 1
  simp only [rightDegreeMass, induced]
  apply Finset.sum_congr
  · ext v
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hv, _⟩, hedge, _, _⟩
      exact ⟨hv, hedge⟩
    · rintro ⟨hv, hedge⟩
      exact ⟨⟨hv, hv⟩, hedge, hv, (Finset.mem_inter.mp hw).2⟩
  · intro v hv
    rfl

lemma lowLeft_add_highLeft_edgeMass (G : WeightedGraph) (κ : ℝ) :
    (∑ v ∈ G.lowLeftVertices κ, G.weight v * G.leftDegreeMass v) +
      ∑ v ∈ G.highLeftVertices κ, G.weight v * G.leftDegreeMass v = G.edgeMass := by
  rw [edgeMass_eq_sum_leftDegreeMass]
  simpa only [lowLeftVertices, highLeftVertices, not_lt] using
    Finset.sum_filter_add_sum_filter_not G.left
      (fun v => G.leftDegreeMass v < κ * G.rightMass)
      (fun v => G.weight v * G.leftDegreeMass v)

lemma highLeft_edgeMass_ge (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    G.edgeMass - κ * G.leftMass * G.rightMass ≤
      ∑ v ∈ G.highLeftVertices κ, G.weight v * G.leftDegreeMass v := by
  have hpartition := lowLeft_add_highLeft_edgeMass G κ
  have hlow := lowLeft_edgeMass_le G hκ
  linarith

lemma induced_lowLeft_edgeMass_le (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    (G.induced (G.lowLeftVertices κ) G.right).edgeMass ≤
      κ * G.leftMass * G.rightMass := by
  have hsubset : G.lowLeftVertices κ ⊆ G.left :=
    fun v hv => (Finset.mem_filter.mp hv).1
  rw [induced_left_edgeMass_eq, Finset.inter_eq_right.mpr hsubset]
  exact G.lowLeft_edgeMass_le hκ

lemma induced_lowRight_edgeMass_le (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    (G.induced G.left (G.lowRightVertices κ)).edgeMass ≤
      κ * G.leftMass * G.rightMass := by
  have hsubset : G.lowRightVertices κ ⊆ G.right :=
    fun w hw => (Finset.mem_filter.mp hw).1
  rw [induced_right_edgeMass_eq, Finset.inter_eq_right.mpr hsubset]
  calc
    _ ≤ κ * G.rightMass * G.leftMass := G.lowRight_edgeMass_le hκ
    _ = κ * G.leftMass * G.rightMass := by ring

lemma highHigh_edgeMass_ge (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    G.edgeMass - 2 * κ * G.leftMass * G.rightMass ≤
      (G.induced (G.highLeftVertices κ) (G.highRightVertices κ)).edgeMass := by
  let H := G.induced (G.highLeftVertices κ) (G.highRightVertices κ)
  let L := G.induced (G.lowLeftVertices κ) G.right
  let R := G.induced G.left (G.lowRightVertices κ)
  have hcover : G.edges = (H.edges ∪ L.edges) ∪ R.edges := by
    ext e
    constructor
    · intro he
      by_cases hleft : κ * G.rightMass ≤ G.leftDegreeMass e.1
      · by_cases hright : κ * G.leftMass ≤ G.rightDegreeMass e.2
        · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
          change e ∈ G.edges.filter fun e =>
            e.1 ∈ G.highLeftVertices κ ∧ e.2 ∈ G.highRightVertices κ
          exact Finset.mem_filter.mpr ⟨he,
            Finset.mem_filter.mpr ⟨G.edge_fst_mem e he, hleft⟩,
            Finset.mem_filter.mpr ⟨G.edge_snd_mem e he, hright⟩⟩
        · refine Finset.mem_union.mpr (Or.inr ?_)
          change e ∈ G.edges.filter fun e =>
            e.1 ∈ G.left ∧ e.2 ∈ G.lowRightVertices κ
          exact Finset.mem_filter.mpr ⟨he, G.edge_fst_mem e he,
            Finset.mem_filter.mpr ⟨G.edge_snd_mem e he, lt_of_not_ge hright⟩⟩
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
        change e ∈ G.edges.filter fun e =>
          e.1 ∈ G.lowLeftVertices κ ∧ e.2 ∈ G.right
        exact Finset.mem_filter.mpr ⟨he,
          Finset.mem_filter.mpr ⟨G.edge_fst_mem e he, lt_of_not_ge hleft⟩,
          G.edge_snd_mem e he⟩
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · exact (Finset.mem_filter.mp he).1
        · exact (Finset.mem_filter.mp he).1
      · exact (Finset.mem_filter.mp he).1
  have hHL := Finset.sum_union_inter (s₁ := H.edges) (s₂ := L.edges)
      (f := fun e => G.weight e.1 * G.weight e.2)
  have hHLR := Finset.sum_union_inter (s₁ := H.edges ∪ L.edges) (s₂ := R.edges)
      (f := fun e => G.weight e.1 * G.weight e.2)
  have hnonnegHL : 0 ≤ ∑ e ∈ H.edges ∩ L.edges, G.weight e.1 * G.weight e.2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)
  have hnonnegHLR : 0 ≤ ∑ e ∈ (H.edges ∪ L.edges) ∩ R.edges,
      G.weight e.1 * G.weight e.2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)
  have hsum : G.edgeMass ≤ H.edgeMass + L.edgeMass + R.edgeMass := by
    change (∑ e ∈ G.edges, G.weight e.1 * G.weight e.2) ≤
      (∑ e ∈ H.edges, G.weight e.1 * G.weight e.2) +
      (∑ e ∈ L.edges, G.weight e.1 * G.weight e.2) +
      ∑ e ∈ R.edges, G.weight e.1 * G.weight e.2
    rw [hcover]
    linarith
  have hL : L.edgeMass ≤ κ * G.leftMass * G.rightMass := by
    exact induced_lowLeft_edgeMass_le G hκ
  have hR : R.edgeMass ≤ κ * G.leftMass * G.rightMass := by
    exact induced_lowRight_edgeMass_le G hκ
  change G.edgeMass - 2 * κ * G.leftMass * G.rightMass ≤ H.edgeMass
  linarith

lemma induced_erase_left_edgeMass_eq (G : WeightedGraph) {V W : Finset ℕ}
    (hV : V ⊆ G.left) (hW : W ⊆ G.right) {v : ℕ} (hv : v ∈ V) :
    (G.induced (V.erase v) W).edgeMass =
      (G.induced V W).edgeMass -
        G.weight v * (G.induced V W).leftDegreeMass v := by
  let H := G.induced V W
  have hvH : v ∈ H.left := Finset.mem_inter.mpr ⟨hV hv, hv⟩
  have hnested : (G.induced (V.erase v) W).edgeMass =
      (H.induced (H.left.erase v) H.right).edgeMass := by
    apply Finset.sum_congr
    · ext e
      simp only [H, induced, Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
      aesop
    · intro e he
      rfl
  rw [hnested, induced_left_edgeMass_eq,
    Finset.inter_eq_right.mpr (Finset.erase_subset v H.left),
    edgeMass_eq_sum_leftDegreeMass]
  have hsum := Finset.sum_erase_add H.left
    (fun x => H.weight x * H.leftDegreeMass x) hvH
  rw [show G.weight v = H.weight v from rfl]
  linarith

lemma induced_erase_left_leftMass_eq (G : WeightedGraph) {V W : Finset ℕ}
    (hV : V ⊆ G.left) {v : ℕ} (hv : v ∈ V) :
    (G.induced (V.erase v) W).leftMass =
      (G.induced V W).leftMass - G.weight v := by
  change (∑ x ∈ G.left ∩ V.erase v, G.weight x) =
    (∑ x ∈ G.left ∩ V, G.weight x) - G.weight v
  rw [Finset.inter_eq_right.mpr (Finset.erase_subset v V |>.trans hV),
    Finset.inter_eq_right.mpr hV]
  have hsum := Finset.sum_erase_add V G.weight hv
  linarith

lemma induced_erase_right_edgeMass_eq (G : WeightedGraph) {V W : Finset ℕ}
    (hV : V ⊆ G.left) (hW : W ⊆ G.right) {w : ℕ} (hw : w ∈ W) :
    (G.induced V (W.erase w)).edgeMass =
      (G.induced V W).edgeMass -
        G.weight w * (G.induced V W).rightDegreeMass w := by
  let H := G.induced V W
  have hwH : w ∈ H.right := Finset.mem_inter.mpr ⟨hW hw, hw⟩
  have hnested : (G.induced V (W.erase w)).edgeMass =
      (H.induced H.left (H.right.erase w)).edgeMass := by
    apply Finset.sum_congr
    · ext e
      simp only [H, induced, Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
      aesop
    · intro e he
      rfl
  rw [hnested, induced_right_edgeMass_eq,
    Finset.inter_eq_right.mpr (Finset.erase_subset w H.right),
    edgeMass_eq_sum_rightDegreeMass]
  have hsum := Finset.sum_erase_add H.right
    (fun x => H.weight x * H.rightDegreeMass x) hwH
  rw [show G.weight w = H.weight w from rfl]
  linarith

lemma induced_erase_right_rightMass_eq (G : WeightedGraph) {V W : Finset ℕ}
    (hW : W ⊆ G.right) {w : ℕ} (hw : w ∈ W) :
    (G.induced V (W.erase w)).rightMass =
      (G.induced V W).rightMass - G.weight w := by
  change (∑ x ∈ G.right ∩ W.erase w, G.weight x) =
    (∑ x ∈ G.right ∩ W, G.weight x) - G.weight w
  rw [Finset.inter_eq_right.mpr (Finset.erase_subset w W |>.trans hW),
    Finset.inter_eq_right.mpr hW]
  have hsum := Finset.sum_erase_add W G.weight hw
  linarith

def pruningPotential (G : WeightedGraph) (κ : ℝ) (V W : Finset ℕ) : ℝ :=
  let H := G.induced V W
  H.edgeMass + κ * G.rightMass * (G.leftMass - H.leftMass) +
    κ * G.leftMass * (G.rightMass - H.rightMass)

lemma pruningPotential_self (G : WeightedGraph) (κ : ℝ) :
    G.pruningPotential κ G.left G.right = G.edgeMass := by
  have hedge := induced_left_edgeMass_eq G G.left
  rw [Finset.inter_self, ← edgeMass_eq_sum_leftDegreeMass] at hedge
  simp only [pruningPotential]
  rw [hedge]
  simp [leftMass, rightMass, induced]

lemma exists_induced_prunedCore (G : WeightedGraph) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ V W : Finset ℕ,
      V ⊆ G.left ∧ W ⊆ G.right ∧
      G.edgeMass - 2 * κ * G.leftMass * G.rightMass ≤ (G.induced V W).edgeMass ∧
      (∀ v ∈ (G.induced V W).left, 0 < G.weight v →
        κ * G.rightMass ≤ (G.induced V W).leftDegreeMass v) ∧
      ∀ w ∈ (G.induced V W).right, 0 < G.weight w →
        κ * G.leftMass ≤ (G.induced V W).rightDegreeMass w := by
  let states := G.left.powerset ×ˢ G.right.powerset
  have hstates : states.Nonempty :=
    Finset.nonempty_product.mpr ⟨G.left.powerset_nonempty, G.right.powerset_nonempty⟩
  obtain ⟨state, hstate, hmax⟩ := states.exists_max_image
    (fun state => G.pruningPotential κ state.1 state.2) hstates
  have hV : state.1 ⊆ G.left := Finset.mem_powerset.mp (Finset.mem_product.mp hstate).1
  have hW : state.2 ⊆ G.right := Finset.mem_powerset.mp (Finset.mem_product.mp hstate).2
  let H := G.induced state.1 state.2
  refine ⟨state.1, state.2, hV, hW, ?_, ?_, ?_⟩
  · have hself_mem : (G.left, G.right) ∈ states :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun _ h => h,
        Finset.mem_powerset.mpr fun _ h => h⟩
    have hpotential := hmax (G.left, G.right) hself_mem
    rw [pruningPotential_self] at hpotential
    have hleftCoeff : 0 ≤ κ * G.rightMass := mul_nonneg hκ G.rightMass_nonneg
    have hrightCoeff : 0 ≤ κ * G.leftMass := mul_nonneg hκ G.leftMass_nonneg
    have hleftPenalty :
        κ * G.rightMass * (G.leftMass - H.leftMass) ≤
          κ * G.rightMass * G.leftMass :=
      mul_le_mul_of_nonneg_left (sub_le_self _ H.leftMass_nonneg) hleftCoeff
    have hrightPenalty :
        κ * G.leftMass * (G.rightMass - H.rightMass) ≤
          κ * G.leftMass * G.rightMass :=
      mul_le_mul_of_nonneg_left (sub_le_self _ H.rightMass_nonneg) hrightCoeff
    change G.edgeMass - 2 * κ * G.leftMass * G.rightMass ≤ H.edgeMass
    simp only [pruningPotential] at hpotential
    dsimp only [H] at hpotential hleftPenalty hrightPenalty ⊢
    nlinarith
  · intro v hv hweight
    by_contra hdegree
    have hvV : v ∈ state.1 := (Finset.mem_inter.mp hv).2
    have herase_mem : (state.1.erase v, state.2) ∈ states :=
      Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v state.1).trans hV),
          Finset.mem_powerset.mpr hW⟩
    have hremove := hmax (state.1.erase v, state.2) herase_mem
    have hedge := induced_erase_left_edgeMass_eq G hV hW hvV
    have hleft := induced_erase_left_leftMass_eq G (W := state.2) hV hvV
    have hright : (G.induced (state.1.erase v) state.2).rightMass = H.rightMass := rfl
    have hdegree' := lt_of_not_ge hdegree
    simp only [pruningPotential] at hremove
    dsimp only [H] at hedge hleft hright hremove hv hdegree' ⊢
    rw [hedge, hleft, hright] at hremove
    nlinarith
  · intro w hw hweight
    by_contra hdegree
    have hwW : w ∈ state.2 := (Finset.mem_inter.mp hw).2
    have herase_mem : (state.1, state.2.erase w) ∈ states :=
      Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hV,
          Finset.mem_powerset.mpr ((Finset.erase_subset w state.2).trans hW)⟩
    have hremove := hmax (state.1, state.2.erase w) herase_mem
    have hedge := induced_erase_right_edgeMass_eq G hV hW hwW
    have hright := induced_erase_right_rightMass_eq G (V := state.1) hW hwW
    have hleft : (G.induced state.1 (state.2.erase w)).leftMass = H.leftMass := rfl
    have hdegree' := lt_of_not_ge hdegree
    simp only [pruningPotential] at hremove
    dsimp only [H] at hedge hleft hright hremove hw hdegree' ⊢
    rw [hedge, hleft, hright] at hremove
    nlinarith

lemma leftDegreeMass_le_rightMass (G : WeightedGraph) (v : ℕ) :
    G.leftDegreeMass v ≤ G.rightMass := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro w hw hnot
    exact G.weight_nonneg w

lemma rightDegreeMass_le_leftMass (G : WeightedGraph) (w : ℕ) :
    G.rightDegreeMass w ≤ G.leftMass := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro v hv hnot
    exact G.weight_nonneg v

lemma edgeMass_le_leftMass_mul_rightMass (G : WeightedGraph) :
    G.edgeMass ≤ G.leftMass * G.rightMass := by
  rw [edgeMass_eq_sum_leftDegreeMass]
  calc
    (∑ v ∈ G.left, G.weight v * G.leftDegreeMass v) ≤
        ∑ v ∈ G.left, G.weight v * G.rightMass := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (G.leftDegreeMass_le_rightMass v) (G.weight_nonneg v)
    _ = G.leftMass * G.rightMass := by
      rw [leftMass, Finset.sum_mul]

lemma density_le_one_of_edgeMass_pos (G : WeightedGraph) (hedge : 0 < G.edgeMass) :
    G.density ≤ 1 := by
  have hproduct : 0 < G.leftMass * G.rightMass :=
    lt_of_lt_of_le hedge G.edgeMass_le_leftMass_mul_rightMass
  rw [density]
  exact (div_le_one₀ hproduct).2 G.edgeMass_le_leftMass_mul_rightMass

lemma induced_leftMass_le (G : WeightedGraph) (V W : Finset ℕ) :
    (G.induced V W).leftMass ≤ G.leftMass := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.inter_subset_left
  · intro v hv hnot
    exact G.weight_nonneg v

lemma induced_rightMass_le (G : WeightedGraph) (V W : Finset ℕ) :
    (G.induced V W).rightMass ≤ G.rightMass := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.inter_subset_left
  · intro w hw hnot
    exact G.weight_nonneg w

lemma density_mul_masses (G : WeightedGraph) (hproduct : G.leftMass * G.rightMass ≠ 0) :
    G.density * G.leftMass * G.rightMass = G.edgeMass := by
  rw [density]
  calc
    G.edgeMass / (G.leftMass * G.rightMass) * G.leftMass * G.rightMass =
        G.edgeMass / (G.leftMass * G.rightMass) * (G.leftMass * G.rightMass) := by ring
    _ = G.edgeMass := div_mul_cancel₀ _ hproduct

lemma exists_dense_induced_prunedCore (G : WeightedGraph) (hedge : 0 < G.edgeMass) :
    ∃ V W : Finset ℕ,
      V ⊆ G.left ∧ W ⊆ G.right ∧
      G.edgeMass / 2 ≤ (G.induced V W).edgeMass ∧
      G.density / 4 * G.leftMass ≤ (G.induced V W).leftMass ∧
      G.density / 4 * G.rightMass ≤ (G.induced V W).rightMass ∧
      G.density / 2 ≤ (G.induced V W).density ∧
      (∀ v ∈ (G.induced V W).left, 0 < G.weight v →
        G.density / 4 * G.rightMass ≤ (G.induced V W).leftDegreeMass v) ∧
      ∀ w ∈ (G.induced V W).right, 0 < G.weight w →
        G.density / 4 * G.leftMass ≤ (G.induced V W).rightDegreeMass w := by
  have hproduct : 0 < G.leftMass * G.rightMass :=
    lt_of_lt_of_le hedge G.edgeMass_le_leftMass_mul_rightMass
  obtain ⟨V, W, hV, hW, hretain, hleftDegree, hrightDegree⟩ :=
    G.exists_induced_prunedCore (κ := G.density / 4) (div_nonneg G.density_nonneg (by norm_num))
  let H := G.induced V W
  have hdensity_mul : G.density * G.leftMass * G.rightMass = G.edgeMass :=
    G.density_mul_masses hproduct.ne'
  have hedgeHalf : G.edgeMass / 2 ≤ H.edgeMass := by
    change G.edgeMass - 2 * (G.density / 4) * G.leftMass * G.rightMass ≤ H.edgeMass at hretain
    nlinarith
  have hHedge : 0 < H.edgeMass := lt_of_lt_of_le (half_pos hedge) hedgeHalf
  have hHproduct : 0 < H.leftMass * H.rightMass :=
    lt_of_lt_of_le hHedge H.edgeMass_le_leftMass_mul_rightMass
  have hHleftMass : 0 < H.leftMass := pos_of_mul_pos_left hHproduct H.rightMass_nonneg
  have hHrightMass : 0 < H.rightMass := pos_of_mul_pos_right hHproduct H.leftMass_nonneg
  have hleftMassRetained : G.density / 4 * G.leftMass ≤ H.leftMass := by
    have hexists : ∃ w ∈ H.right, 0 < H.weight w := by
      apply (Finset.sum_pos_iff_of_nonneg fun w hw => H.weight_nonneg w).mp
      exact hHrightMass
    obtain ⟨w, hw, hweight⟩ := hexists
    calc
      G.density / 4 * G.leftMass ≤ H.rightDegreeMass w := by
        exact hrightDegree w hw hweight
      _ ≤ H.leftMass := H.rightDegreeMass_le_leftMass w
  have hrightMassRetained : G.density / 4 * G.rightMass ≤ H.rightMass := by
    have hexists : ∃ v ∈ H.left, 0 < H.weight v := by
      apply (Finset.sum_pos_iff_of_nonneg fun v hv => H.weight_nonneg v).mp
      exact hHleftMass
    obtain ⟨v, hv, hweight⟩ := hexists
    calc
      G.density / 4 * G.rightMass ≤ H.leftDegreeMass v := by
        exact hleftDegree v hv hweight
      _ ≤ H.rightMass := H.leftDegreeMass_le_rightMass v
  have hHleft_le : H.leftMass ≤ G.leftMass := G.induced_leftMass_le V W
  have hHright_le : H.rightMass ≤ G.rightMass := G.induced_rightMass_le V W
  have hHproduct_le : H.leftMass * H.rightMass ≤ G.leftMass * G.rightMass :=
    mul_le_mul hHleft_le hHright_le H.rightMass_nonneg G.leftMass_nonneg
  have hDensityRetained : G.density / 2 ≤ H.density := by
    rw [density]
    apply (le_div_iff₀ hHproduct).2
    calc
      G.density / 2 * (H.leftMass * H.rightMass) ≤
          G.density / 2 * (G.leftMass * G.rightMass) :=
        mul_le_mul_of_nonneg_left hHproduct_le (div_nonneg G.density_nonneg (by norm_num))
      _ = G.edgeMass / 2 := by
        calc
          G.density / 2 * (G.leftMass * G.rightMass) =
              (G.density * G.leftMass * G.rightMass) / 2 := by ring
          _ = G.edgeMass / 2 := by rw [hdensity_mul]
      _ ≤ H.edgeMass := hedgeHalf
  refine ⟨V, W, hV, hW, hedgeHalf, hleftMassRetained, hrightMassRetained,
    hDensityRetained, ?_, ?_⟩
  · exact hleftDegree
  · exact hrightDegree

def denominatorGraph (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ)
    (edge : ℕ → ℕ → Prop) [DecidableRel edge] : WeightedGraph where
  weight := ReducedFractions.paperWeight ε
  weight_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) (hε n)
  left := S
  right := S
  edges := (S ×ˢ S).filter fun qr => edge qr.1 qr.2
  edge_fst_mem := by
    intro qr hqr
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hqr).1).1
  edge_snd_mem := by
    intro qr hqr
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hqr).1).2

lemma denominatorGraph_leftMass (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (edge : ℕ → ℕ → Prop) [DecidableRel edge] :
    (denominatorGraph ε hε S edge).leftMass =
      ∑ q ∈ S, ReducedFractions.paperWeight ε q := rfl

lemma denominatorGraph_rightMass (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (edge : ℕ → ℕ → Prop) [DecidableRel edge] :
    (denominatorGraph ε hε S edge).rightMass =
      ∑ q ∈ S, ReducedFractions.paperWeight ε q := rfl

lemma denominatorGraph_edgeMass (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (edge : ℕ → ℕ → Prop) [DecidableRel edge] :
    (denominatorGraph ε hε S edge).edgeMass =
      ∑ q ∈ S, ∑ r ∈ S,
        if edge q r then
          ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r else 0 := by
  classical
  simp only [edgeMass, denominatorGraph, Finset.sum_filter]
  rw [Finset.sum_product]

def exceptionalEdge (ε : ℕ → ℝ) (t : ℝ) (q r : ℕ) : Prop :=
  t * q.gcd r > Overlap.overlapScale ε q r ∧
    exceptionalPrimeThreshold ≤ Overlap.largePrimeSum t q r

def exceptionalGraph (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) : WeightedGraph := by
  letI : DecidableRel (exceptionalEdge ε t) := Classical.decRel _
  exact denominatorGraph ε hε S (exceptionalEdge ε t)

end WeightedGraph

structure GraphData extends WeightedGraph where
  primes : Finset ℕ
  primes_prime : ∀ p ∈ primes, p.Prime
  leftExponent : ℕ → ℕ
  rightExponent : ℕ → ℕ
  left_dvd : ∀ p ∈ primes, ∀ v ∈ left, p ^ leftExponent p ∣ v
  right_dvd : ∀ p ∈ primes, ∀ w ∈ right, p ^ rightExponent p ∣ w
  edge_gcd_exact : ∀ p ∈ primes, ∀ e ∈ edges,
    multiplicity p (e.1.gcd e.2) = min (leftExponent p) (rightExponent p)
  left_exact_of_ne : ∀ p ∈ primes, leftExponent p ≠ rightExponent p →
    ∀ v ∈ left, multiplicity p v = leftExponent p
  right_exact_of_ne : ∀ p ∈ primes, leftExponent p ≠ rightExponent p →
    ∀ w ∈ right, multiplicity p w = rightExponent p

namespace GraphData

@[ext] lemma ext {G H : GraphData}
    (hgraph : G.toWeightedGraph = H.toWeightedGraph)
    (hprimes : G.primes = H.primes)
    (hleft : G.leftExponent = H.leftExponent)
    (hright : G.rightExponent = H.rightExponent) : G = H := by
  cases G
  cases H
  simp_all

def exceptionalGraphData (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) : GraphData where
  toWeightedGraph := WeightedGraph.exceptionalGraph ε hε S t
  primes := ∅
  primes_prime := by simp
  leftExponent := 0
  rightExponent := 0
  left_dvd := by simp
  right_dvd := by simp
  edge_gcd_exact := by simp
  left_exact_of_ne := by simp
  right_exact_of_ne := by simp

def primeFactor (G : GraphData) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)) /
    ((1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
      then 1 / (p : ℝ) else 0)) ^ 2 *
      (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10)

def quality (G : GraphData) : ℝ :=
  G.toWeightedGraph.density ^ 10 * G.toWeightedGraph.leftMass *
    G.toWeightedGraph.rightMass * ∏ p ∈ G.primes, G.primeFactor p

lemma exceptionalGraphData_quality (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) :
    (exceptionalGraphData ε hε S t).quality =
      (WeightedGraph.exceptionalGraph ε hε S t).density ^ 10 *
        (WeightedGraph.exceptionalGraph ε hε S t).leftMass *
        (WeightedGraph.exceptionalGraph ε hε S t).rightMass := by
  simp [quality, exceptionalGraphData]

lemma exceptionalGraphData_left_nonzero (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) (hS : ∀ q ∈ S, 1 ≤ q) :
    ∀ q ∈ (exceptionalGraphData ε hε S t).toWeightedGraph.left, q ≠ 0 := by
  intro q hq
  apply Nat.ne_of_gt
  exact lt_of_lt_of_le Nat.zero_lt_one (hS q (by simpa [exceptionalGraphData,
    WeightedGraph.exceptionalGraph, WeightedGraph.denominatorGraph] using hq))

lemma exceptionalGraphData_right_nonzero (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) (hS : ∀ q ∈ S, 1 ≤ q) :
    ∀ q ∈ (exceptionalGraphData ε hε S t).toWeightedGraph.right, q ≠ 0 := by
  intro q hq
  apply Nat.ne_of_gt
  exact lt_of_lt_of_le Nat.zero_lt_one (hS q (by simpa [exceptionalGraphData,
    WeightedGraph.exceptionalGraph, WeightedGraph.denominatorGraph] using hq))

@[simp] lemma mem_exceptionalGraphData_edges (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) (q r : ℕ) :
    (q, r) ∈ (exceptionalGraphData ε hε S t).toWeightedGraph.edges ↔
      q ∈ S ∧ r ∈ S ∧ t * q.gcd r > Overlap.overlapScale ε q r ∧
        exceptionalPrimeThreshold ≤ Overlap.largePrimeSum t q r := by
  simp [exceptionalGraphData, WeightedGraph.exceptionalGraph,
    WeightedGraph.denominatorGraph, WeightedGraph.exceptionalEdge, and_assoc]

lemma primeFactor_pos (G : GraphData) {p : ℕ} (hp : p.Prime) :
    0 < G.primeFactor p := by
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpPos : 0 < (p : ℝ) := lt_trans zero_lt_one hpReal
  have honeDiv : 1 / (p : ℝ) < 1 := by
    apply (div_lt_iff₀ hpPos).2
    simpa using hpReal
  have hfirst : 0 <
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2 := by
    by_cases heq : G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
    · rw [if_pos heq]
      exact pow_pos (sub_pos.mpr honeDiv) 2
    · rw [if_neg heq]
      norm_num
  have hrpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpReal (by norm_num)
  have hrpowPos : 0 < (p : ℝ) ^ (31 / 30 : ℝ) := lt_trans zero_lt_one hrpow
  have honeDivRpow : 1 / (p : ℝ) ^ (31 / 30 : ℝ) < 1 := by
    apply (div_lt_iff₀ hrpowPos).2
    simpa using hrpow
  have hsecond : 0 < (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 :=
    pow_pos (sub_pos.mpr honeDivRpow) 10
  exact div_pos (pow_pos hpPos _) (mul_pos hfirst hsecond)

lemma primeFactor_one_lt (G : GraphData) {p : ℕ} (hp : p.Prime) :
    1 < G.primeFactor p := by
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpPos : 0 < (p : ℝ) := lt_trans zero_lt_one hpReal
  have honeDiv : 1 / (p : ℝ) < 1 := by
    apply (div_lt_iff₀ hpPos).2
    simpa using hpReal
  have hfirstPos : 0 <
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2 := by
    by_cases heq : G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
    · rw [if_pos heq]
      exact pow_pos (sub_pos.mpr honeDiv) 2
    · rw [if_neg heq]
      norm_num
  have hfirstLe :
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2 ≤ 1 := by
    by_cases heq : G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
    · rw [if_pos heq]
      apply pow_le_one₀
      · exact (sub_pos.mpr honeDiv).le
      · linarith [one_div_pos.mpr hpPos]
    · rw [if_neg heq]
      norm_num
  have hrpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpReal (by norm_num)
  have hrpowPos : 0 < (p : ℝ) ^ (31 / 30 : ℝ) := lt_trans zero_lt_one hrpow
  have honeDivRpowPos : 0 < 1 / (p : ℝ) ^ (31 / 30 : ℝ) := one_div_pos.mpr hrpowPos
  have honeDivRpow : 1 / (p : ℝ) ^ (31 / 30 : ℝ) < 1 := by
    apply (div_lt_iff₀ hrpowPos).2
    simpa using hrpow
  have hsecondPos : 0 < (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 :=
    pow_pos (sub_pos.mpr honeDivRpow) 10
  have hsecondLt : (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 < 1 := by
    apply pow_lt_one₀
    · exact (sub_pos.mpr honeDivRpow).le
    · linarith
    · norm_num
  have hdenPos : 0 <
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2 *
      (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 :=
    mul_pos hfirstPos hsecondPos
  have hdenLt :
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2 *
      (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 < 1 := by
    calc
      _ < (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
          then 1 / (p : ℝ) else 0)) ^ 2 * 1 :=
        mul_lt_mul_of_pos_left hsecondLt hfirstPos
      _ ≤ 1 := by simpa using hfirstLe
  have hnum : 1 ≤ (p : ℝ) ^
      Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p) :=
    one_le_pow₀ hpReal.le
  rw [primeFactor]
  apply (lt_div_iff₀ hdenPos).2
  simpa using hdenLt.trans_le hnum

lemma primeFactorProduct_pos (G : GraphData) :
    0 < ∏ p ∈ G.primes, G.primeFactor p := by
  exact Finset.prod_pos fun p hp => G.primeFactor_pos (G.primes_prime p hp)

lemma quality_pos_of_edgeMass_pos (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass) : 0 < G.quality := by
  have hmassProduct : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hleftMass : 0 < G.toWeightedGraph.leftMass :=
    pos_of_mul_pos_left hmassProduct G.toWeightedGraph.rightMass_nonneg
  have hrightMass : 0 < G.toWeightedGraph.rightMass :=
    pos_of_mul_pos_right hmassProduct G.toWeightedGraph.leftMass_nonneg
  have hdensity : 0 < G.toWeightedGraph.density := div_pos hedge hmassProduct
  exact mul_pos (mul_pos (mul_pos (pow_pos hdensity 10) hleftMass) hrightMass)
    G.primeFactorProduct_pos

def edgeResidualPrimes (G : GraphData) (e : ℕ × ℕ) : Finset ℕ :=
  (e.1.gcd e.2).primeFactors \ G.primes

def residualPrimes (G : GraphData) : Finset ℕ :=
  G.toWeightedGraph.edges.biUnion G.edgeResidualPrimes

@[simp] lemma mem_edgeResidualPrimes {G : GraphData} {e : ℕ × ℕ} {p : ℕ} :
    p ∈ G.edgeResidualPrimes e ↔ p ∈ (e.1.gcd e.2).primeFactors ∧ p ∉ G.primes := by
  simp [edgeResidualPrimes]

@[simp] lemma mem_residualPrimes {G : GraphData} {p : ℕ} :
    p ∈ G.residualPrimes ↔
      ∃ e ∈ G.toWeightedGraph.edges,
        p ∈ (e.1.gcd e.2).primeFactors ∧ p ∉ G.primes := by
  simp [residualPrimes]

lemma residualPrimes_prime {G : GraphData} {p : ℕ} (hp : p ∈ G.residualPrimes) :
    p.Prime := by
  obtain ⟨e, _, hpFactor, _⟩ := mem_residualPrimes.mp hp
  exact Nat.prime_of_mem_primeFactors hpFactor

lemma residualPrimes_fresh {G : GraphData} {p : ℕ} (hp : p ∈ G.residualPrimes) :
    p ∉ G.primes := by
  obtain ⟨e, _, _, hpFresh⟩ := mem_residualPrimes.mp hp
  exact hpFresh

lemma residualPrimes_dvd_gcd {G : GraphData} {p : ℕ} (hp : p ∈ G.residualPrimes) :
    ∃ e ∈ G.toWeightedGraph.edges, p ∣ e.1.gcd e.2 := by
  obtain ⟨e, he, hpFactor, _⟩ := mem_residualPrimes.mp hp
  exact ⟨e, he, Nat.dvd_of_mem_primeFactors hpFactor⟩

def induced (G : GraphData) (V W : Finset ℕ) : GraphData where
  toWeightedGraph := G.toWeightedGraph.induced V W
  primes := G.primes
  primes_prime := G.primes_prime
  leftExponent := G.leftExponent
  rightExponent := G.rightExponent
  left_dvd := by
    intro p hp v hv
    exact G.left_dvd p hp v (Finset.mem_inter.mp hv).1
  right_dvd := by
    intro p hp w hw
    exact G.right_dvd p hp w (Finset.mem_inter.mp hw).1
  edge_gcd_exact := by
    intro p hp e he
    exact G.edge_gcd_exact p hp e (Finset.mem_filter.mp he).1
  left_exact_of_ne := by
    intro p hp hne v hv
    exact G.left_exact_of_ne p hp hne v (Finset.mem_inter.mp hv).1
  right_exact_of_ne := by
    intro p hp hne w hw
    exact G.right_exact_of_ne p hp hne w (Finset.mem_inter.mp hw).1

def restrictEdges (G : GraphData) (E : Finset (ℕ × ℕ)) : GraphData where
  toWeightedGraph := G.toWeightedGraph.restrictEdges E
  primes := G.primes
  primes_prime := G.primes_prime
  leftExponent := G.leftExponent
  rightExponent := G.rightExponent
  left_dvd := G.left_dvd
  right_dvd := G.right_dvd
  edge_gcd_exact := by
    intro p hp e he
    exact G.edge_gcd_exact p hp e (Finset.mem_inter.mp he).1
  left_exact_of_ne := G.left_exact_of_ne
  right_exact_of_ne := G.right_exact_of_ne

@[simp] lemma restrictEdges_primes (G : GraphData) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).primes = G.primes := rfl

@[simp] lemma restrictEdges_leftExponent (G : GraphData) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).leftExponent = G.leftExponent := rfl

@[simp] lemma restrictEdges_rightExponent (G : GraphData) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).rightExponent = G.rightExponent := rfl

@[simp] lemma restrictEdges_primeFactor (G : GraphData) (E : Finset (ℕ × ℕ))
    (p : ℕ) : (G.restrictEdges E).primeFactor p = G.primeFactor p := rfl

@[simp] lemma induced_self (G : GraphData) :
    G.induced G.toWeightedGraph.left G.toWeightedGraph.right = G := by
  apply ext
  · exact G.toWeightedGraph.induced_self
  · rfl
  · rfl
  · rfl

lemma induced_induced (G : GraphData) (V W A B : Finset ℕ)
    (hA : A ⊆ (G.induced V W).toWeightedGraph.left)
    (hB : B ⊆ (G.induced V W).toWeightedGraph.right) :
    (G.induced V W).induced A B = G.induced A B := by
  apply ext
  · apply WeightedGraph.ext
    · rfl
    · ext v
      simp only [induced, WeightedGraph.induced, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hv, _⟩, hvA⟩
        exact ⟨hv, hvA⟩
      · rintro ⟨hv, hvA⟩
        exact ⟨⟨hv, (Finset.mem_inter.mp (hA hvA)).2⟩, hvA⟩
    · ext w
      simp only [induced, WeightedGraph.induced, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hw, _⟩, hwB⟩
        exact ⟨hw, hwB⟩
      · rintro ⟨hw, hwB⟩
        exact ⟨⟨hw, (Finset.mem_inter.mp (hB hwB)).2⟩, hwB⟩
    · ext e
      simp only [induced, WeightedGraph.induced, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _, _⟩, heA, heB⟩
        exact ⟨he, heA, heB⟩
      · rintro ⟨he, heA, heB⟩
        exact ⟨⟨he, (Finset.mem_inter.mp (hA heA)).2,
          (Finset.mem_inter.mp (hB heB)).2⟩, heA, heB⟩
  · rfl
  · rfl
  · rfl

lemma induced_residualPrimes_subset (G : GraphData) (V W : Finset ℕ) :
    (G.induced V W).residualPrimes ⊆ G.residualPrimes := by
  intro p hp
  obtain ⟨e, he, hpFactor, hpFresh⟩ := mem_residualPrimes.mp hp
  exact mem_residualPrimes.mpr
    ⟨e, (Finset.mem_filter.mp he).1, hpFactor, hpFresh⟩

lemma restrictEdges_residualPrimes_subset (G : GraphData) (E : Finset (ℕ × ℕ)) :
    (G.restrictEdges E).residualPrimes ⊆ G.residualPrimes := by
  intro p hp
  obtain ⟨e, he, hpFactor, hpFresh⟩ := mem_residualPrimes.mp hp
  exact mem_residualPrimes.mpr
    ⟨e, (Finset.mem_inter.mp he).1, hpFactor, hpFresh⟩

lemma induced_primeFactorProduct (G : GraphData) (V W : Finset ℕ) :
    (∏ q ∈ (G.induced V W).primes, (G.induced V W).primeFactor q) =
      ∏ q ∈ G.primes, G.primeFactor q := by
  apply Finset.prod_congr rfl
  intro q hq
  rfl

lemma induced_quality_ratio (G : GraphData) (V W : Finset ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hInduced : 0 < (G.induced V W).toWeightedGraph.edgeMass) :
    (G.induced V W).quality / G.quality =
      ((G.induced V W).toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass) ^ 10 /
        (((G.induced V W).toWeightedGraph.leftMass / G.toWeightedGraph.leftMass) ^ 9 *
          ((G.induced V W).toWeightedGraph.rightMass / G.toWeightedGraph.rightMass) ^ 9) := by
  let H := G.induced V W
  have hGprod : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hHprod : 0 < H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hInduced H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGleft := (pos_of_mul_pos_left hGprod G.toWeightedGraph.rightMass_nonneg).ne'
  have hGright := (pos_of_mul_pos_right hGprod G.toWeightedGraph.leftMass_nonneg).ne'
  have hHleft := (pos_of_mul_pos_left hHprod H.toWeightedGraph.rightMass_nonneg).ne'
  have hHright := (pos_of_mul_pos_right hHprod H.toWeightedGraph.leftMass_nonneg).ne'
  have hGedge := hedge.ne'
  have hprod : (∏ q ∈ G.primes, G.primeFactor q) ≠ 0 := ne_of_gt G.primeFactorProduct_pos
  simp only [quality, WeightedGraph.density]
  rw [induced_primeFactorProduct]
  field_simp [hGleft, hGright, hHleft, hHright, hGedge, hprod]

lemma restrictEdges_quality_ratio (G : GraphData) (E : Finset (ℕ × ℕ))
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    (G.restrictEdges E).quality / G.quality =
      ((G.restrictEdges E).toWeightedGraph.edgeMass /
        G.toWeightedGraph.edgeMass) ^ 10 := by
  have hGprod : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGleft := (pos_of_mul_pos_left hGprod
    G.toWeightedGraph.rightMass_nonneg).ne'
  have hGright := (pos_of_mul_pos_right hGprod
    G.toWeightedGraph.leftMass_nonneg).ne'
  have hGedge := hedge.ne'
  have hprod : (∏ q ∈ G.primes, G.primeFactor q) ≠ 0 :=
    ne_of_gt G.primeFactorProduct_pos
  change
    ((((G.restrictEdges E).toWeightedGraph.edgeMass /
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) ^ 10 *
        G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass *
        ∏ q ∈ G.primes, G.primeFactor q) /
      ((G.toWeightedGraph.edgeMass /
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) ^ 10 *
        G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass *
        ∏ q ∈ G.primes, G.primeFactor q)) =
      ((G.restrictEdges E).toWeightedGraph.edgeMass /
        G.toWeightedGraph.edgeMass) ^ 10
  field_simp [hGleft, hGright, hGedge, hprod]

lemma smallSet_numeric_quality_gain (η leftRatio rightRatio edgeRatio : ℝ)
    (hη : 0 < η) (hleft : 0 < leftRatio) (hright : 0 < rightRatio)
    (hleftLe : leftRatio ≤ η) (hrightLe : rightRatio ≤ η)
    (hedge : η ^ (9 / 5 : ℝ) < edgeRatio) :
    1 < edgeRatio ^ 10 / (leftRatio ^ 9 * rightRatio ^ 9) := by
  have hηpow : (η ^ (9 / 5 : ℝ)) ^ 10 = η ^ 18 := by
    calc
      (η ^ (9 / 5 : ℝ)) ^ 10 = (η ^ (9 / 5 : ℝ)) ^ (10 : ℝ) :=
        (Real.rpow_natCast _ 10).symm
      _ = η ^ ((9 / 5 : ℝ) * 10) := (Real.rpow_mul hη.le _ _).symm
      _ = η ^ (18 : ℝ) := by norm_num
      _ = η ^ 18 := Real.rpow_natCast _ 18
  have hedgePow : η ^ 18 < edgeRatio ^ 10 := by
    rw [← hηpow]
    exact pow_lt_pow_left₀ hedge (Real.rpow_nonneg hη.le _) (by norm_num)
  have hleftPow : leftRatio ^ 9 ≤ η ^ 9 := pow_le_pow_left₀ hleft.le hleftLe 9
  have hrightPow : rightRatio ^ 9 ≤ η ^ 9 := pow_le_pow_left₀ hright.le hrightLe 9
  have hden : leftRatio ^ 9 * rightRatio ^ 9 ≤ η ^ 18 := by
    calc
      leftRatio ^ 9 * rightRatio ^ 9 ≤ η ^ 9 * η ^ 9 :=
        mul_le_mul hleftPow hrightPow (by positivity) (by positivity)
      _ = η ^ 18 := by ring
  exact (one_lt_div₀ (mul_pos (pow_pos hleft 9) (pow_pos hright 9))).2
    (hden.trans_lt hedgePow)

lemma removal_numeric_quality_gain (massRatio edgeRatio : ℝ)
    (hmass : 0 < massRatio) (hmassOne : massRatio ≤ 1)
    (hedge : massRatio + (1 - massRatio) / 10 ≤ edgeRatio) :
    1 ≤ edgeRatio ^ 10 / massRatio ^ 9 := by
  let x := (1 - massRatio) / (10 * massRatio)
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hbase : 1 + x ≤ edgeRatio / massRatio := by
    apply (le_div_iff₀ hmass).2
    dsimp [x]
    field_simp [hmass.ne']
    linarith only [hedge]
  have hpow : (1 + x) ^ 10 ≤ (edgeRatio / massRatio) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hbase 10
  have hbernoulli : 1 + 10 * x ≤ (1 + x) ^ 10 :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) 10
  have hinverse : 1 / massRatio ≤ (edgeRatio / massRatio) ^ 10 := by
    calc
      1 / massRatio = 1 + 10 * x := by
        dsimp [x]
        field_simp [hmass.ne']
        ring
      _ ≤ (1 + x) ^ 10 := hbernoulli
      _ ≤ (edgeRatio / massRatio) ^ 10 := hpow
  have hmul := mul_le_mul_of_nonneg_right hinverse hmass.le
  have hmassNe : massRatio ≠ 0 := hmass.ne'
  calc
    1 = (1 / massRatio) * massRatio := by field_simp
    _ ≤ (edgeRatio / massRatio) ^ 10 * massRatio := hmul
    _ = edgeRatio ^ 10 / massRatio ^ 9 := by
      field_simp [hmassNe]

lemma eraseLeft_lowDegree_improves (G : GraphData) (v : ℕ)
    (hv : v ∈ G.toWeightedGraph.left)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hlow : G.toWeightedGraph.leftDegreeMass v <
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.rightMass) :
    let H := G.induced (G.toWeightedGraph.left.erase v) G.toWeightedGraph.right
    0 < H.toWeightedGraph.edgeMass ∧
      G.toWeightedGraph.density ≤ H.toWeightedGraph.density ∧
      G.quality ≤ H.quality := by
  let H := G.induced (G.toWeightedGraph.left.erase v) G.toWeightedGraph.right
  let leftMass := G.toWeightedGraph.leftMass
  let rightMass := G.toWeightedGraph.rightMass
  let edgeMass := G.toWeightedGraph.edgeMass
  let vertexMass := G.toWeightedGraph.weight v
  let degreeMass := G.toWeightedGraph.leftDegreeMass v
  have hmassProduct : 0 < leftMass * rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hleftMass : 0 < leftMass :=
    pos_of_mul_pos_left hmassProduct G.toWeightedGraph.rightMass_nonneg
  have hrightMass : 0 < rightMass :=
    pos_of_mul_pos_right hmassProduct G.toWeightedGraph.leftMass_nonneg
  have hdensity : 0 < G.toWeightedGraph.density := div_pos hedge hmassProduct
  have hdensityMass :
      G.toWeightedGraph.density * leftMass * rightMass = edgeMass := by
    exact G.toWeightedGraph.density_mul_masses hmassProduct.ne'
  have hvertex0 : 0 ≤ vertexMass := G.toWeightedGraph.weight_nonneg v
  have hvertexLe : vertexMass ≤ leftMass := by
    dsimp [vertexMass, leftMass, WeightedGraph.leftMass]
    exact Finset.single_le_sum (fun i _ => G.toWeightedGraph.weight_nonneg i) hv
  have hdegree0 : 0 ≤ degreeMass := G.toWeightedGraph.leftDegreeMass_nonneg v
  have hdegreeBound : degreeMass * leftMass ≤ (9 / 10 : ℝ) * edgeMass := by
    have hmul := mul_le_mul_of_nonneg_right hlow.le hleftMass.le
    dsimp [degreeMass, leftMass, rightMass, edgeMass] at hmul hdensityMass ⊢
    nlinarith only [hmul, hdensityMass]
  have heraseEdge : H.toWeightedGraph.edgeMass = edgeMass - vertexMass * degreeMass := by
    change (G.toWeightedGraph.induced (G.toWeightedGraph.left.erase v)
      G.toWeightedGraph.right).edgeMass = _
    simpa only [G.toWeightedGraph.induced_self, edgeMass, vertexMass, degreeMass] using
      G.toWeightedGraph.induced_erase_left_edgeMass_eq
        (V := G.toWeightedGraph.left) (W := G.toWeightedGraph.right)
        (fun _ h => h) (fun _ h => h) hv
  have heraseLeft : H.toWeightedGraph.leftMass = leftMass - vertexMass := by
    change (G.toWeightedGraph.induced (G.toWeightedGraph.left.erase v)
      G.toWeightedGraph.right).leftMass = _
    simpa only [G.toWeightedGraph.induced_self, leftMass, vertexMass] using
      G.toWeightedGraph.induced_erase_left_leftMass_eq
        (V := G.toWeightedGraph.left) (W := G.toWeightedGraph.right)
        (fun _ h => h) hv
  have heraseRight : H.toWeightedGraph.rightMass = rightMass := by
    simp [H, rightMass, GraphData.induced, WeightedGraph.induced,
      WeightedGraph.rightMass]
  have hremoved : vertexMass * degreeMass ≤ (9 / 10 : ℝ) * edgeMass := by
    calc
      vertexMass * degreeMass ≤ leftMass * degreeMass :=
        mul_le_mul_of_nonneg_right hvertexLe hdegree0
      _ = degreeMass * leftMass := mul_comm _ _
      _ ≤ (9 / 10 : ℝ) * edgeMass := hdegreeBound
  have hHedge : 0 < H.toWeightedGraph.edgeMass := by
    rw [heraseEdge]
    nlinarith only [hedge, hremoved]
  have hHmassProduct : 0 <
      H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hHedge H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hHleft : 0 < H.toWeightedGraph.leftMass :=
    pos_of_mul_pos_left hHmassProduct H.toWeightedGraph.rightMass_nonneg
  have hcrossDensity : edgeMass * H.toWeightedGraph.leftMass ≤
      H.toWeightedGraph.edgeMass * leftMass := by
    rw [heraseEdge, heraseLeft]
    have hdegreeBound' : degreeMass * leftMass ≤ edgeMass :=
      hdegreeBound.trans (by nlinarith only [hedge])
    nlinarith only [hdegreeBound', hvertex0]
  have hdensityGain : G.toWeightedGraph.density ≤ H.toWeightedGraph.density := by
    simp only [WeightedGraph.density]
    rw [heraseRight]
    apply (div_le_div_iff₀ (mul_pos hleftMass hrightMass)
      (mul_pos hHleft hrightMass)).2
    dsimp [edgeMass, leftMass, rightMass] at hcrossDensity ⊢
    nlinarith only [hcrossDensity, hrightMass]
  let massRatio := H.toWeightedGraph.leftMass / leftMass
  let edgeRatio := H.toWeightedGraph.edgeMass / edgeMass
  have hmassRatio : 0 < massRatio := div_pos hHleft hleftMass
  have hmassRatioOne : massRatio ≤ 1 := by
    dsimp [massRatio]
    apply (div_le_one₀ hleftMass).2
    rw [heraseLeft]
    linarith only [hvertex0]
  have hratioCross :
      edgeMass * ((9 / 10 : ℝ) * H.toWeightedGraph.leftMass + leftMass / 10) ≤
        H.toWeightedGraph.edgeMass * leftMass := by
    rw [heraseEdge, heraseLeft]
    nlinarith only [hdegreeBound, hvertex0]
  have hratioBound : massRatio + (1 - massRatio) / 10 ≤ edgeRatio := by
    apply (le_div_iff₀ hedge).2
    have hscaled :
        (H.toWeightedGraph.leftMass / leftMass +
            (1 - H.toWeightedGraph.leftMass / leftMass) / 10) * edgeMass *
            leftMass ≤ H.toWeightedGraph.edgeMass * leftMass := by
      calc
        (H.toWeightedGraph.leftMass / leftMass +
            (1 - H.toWeightedGraph.leftMass / leftMass) / 10) * edgeMass *
            leftMass = edgeMass *
              ((9 / 10 : ℝ) * H.toWeightedGraph.leftMass + leftMass / 10) := by
                field_simp [hleftMass.ne']
                ring
        _ ≤ H.toWeightedGraph.edgeMass * leftMass := hratioCross
    exact le_of_mul_le_mul_right (by
      simpa [massRatio, edgeRatio, mul_assoc] using hscaled)
      hleftMass
  have hnumeric := removal_numeric_quality_gain massRatio edgeRatio
    hmassRatio hmassRatioOne hratioBound
  have hqualityRatio : 1 ≤ H.quality / G.quality := by
    rw [G.induced_quality_ratio _ _ hedge hHedge]
    change 1 ≤ edgeRatio ^ 10 /
      (massRatio ^ 9 * (H.toWeightedGraph.rightMass / rightMass) ^ 9)
    rw [heraseRight, div_self hrightMass.ne']
    simpa using hnumeric
  have hqualityGain : G.quality ≤ H.quality := by
    simpa using (le_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hqualityRatio
  exact ⟨hHedge, hdensityGain, hqualityGain⟩

lemma eraseRight_lowDegree_improves (G : GraphData) (w : ℕ)
    (hw : w ∈ G.toWeightedGraph.right)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hlow : G.toWeightedGraph.rightDegreeMass w <
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass) :
    let H := G.induced G.toWeightedGraph.left (G.toWeightedGraph.right.erase w)
    0 < H.toWeightedGraph.edgeMass ∧
      G.toWeightedGraph.density ≤ H.toWeightedGraph.density ∧
      G.quality ≤ H.quality := by
  let H := G.induced G.toWeightedGraph.left (G.toWeightedGraph.right.erase w)
  let leftMass := G.toWeightedGraph.leftMass
  let rightMass := G.toWeightedGraph.rightMass
  let edgeMass := G.toWeightedGraph.edgeMass
  let vertexMass := G.toWeightedGraph.weight w
  let degreeMass := G.toWeightedGraph.rightDegreeMass w
  have hmassProduct : 0 < leftMass * rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hleftMass : 0 < leftMass :=
    pos_of_mul_pos_left hmassProduct G.toWeightedGraph.rightMass_nonneg
  have hrightMass : 0 < rightMass :=
    pos_of_mul_pos_right hmassProduct G.toWeightedGraph.leftMass_nonneg
  have hdensityMass :
      G.toWeightedGraph.density * leftMass * rightMass = edgeMass := by
    exact G.toWeightedGraph.density_mul_masses hmassProduct.ne'
  have hvertex0 : 0 ≤ vertexMass := G.toWeightedGraph.weight_nonneg w
  have hvertexLe : vertexMass ≤ rightMass := by
    dsimp [vertexMass, rightMass, WeightedGraph.rightMass]
    exact Finset.single_le_sum (fun i _ => G.toWeightedGraph.weight_nonneg i) hw
  have hdegree0 : 0 ≤ degreeMass := G.toWeightedGraph.rightDegreeMass_nonneg w
  have hdegreeBound : degreeMass * rightMass ≤ (9 / 10 : ℝ) * edgeMass := by
    have hmul := mul_le_mul_of_nonneg_right hlow.le hrightMass.le
    dsimp [degreeMass, leftMass, rightMass, edgeMass] at hmul hdensityMass ⊢
    nlinarith only [hmul, hdensityMass]
  have heraseEdge : H.toWeightedGraph.edgeMass = edgeMass - vertexMass * degreeMass := by
    change (G.toWeightedGraph.induced G.toWeightedGraph.left
      (G.toWeightedGraph.right.erase w)).edgeMass = _
    simpa only [G.toWeightedGraph.induced_self, edgeMass, vertexMass, degreeMass] using
      G.toWeightedGraph.induced_erase_right_edgeMass_eq
        (V := G.toWeightedGraph.left) (W := G.toWeightedGraph.right)
        (fun _ h => h) (fun _ h => h) hw
  have heraseRight : H.toWeightedGraph.rightMass = rightMass - vertexMass := by
    change (G.toWeightedGraph.induced G.toWeightedGraph.left
      (G.toWeightedGraph.right.erase w)).rightMass = _
    simpa only [G.toWeightedGraph.induced_self, rightMass, vertexMass] using
      G.toWeightedGraph.induced_erase_right_rightMass_eq
        (V := G.toWeightedGraph.left) (W := G.toWeightedGraph.right)
        (fun _ h => h) hw
  have heraseLeft : H.toWeightedGraph.leftMass = leftMass := by
    simp [H, leftMass, GraphData.induced, WeightedGraph.induced,
      WeightedGraph.leftMass]
  have hremoved : vertexMass * degreeMass ≤ (9 / 10 : ℝ) * edgeMass := by
    calc
      vertexMass * degreeMass ≤ rightMass * degreeMass :=
        mul_le_mul_of_nonneg_right hvertexLe hdegree0
      _ = degreeMass * rightMass := mul_comm _ _
      _ ≤ (9 / 10 : ℝ) * edgeMass := hdegreeBound
  have hHedge : 0 < H.toWeightedGraph.edgeMass := by
    rw [heraseEdge]
    nlinarith only [hedge, hremoved]
  have hHmassProduct : 0 <
      H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hHedge H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hHright : 0 < H.toWeightedGraph.rightMass :=
    pos_of_mul_pos_right hHmassProduct H.toWeightedGraph.leftMass_nonneg
  have hcrossDensity : edgeMass * H.toWeightedGraph.rightMass ≤
      H.toWeightedGraph.edgeMass * rightMass := by
    rw [heraseEdge, heraseRight]
    have hdegreeBound' : degreeMass * rightMass ≤ edgeMass :=
      hdegreeBound.trans (by nlinarith only [hedge])
    nlinarith only [hdegreeBound', hvertex0]
  have hdensityGain : G.toWeightedGraph.density ≤ H.toWeightedGraph.density := by
    simp only [WeightedGraph.density]
    rw [heraseLeft]
    apply (div_le_div_iff₀ (mul_pos hleftMass hrightMass)
      (mul_pos hleftMass hHright)).2
    dsimp [edgeMass, leftMass, rightMass] at hcrossDensity ⊢
    nlinarith only [hcrossDensity, hleftMass]
  let massRatio := H.toWeightedGraph.rightMass / rightMass
  let edgeRatio := H.toWeightedGraph.edgeMass / edgeMass
  have hmassRatio : 0 < massRatio := div_pos hHright hrightMass
  have hmassRatioOne : massRatio ≤ 1 := by
    dsimp [massRatio]
    apply (div_le_one₀ hrightMass).2
    rw [heraseRight]
    linarith only [hvertex0]
  have hratioCross :
      edgeMass * ((9 / 10 : ℝ) * H.toWeightedGraph.rightMass + rightMass / 10) ≤
        H.toWeightedGraph.edgeMass * rightMass := by
    rw [heraseEdge, heraseRight]
    nlinarith only [hdegreeBound, hvertex0]
  have hratioBound : massRatio + (1 - massRatio) / 10 ≤ edgeRatio := by
    apply (le_div_iff₀ hedge).2
    have hscaled :
        (H.toWeightedGraph.rightMass / rightMass +
            (1 - H.toWeightedGraph.rightMass / rightMass) / 10) * edgeMass *
            rightMass ≤ H.toWeightedGraph.edgeMass * rightMass := by
      calc
        (H.toWeightedGraph.rightMass / rightMass +
            (1 - H.toWeightedGraph.rightMass / rightMass) / 10) * edgeMass *
            rightMass = edgeMass *
              ((9 / 10 : ℝ) * H.toWeightedGraph.rightMass + rightMass / 10) := by
                field_simp [hrightMass.ne']
                ring
        _ ≤ H.toWeightedGraph.edgeMass * rightMass := hratioCross
    exact le_of_mul_le_mul_right (by
      simpa [massRatio, edgeRatio, mul_assoc] using hscaled) hrightMass
  have hnumeric := removal_numeric_quality_gain massRatio edgeRatio
    hmassRatio hmassRatioOne hratioBound
  have hqualityRatio : 1 ≤ H.quality / G.quality := by
    rw [G.induced_quality_ratio _ _ hedge hHedge]
    change 1 ≤ edgeRatio ^ 10 /
      ((H.toWeightedGraph.leftMass / leftMass) ^ 9 * massRatio ^ 9)
    rw [heraseLeft, div_self hleftMass.ne', one_pow, one_mul]
    simpa using hnumeric
  have hqualityGain : G.quality ≤ H.quality := by
    simpa using (le_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hqualityRatio
  exact ⟨hHedge, hdensityGain, hqualityGain⟩

structure PrimeAdjoinSpec (G : GraphData) (p a b : ℕ) (V W : Finset ℕ) : Prop where
  left_dvd : ∀ v ∈ (G.induced V W).toWeightedGraph.left, p ^ a ∣ v
  right_dvd : ∀ w ∈ (G.induced V W).toWeightedGraph.right, p ^ b ∣ w
  edge_gcd_exact : ∀ e ∈ (G.induced V W).toWeightedGraph.edges,
    multiplicity p (e.1.gcd e.2) = min a b
  left_exact_of_ne : a ≠ b →
    ∀ v ∈ (G.induced V W).toWeightedGraph.left, multiplicity p v = a
  right_exact_of_ne : a ≠ b →
    ∀ w ∈ (G.induced V W).toWeightedGraph.right, multiplicity p w = b

def adjoinPrime (G : GraphData) (p : ℕ) (hp : p.Prime) (hpnew : p ∉ G.primes)
    (a b : ℕ) (V W : Finset ℕ) (S : PrimeAdjoinSpec G p a b V W) :
    GraphData where
  toWeightedGraph := (G.induced V W).toWeightedGraph
  primes := insert p G.primes
  primes_prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      exact hp
    · exact G.primes_prime q hq
  leftExponent := Function.update G.leftExponent p a
  rightExponent := Function.update G.rightExponent p b
  left_dvd := by
    intro q hq v hv
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      simpa using S.left_dvd v hv
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      simpa [Function.update_of_ne hqp] using
        G.left_dvd q hq v (Finset.mem_inter.mp hv).1
  right_dvd := by
    intro q hq w hw
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      simpa using S.right_dvd w hw
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      simpa [Function.update_of_ne hqp] using
        G.right_dvd q hq w (Finset.mem_inter.mp hw).1
  edge_gcd_exact := by
    intro q hq e he
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      simpa using S.edge_gcd_exact e he
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      simpa [Function.update_of_ne hqp] using
        G.edge_gcd_exact q hq e (Finset.mem_filter.mp he).1
  left_exact_of_ne := by
    intro q hq hne v hv
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      have hab : a ≠ b := by simpa using hne
      simpa using S.left_exact_of_ne hab v hv
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      have holdNe : G.leftExponent q ≠ G.rightExponent q := by
        simpa [Function.update_of_ne hqp] using hne
      simpa [Function.update_of_ne hqp] using
        G.left_exact_of_ne q hq holdNe v (Finset.mem_inter.mp hv).1
  right_exact_of_ne := by
    intro q hq hne w hw
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      have hab : a ≠ b := by simpa using hne
      simpa using S.right_exact_of_ne hab w hw
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      have holdNe : G.leftExponent q ≠ G.rightExponent q := by
        simpa [Function.update_of_ne hqp] using hne
      simpa [Function.update_of_ne hqp] using
        G.right_exact_of_ne q hq holdNe w (Finset.mem_inter.mp hw).1

def storePrimeAtZero (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0) : GraphData where
  toWeightedGraph := G.toWeightedGraph
  primes := insert p G.primes
  primes_prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact G.primes_prime q hq
  leftExponent := Function.update G.leftExponent p 0
  rightExponent := Function.update G.rightExponent p 0
  left_dvd := by
    intro q hq v hv
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      simpa [Function.update_of_ne hqp] using G.left_dvd q hq v hv
  right_dvd := by
    intro q hq w hw
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      simpa [Function.update_of_ne hqp] using G.right_dvd q hq w hw
  edge_gcd_exact := by
    intro q hq e he
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp only [Function.update_self, min_self]
      apply padicValNat.eq_zero_iff.mpr
      refine Or.inr (Or.inr ?_)
      intro hpDvd
      apply hpNoResidual
      apply mem_residualPrimes.mpr
      refine ⟨e, he, Nat.mem_primeFactors.mpr ⟨hp, hpDvd, ?_⟩, hpnew⟩
      exact Nat.gcd_ne_zero_left (hleftNonzero e.1 (G.edge_fst_mem e he))
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      simpa [Function.update_of_ne hqp] using G.edge_gcd_exact q hq e he
  left_exact_of_ne := by
    intro q hq hne v hv
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp at hne
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      have holdNe : G.leftExponent q ≠ G.rightExponent q := by
        simpa [Function.update_of_ne hqp] using hne
      simpa [Function.update_of_ne hqp] using G.left_exact_of_ne q hq holdNe v hv
  right_exact_of_ne := by
    intro q hq hne w hw
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp at hne
    · have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpnew hq
      have holdNe : G.leftExponent q ≠ G.rightExponent q := by
        simpa [Function.update_of_ne hqp] using hne
      simpa [Function.update_of_ne hqp] using G.right_exact_of_ne q hq holdNe w hw

@[simp] lemma storePrimeAtZero_primes (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0) :
    (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).primes =
      insert p G.primes := rfl

lemma storePrimeAtZero_residualPrimes_subset (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0) :
    (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).residualPrimes ⊆
      G.residualPrimes := by
  intro q hq
  obtain ⟨e, he, hqFactor, hqFresh⟩ := mem_residualPrimes.mp hq
  exact mem_residualPrimes.mpr
    ⟨e, he, hqFactor, fun hqG => hqFresh (Finset.mem_insert.mpr (Or.inr hqG))⟩

lemma storePrimeAtZero_not_mem_residualPrimes (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0) :
    p ∉ (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).residualPrimes := by
  intro hpResidual
  obtain ⟨_, _, _, hpFresh⟩ := mem_residualPrimes.mp hpResidual
  exact hpFresh (by simp)

lemma storePrimeAtZero_primeFactor_of_ne (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    {q : ℕ} (hqp : q ≠ p) :
    (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).primeFactor q =
      G.primeFactor q := by
  simp [storePrimeAtZero, primeFactor, Function.update_of_ne hqp]

lemma storePrimeAtZero_quality (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0) :
    (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).quality =
      G.quality *
        (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).primeFactor p := by
  let A := G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero
  have hprod : ∏ q ∈ G.primes, A.primeFactor q =
      ∏ q ∈ G.primes, G.primeFactor q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact G.storePrimeAtZero_primeFactor_of_ne p hp hpnew hpNoResidual
      hleftNonzero (fun h => hpnew (h ▸ hq))
  change G.toWeightedGraph.density ^ 10 * G.toWeightedGraph.leftMass *
      G.toWeightedGraph.rightMass * (∏ q ∈ insert p G.primes, A.primeFactor q) =
    (G.toWeightedGraph.density ^ 10 * G.toWeightedGraph.leftMass *
      G.toWeightedGraph.rightMass * ∏ q ∈ G.primes, G.primeFactor q) *
        A.primeFactor p
  rw [Finset.prod_insert hpnew, hprod]
  ring

lemma storePrimeAtZero_quality_le (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hpNoResidual : p ∉ G.residualPrimes)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    G.quality ≤
      (G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).quality := by
  rw [G.storePrimeAtZero_quality p hp hpnew hpNoResidual hleftNonzero]
  exact le_mul_of_one_le_right (G.quality_pos_of_edgeMass_pos hedge).le
    ((G.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero).primeFactor_one_lt hp).le

lemma adjoinPrime_residualPrimes_subset (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) :
    (G.adjoinPrime p hp hpnew a b V W S).residualPrimes ⊆ G.residualPrimes := by
  intro q hq
  obtain ⟨e, he, hqFactor, hqFresh⟩ := mem_residualPrimes.mp hq
  apply mem_residualPrimes.mpr
  refine ⟨e, ?_, hqFactor, ?_⟩
  · change e ∈ (G.induced V W).toWeightedGraph.edges at he
    exact (Finset.mem_filter.mp he).1
  · change q ∉ insert p G.primes at hqFresh
    exact fun hqG => hqFresh (Finset.mem_insert.mpr (Or.inr hqG))

lemma adjoinPrime_not_mem_residualPrimes (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) :
    p ∉ (G.adjoinPrime p hp hpnew a b V W S).residualPrimes := by
  intro hpResidual
  exact residualPrimes_fresh hpResidual (by
    change p ∈ insert p G.primes
    simp)

lemma adjoinPrime_residualPrimes_ssubset (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) (hpResidual : p ∈ G.residualPrimes) :
    (G.adjoinPrime p hp hpnew a b V W S).residualPrimes ⊂ G.residualPrimes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨G.adjoinPrime_residualPrimes_subset p hp hpnew a b V W S, ?_⟩
  intro heq
  apply G.adjoinPrime_not_mem_residualPrimes p hp hpnew a b V W S
  rw [heq]
  exact hpResidual

lemma adjoinPrime_residualPrimes_card_lt (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) (hpResidual : p ∈ G.residualPrimes) :
    (G.adjoinPrime p hp hpnew a b V W S).residualPrimes.card < G.residualPrimes.card := by
  exact Finset.card_lt_card
    (G.adjoinPrime_residualPrimes_ssubset p hp hpnew a b V W S hpResidual)

lemma adjoinPrime_primeFactor_of_ne (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) {q : ℕ} (hqp : q ≠ p) :
    (adjoinPrime G p hp hpnew a b V W S).primeFactor q = G.primeFactor q := by
  simp [adjoinPrime, primeFactor, Function.update_of_ne hqp]

lemma adjoinPrime_quality (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) :
    (adjoinPrime G p hp hpnew a b V W S).quality =
      (G.induced V W).quality *
        (adjoinPrime G p hp hpnew a b V W S).primeFactor p := by
  let A := adjoinPrime G p hp hpnew a b V W S
  have hprod : ∏ q ∈ G.primes, A.primeFactor q =
      ∏ q ∈ G.primes, G.primeFactor q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact adjoinPrime_primeFactor_of_ne G p hp hpnew a b V W S
      (fun h => hpnew (h ▸ hq))
  change (G.induced V W).toWeightedGraph.density ^ 10 *
      (G.induced V W).toWeightedGraph.leftMass *
      (G.induced V W).toWeightedGraph.rightMass *
      (∏ q ∈ insert p G.primes, A.primeFactor q) =
    ((G.induced V W).toWeightedGraph.density ^ 10 *
      (G.induced V W).toWeightedGraph.leftMass *
      (G.induced V W).toWeightedGraph.rightMass *
      ∏ q ∈ G.primes, G.primeFactor q) * A.primeFactor p
  rw [Finset.prod_insert hpnew, hprod]
  ring

def adjoinPrimeGain (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) : ℝ :=
  ((G.induced V W).toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass) ^ 10 *
    (G.toWeightedGraph.leftMass / (G.induced V W).toWeightedGraph.leftMass) ^ 9 *
    (G.toWeightedGraph.rightMass / (G.induced V W).toWeightedGraph.rightMass) ^ 9 *
    (G.adjoinPrime p hp hpnew a b V W S).primeFactor p

lemma adjoinPrime_quality_ratio (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hfiber : 0 < (G.induced V W).toWeightedGraph.edgeMass) :
    (G.adjoinPrime p hp hpnew a b V W S).quality / G.quality =
      G.adjoinPrimeGain p hp hpnew a b V W S := by
  let H := G.induced V W
  let A := G.adjoinPrime p hp hpnew a b V W S
  have hGmassProduct : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hHmassProduct : 0 < H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hfiber H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGleft : G.toWeightedGraph.leftMass ≠ 0 :=
    ne_of_gt (pos_of_mul_pos_left hGmassProduct G.toWeightedGraph.rightMass_nonneg)
  have hGright : G.toWeightedGraph.rightMass ≠ 0 :=
    ne_of_gt (pos_of_mul_pos_right hGmassProduct G.toWeightedGraph.leftMass_nonneg)
  have hHleft : H.toWeightedGraph.leftMass ≠ 0 :=
    ne_of_gt (pos_of_mul_pos_left hHmassProduct H.toWeightedGraph.rightMass_nonneg)
  have hHright : H.toWeightedGraph.rightMass ≠ 0 :=
    ne_of_gt (pos_of_mul_pos_right hHmassProduct H.toWeightedGraph.leftMass_nonneg)
  have hGedge : G.toWeightedGraph.edgeMass ≠ 0 := ne_of_gt hedge
  have hprod : (∏ q ∈ G.primes, G.primeFactor q) ≠ 0 :=
    ne_of_gt G.primeFactorProduct_pos
  rw [G.adjoinPrime_quality p hp hpnew a b V W S]
  have halgebra :
      (((H.toWeightedGraph.edgeMass /
          (H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass)) ^ 10 *
          H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass *
          (∏ q ∈ G.primes, G.primeFactor q)) * A.primeFactor p) /
        ((G.toWeightedGraph.edgeMass /
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) ^ 10 *
          G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass *
          (∏ q ∈ G.primes, G.primeFactor q)) =
      (H.toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass) ^ 10 *
        (G.toWeightedGraph.leftMass / H.toWeightedGraph.leftMass) ^ 9 *
        (G.toWeightedGraph.rightMass / H.toWeightedGraph.rightMass) ^ 9 *
        A.primeFactor p := by
    field_simp [hGleft, hGright, hHleft, hHright, hGedge, hprod]
  simp only [quality, WeightedGraph.density]
  rw [induced_primeFactorProduct]
  simpa [H, A, adjoinPrimeGain] using halgebra

lemma restrictEdges_adjoinPrime_quality_ratio (G : GraphData)
    (E : Finset (ℕ × ℕ)) (p : ℕ) (hp : p.Prime) (hpnew : p ∉ G.primes)
    (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec (G.restrictEdges E) p a b V W)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hfiber : 0 < ((G.restrictEdges E).induced V W).toWeightedGraph.edgeMass) :
    ((G.restrictEdges E).adjoinPrime p hp hpnew a b V W S).quality / G.quality =
      (((G.restrictEdges E).induced V W).toWeightedGraph.edgeMass /
          G.toWeightedGraph.edgeMass) ^ 10 /
        ((((G.restrictEdges E).induced V W).toWeightedGraph.leftMass /
            G.toWeightedGraph.leftMass) ^ 9 *
          (((G.restrictEdges E).induced V W).toWeightedGraph.rightMass /
            G.toWeightedGraph.rightMass) ^ 9) *
        ((G.restrictEdges E).adjoinPrime p hp hpnew a b V W S).primeFactor p := by
  let R := G.restrictEdges E
  let H := R.induced V W
  let A := R.adjoinPrime p hp hpnew a b V W S
  have hGmassProduct : 0 <
      G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hHmassProduct : 0 <
      H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hfiber H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGleft := (pos_of_mul_pos_left hGmassProduct
    G.toWeightedGraph.rightMass_nonneg).ne'
  have hGright := (pos_of_mul_pos_right hGmassProduct
    G.toWeightedGraph.leftMass_nonneg).ne'
  have hHleft := (pos_of_mul_pos_left hHmassProduct
    H.toWeightedGraph.rightMass_nonneg).ne'
  have hHright := (pos_of_mul_pos_right hHmassProduct
    H.toWeightedGraph.leftMass_nonneg).ne'
  have hGedge := hedge.ne'
  have hprod : (∏ q ∈ G.primes, G.primeFactor q) ≠ 0 :=
    ne_of_gt G.primeFactorProduct_pos
  rw [R.adjoinPrime_quality p hp hpnew a b V W S]
  change
    ((H.toWeightedGraph.edgeMass /
        (H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass)) ^ 10 *
        H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass *
        (∏ q ∈ G.primes, G.primeFactor q) * A.primeFactor p) /
      ((G.toWeightedGraph.edgeMass /
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) ^ 10 *
        G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass *
        (∏ q ∈ G.primes, G.primeFactor q)) = _
  dsimp [H, A, R]
  field_simp [hGleft, hGright, hHleft, hHright, hGedge, hprod]

lemma adjoinPrime_compressionStep_of_gain (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W) (hpResidual : p ∈ G.residualPrimes)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hfiber : 0 < (G.induced V W).toWeightedGraph.edgeMass)
    (hgain : 1 ≤ G.adjoinPrimeGain p hp hpnew a b V W S) :
    G.quality ≤ (G.adjoinPrime p hp hpnew a b V W S).quality ∧
      (G.adjoinPrime p hp hpnew a b V W S).residualPrimes.card <
        G.residualPrimes.card := by
  constructor
  · have hratio : 1 ≤
        (G.adjoinPrime p hp hpnew a b V W S).quality / G.quality := by
      rw [G.adjoinPrime_quality_ratio p hp hpnew a b V W S hedge hfiber]
      exact hgain
    have hquality := (le_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
    simpa using hquality
  · exact G.adjoinPrime_residualPrimes_card_lt p hp hpnew a b V W S hpResidual

lemma adjoinPrime_quality_strict (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec G p a b V W)
    (hedge : 0 < (G.induced V W).toWeightedGraph.edgeMass) :
    (G.induced V W).quality <
      (adjoinPrime G p hp hpnew a b V W S).quality := by
  rw [adjoinPrime_quality G p hp hpnew a b V W S]
  exact lt_mul_of_one_lt_right ((G.induced V W).quality_pos_of_edgeMass_pos hedge)
    ((adjoinPrime G p hp hpnew a b V W S).primeFactor_one_lt hp)

def leftValuationFiber (G : GraphData) (p a : ℕ) : Finset ℕ :=
  G.toWeightedGraph.left.filter fun v => multiplicity p v = a

def rightValuationFiber (G : GraphData) (p b : ℕ) : Finset ℕ :=
  G.toWeightedGraph.right.filter fun w => multiplicity p w = b

def leftValuationLevels (G : GraphData) (p : ℕ) : Finset ℕ :=
  G.toWeightedGraph.left.image (multiplicity p)

def rightValuationLevels (G : GraphData) (p : ℕ) : Finset ℕ :=
  G.toWeightedGraph.right.image (multiplicity p)

def leftValuationMass (G : GraphData) (p a : ℕ) : ℝ :=
  ∑ v ∈ G.leftValuationFiber p a, G.toWeightedGraph.weight v

def rightValuationMass (G : GraphData) (p b : ℕ) : ℝ :=
  ∑ w ∈ G.rightValuationFiber p b, G.toWeightedGraph.weight w

def leftPositiveValuationLevels (G : GraphData) (p : ℕ) : Finset ℕ :=
  (G.leftValuationLevels p).filter fun a => 0 < G.leftValuationMass p a

def rightPositiveValuationLevels (G : GraphData) (p : ℕ) : Finset ℕ :=
  (G.rightValuationLevels p).filter fun b => 0 < G.rightValuationMass p b

def leftValuationFraction (G : GraphData) (p a : ℕ) : ℝ :=
  G.leftValuationMass p a / G.toWeightedGraph.leftMass

def rightValuationFraction (G : GraphData) (p b : ℕ) : ℝ :=
  G.rightValuationMass p b / G.toWeightedGraph.rightMass

def valuationFiberEdgeMass (G : GraphData) (p a b : ℕ) : ℝ :=
  (G.induced (G.leftValuationFiber p a) (G.rightValuationFiber p b)).toWeightedGraph.edgeMass

lemma leftValuationMass_nonneg (G : GraphData) (p a : ℕ) :
    0 ≤ G.leftValuationMass p a := by
  exact Finset.sum_nonneg fun v _ => G.toWeightedGraph.weight_nonneg v

lemma rightValuationMass_nonneg (G : GraphData) (p b : ℕ) :
    0 ≤ G.rightValuationMass p b := by
  exact Finset.sum_nonneg fun w _ => G.toWeightedGraph.weight_nonneg w

lemma sum_leftValuationMass (G : GraphData) (p : ℕ) :
    ∑ a ∈ G.leftValuationLevels p, G.leftValuationMass p a =
      G.toWeightedGraph.leftMass := by
  simpa [leftValuationLevels, leftValuationMass, leftValuationFiber,
    WeightedGraph.leftMass] using
    (Finset.sum_fiberwise_of_maps_to
      (s := G.toWeightedGraph.left) (t := G.leftValuationLevels p)
      (g := multiplicity p)
      (fun v hv => Finset.mem_image_of_mem (multiplicity p) hv)
      G.toWeightedGraph.weight)

lemma sum_rightValuationMass (G : GraphData) (p : ℕ) :
    ∑ b ∈ G.rightValuationLevels p, G.rightValuationMass p b =
      G.toWeightedGraph.rightMass := by
  simpa [rightValuationLevels, rightValuationMass, rightValuationFiber,
    WeightedGraph.rightMass] using
    (Finset.sum_fiberwise_of_maps_to
      (s := G.toWeightedGraph.right) (t := G.rightValuationLevels p)
      (g := multiplicity p)
      (fun w hw => Finset.mem_image_of_mem (multiplicity p) hw)
      G.toWeightedGraph.weight)

lemma sum_leftPositiveValuationMass (G : GraphData) (p : ℕ) :
    ∑ a ∈ G.leftPositiveValuationLevels p, G.leftValuationMass p a =
      G.toWeightedGraph.leftMass := by
  calc
    _ = ∑ a ∈ G.leftValuationLevels p, G.leftValuationMass p a := by
      rw [leftPositiveValuationLevels, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hpos : 0 < G.leftValuationMass p a
      · simp [hpos]
      · have hzero : G.leftValuationMass p a = 0 :=
          le_antisymm (not_lt.mp hpos) (G.leftValuationMass_nonneg p a)
        simp [hzero]
    _ = _ := G.sum_leftValuationMass p

lemma sum_rightPositiveValuationMass (G : GraphData) (p : ℕ) :
    ∑ b ∈ G.rightPositiveValuationLevels p, G.rightValuationMass p b =
      G.toWeightedGraph.rightMass := by
  calc
    _ = ∑ b ∈ G.rightValuationLevels p, G.rightValuationMass p b := by
      rw [rightPositiveValuationLevels, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hpos : 0 < G.rightValuationMass p b
      · simp [hpos]
      · have hzero : G.rightValuationMass p b = 0 :=
          le_antisymm (not_lt.mp hpos) (G.rightValuationMass_nonneg p b)
        simp [hzero]
    _ = _ := G.sum_rightValuationMass p

lemma leftMass_pos_of_edgeMass_pos (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass) : 0 < G.toWeightedGraph.leftMass := by
  have hproduct : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  exact pos_of_mul_pos_left hproduct G.toWeightedGraph.rightMass_nonneg

lemma rightMass_pos_of_edgeMass_pos (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass) : 0 < G.toWeightedGraph.rightMass := by
  have hproduct : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  exact pos_of_mul_pos_right hproduct G.toWeightedGraph.leftMass_nonneg

lemma induced_quality_lt_of_smallSets (G : GraphData) (V W : Finset ℕ) (η : ℝ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) (hη : 0 < η)
    (hInduced : 0 < (G.induced V W).toWeightedGraph.edgeMass)
    (hleft : (G.induced V W).toWeightedGraph.leftMass ≤
      η * G.toWeightedGraph.leftMass)
    (hright : (G.induced V W).toWeightedGraph.rightMass ≤
      η * G.toWeightedGraph.rightMass)
    (hlarge : η ^ (9 / 5 : ℝ) * G.toWeightedGraph.edgeMass <
      (G.induced V W).toWeightedGraph.edgeMass) :
    G.quality < (G.induced V W).quality := by
  let H := G.induced V W
  let leftRatio := H.toWeightedGraph.leftMass / G.toWeightedGraph.leftMass
  let rightRatio := H.toWeightedGraph.rightMass / G.toWeightedGraph.rightMass
  let edgeRatio := H.toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass
  have hGleft := G.leftMass_pos_of_edgeMass_pos hedge
  have hGright := G.rightMass_pos_of_edgeMass_pos hedge
  have hHleft := H.leftMass_pos_of_edgeMass_pos hInduced
  have hHright := H.rightMass_pos_of_edgeMass_pos hInduced
  have hleftRatio : 0 < leftRatio := div_pos hHleft hGleft
  have hrightRatio : 0 < rightRatio := div_pos hHright hGright
  have hleftLe : leftRatio ≤ η :=
    (div_le_iff₀ hGleft).2 (by simpa [H] using hleft)
  have hrightLe : rightRatio ≤ η :=
    (div_le_iff₀ hGright).2 (by simpa [H] using hright)
  have hedgeLarge : η ^ (9 / 5 : ℝ) < edgeRatio :=
    (lt_div_iff₀ hedge).2 (by simpa [H] using hlarge)
  have hratio := smallSet_numeric_quality_gain η leftRatio rightRatio edgeRatio
    hη hleftRatio hrightRatio hleftLe hrightLe hedgeLarge
  rw [← G.induced_quality_ratio V W hedge hInduced] at hratio
  exact (one_lt_div₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio

def HasNoSmallSetEdges (G : GraphData) (η : ℝ) : Prop :=
  ∀ A B : Finset ℕ,
    A ⊆ G.toWeightedGraph.left → B ⊆ G.toWeightedGraph.right →
    (G.induced A B).toWeightedGraph.leftMass ≤ η * G.toWeightedGraph.leftMass →
    (G.induced A B).toWeightedGraph.rightMass ≤ η * G.toWeightedGraph.rightMass →
    (G.induced A B).toWeightedGraph.edgeMass ≤
      η ^ (9 / 5 : ℝ) * G.toWeightedGraph.edgeMass

lemma exists_induced_hasNoSmallSetEdges (G : GraphData) (η : ℝ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) (hη : 0 < η) :
    ∃ V W : Finset ℕ,
      V ⊆ G.toWeightedGraph.left ∧ W ⊆ G.toWeightedGraph.right ∧
      0 < (G.induced V W).toWeightedGraph.edgeMass ∧
      G.quality ≤ (G.induced V W).quality ∧
      (G.induced V W).HasNoSmallSetEdges η := by
  let candidates :=
    (G.toWeightedGraph.left.powerset ×ˢ G.toWeightedGraph.right.powerset).filter
      fun pair => 0 < (G.induced pair.1 pair.2).toWeightedGraph.edgeMass
  have hfull : (G.toWeightedGraph.left, G.toWeightedGraph.right) ∈ candidates := by
    simp [candidates, hedge]
  obtain ⟨pair, hpair, hmax⟩ := candidates.exists_max_image
    (fun pair => (G.induced pair.1 pair.2).quality) ⟨_, hfull⟩
  have hpair' := Finset.mem_filter.mp hpair
  have hsubsets := Finset.mem_product.mp hpair'.1
  have hV : pair.1 ⊆ G.toWeightedGraph.left := Finset.mem_powerset.mp hsubsets.1
  have hW : pair.2 ⊆ G.toWeightedGraph.right := Finset.mem_powerset.mp hsubsets.2
  have hpositive : 0 < (G.induced pair.1 pair.2).toWeightedGraph.edgeMass := hpair'.2
  have hquality : G.quality ≤ (G.induced pair.1 pair.2).quality := by
    simpa using hmax _ hfull
  refine ⟨pair.1, pair.2, hV, hW, hpositive, hquality, ?_⟩
  intro A B hA hB hleft hright
  by_contra hnot
  have hlarge : η ^ (9 / 5 : ℝ) *
      (G.induced pair.1 pair.2).toWeightedGraph.edgeMass <
      ((G.induced pair.1 pair.2).induced A B).toWeightedGraph.edgeMass :=
    lt_of_not_ge hnot
  have hnestedPositive :
      0 < ((G.induced pair.1 pair.2).induced A B).toWeightedGraph.edgeMass := by
    exact lt_of_le_of_lt
      (mul_nonneg (Real.rpow_nonneg hη.le _)
        (G.induced pair.1 pair.2).toWeightedGraph.edgeMass_nonneg)
      hlarge
  have hAoriginal : A ⊆ G.toWeightedGraph.left := by
    intro v hv
    exact (Finset.mem_inter.mp (hA hv)).1
  have hBoriginal : B ⊆ G.toWeightedGraph.right := by
    intro w hw
    exact (Finset.mem_inter.mp (hB hw)).1
  have hnestedEq : (G.induced pair.1 pair.2).induced A B = G.induced A B :=
    G.induced_induced pair.1 pair.2 A B hA hB
  have hnestedCandidate : (A, B) ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hAoriginal, Finset.mem_powerset.mpr hBoriginal⟩, ?_⟩
    rw [← hnestedEq]
    exact hnestedPositive
  have himprove :
      (G.induced pair.1 pair.2).quality <
        ((G.induced pair.1 pair.2).induced A B).quality :=
    (G.induced pair.1 pair.2).induced_quality_lt_of_smallSets A B η
      hpositive hη hnestedPositive hleft hright hlarge
  have hbounded := hmax (A, B) hnestedCandidate
  rw [← hnestedEq] at hbounded
  exact (not_lt_of_ge hbounded) himprove

lemma sum_leftValuationFraction (G : GraphData) (p : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∑ a ∈ G.leftPositiveValuationLevels p, G.leftValuationFraction p a = 1 := by
  simp_rw [leftValuationFraction]
  rw [← Finset.sum_div, G.sum_leftPositiveValuationMass p,
    div_self (G.leftMass_pos_of_edgeMass_pos hedge).ne']

lemma sum_rightValuationFraction (G : GraphData) (p : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∑ b ∈ G.rightPositiveValuationLevels p, G.rightValuationFraction p b = 1 := by
  simp_rw [rightValuationFraction]
  rw [← Finset.sum_div, G.sum_rightPositiveValuationMass p,
    div_self (G.rightMass_pos_of_edgeMass_pos hedge).ne']

@[simp] lemma mem_valuationFiber_edges (G : GraphData) (p a b : ℕ)
    (e : ℕ × ℕ) :
    e ∈ (G.induced (G.leftValuationFiber p a)
      (G.rightValuationFiber p b)).toWeightedGraph.edges ↔
      e ∈ G.toWeightedGraph.edges ∧
        multiplicity p e.1 = a ∧ multiplicity p e.2 = b := by
  constructor
  · intro he
    have heFilter := Finset.mem_filter.mp he
    have heLeft := Finset.mem_filter.mp heFilter.2.1
    have heRight := Finset.mem_filter.mp heFilter.2.2
    exact ⟨heFilter.1, heLeft.2, heRight.2⟩
  · rintro ⟨he, heLeft, heRight⟩
    exact Finset.mem_filter.mpr
      ⟨he,
        Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_fst_mem e he, heLeft⟩,
        Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_snd_mem e he, heRight⟩⟩

lemma valuationFiberEdgeMass_nonneg (G : GraphData) (p a b : ℕ) :
    0 ≤ G.valuationFiberEdgeMass p a b :=
  (G.induced (G.leftValuationFiber p a)
    (G.rightValuationFiber p b)).toWeightedGraph.edgeMass_nonneg

lemma sum_valuationFiberEdgeMass (G : GraphData) (p : ℕ) :
    ∑ a ∈ G.leftValuationLevels p, ∑ b ∈ G.rightValuationLevels p,
      G.valuationFiberEdgeMass p a b = G.toWeightedGraph.edgeMass := by
  let edgeWeight := fun e : ℕ × ℕ =>
    G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2
  have hmap : ∀ e ∈ G.toWeightedGraph.edges,
      (multiplicity p e.1, multiplicity p e.2) ∈
        G.leftValuationLevels p ×ˢ G.rightValuationLevels p := by
    intro e he
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr
          ⟨e.1, G.toWeightedGraph.edge_fst_mem e he, rfl⟩,
        Finset.mem_image.mpr
          ⟨e.2, G.toWeightedGraph.edge_snd_mem e he, rfl⟩⟩
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := G.toWeightedGraph.edges)
    (t := G.leftValuationLevels p ×ˢ G.rightValuationLevels p)
    (g := fun e => (multiplicity p e.1, multiplicity p e.2)) hmap edgeWeight
  rw [Finset.sum_product] at hsum
  have hfiber (a b : ℕ) :
      G.valuationFiberEdgeMass p a b =
        ∑ e ∈ G.toWeightedGraph.edges with
          (multiplicity p e.1, multiplicity p e.2) = (a, b), edgeWeight e := by
    unfold valuationFiberEdgeMass WeightedGraph.edgeMass
    apply Finset.sum_congr
    · ext e
      simp [Prod.ext_iff]
    · intro e he
      rfl
  calc
    _ = ∑ a ∈ G.leftValuationLevels p, ∑ b ∈ G.rightValuationLevels p,
        ∑ e ∈ G.toWeightedGraph.edges with
          (multiplicity p e.1, multiplicity p e.2) = (a, b), edgeWeight e := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hfiber a b
    _ = _ := hsum

lemma sum_right_valuationFiberEdgeMass (G : GraphData) (p a : ℕ) :
    ∑ b ∈ G.rightValuationLevels p, G.valuationFiberEdgeMass p a b =
      (G.induced (G.leftValuationFiber p a) G.toWeightedGraph.right).toWeightedGraph.edgeMass := by
  let H := G.induced (G.leftValuationFiber p a) G.toWeightedGraph.right
  let edgeWeight := fun e : ℕ × ℕ =>
    G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2
  have hmap : ∀ e ∈ H.toWeightedGraph.edges,
      multiplicity p e.2 ∈ G.rightValuationLevels p := by
    intro e he
    exact Finset.mem_image.mpr
      ⟨e.2, (Finset.mem_inter.mp (H.toWeightedGraph.edge_snd_mem e he)).1, rfl⟩
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := H.toWeightedGraph.edges) (t := G.rightValuationLevels p)
    (g := fun e => multiplicity p e.2) hmap edgeWeight
  have hfiber (b : ℕ) :
      G.valuationFiberEdgeMass p a b =
        ∑ e ∈ H.toWeightedGraph.edges with multiplicity p e.2 = b, edgeWeight e := by
    unfold valuationFiberEdgeMass WeightedGraph.edgeMass
    apply Finset.sum_congr
    · ext e
      simp only [H, GraphData.induced, WeightedGraph.induced, Finset.mem_filter]
      constructor
      · rintro ⟨he, heLeft, heRight⟩
        exact ⟨⟨he, heLeft, G.toWeightedGraph.edge_snd_mem e he⟩,
          (Finset.mem_filter.mp heRight).2⟩
      · rintro ⟨⟨he, heLeft, _⟩, heRight⟩
        exact ⟨he, heLeft, Finset.mem_filter.mpr
          ⟨G.toWeightedGraph.edge_snd_mem e he, heRight⟩⟩
    · intro e he
      rfl
  calc
    _ = ∑ b ∈ G.rightValuationLevels p,
        ∑ e ∈ H.toWeightedGraph.edges with multiplicity p e.2 = b, edgeWeight e := by
      apply Finset.sum_congr rfl
      intro b hb
      exact hfiber b
    _ = H.toWeightedGraph.edgeMass := by
      change (∑ b ∈ G.rightValuationLevels p,
        ∑ e ∈ H.toWeightedGraph.edges with multiplicity p e.2 = b, edgeWeight e) =
          ∑ e ∈ H.toWeightedGraph.edges, edgeWeight e
      exact hsum

lemma induced_leftMass_leftValuationFiber (G : GraphData) (p a b : ℕ) :
    (G.induced (G.leftValuationFiber p a)
      (G.rightValuationFiber p b)).toWeightedGraph.leftMass =
        G.leftValuationMass p a := by
  change (∑ v ∈ G.toWeightedGraph.left ∩ G.leftValuationFiber p a,
      G.toWeightedGraph.weight v) = G.leftValuationMass p a
  have hsubset : G.leftValuationFiber p a ⊆ G.toWeightedGraph.left := by
    intro v hv
    exact (Finset.mem_filter.mp hv).1
  rw [Finset.inter_eq_right.mpr hsubset]
  rfl

lemma induced_rightMass_rightValuationFiber (G : GraphData) (p a b : ℕ) :
    (G.induced (G.leftValuationFiber p a)
      (G.rightValuationFiber p b)).toWeightedGraph.rightMass =
        G.rightValuationMass p b := by
  change (∑ w ∈ G.toWeightedGraph.right ∩ G.rightValuationFiber p b,
      G.toWeightedGraph.weight w) = G.rightValuationMass p b
  have hsubset : G.rightValuationFiber p b ⊆ G.toWeightedGraph.right := by
    intro w hw
    exact (Finset.mem_filter.mp hw).1
  rw [Finset.inter_eq_right.mpr hsubset]
  rfl

lemma valuationFiberEdgeMass_eq_zero_of_leftMass_eq_zero (G : GraphData)
    (p a b : ℕ) (hzero : G.leftValuationMass p a = 0) :
    G.valuationFiberEdgeMass p a b = 0 := by
  let H := G.induced (G.leftValuationFiber p a) (G.rightValuationFiber p b)
  have hleft : H.toWeightedGraph.leftMass = 0 := by
    simpa [H, hzero] using G.induced_leftMass_leftValuationFiber p a b
  have hle := H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  rw [hleft, zero_mul] at hle
  exact le_antisymm hle H.toWeightedGraph.edgeMass_nonneg

lemma valuationFiberEdgeMass_eq_zero_of_rightMass_eq_zero (G : GraphData)
    (p a b : ℕ) (hzero : G.rightValuationMass p b = 0) :
    G.valuationFiberEdgeMass p a b = 0 := by
  let H := G.induced (G.leftValuationFiber p a) (G.rightValuationFiber p b)
  have hright : H.toWeightedGraph.rightMass = 0 := by
    simpa [H, hzero] using G.induced_rightMass_rightValuationFiber p a b
  have hle := H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  rw [hright, mul_zero] at hle
  exact le_antisymm hle H.toWeightedGraph.edgeMass_nonneg

lemma sum_rightPositive_valuationFiberEdgeMass (G : GraphData) (p a : ℕ) :
    ∑ b ∈ G.rightPositiveValuationLevels p, G.valuationFiberEdgeMass p a b =
      (G.induced (G.leftValuationFiber p a) G.toWeightedGraph.right).toWeightedGraph.edgeMass := by
  calc
    _ = ∑ b ∈ G.rightValuationLevels p, G.valuationFiberEdgeMass p a b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b hb hbNot
      have hnotpos : ¬ 0 < G.rightValuationMass p b := by
        intro hpos
        exact hbNot (Finset.mem_filter.mpr ⟨hb, hpos⟩)
      exact G.valuationFiberEdgeMass_eq_zero_of_rightMass_eq_zero p a b
        (le_antisymm (not_lt.mp hnotpos) (G.rightValuationMass_nonneg p b))
    _ = _ := G.sum_right_valuationFiberEdgeMass p a

lemma sum_positiveValuationFiberEdgeMass (G : GraphData) (p : ℕ) :
    ∑ a ∈ G.leftPositiveValuationLevels p,
      ∑ b ∈ G.rightPositiveValuationLevels p, G.valuationFiberEdgeMass p a b =
        G.toWeightedGraph.edgeMass := by
  calc
    _ = ∑ a ∈ G.leftPositiveValuationLevels p,
        ∑ b ∈ G.rightValuationLevels p, G.valuationFiberEdgeMass p a b := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b hb hbNot
      have hnotpos : ¬0 < G.rightValuationMass p b := by
        intro hpos
        exact hbNot (Finset.mem_filter.mpr ⟨hb, hpos⟩)
      exact G.valuationFiberEdgeMass_eq_zero_of_rightMass_eq_zero p a b
        (le_antisymm (not_lt.mp hnotpos) (G.rightValuationMass_nonneg p b))
    _ = ∑ a ∈ G.leftValuationLevels p,
        ∑ b ∈ G.rightValuationLevels p, G.valuationFiberEdgeMass p a b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha haNot
      have hnotpos : ¬0 < G.leftValuationMass p a := by
        intro hpos
        exact haNot (Finset.mem_filter.mpr ⟨ha, hpos⟩)
      have hzero : G.leftValuationMass p a = 0 :=
        le_antisymm (not_lt.mp hnotpos) (G.leftValuationMass_nonneg p a)
      apply Finset.sum_eq_zero
      intro b hb
      exact G.valuationFiberEdgeMass_eq_zero_of_leftMass_eq_zero p a b hzero
    _ = _ := G.sum_valuationFiberEdgeMass p

lemma sum_valuationFractionProducts (G : GraphData) (p : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∑ ab ∈ G.leftPositiveValuationLevels p ×ˢ G.rightPositiveValuationLevels p,
      G.leftValuationFraction p ab.1 * G.rightValuationFraction p ab.2 = 1 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, G.sum_leftValuationFraction p hedge,
    G.sum_rightValuationFraction p hedge, one_mul]

lemma sum_normalizedValuationFiberEdgeMass (G : GraphData) (p : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∑ ab ∈ G.leftPositiveValuationLevels p ×ˢ G.rightPositiveValuationLevels p,
      G.valuationFiberEdgeMass p ab.1 ab.2 / G.toWeightedGraph.edgeMass = 1 := by
  calc
    _ = (∑ ab ∈ G.leftPositiveValuationLevels p ×ˢ G.rightPositiveValuationLevels p,
        G.valuationFiberEdgeMass p ab.1 ab.2) / G.toWeightedGraph.edgeMass := by
      rw [Finset.sum_div]
    _ = (∑ a ∈ G.leftPositiveValuationLevels p,
        ∑ b ∈ G.rightPositiveValuationLevels p,
          G.valuationFiberEdgeMass p a b) / G.toWeightedGraph.edgeMass := by
      rw [Finset.sum_product]
    _ = 1 := by
      rw [G.sum_positiveValuationFiberEdgeMass p, div_self hedge.ne']

lemma exists_weightedValuationFiber (G : GraphData) (p : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∃ a ∈ G.leftPositiveValuationLevels p,
      ∃ b ∈ G.rightPositiveValuationLevels p,
        G.leftValuationFraction p a * G.rightValuationFraction p b ≤
          G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass := by
  let pairs := G.leftPositiveValuationLevels p ×ˢ G.rightPositiveValuationLevels p
  have hpairs : pairs.Nonempty := by
    by_contra hempty
    have hzero : pairs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hsum := G.sum_valuationFractionProducts p hedge
    rw [show G.leftPositiveValuationLevels p ×ˢ G.rightPositiveValuationLevels p = pairs
      by rfl, hzero] at hsum
    simp at hsum
  have hsumLe :
      ∑ ab ∈ pairs,
          G.leftValuationFraction p ab.1 * G.rightValuationFraction p ab.2 ≤
        ∑ ab ∈ pairs,
          G.valuationFiberEdgeMass p ab.1 ab.2 / G.toWeightedGraph.edgeMass := by
    rw [show pairs = G.leftPositiveValuationLevels p ×ˢ G.rightPositiveValuationLevels p
      by rfl, G.sum_valuationFractionProducts p hedge,
      G.sum_normalizedValuationFiberEdgeMass p hedge]
  obtain ⟨ab, hab, habBound⟩ := Finset.exists_le_of_sum_le hpairs hsumLe
  exact ⟨ab.1, (Finset.mem_product.mp hab).1, ab.2,
    (Finset.mem_product.mp hab).2, habBound⟩

lemma sum_mul_rpow_nine_tenths_le_max_rpow_two_fifths
    (s : Finset ℕ) (α β : ℕ → ℝ) (γ : ℝ)
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαsum : ∑ k ∈ s, α k = 1) (hβsum : ∑ k ∈ s, β k = 1)
    (hγ : 0 ≤ γ) (hmax : ∀ k ∈ s, α k * β k ≤ γ) :
    ∑ k ∈ s, (α k * β k) ^ (9 / 10 : ℝ) ≤ γ ^ (2 / 5 : ℝ) := by
  have hterm (k : ℕ) (hk : k ∈ s) :
      (α k * β k) ^ (9 / 10 : ℝ) ≤
        γ ^ (2 / 5 : ℝ) * (√(α k) * √(β k)) := by
    have hprod : 0 ≤ α k * β k := mul_nonneg (hα k) (hβ k)
    by_cases hzero : α k * β k = 0
    · rw [hzero, Real.zero_rpow (by norm_num)]
      exact mul_nonneg (Real.rpow_nonneg hγ _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hpos : 0 < α k * β k := lt_of_le_of_ne hprod (Ne.symm hzero)
      calc
        (α k * β k) ^ (9 / 10 : ℝ) =
            (α k * β k) ^ (2 / 5 : ℝ) * (α k * β k) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hpos]
              congr 2
              norm_num
        _ ≤ γ ^ (2 / 5 : ℝ) * (α k * β k) ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hprod (hmax k hk) (by norm_num))
            (Real.rpow_nonneg hprod _)
        _ = γ ^ (2 / 5 : ℝ) * (√(α k) * √(β k)) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (hα k)]
  calc
    _ ≤ ∑ k ∈ s, γ ^ (2 / 5 : ℝ) * (√(α k) * √(β k)) := by
      exact Finset.sum_le_sum fun k hk => hterm k hk
    _ = γ ^ (2 / 5 : ℝ) * ∑ k ∈ s, √(α k) * √(β k) := by
      rw [Finset.mul_sum]
    _ ≤ γ ^ (2 / 5 : ℝ) *
        (√(∑ k ∈ s, α k) * √(∑ k ∈ s, β k)) := by
      exact mul_le_mul_of_nonneg_left
        (Real.sum_sqrt_mul_sqrt_le s hα hβ) (Real.rpow_nonneg hγ _)
    _ = γ ^ (2 / 5 : ℝ) := by rw [hαsum, hβsum]; norm_num

lemma rpow_two_fifths_add_two_fifths_one_sub_le_one (x : ℝ) (hx : 0 ≤ x) :
    x ^ (2 / 5 : ℝ) + (2 / 5 : ℝ) * (1 - x) ≤ 1 := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (2 / 5 : ℝ)) (w₂ := (3 / 5 : ℝ))
    (p₁ := x) (p₂ := 1) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
  norm_num at hamgm ⊢
  linarith

lemma two_rpow_neg_one_twentieth_le :
    (2 : ℝ) ^ (-1 / 20 : ℝ) ≤ 49 / 50 := by
  let q : ℝ := (2 : ℝ) ^ (1 / 20 : ℝ)
  have hqpow : q ^ 20 = 2 := by
    simpa [q, one_div] using Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := 20)
      (by norm_num) (by norm_num)
  have hrpow : ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ 20 = 1 / 2 := by
    rw [show (-1 / 20 : ℝ) = -(1 / 20 : ℝ) by ring,
      Real.rpow_neg (by norm_num)]
    change q⁻¹ ^ 20 = 1 / 2
    rw [inv_pow, hqpow]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : 0 ≤ (49 / 50 : ℝ))
    (by norm_num : 20 ≠ 0)).mp
  rw [hrpow]
  norm_num

lemma tsum_two_rpow_neg_one_twentieth_le :
    ∑' n : ℕ, ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ n ≤ 50 := by
  let r : ℝ := (2 : ℝ) ^ (-1 / 20 : ℝ)
  have hrpos : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrsum := tsum_geometric_of_norm_lt_one (K := ℝ) (ξ := r)
    (by simpa [Real.norm_of_nonneg hrpos])
  rw [hrsum]
  have hrle : r ≤ 49 / 50 := by simpa [r] using two_rpow_neg_one_twentieth_le
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (sub_pos.mpr hrlt)).2
  nlinarith

def valuationDistance (k l : ℕ) : ℕ := (k - l) + (l - k)

lemma valuationDistance_of_lt {k l : ℕ} (h : l < k) :
    valuationDistance k l = k - l := by
  simp [valuationDistance, Nat.sub_eq_zero_of_le h.le]

lemma valuationDistance_of_gt {k l : ℕ} (h : k < l) :
    valuationDistance k l = l - k := by
  simp [valuationDistance, Nat.sub_eq_zero_of_le h.le]

lemma valuationKernel_eq_pow (k l : ℕ) :
    1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) =
      ((2 : ℝ) ^ (-1 / 20 : ℝ)) ^ valuationDistance k l := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

lemma sum_valuationKernel_lt_le (s : Finset ℕ) (k : ℕ) :
    ∑ l ∈ s.filter (fun l => l < k),
        1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤ 50 := by
  let r : ℝ := (2 : ℝ) ^ (-1 / 20 : ℝ)
  let t := s.filter (fun l => l < k)
  have hinj : Set.InjOn (fun l : ℕ => k - l) (t : Set ℕ) := by
    intro a ha b hb hab
    have hak : a ≤ k := (Finset.mem_filter.mp ha).2.le
    have hbk : b ≤ k := (Finset.mem_filter.mp hb).2.le
    change k - a = k - b at hab
    omega
  calc
    _ = ∑ l ∈ t, r ^ (k - l) := by
      apply Finset.sum_congr
      · rfl
      · intro l hl
        rw [valuationKernel_eq_pow, valuationDistance_of_lt (Finset.mem_filter.mp hl).2]
    _ = ∑ d ∈ t.image (fun l : ℕ => k - l), r ^ d := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑' d : ℕ, r ^ d := by
      apply Summable.sum_le_tsum
      · intro d hd
        exact pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) _
      · exact summable_geometric_of_lt_one
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    _ ≤ 50 := by
      simpa [r] using tsum_two_rpow_neg_one_twentieth_le

lemma sum_valuationKernel_gt_le (s : Finset ℕ) (k : ℕ) :
    ∑ l ∈ s.filter (fun l => k < l),
        1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤ 50 := by
  let r : ℝ := (2 : ℝ) ^ (-1 / 20 : ℝ)
  let t := s.filter (fun l => k < l)
  have hinj : Set.InjOn (fun l : ℕ => l - k) (t : Set ℕ) := by
    intro a ha b hb hab
    have hka : k ≤ a := (Finset.mem_filter.mp ha).2.le
    have hkb : k ≤ b := (Finset.mem_filter.mp hb).2.le
    change a - k = b - k at hab
    omega
  calc
    _ = ∑ l ∈ t, r ^ (l - k) := by
      apply Finset.sum_congr
      · rfl
      · intro l hl
        rw [valuationKernel_eq_pow, valuationDistance_of_gt (Finset.mem_filter.mp hl).2]
    _ = ∑ d ∈ t.image (fun l : ℕ => l - k), r ^ d := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑' d : ℕ, r ^ d := by
      apply Summable.sum_le_tsum
      · intro d hd
        exact pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) _
      · exact summable_geometric_of_lt_one
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    _ ≤ 50 := by
      simpa [r] using tsum_two_rpow_neg_one_twentieth_le

lemma sum_valuationKernel_ne_le (s : Finset ℕ) (k : ℕ) :
    ∑ l ∈ s.filter (fun l => l ≠ k),
        1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤ 100 := by
  let below := s.filter (fun l => l < k)
  let above := s.filter (fun l => k < l)
  have hsplit : s.filter (fun l => l ≠ k) = below ∪ above := by
    ext l
    simp only [below, above, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hl, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hl, hlt⟩
      · exact Or.inr ⟨hl, hgt⟩
    · rintro (⟨hl, hlt⟩ | ⟨hl, hgt⟩)
      · exact ⟨hl, ne_of_lt hlt⟩
      · exact ⟨hl, ne_of_gt hgt⟩
  have hdisjoint : Disjoint below above := by
    rw [Finset.disjoint_left]
    intro l hbelow habove
    exact (not_lt_of_ge (Finset.mem_filter.mp habove).2.le)
      (Finset.mem_filter.mp hbelow).2
  rw [hsplit, Finset.sum_union hdisjoint]
  have hbelow := sum_valuationKernel_lt_le s k
  have habove := sum_valuationKernel_gt_le s k
  dsimp [below, above] at hbelow habove ⊢
  linarith

lemma valuationDistance_comm (k l : ℕ) : valuationDistance k l = valuationDistance l k := by
  simp [valuationDistance, add_comm]

lemma sum_left_offDiagonalDefect_le (s t : Finset ℕ) (D : ℕ → ℝ)
    (hD : ∀ k ∈ s, 0 ≤ D k) :
    ∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
        D k / (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) ≤
      (1 / 10 : ℝ) * ∑ k ∈ s, D k := by
  calc
    _ ≤ ∑ k ∈ s, D k / 10 := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ = D k / 1000 *
            ∑ l ∈ t.filter (fun l => l ≠ k),
              1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          ring
        _ ≤ D k / 1000 * 100 := by
          exact mul_le_mul_of_nonneg_left (sum_valuationKernel_ne_le t k)
            (div_nonneg (hD k hk) (by norm_num))
        _ = D k / 10 := by ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma sum_right_offDiagonalDefect_le (s t : Finset ℕ) (D : ℕ → ℝ)
    (hD : ∀ k ∈ t, 0 ≤ D k) :
    ∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
        D l / (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) ≤
      (1 / 10 : ℝ) * ∑ l ∈ t, D l := by
  calc
    _ = ∑ l ∈ t, ∑ k ∈ s.filter (fun k => k ≠ l),
        D l / (1000 * (2 : ℝ) ^ ((valuationDistance l k : ℝ) / 20)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro k hk
      rw [valuationDistance_comm]
      by_cases hkl : k = l
      · subst l
        simp
      · simp [hkl, Ne.symm hkl]
    _ ≤ (1 / 10 : ℝ) * ∑ l ∈ t, D l :=
      sum_left_offDiagonalDefect_le t s D hD

lemma sum_offDiagonalDefect_le (s t u : Finset ℕ) (D : ℕ → ℝ)
    (hsu : s ⊆ u) (htu : t ⊆ u) (hD : ∀ k ∈ u, 0 ≤ D k) :
    ∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
        (D k + D l) /
          (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) ≤
      (1 / 5 : ℝ) * ∑ i ∈ u, D i := by
  have hsplit :
      (∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
          (D k + D l) /
            (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) =
        (∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
          D k / (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) +
        (∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
          D l / (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) := by
    simp_rw [add_div, Finset.sum_add_distrib]
  rw [hsplit]
  have hleft := sum_left_offDiagonalDefect_le s t D
    (fun k hk => hD k (hsu hk))
  have hright := sum_right_offDiagonalDefect_le s t D
    (fun l hl => hD l (htu hl))
  have hs : ∑ k ∈ s, D k ≤ ∑ i ∈ u, D i := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsu (fun i hiu his => hD i hiu)
  have ht : ∑ l ∈ t, D l ≤ ∑ i ∈ u, D i := by
    exact Finset.sum_le_sum_of_subset_of_nonneg htu (fun i hiu hit => hD i hiu)
  nlinarith


lemma sum_probabilityDefect (u : Finset ℕ) (α β : ℕ → ℝ)
    (hαsum : ∑ k ∈ u, α k = 1) (hβsum : ∑ k ∈ u, β k = 1) :
    ∑ k ∈ u, (α k * (1 - β k) + β k * (1 - α k)) =
      2 * (1 - ∑ k ∈ u, α k * β k) := by
  simp_rw [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hαsum, hβsum]
  have hcomm : (∑ x ∈ u, β x * α x) = ∑ x ∈ u, α x * β x := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hcomm]
  ring

lemma probabilityDefect_nonneg (u : Finset ℕ) (α β : ℕ → ℝ)
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαsum : ∑ k ∈ u, α k = 1) (hβsum : ∑ k ∈ u, β k = 1) :
    ∀ k ∈ u, 0 ≤ α k * (1 - β k) + β k * (1 - α k) := by
  intro k hk
  have hαle : α k ≤ 1 := by
    calc
      α k ≤ ∑ i ∈ u, α i := by
        exact Finset.single_le_sum (fun i hi => hα i) hk
      _ = 1 := hαsum
  have hβle : β k ≤ 1 := by
    calc
      β k ≤ ∑ i ∈ u, β i := by
        exact Finset.single_le_sum (fun i hi => hβ i) hk
      _ = 1 := hβsum
  exact add_nonneg
    (mul_nonneg (hα k) (sub_nonneg.mpr hβle))
    (mul_nonneg (hβ k) (sub_nonneg.mpr hαle))

lemma sum_offDiagonalProbabilityDefect_le (s t u : Finset ℕ) (α β : ℕ → ℝ)
    (hsu : s ⊆ u) (htu : t ⊆ u)
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαsum : ∑ k ∈ u, α k = 1) (hβsum : ∑ k ∈ u, β k = 1) :
    ∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
        (α k * (1 - β k) + β k * (1 - α k) +
          (α l * (1 - β l) + β l * (1 - α l))) /
          (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) ≤
      (2 / 5 : ℝ) * (1 - ∑ i ∈ u, α i * β i) := by
  let D := fun i => α i * (1 - β i) + β i * (1 - α i)
  calc
    _ ≤ (1 / 5 : ℝ) * ∑ i ∈ u, D i := by
      exact sum_offDiagonalDefect_le s t u D hsu htu
        (probabilityDefect_nonneg u α β hα hβ hαsum hβsum)
    _ = _ := by
      rw [sum_probabilityDefect u α β hαsum hβsum]
      ring


lemma sum_diagonal_le_union (s t u : Finset ℕ) (f : ℕ → ℝ)
    (hsu : s ⊆ u) (hfu : ∀ k ∈ u, 0 ≤ f k) :
    ∑ k ∈ s, ∑ _l ∈ t.filter (fun l => l = k), f k ≤ ∑ k ∈ u, f k := by
  calc
    _ ≤ ∑ k ∈ s, f k := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hkt : k ∈ t
      · simp [Finset.filter_eq', hkt]
      · simpa [Finset.filter_eq', hkt] using hfu k (hsu hk)
    _ ≤ _ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsu
        (fun k hku hnot => hfu k hku)


lemma exists_diagonal_or_offDiagonal_edge_bound
    (s t u : Finset ℕ) (α β : ℕ → ℝ) (edge : ℕ → ℕ → ℝ)
    (hsu : s ⊆ u) (htu : t ⊆ u)
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hαsum : ∑ k ∈ u, α k = 1) (hβsum : ∑ k ∈ u, β k = 1)
    (hedgesum : ∑ kl ∈ s ×ˢ t, edge kl.1 kl.2 = 1) :
    ∃ k ∈ s, ∃ l ∈ t,
      (if k = l then (α k * β k) ^ (9 / 10 : ℝ)
        else
          (α k * (1 - β k) + β k * (1 - α k) +
            α l * (1 - β l) + β l * (1 - α l)) /
            (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) ≤ edge k l := by
  let α' := α
  let β' := β
  let diagonal := fun k => α' k * β' k
  let defect := fun k => α' k * (1 - β' k) + β' k * (1 - α' k)
  let threshold := fun kl : ℕ × ℕ =>
    if kl.1 = kl.2 then diagonal kl.1 ^ (9 / 10 : ℝ)
    else (defect kl.1 + defect kl.2) /
      (1000 * (2 : ℝ) ^ ((valuationDistance kl.1 kl.2 : ℝ) / 20))
  have hα' : ∀ k, 0 ≤ α' k := hα
  have hβ' : ∀ k, 0 ≤ β' k := hβ
  have hpairs : (s ×ˢ t).Nonempty := by
    by_contra hempty
    have hzero : s ×ˢ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [hzero] at hedgesum
    simp at hedgesum
  by_contra hnone
  push Not at hnone
  have hstrict :
      (∑ kl ∈ s ×ˢ t, edge kl.1 kl.2) < ∑ kl ∈ s ×ˢ t, threshold kl := by
    apply Finset.sum_lt_sum_of_nonempty hpairs
    intro kl hkl
    have hmem := Finset.mem_product.mp hkl
    simpa [threshold, diagonal, defect, α', β', add_assoc] using
      hnone kl.1 hmem.1 kl.2 hmem.2
  have hdiagNonneg : ∀ k, 0 ≤ diagonal k := fun k => mul_nonneg (hα' k) (hβ' k)
  have hdiagTotalNonneg : 0 ≤ ∑ k ∈ u, diagonal k :=
    Finset.sum_nonneg fun k hk => hdiagNonneg k
  have hdiagMax : ∀ k ∈ u, diagonal k ≤ ∑ i ∈ u, diagonal i := by
    intro k hk
    exact Finset.single_le_sum (fun i hi => hdiagNonneg i) hk
  have hdiagBound :
      ∑ k ∈ u, diagonal k ^ (9 / 10 : ℝ) ≤
        (∑ i ∈ u, diagonal i) ^ (2 / 5 : ℝ) := by
    exact sum_mul_rpow_nine_tenths_le_max_rpow_two_fifths u α' β'
      (∑ i ∈ u, diagonal i) hα' hβ' hαsum hβsum hdiagTotalNonneg hdiagMax
  have hdiagPart :
      ∑ k ∈ s, ∑ l ∈ t.filter (fun l => l = k),
          diagonal k ^ (9 / 10 : ℝ) ≤
        (∑ i ∈ u, diagonal i) ^ (2 / 5 : ℝ) := by
    exact (sum_diagonal_le_union s t u
      (fun k => diagonal k ^ (9 / 10 : ℝ)) hsu
      (fun k hk => Real.rpow_nonneg (hdiagNonneg k) _)).trans hdiagBound
  have hoffdiagPart :
      ∑ k ∈ s, ∑ l ∈ t.filter (fun l => l ≠ k),
          (defect k + defect l) /
            (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) ≤
        (2 / 5 : ℝ) * (1 - ∑ i ∈ u, diagonal i) := by
    exact sum_offDiagonalProbabilityDefect_le s t u α' β' hsu htu
      hα' hβ' hαsum hβsum
  have hthreshold : ∑ kl ∈ s ×ˢ t, threshold kl ≤ 1 := by
    rw [Finset.sum_product]
    change (∑ k ∈ s, ∑ l ∈ t,
      if k = l then diagonal k ^ (9 / 10 : ℝ)
      else (defect k + defect l) /
        (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) ≤ 1
    have hsplit :
        (∑ k ∈ s, ∑ l ∈ t,
          if k = l then diagonal k ^ (9 / 10 : ℝ)
          else (defect k + defect l) /
            (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) =
          (∑ k ∈ s, ∑ l ∈ t.filter (fun l => k = l),
            diagonal k ^ (9 / 10 : ℝ)) +
          (∑ k ∈ s, ∑ l ∈ t.filter (fun l => k ≠ l),
            (defect k + defect l) /
              (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20))) := by
      simp_rw [Finset.sum_ite, Finset.sum_add_distrib]
    rw [hsplit]
    have hdiagPart' :
        ∑ k ∈ s, ∑ l ∈ t.filter (fun l => k = l),
            diagonal k ^ (9 / 10 : ℝ) ≤
          (∑ i ∈ u, diagonal i) ^ (2 / 5 : ℝ) := by
      simpa [eq_comm] using hdiagPart
    have hoffdiagPart' :
        ∑ k ∈ s, ∑ l ∈ t.filter (fun l => k ≠ l),
            (defect k + defect l) /
              (1000 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) ≤
          (2 / 5 : ℝ) * (1 - ∑ i ∈ u, diagonal i) := by
      simpa [ne_eq, eq_comm] using hoffdiagPart
    calc
      _ ≤ (∑ i ∈ u, diagonal i) ^ (2 / 5 : ℝ) +
          (2 / 5 : ℝ) * (1 - ∑ i ∈ u, diagonal i) :=
        add_le_add hdiagPart' hoffdiagPart'
      _ ≤ 1 := rpow_two_fifths_add_two_fifths_one_sub_le_one
        (∑ i ∈ u, diagonal i) hdiagTotalNonneg
  rw [hedgesum] at hstrict
  exact (not_lt_of_ge hthreshold) hstrict


lemma mem_leftPositiveValuationLevels_of_mass_pos (G : GraphData) (p k : ℕ)
    (hpos : 0 < G.leftValuationMass p k) : k ∈ G.leftPositiveValuationLevels p := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpos⟩
  by_contra hk
  have hfiber : G.leftValuationFiber p k = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨v, hv⟩
    have hv' := Finset.mem_filter.mp hv
    exact hk (Finset.mem_image.mpr ⟨v, hv'.1, hv'.2⟩)
  rw [leftValuationMass, hfiber] at hpos
  simp at hpos

lemma mem_rightPositiveValuationLevels_of_mass_pos (G : GraphData) (p k : ℕ)
    (hpos : 0 < G.rightValuationMass p k) : k ∈ G.rightPositiveValuationLevels p := by
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpos⟩
  by_contra hk
  have hfiber : G.rightValuationFiber p k = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨w, hw⟩
    have hw' := Finset.mem_filter.mp hw
    exact hk (Finset.mem_image.mpr ⟨w, hw'.1, hw'.2⟩)
  rw [rightValuationMass, hfiber] at hpos
  simp at hpos

lemma leftValuationFraction_eq_zero_of_not_mem_positive (G : GraphData) (p k : ℕ)
    (hk : k ∉ G.leftPositiveValuationLevels p) : G.leftValuationFraction p k = 0 := by
  have hnotpos : ¬0 < G.leftValuationMass p k := fun hpos =>
    hk (G.mem_leftPositiveValuationLevels_of_mass_pos p k hpos)
  have hzero : G.leftValuationMass p k = 0 :=
    le_antisymm (not_lt.mp hnotpos) (G.leftValuationMass_nonneg p k)
  simp [leftValuationFraction, hzero]

lemma rightValuationFraction_eq_zero_of_not_mem_positive (G : GraphData) (p k : ℕ)
    (hk : k ∉ G.rightPositiveValuationLevels p) : G.rightValuationFraction p k = 0 := by
  have hnotpos : ¬0 < G.rightValuationMass p k := fun hpos =>
    hk (G.mem_rightPositiveValuationLevels_of_mass_pos p k hpos)
  have hzero : G.rightValuationMass p k = 0 :=
    le_antisymm (not_lt.mp hnotpos) (G.rightValuationMass_nonneg p k)
  simp [rightValuationFraction, hzero]

lemma leftValuationFraction_nonneg (G : GraphData) (p k : ℕ) :
    0 ≤ G.leftValuationFraction p k := by
  exact div_nonneg (G.leftValuationMass_nonneg p k) G.toWeightedGraph.leftMass_nonneg

lemma rightValuationFraction_nonneg (G : GraphData) (p k : ℕ) :
    0 ≤ G.rightValuationFraction p k := by
  exact div_nonneg (G.rightValuationMass_nonneg p k) G.toWeightedGraph.rightMass_nonneg

lemma exists_valuationFiber_edge_bound (G : GraphData) (p : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∃ a ∈ G.leftPositiveValuationLevels p,
      ∃ b ∈ G.rightPositiveValuationLevels p,
        (if a = b then
          (G.leftValuationFraction p a * G.rightValuationFraction p a) ^
            (9 / 10 : ℝ)
        else
          (G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
            G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
            G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
            G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)) /
            (1000 * (2 : ℝ) ^ ((valuationDistance a b : ℝ) / 20))) ≤
          G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass := by
  let s := G.leftPositiveValuationLevels p
  let t := G.rightPositiveValuationLevels p
  let u := s ∪ t
  have hsu : s ⊆ u := Finset.subset_union_left
  have htu : t ⊆ u := Finset.subset_union_right
  have hαsum : ∑ k ∈ u, G.leftValuationFraction p k = 1 := by
    calc
      _ = ∑ k ∈ s, G.leftValuationFraction p k := by
        symm
        exact Finset.sum_subset hsu fun k hku hks =>
          G.leftValuationFraction_eq_zero_of_not_mem_positive p k hks
      _ = 1 := G.sum_leftValuationFraction p hedge
  have hβsum : ∑ k ∈ u, G.rightValuationFraction p k = 1 := by
    calc
      _ = ∑ k ∈ t, G.rightValuationFraction p k := by
        symm
        exact Finset.sum_subset htu fun k hku hkt =>
          G.rightValuationFraction_eq_zero_of_not_mem_positive p k hkt
      _ = 1 := G.sum_rightValuationFraction p hedge
  obtain ⟨a, ha, b, hb, hab⟩ := exists_diagonal_or_offDiagonal_edge_bound
    s t u (G.leftValuationFraction p) (G.rightValuationFraction p)
    (fun a b => G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass)
    hsu htu (G.leftValuationFraction_nonneg p) (G.rightValuationFraction_nonneg p)
    hαsum hβsum (G.sum_normalizedValuationFiberEdgeMass p hedge)
  exact ⟨a, ha, b, hb, by simpa [s, t, u, add_assoc] using hab⟩

lemma padicValNat_gcd (p : ℕ) (hp : p.Prime) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    multiplicity p (m.gcd n) = min (multiplicity p m) (multiplicity p n) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hgcd : m.gcd n ≠ 0 := by
    exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm))
  apply le_antisymm
  · apply le_min
    · rw [← padicValNat_dvd_iff_le hm]
      exact dvd_trans ((padicValNat_dvd_iff_le hgcd).2 le_rfl) (Nat.gcd_dvd_left m n)
    · rw [← padicValNat_dvd_iff_le hn]
      exact dvd_trans ((padicValNat_dvd_iff_le hgcd).2 le_rfl) (Nat.gcd_dvd_right m n)
  · rw [← padicValNat_dvd_iff_le hgcd]
    apply Nat.dvd_gcd
    · exact (padicValNat_dvd_iff_le hm).2 (min_le_left _ _)
    · exact (padicValNat_dvd_iff_le hn).2 (min_le_right _ _)

theorem valuationFiberSpec (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) (a b : ℕ) :
    PrimeAdjoinSpec G p a b (leftValuationFiber G p a) (rightValuationFiber G p b) where
  left_dvd := by
    letI : Fact p.Prime := ⟨hp⟩
    intro v hv
    have hvOriginal := (Finset.mem_inter.mp hv).1
    have hvFiber := (Finset.mem_inter.mp hv).2
    have hval := (Finset.mem_filter.mp hvFiber).2
    exact (padicValNat_dvd_iff_le (hleftNonzero v hvOriginal)).2 hval.ge
  right_dvd := by
    letI : Fact p.Prime := ⟨hp⟩
    intro w hw
    have hwOriginal := (Finset.mem_inter.mp hw).1
    have hwFiber := (Finset.mem_inter.mp hw).2
    have hval := (Finset.mem_filter.mp hwFiber).2
    exact (padicValNat_dvd_iff_le (hrightNonzero w hwOriginal)).2 hval.ge
  edge_gcd_exact := by
    intro e he
    have heFilter := Finset.mem_filter.mp he
    have hleft := (Finset.mem_filter.mp heFilter.2.1).2
    have hright := (Finset.mem_filter.mp heFilter.2.2).2
    rw [padicValNat_gcd p hp
      (hleftNonzero e.1 (G.toWeightedGraph.edge_fst_mem e heFilter.1))
      (hrightNonzero e.2 (G.toWeightedGraph.edge_snd_mem e heFilter.1)), hleft, hright]
  left_exact_of_ne := by
    intro _ v hv
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  right_exact_of_ne := by
    intro _ w hw
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2

lemma leftValuationFraction_pos_of_mem (G : GraphData) (p a : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (ha : a ∈ G.leftPositiveValuationLevels p) :
    0 < G.leftValuationFraction p a := by
  exact div_pos (Finset.mem_filter.mp ha).2 (G.leftMass_pos_of_edgeMass_pos hedge)

lemma rightValuationFraction_pos_of_mem (G : GraphData) (p b : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hb : b ∈ G.rightPositiveValuationLevels p) :
    0 < G.rightValuationFraction p b := by
  exact div_pos (Finset.mem_filter.mp hb).2 (G.rightMass_pos_of_edgeMass_pos hedge)

lemma leftValuationFraction_le_one (G : GraphData) (p a : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    G.leftValuationFraction p a ≤ 1 := by
  have hmass : G.leftValuationMass p a ≤ G.toWeightedGraph.leftMass := by
    rw [← G.induced_leftMass_leftValuationFiber p a 0]
    exact G.toWeightedGraph.induced_leftMass_le _ _
  exact (div_le_one₀ (G.leftMass_pos_of_edgeMass_pos hedge)).2 hmass

lemma rightValuationFraction_le_one (G : GraphData) (p b : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    G.rightValuationFraction p b ≤ 1 := by
  have hmass : G.rightValuationMass p b ≤ G.toWeightedGraph.rightMass := by
    rw [← G.induced_rightMass_rightValuationFiber p 0 b]
    exact G.toWeightedGraph.induced_rightMass_le _ _
  exact (div_le_one₀ (G.rightMass_pos_of_edgeMass_pos hedge)).2 hmass

lemma leftValuationFraction_add_le_one (G : GraphData) (p a b : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) (hab : a ≠ b) :
    G.leftValuationFraction p a + G.leftValuationFraction p b ≤ 1 := by
  by_cases ha : a ∈ G.leftPositiveValuationLevels p
  · by_cases hb : b ∈ G.leftPositiveValuationLevels p
    · have hsubset : ({a, b} : Finset ℕ) ⊆ G.leftPositiveValuationLevels p := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ha
        · exact hb
      calc
        G.leftValuationFraction p a + G.leftValuationFraction p b =
            ∑ k ∈ ({a, b} : Finset ℕ), G.leftValuationFraction p k := by
              simp [hab]
        _ ≤ ∑ k ∈ G.leftPositiveValuationLevels p,
            G.leftValuationFraction p k := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun k _ _ => G.leftValuationFraction_nonneg p k)
        _ = 1 := G.sum_leftValuationFraction p hedge
    · rw [G.leftValuationFraction_eq_zero_of_not_mem_positive p b hb, add_zero]
      exact G.leftValuationFraction_le_one p a hedge
  · rw [G.leftValuationFraction_eq_zero_of_not_mem_positive p a ha, zero_add]
    exact G.leftValuationFraction_le_one p b hedge

lemma rightValuationFraction_add_le_one (G : GraphData) (p a b : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) (hab : a ≠ b) :
    G.rightValuationFraction p a + G.rightValuationFraction p b ≤ 1 := by
  by_cases ha : a ∈ G.rightPositiveValuationLevels p
  · by_cases hb : b ∈ G.rightPositiveValuationLevels p
    · have hsubset : ({a, b} : Finset ℕ) ⊆ G.rightPositiveValuationLevels p := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ha
        · exact hb
      calc
        G.rightValuationFraction p a + G.rightValuationFraction p b =
            ∑ k ∈ ({a, b} : Finset ℕ), G.rightValuationFraction p k := by
              simp [hab]
        _ ≤ ∑ k ∈ G.rightPositiveValuationLevels p,
            G.rightValuationFraction p k := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun k _ _ => G.rightValuationFraction_nonneg p k)
        _ = 1 := G.sum_rightValuationFraction p hedge
    · rw [G.rightValuationFraction_eq_zero_of_not_mem_positive p b hb, add_zero]
      exact G.rightValuationFraction_le_one p a hedge
  · rw [G.rightValuationFraction_eq_zero_of_not_mem_positive p a ha, zero_add]
    exact G.rightValuationFraction_le_one p b hedge

lemma natAbs_sub_eq_valuationDistance (a b : ℕ) :
    Int.natAbs ((a : ℤ) - b) = valuationDistance a b := by
  simp only [valuationDistance]
  omega

lemma valuationDistance_pos {a b : ℕ} (hab : a ≠ b) : 0 < valuationDistance a b := by
  simp only [valuationDistance]
  omega

lemma valuationDenominator_pow_ten_le (p d : ℕ) (hp : p.Prime)
    (hd : 6645 ≤ d) :
    ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 10 ≤ (p : ℝ) ^ (d - 3000) := by
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpOne : (1 : ℝ) ≤ p := le_trans (by norm_num) hpReal
  have hsub : 3000 ≤ d := le_trans (by norm_num) hd
  have hdReal : (6645 : ℝ) ≤ d := by exact_mod_cast hd
  have hexponent : (d : ℝ) / 2 ≤ ((d - 3000 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsub]
    linarith only [hdReal]
  calc
    ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 10 = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      calc
        ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ (10 : ℝ) =
            (2 : ℝ) ^ (((d : ℝ) / 20) * 10) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) := by congr 1; ring
    _ ≤ (p : ℝ) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hpReal (by positivity)
    _ ≤ (p : ℝ) ^ ((d - 3000 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hpOne hexponent
    _ = (p : ℝ) ^ (d - 3000) := Real.rpow_natCast _ _

lemma valuationDenominator_pow_eleven_le (p d : ℕ) (hp : p.Prime)
    (hd : 6645 ≤ d) :
    ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 11 ≤ (p : ℝ) ^ (d - 2900) := by
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpOne : (1 : ℝ) ≤ p := le_trans (by norm_num) hpReal
  have hsub : 2900 ≤ d := le_trans (by norm_num) hd
  have hdReal : (6645 : ℝ) ≤ d := by exact_mod_cast hd
  have hexponent : (11 : ℝ) * d / 20 ≤ ((d - 2900 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsub]
    linarith only [hdReal]
  calc
    ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 11 = (2 : ℝ) ^ ((11 : ℝ) * d / 20) := by
      rw [← Real.rpow_natCast]
      calc
        ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ (11 : ℝ) =
            (2 : ℝ) ^ (((d : ℝ) / 20) * 11) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = (2 : ℝ) ^ ((11 : ℝ) * d / 20) := by congr 1; ring
    _ ≤ (p : ℝ) ^ ((11 : ℝ) * d / 20) :=
      Real.rpow_le_rpow (by norm_num) hpReal (by positivity)
    _ ≤ (p : ℝ) ^ ((d - 2900 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hpOne hexponent
    _ = (p : ℝ) ^ (d - 2900) := Real.rpow_natCast _ _

lemma farValuationFiber_numeric_gain (p d : ℕ) (α β e : ℝ)
    (hp : p.Prime) (hd : 6645 ≤ d)
    (hα : 0 < α) (hαOne : α ≤ 1) (hβ : 0 < β)
    (hβSmall : β ≤ (10 ^ 40 : ℝ) / p)
    (he : 1 /
      (300 * (2 : ℝ) ^ ((d : ℝ) / 20) * (p : ℝ) ^ (31 / 30 : ℝ)) < e) :
    2 < e ^ 10 / (α * β) ^ 9 * (p : ℝ) ^ d ∧
      2 < (e / (α * β)) *
        (e ^ 10 / (α * β) ^ 9 * (p : ℝ) ^ d) := by
  let x := α * β
  let z := (2 : ℝ) ^ ((d : ℝ) / 20)
  let t := (p : ℝ) ^ (31 / 30 : ℝ)
  let cap := (10 ^ 40 : ℝ) / p
  let e0 := 1 / (300 * z * t)
  let primePower := (p : ℝ) ^ d
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpPos : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hpReal
  have hpOne : (1 : ℝ) ≤ p := le_trans (by norm_num) hpReal
  have hx : 0 < x := mul_pos hα hβ
  have hcap : 0 < cap := div_pos (by positivity) hpPos
  have hxCap : x ≤ cap := by
    dsimp [x, cap]
    calc
      α * β ≤ 1 * β := mul_le_mul_of_nonneg_right hαOne hβ.le
      _ = β := one_mul _
      _ ≤ (10 ^ 40 : ℝ) / p := hβSmall
  have hz : 0 < z := by dsimp [z]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have he0 : 0 < e0 := by dsimp [e0]; positivity
  have he' : e0 < e := by simpa [e0, z, t] using he
  have hePos : 0 < e := he0.trans he'
  have hprimePower : 0 < primePower := by dsimp [primePower]; positivity
  have hxPow9 : x ^ 9 ≤ cap ^ 9 := pow_le_pow_left₀ hx.le hxCap 9
  have hxPow10 : x ^ 10 ≤ cap ^ 10 := pow_le_pow_left₀ hx.le hxCap 10
  have hePow10 : e0 ^ 10 < e ^ 10 :=
    pow_lt_pow_left₀ he' he0.le (by norm_num)
  have hePow11 : e0 ^ 11 < e ^ 11 :=
    pow_lt_pow_left₀ he' he0.le (by norm_num)
  have hratio10 : e0 ^ 10 / cap ^ 9 < e ^ 10 / x ^ 9 :=
    (div_lt_div_of_pos_right hePow10 (pow_pos hcap 9)).trans_le
      (div_le_div_of_nonneg_left (pow_nonneg hePos.le 10) (pow_pos hx 9) hxPow9)
  have hratio11 : e0 ^ 11 / cap ^ 10 < e ^ 11 / x ^ 10 :=
    (div_lt_div_of_pos_right hePow11 (pow_pos hcap 10)).trans_le
      (div_le_div_of_nonneg_left (pow_nonneg hePos.le 11) (pow_pos hx 10) hxPow10)
  have ht10 : t ^ 10 ≤ (p : ℝ) ^ 11 := by
    calc
      t ^ 10 = (p : ℝ) ^ (31 / 3 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_natCast]
        calc
          ((p : ℝ) ^ (31 / 30 : ℝ)) ^ (10 : ℝ) =
              (p : ℝ) ^ ((31 / 30 : ℝ) * 10) :=
            (Real.rpow_mul hpPos.le _ _).symm
          _ = (p : ℝ) ^ (31 / 3 : ℝ) := by congr 1; ring
      _ ≤ (p : ℝ) ^ (11 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpOne (by norm_num)
      _ = (p : ℝ) ^ 11 := Real.rpow_natCast _ _
  have ht11 : t ^ 11 ≤ (p : ℝ) ^ 12 := by
    calc
      t ^ 11 = (p : ℝ) ^ (341 / 30 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_natCast]
        calc
          ((p : ℝ) ^ (31 / 30 : ℝ)) ^ (11 : ℝ) =
              (p : ℝ) ^ ((31 / 30 : ℝ) * 11) :=
            (Real.rpow_mul hpPos.le _ _).symm
          _ = (p : ℝ) ^ (341 / 30 : ℝ) := by congr 1; ring
      _ ≤ (p : ℝ) ^ (12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpOne (by norm_num)
      _ = (p : ℝ) ^ 12 := Real.rpow_natCast _ _
  have hz10 := valuationDenominator_pow_ten_le p d hp hd
  have hz11 := valuationDenominator_pow_eleven_le p d hp hd
  have hden10 : z ^ 10 * t ^ 10 ≤
      (p : ℝ) ^ (d - 3000) * (p : ℝ) ^ 11 :=
    mul_le_mul hz10 ht10 (by positivity) (by positivity)
  have hden11 : z ^ 11 * t ^ 11 ≤
      (p : ℝ) ^ (d - 2900) * (p : ℝ) ^ 12 :=
    mul_le_mul hz11 ht11 (by positivity) (by positivity)
  have hsplit10 : (p : ℝ) ^ (d - 3000) * (p : ℝ) ^ 3000 = primePower := by
    simpa [primePower] using pow_sub_mul_pow (p : ℝ) (le_trans (by norm_num) hd)
  have hsplit11 : (p : ℝ) ^ (d - 2900) * (p : ℝ) ^ 2900 = primePower := by
    simpa [primePower] using pow_sub_mul_pow (p : ℝ) (le_trans (by norm_num) hd)
  have hpExp10 : (p : ℝ) ^ 3000 * (p : ℝ) ^ 9 =
      (p : ℝ) ^ 2998 * (p : ℝ) ^ 11 := by
    rw [← pow_add, ← pow_add]
  have hpExp11 : (p : ℝ) ^ 2900 * (p : ℝ) ^ 10 =
      (p : ℝ) ^ 2898 * (p : ℝ) ^ 12 := by
    rw [← pow_add, ← pow_add]
  have hbase10 : (p : ℝ) ^ 2998 /
      (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) ≤ e0 ^ 10 / cap ^ 9 * primePower := by
    have hrewrite : e0 ^ 10 / cap ^ 9 * primePower =
        primePower * (p : ℝ) ^ 9 /
          (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9 * (z ^ 10 * t ^ 10)) := by
      dsimp [e0, cap]
      field_simp [hpPos.ne', hz.ne', ht.ne']
    rw [hrewrite]
    have hdenPos : 0 <
        300 ^ 10 * (10 ^ 40 : ℝ) ^ 9 *
          ((p : ℝ) ^ (d - 3000) * (p : ℝ) ^ 11) := by positivity
    calc
      (p : ℝ) ^ 2998 / (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) =
          primePower * (p : ℝ) ^ 9 /
            (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9 *
              ((p : ℝ) ^ (d - 3000) * (p : ℝ) ^ 11)) := by
                field_simp [hpPos.ne']
                rw [← hsplit10]
                nlinarith only [hpExp10]
      _ ≤ primePower * (p : ℝ) ^ 9 /
          (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9 * (z ^ 10 * t ^ 10)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hden10 (by positivity))
  have hbase11 : (p : ℝ) ^ 2898 /
      (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) ≤ e0 ^ 11 / cap ^ 10 * primePower := by
    have hrewrite : e0 ^ 11 / cap ^ 10 * primePower =
        primePower * (p : ℝ) ^ 10 /
          (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10 * (z ^ 11 * t ^ 11)) := by
      dsimp [e0, cap]
      field_simp [hpPos.ne', hz.ne', ht.ne']
    rw [hrewrite]
    calc
      (p : ℝ) ^ 2898 / (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) =
          primePower * (p : ℝ) ^ 10 /
            (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10 *
              ((p : ℝ) ^ (d - 2900) * (p : ℝ) ^ 12)) := by
                field_simp [hpPos.ne']
                rw [← hsplit11]
                nlinarith only [hpExp11]
      _ ≤ primePower * (p : ℝ) ^ 10 /
          (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10 * (z ^ 11 * t ^ 11)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hden11 (by positivity))
  have hfixed10 : (2 : ℝ) < (p : ℝ) ^ 2998 /
      (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) := by
    have hnumeric : (2 : ℝ) * (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) < 2 ^ 2998 := by
      calc
        (2 : ℝ) * (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) ≤
            2 * ((2 ^ 9) ^ 10 * (((2 ^ 4) ^ 40) ^ 9)) := by
          gcongr <;> norm_num
        _ = 2 ^ 1531 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          conv_lhs => lhs; rw [show (2 : ℝ) = 2 ^ 1 by norm_num]
          rw [← pow_add]
        _ < 2 ^ 2998 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    calc
      (2 : ℝ) < (2 : ℝ) ^ 2998 / (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) :=
        (lt_div_iff₀ (by positivity)).2 hnumeric
      _ ≤ (p : ℝ) ^ 2998 / (300 ^ 10 * (10 ^ 40 : ℝ) ^ 9) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hpReal 2998)
          (by positivity)
  have hfixed11 : (2 : ℝ) < (p : ℝ) ^ 2898 /
      (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) := by
    have hnumeric : (2 : ℝ) * (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) < 2 ^ 2898 := by
      calc
        (2 : ℝ) * (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) ≤
            2 * ((2 ^ 9) ^ 11 * (((2 ^ 4) ^ 40) ^ 10)) := by
          gcongr <;> norm_num
        _ = 2 ^ 1700 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          conv_lhs => lhs; rw [show (2 : ℝ) = 2 ^ 1 by norm_num]
          rw [← pow_add]
        _ < 2 ^ 2898 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    calc
      (2 : ℝ) < (2 : ℝ) ^ 2898 / (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) :=
        (lt_div_iff₀ (by positivity)).2 hnumeric
      _ ≤ (p : ℝ) ^ 2898 / (300 ^ 11 * (10 ^ 40 : ℝ) ^ 10) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hpReal 2898)
          (by positivity)
  constructor
  · exact (hfixed10.trans_le hbase10).trans
      (mul_lt_mul_of_pos_right hratio10 hprimePower)
  · have hgain11 : 2 < e ^ 11 / x ^ 10 * primePower :=
      (hfixed11.trans_le hbase11).trans
        (mul_lt_mul_of_pos_right hratio11 hprimePower)
    dsimp [x, primePower] at hgain11 ⊢
    have halgebra : e / (α * β) *
        (e ^ 10 / (α * β) ^ 9 * (p : ℝ) ^ d) =
      e ^ 11 / (α * β) ^ 10 * (p : ℝ) ^ d := by ring
    rw [halgebra]
    exact hgain11

lemma largePrime_farValuationFiber_numeric_gain (p d : ℕ) (α β e : ℝ)
    (hp : p.Prime) (hpHuge : 10 ^ 2000 < p) (hd : 2 ≤ d)
    (hα : 0 < α) (hαOne : α ≤ 1) (hβ : 0 < β)
    (hβSmall : β ≤ (10 ^ 40 : ℝ) / p)
    (he : 1 /
      (400 * (2 : ℝ) ^ ((d : ℝ) / 20) * (p : ℝ) ^ (31 / 30 : ℝ)) < e) :
    2 < e ^ 10 / (α * β) ^ 9 * (p : ℝ) ^ d ∧
      2 < (e / (α * β)) *
        (e ^ 10 / (α * β) ^ 9 * (p : ℝ) ^ d) := by
  let x := α * β
  let z := (2 : ℝ) ^ ((d : ℝ) / 20)
  let t := (p : ℝ) ^ (31 / 30 : ℝ)
  let cap := (10 ^ 40 : ℝ) / p
  let e0 := 1 / (400 * z * t)
  let primePower := (p : ℝ) ^ d
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpPos : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hpReal
  have hpOne : (1 : ℝ) ≤ p := le_trans (by norm_num) hpReal
  have hx : 0 < x := mul_pos hα hβ
  have hcap : 0 < cap := div_pos (by positivity) hpPos
  have hxCap : x ≤ cap := by
    dsimp [x, cap]
    calc
      α * β ≤ 1 * β := mul_le_mul_of_nonneg_right hαOne hβ.le
      _ = β := one_mul _
      _ ≤ (10 ^ 40 : ℝ) / p := hβSmall
  have hz : 0 < z := by dsimp [z]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have he0 : 0 < e0 := by dsimp [e0]; positivity
  have he' : e0 < e := by simpa [e0, z, t] using he
  have hePos : 0 < e := he0.trans he'
  have hprimePower : 0 < primePower := by dsimp [primePower]; positivity
  have hxPow9 : x ^ 9 ≤ cap ^ 9 := pow_le_pow_left₀ hx.le hxCap 9
  have hxPow10 : x ^ 10 ≤ cap ^ 10 := pow_le_pow_left₀ hx.le hxCap 10
  have hePow10 : e0 ^ 10 < e ^ 10 :=
    pow_lt_pow_left₀ he' he0.le (by norm_num)
  have hePow11 : e0 ^ 11 < e ^ 11 :=
    pow_lt_pow_left₀ he' he0.le (by norm_num)
  have hratio10 : e0 ^ 10 / cap ^ 9 < e ^ 10 / x ^ 9 :=
    (div_lt_div_of_pos_right hePow10 (pow_pos hcap 9)).trans_le
      (div_le_div_of_nonneg_left (pow_nonneg hePos.le 10) (pow_pos hx 9) hxPow9)
  have hratio11 : e0 ^ 11 / cap ^ 10 < e ^ 11 / x ^ 10 :=
    (div_lt_div_of_pos_right hePow11 (pow_pos hcap 10)).trans_le
      (div_le_div_of_nonneg_left (pow_nonneg hePos.le 11) (pow_pos hx 10) hxPow10)
  have ht10 : t ^ 10 ≤ (p : ℝ) ^ (21 / 2 : ℝ) := by
    calc
      t ^ 10 = (p : ℝ) ^ (31 / 3 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_natCast]
        calc
          ((p : ℝ) ^ (31 / 30 : ℝ)) ^ (10 : ℝ) =
              (p : ℝ) ^ ((31 / 30 : ℝ) * 10) :=
            (Real.rpow_mul hpPos.le _ _).symm
          _ = (p : ℝ) ^ (31 / 3 : ℝ) := by congr 1; ring
      _ ≤ (p : ℝ) ^ (21 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpOne (by norm_num)
  have ht11 : t ^ 11 ≤ (p : ℝ) ^ (23 / 2 : ℝ) := by
    calc
      t ^ 11 = (p : ℝ) ^ (341 / 30 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_natCast]
        calc
          ((p : ℝ) ^ (31 / 30 : ℝ)) ^ (11 : ℝ) =
              (p : ℝ) ^ ((31 / 30 : ℝ) * 11) :=
            (Real.rpow_mul hpPos.le _ _).symm
          _ = (p : ℝ) ^ (341 / 30 : ℝ) := by congr 1; ring
      _ ≤ (p : ℝ) ^ (23 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpOne (by norm_num)
  have hz10Two : z ^ 10 ≤ (2 : ℝ) ^ d := by
    calc
      z ^ 10 = (2 : ℝ) ^ ((d : ℝ) / 2) := by
        dsimp [z]
        rw [← Real.rpow_natCast]
        calc
          ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ (10 : ℝ) =
              (2 : ℝ) ^ (((d : ℝ) / 20) * 10) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
          _ = (2 : ℝ) ^ ((d : ℝ) / 2) := by congr 1; ring
      _ ≤ (2 : ℝ) ^ (d : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hdNonneg : (0 : ℝ) ≤ d := by positivity
          linarith)
      _ = (2 : ℝ) ^ d := Real.rpow_natCast _ _
  have hz11Two : z ^ 11 ≤ (2 : ℝ) ^ d := by
    calc
      z ^ 11 = (2 : ℝ) ^ ((11 : ℝ) * d / 20) := by
        dsimp [z]
        rw [← Real.rpow_natCast]
        calc
          ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ (11 : ℝ) =
              (2 : ℝ) ^ (((d : ℝ) / 20) * 11) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
          _ = (2 : ℝ) ^ ((11 : ℝ) * d / 20) := by congr 1; ring
      _ ≤ (2 : ℝ) ^ (d : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hdNonneg : (0 : ℝ) ≤ d := by positivity
          linarith)
      _ = (2 : ℝ) ^ d := Real.rpow_natCast _ _
  have htwoPow : (2 : ℝ) ^ d ≤ 4 * (p : ℝ) ^ (d - 2) := by
    calc
      (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 2) * 2 ^ 2 := by
        symm
        exact pow_sub_mul_pow (2 : ℝ) hd
      _ ≤ (p : ℝ) ^ (d - 2) * 2 ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) hpReal (d - 2)) (by norm_num)
      _ = 4 * (p : ℝ) ^ (d - 2) := by ring
  have hz10Prime : z ^ 10 * (p : ℝ) ^ 2 ≤ 4 * primePower := by
    calc
      z ^ 10 * (p : ℝ) ^ 2 ≤
          (4 * (p : ℝ) ^ (d - 2)) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hz10Two.trans htwoPow) (by positivity)
      _ = 4 * primePower := by
        dsimp [primePower]
        rw [mul_assoc, pow_sub_mul_pow (p : ℝ) hd]
  have hz11Prime : z ^ 11 * (p : ℝ) ^ 2 ≤ 4 * primePower := by
    calc
      z ^ 11 * (p : ℝ) ^ 2 ≤
          (4 * (p : ℝ) ^ (d - 2)) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hz11Two.trans htwoPow) (by positivity)
      _ = 4 * primePower := by
        dsimp [primePower]
        rw [mul_assoc, pow_sub_mul_pow (p : ℝ) hd]
  have hsqrtT10 : √(p : ℝ) * t ^ 10 ≤ (p : ℝ) ^ 11 := by
    calc
      √(p : ℝ) * t ^ 10 ≤
          (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (21 / 2 : ℝ) :=
        mul_le_mul (by rw [Real.sqrt_eq_rpow]) ht10 (pow_nonneg ht.le 10)
          (Real.rpow_nonneg hpPos.le _)
      _ = (p : ℝ) ^ (11 : ℝ) := by
        rw [← Real.rpow_add hpPos]
        norm_num
      _ = (p : ℝ) ^ 11 := Real.rpow_natCast _ _
  have hsqrtT11 : √(p : ℝ) * t ^ 11 ≤ (p : ℝ) ^ 12 := by
    calc
      √(p : ℝ) * t ^ 11 ≤
          (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (23 / 2 : ℝ) :=
        mul_le_mul (by rw [Real.sqrt_eq_rpow]) ht11 (pow_nonneg ht.le 11)
          (Real.rpow_nonneg hpPos.le _)
      _ = (p : ℝ) ^ (12 : ℝ) := by
        rw [← Real.rpow_add hpPos]
        norm_num
      _ = (p : ℝ) ^ 12 := Real.rpow_natCast _ _
  have hden10 : √(p : ℝ) * (z ^ 10 * t ^ 10) ≤
      4 * (primePower * (p : ℝ) ^ 9) := by
    calc
      √(p : ℝ) * (z ^ 10 * t ^ 10) = z ^ 10 * (√(p : ℝ) * t ^ 10) := by ring
      _ ≤ z ^ 10 * (p : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_left hsqrtT10 (by positivity)
      _ = (z ^ 10 * (p : ℝ) ^ 2) * (p : ℝ) ^ 9 := by ring
      _ ≤ (4 * primePower) * (p : ℝ) ^ 9 :=
        mul_le_mul_of_nonneg_right hz10Prime (by positivity)
      _ = 4 * (primePower * (p : ℝ) ^ 9) := by ring
  have hden11 : √(p : ℝ) * (z ^ 11 * t ^ 11) ≤
      4 * (primePower * (p : ℝ) ^ 10) := by
    calc
      √(p : ℝ) * (z ^ 11 * t ^ 11) = z ^ 11 * (√(p : ℝ) * t ^ 11) := by ring
      _ ≤ z ^ 11 * (p : ℝ) ^ 12 :=
        mul_le_mul_of_nonneg_left hsqrtT11 (by positivity)
      _ = (z ^ 11 * (p : ℝ) ^ 2) * (p : ℝ) ^ 10 := by ring
      _ ≤ (4 * primePower) * (p : ℝ) ^ 10 :=
        mul_le_mul_of_nonneg_right hz11Prime (by positivity)
      _ = 4 * (primePower * (p : ℝ) ^ 10) := by ring
  have hbase10 : √(p : ℝ) /
      (4 * (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9)) ≤
        e0 ^ 10 / cap ^ 9 * primePower := by
    have hrewrite : e0 ^ 10 / cap ^ 9 * primePower =
        primePower * (p : ℝ) ^ 9 /
          (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9 * (z ^ 10 * t ^ 10)) := by
      dsimp [e0, cap]
      field_simp [hpPos.ne', hz.ne', ht.ne']
    rw [hrewrite]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      √(p : ℝ) *
          (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9 * (z ^ 10 * t ^ 10)) =
          (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9) *
            (√(p : ℝ) * (z ^ 10 * t ^ 10)) := by ring
      _ ≤ (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9) *
          (4 * (primePower * (p : ℝ) ^ 9)) :=
        mul_le_mul_of_nonneg_left hden10 (by positivity)
      _ = primePower * (p : ℝ) ^ 9 *
          (4 * (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9)) := by ring
  have hbase11 : √(p : ℝ) /
      (4 * (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10)) ≤
        e0 ^ 11 / cap ^ 10 * primePower := by
    have hrewrite : e0 ^ 11 / cap ^ 10 * primePower =
        primePower * (p : ℝ) ^ 10 /
          (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10 * (z ^ 11 * t ^ 11)) := by
      dsimp [e0, cap]
      field_simp [hpPos.ne', hz.ne', ht.ne']
    rw [hrewrite]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      √(p : ℝ) *
          (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10 * (z ^ 11 * t ^ 11)) =
          (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10) *
            (√(p : ℝ) * (z ^ 11 * t ^ 11)) := by ring
      _ ≤ (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10) *
          (4 * (primePower * (p : ℝ) ^ 10)) :=
        mul_le_mul_of_nonneg_left hden11 (by positivity)
      _ = primePower * (p : ℝ) ^ 10 *
          (4 * (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10)) := by ring
  have hpCast : (10 : ℝ) ^ 2000 < (p : ℝ) := by
    exact_mod_cast hpHuge
  have hsqrtLarge : (10 : ℝ) ^ 1000 < √(p : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    calc
      ((10 : ℝ) ^ 1000) ^ 2 = (10 : ℝ) ^ 2000 := by
        rw [← pow_mul]
      _ < (p : ℝ) := hpCast
  have hfixed10 : (2 : ℝ) < √(p : ℝ) /
      (4 * (400 ^ 10 * (10 ^ 40 : ℝ) ^ 9)) := by
    apply (lt_div_iff₀ (by positivity)).2
    apply lt_trans _ hsqrtLarge
    set_option exponentiation.threshold 1001 in
      norm_num
  have hfixed11 : (2 : ℝ) < √(p : ℝ) /
      (4 * (400 ^ 11 * (10 ^ 40 : ℝ) ^ 10)) := by
    apply (lt_div_iff₀ (by positivity)).2
    apply lt_trans _ hsqrtLarge
    set_option exponentiation.threshold 1001 in
      norm_num
  constructor
  · exact (hfixed10.trans_le hbase10).trans
      (mul_lt_mul_of_pos_right hratio10 hprimePower)
  · have hgain11 : 2 < e ^ 11 / x ^ 10 * primePower :=
      (hfixed11.trans_le hbase11).trans
        (mul_lt_mul_of_pos_right hratio11 hprimePower)
    dsimp [x, primePower] at hgain11 ⊢
    have halgebra : e / (α * β) *
        (e ^ 10 / (α * β) ^ 9 * (p : ℝ) ^ d) =
      e ^ 11 / (α * β) ^ 10 * (p : ℝ) ^ d := by ring
    rw [halgebra]
    exact hgain11

lemma largePrime_ten_pow_thousand_lt_rpow (p : ℕ) (r : ℝ)
    (hpHuge : 10 ^ 2000 < p) (hr : (1 / 2 : ℝ) ≤ r) :
    (10 : ℝ) ^ 1000 < (p : ℝ) ^ r := by
  have hpCast : (10 : ℝ) ^ 2000 < (p : ℝ) := by
    exact_mod_cast hpHuge
  have hsqrtLarge : (10 : ℝ) ^ 1000 < √(p : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    calc
      ((10 : ℝ) ^ 1000) ^ 2 = (10 : ℝ) ^ 2000 := by rw [← pow_mul]
      _ < (p : ℝ) := hpCast
  have hpOne : (1 : ℝ) ≤ p := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (ne_of_gt (lt_trans (by positivity : 0 < 10 ^ 2000) hpHuge))
  calc
    (10 : ℝ) ^ 1000 < (p : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [Real.sqrt_eq_rpow] using hsqrtLarge
    _ ≤ (p : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le hpOne hr

lemma largePrime_smallSetPower_le (p : ℕ) (hpHuge : 10 ^ 2000 < p) :
    ((10 ^ 40 : ℝ) / p) ^ (9 / 5 : ℝ) ≤
      1 / (4 * (p : ℝ) ^ (31 / 30 : ℝ)) := by
  have hpPos : 0 < (p : ℝ) := by
    exact_mod_cast (lt_trans (by positivity : 0 < 10 ^ 2000) hpHuge)
  have hconst : (4 : ℝ) * (10 : ℝ) ^ 72 < (10 : ℝ) ^ 1000 := by
    set_option exponentiation.threshold 1001 in
      norm_num
  have hpower : (4 : ℝ) * (10 : ℝ) ^ 72 <
      (p : ℝ) ^ (23 / 30 : ℝ) :=
    hconst.trans (largePrime_ten_pow_thousand_lt_rpow p (23 / 30) hpHuge (by norm_num))
  have hnumerator : ((10 ^ 40 : ℝ)) ^ (9 / 5 : ℝ) = (10 : ℝ) ^ 72 := by
    rw [← Real.rpow_natCast]
    calc
      ((10 : ℝ) ^ (40 : ℝ)) ^ (9 / 5 : ℝ) =
          (10 : ℝ) ^ ((40 : ℝ) * (9 / 5 : ℝ)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10) _ _).symm
      _ = (10 : ℝ) ^ (72 : ℝ) := by norm_num
      _ = (10 : ℝ) ^ 72 := Real.rpow_natCast _ _
  have hdenominator :
      (p : ℝ) ^ (31 / 30 : ℝ) * (p : ℝ) ^ (23 / 30 : ℝ) =
        (p : ℝ) ^ (9 / 5 : ℝ) := by
    rw [← Real.rpow_add hpPos]
    congr 1
    norm_num
  rw [Real.div_rpow (by positivity) hpPos.le, hnumerator]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hpPos _)).2
  have hcross : (10 : ℝ) ^ 72 *
      (4 * (p : ℝ) ^ (31 / 30 : ℝ)) ≤ (p : ℝ) ^ (9 / 5 : ℝ) := by
    calc
      (10 : ℝ) ^ 72 * (4 * (p : ℝ) ^ (31 / 30 : ℝ)) =
          ((4 : ℝ) * (10 : ℝ) ^ 72) * (p : ℝ) ^ (31 / 30 : ℝ) := by ring
      _ ≤ (p : ℝ) ^ (23 / 30 : ℝ) * (p : ℝ) ^ (31 / 30 : ℝ) :=
        mul_le_mul_of_nonneg_right hpower.le (Real.rpow_nonneg hpPos.le _)
      _ = (p : ℝ) ^ (9 / 5 : ℝ) := by rw [mul_comm, hdenominator]
  have hdiv := (le_div_iff₀
    (by positivity : 0 < (4 : ℝ) * (p : ℝ) ^ (31 / 30 : ℝ))).2 hcross
  simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv

lemma largePrime_quadraticError_lt (p : ℕ) (hpHuge : 10 ^ 2000 < p) :
    ((10 ^ 41 : ℝ) / p) ^ 2 <
      1 / (8 * (p : ℝ) ^ (31 / 30 : ℝ)) := by
  have hpPos : 0 < (p : ℝ) := by
    exact_mod_cast (lt_trans (by positivity : 0 < 10 ^ 2000) hpHuge)
  have hconst : (8 : ℝ) * (10 : ℝ) ^ 82 < (10 : ℝ) ^ 1000 := by
    set_option exponentiation.threshold 1001 in
      norm_num
  have hpower : (8 : ℝ) * (10 : ℝ) ^ 82 <
      (p : ℝ) ^ (29 / 30 : ℝ) :=
    hconst.trans (largePrime_ten_pow_thousand_lt_rpow p (29 / 30) hpHuge (by norm_num))
  have hcombine :
      (p : ℝ) ^ (31 / 30 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ) =
        (p : ℝ) ^ 2 := by
    calc
      _ = (p : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hpPos]
        norm_num
      _ = (p : ℝ) ^ 2 := Real.rpow_natCast _ _
  rw [div_pow]
  apply (div_lt_iff₀ (pow_pos hpPos 2)).2
  have hcross : (10 ^ 41 : ℝ) ^ 2 *
      (8 * (p : ℝ) ^ (31 / 30 : ℝ)) < (p : ℝ) ^ 2 := by
    calc
      (10 ^ 41 : ℝ) ^ 2 * (8 * (p : ℝ) ^ (31 / 30 : ℝ)) =
          (8 * (10 : ℝ) ^ 82) * (p : ℝ) ^ (31 / 30 : ℝ) := by
        rw [← pow_mul]
        ring
      _ < (p : ℝ) ^ (29 / 30 : ℝ) * (p : ℝ) ^ (31 / 30 : ℝ) :=
        mul_lt_mul_of_pos_right hpower (Real.rpow_pos_of_pos hpPos _)
      _ = (p : ℝ) ^ 2 := by rw [mul_comm, hcombine]
  have hdiv := (lt_div_iff₀
    (by positivity : 0 < (8 : ℝ) * (p : ℝ) ^ (31 / 30 : ℝ))).2 hcross
  simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv

set_option exponentiation.threshold 2001 in
lemma sharpThreeCandidate_threshold (p : ℕ) (a b eplus eright eleft : ℝ)
    (hpHuge : 10 ^ 2000 < p)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ (10 ^ 40 : ℝ) / p) (hb : b ≤ (10 ^ 40 : ℝ) / p)
    (hsum : 1 - 3 / (4 * (p : ℝ) ^ (31 / 30 : ℝ)) ≤
      eplus + eright + eleft) :
    (1 - a) ^ (9 / 10 : ℝ) * (1 - b) ^ (9 / 10 : ℝ) *
        (1 - 1 / (p : ℝ)) ^ (1 / 5 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) < eplus ∨
      b ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) < eright ∨
      a ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) < eleft := by
  let t := (p : ℝ) ^ (31 / 30 : ℝ)
  let x := 1 / t
  let A := (9 / 10 : ℝ) * a
  let B := (9 / 10 : ℝ) * b
  let C := (1 / 5 : ℝ) / p
  let s := A + B + C
  have hpPos : 0 < (p : ℝ) := by
    exact_mod_cast (lt_trans (by positivity : 0 < 10 ^ 2000) hpHuge)
  have hpOne : (1 : ℝ) ≤ p := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (ne_of_gt (lt_trans (by positivity : 0 < 10 ^ 2000) hpHuge))
  have htOne : (1 : ℝ) ≤ t := by
    dsimp [t]
    exact Real.one_le_rpow hpOne (by norm_num)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_one (by positivity)).2 htOne
  have hetaOne : (10 ^ 40 : ℝ) / p ≤ 1 := by
    apply (div_le_one hpPos).2
    have hp40 : 10 ^ 40 ≤ p := le_trans
      (Nat.pow_le_pow_right (by positivity : 0 < 10) (by norm_num : 40 ≤ 2000))
      hpHuge.le
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hp40
  have ha1 : a ≤ 1 := ha.trans hetaOne
  have hb1 : b ≤ 1 := hb.trans hetaOne
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hA1 : A ≤ 1 := by dsimp [A]; nlinarith
  have hB1 : B ≤ 1 := by dsimp [B]; nlinarith
  have hC1 : C ≤ 1 := by
    dsimp [C]
    exact ((div_le_div_iff_of_pos_right hpPos).2 (by norm_num)).trans
      ((div_le_one hpPos).2 hpOne)
  have haMean : (1 - a) ^ (9 / 10 : ℝ) ≤ 1 - A := by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := (9 / 10 : ℝ)) (w₂ := (1 / 10 : ℝ))
      (p₁ := 1 - a) (p₂ := 1) (by norm_num) (by norm_num)
      (sub_nonneg.mpr ha1) (by norm_num) (by norm_num)
    norm_num at hamgm
    calc
      (1 - a) ^ (9 / 10 : ℝ) ≤
          (9 / 10 : ℝ) * (1 - a) + (1 / 10 : ℝ) := hamgm
      _ = 1 - A := by dsimp [A]; ring
  have hbMean : (1 - b) ^ (9 / 10 : ℝ) ≤ 1 - B := by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := (9 / 10 : ℝ)) (w₂ := (1 / 10 : ℝ))
      (p₁ := 1 - b) (p₂ := 1) (by norm_num) (by norm_num)
      (sub_nonneg.mpr hb1) (by norm_num) (by norm_num)
    norm_num at hamgm
    calc
      (1 - b) ^ (9 / 10 : ℝ) ≤
          (9 / 10 : ℝ) * (1 - b) + (1 / 10 : ℝ) := hamgm
      _ = 1 - B := by dsimp [B]; ring
  have hpMean : (1 - 1 / (p : ℝ)) ^ (1 / 5 : ℝ) ≤ 1 - C := by
    have hone : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      exact sub_nonneg.mpr ((div_le_one hpPos).2 hpOne)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := (1 / 5 : ℝ)) (w₂ := (4 / 5 : ℝ))
      (p₁ := 1 - 1 / (p : ℝ)) (p₂ := 1)
      (by norm_num) (by norm_num) hone (by norm_num) (by norm_num)
    norm_num at hamgm
    calc
      (1 - 1 / (p : ℝ)) ^ (1 / 5 : ℝ) ≤
          (1 / 5 : ℝ) * (1 - 1 / (p : ℝ)) + (4 / 5 : ℝ) := by
        simpa only [one_div] using hamgm
      _ = 1 - C := by dsimp [C]; ring
  have haLower : a ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) ≤
      A + (1 / 10 : ℝ) / p := by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := (9 / 10 : ℝ)) (w₂ := (1 / 10 : ℝ))
      (p₁ := a) (p₂ := 1 / (p : ℝ))
      (by norm_num) (by norm_num) ha0 (by positivity) (by norm_num)
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hpPos.le,
      Real.one_rpow] at hamgm
    simpa [A, div_eq_mul_inv, mul_comm] using hamgm
  have hbLower : b ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) ≤
      B + (1 / 10 : ℝ) / p := by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := (9 / 10 : ℝ)) (w₂ := (1 / 10 : ℝ))
      (p₁ := b) (p₂ := 1 / (p : ℝ))
      (by norm_num) (by norm_num) hb0 (by positivity) (by norm_num)
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hpPos.le,
      Real.one_rpow] at hamgm
    simpa [B, div_eq_mul_inv, mul_comm] using hamgm
  have hproduct : (1 - A) * (1 - B) * (1 - C) ≤ 1 - s + s ^ 2 := by
    have hAB := mul_nonneg hA0 hB0
    have hAC := mul_nonneg hA0 hC0
    have hBC := mul_nonneg hB0 hC0
    have hABC := mul_nonneg hAB hC0
    dsimp [s]
    ring_nf
    nlinarith only [hAB, hAC, hBC, hABC, sq_nonneg A, sq_nonneg B,
      sq_nonneg C]
  have hsBound : s ≤ (10 ^ 41 : ℝ) / p := by
    dsimp [s, A, B, C]
    have hpInv : (0 : ℝ) ≤ 1 / p := by positivity
    have hscaledA : (9 / 10 : ℝ) * a ≤ (9 / 10) * ((10 ^ 40 : ℝ) / p) :=
      mul_le_mul_of_nonneg_left ha (by norm_num)
    have hscaledB : (9 / 10 : ℝ) * b ≤ (9 / 10) * ((10 ^ 40 : ℝ) / p) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    calc
      (9 / 10 : ℝ) * a + (9 / 10 : ℝ) * b + (1 / 5 : ℝ) / p ≤
          (9 / 10) * ((10 ^ 40 : ℝ) / p) +
            (9 / 10) * ((10 ^ 40 : ℝ) / p) + (1 / 5 : ℝ) / p := by
        linarith only [hscaledA, hscaledB]
      _ ≤ (10 ^ 41 : ℝ) / p := by
        have hconst :
            (9 / 10 : ℝ) * 10 ^ 40 + (9 / 10 : ℝ) * 10 ^ 40 + 1 / 5 ≤
              10 ^ 41 := by
          set_option exponentiation.threshold 42 in
            norm_num
        calc
          (9 / 10 : ℝ) * ((10 ^ 40 : ℝ) / p) +
                (9 / 10) * ((10 ^ 40 : ℝ) / p) + (1 / 5 : ℝ) / p =
              ((9 / 10 : ℝ) * 10 ^ 40 + (9 / 10 : ℝ) * 10 ^ 40 + 1 / 5) /
                p := by ring
          _ ≤ (10 ^ 41 : ℝ) / p :=
            div_le_div_of_nonneg_right hconst hpPos.le
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hsSq : s ^ 2 ≤ ((10 ^ 41 : ℝ) / p) ^ 2 :=
    pow_le_pow_left₀ hs0 hsBound 2
  have herror : s ^ 2 < x / 8 := by
    calc
      s ^ 2 ≤ ((10 ^ 41 : ℝ) / p) ^ 2 := hsSq
      _ < 1 / (8 * (p : ℝ) ^ (31 / 30 : ℝ)) :=
        largePrime_quadraticError_lt p hpHuge
      _ = x / 8 := by dsimp [x, t]; ring
  let rplus := (1 - a) ^ (9 / 10 : ℝ) * (1 - b) ^ (9 / 10 : ℝ) *
    (1 - 1 / (p : ℝ)) ^ (1 / 5 : ℝ)
  let rright := b ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ)
  let rleft := a ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ)
  have hrplus : rplus ≤ (1 - A) * (1 - B) * (1 - C) := by
    dsimp [rplus]
    exact mul_le_mul
      (mul_le_mul haMean hbMean (Real.rpow_nonneg (sub_nonneg.mpr hb1) _)
        (sub_nonneg.mpr hA1))
      hpMean (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hpPos).2 hpOne)) _)
      (mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1))
  have hthresholdSum :
      (rplus + rright + rleft) * (1 - x) < 1 - 3 * x / 4 := by
    have hbase : rplus + rright + rleft ≤ 1 + s ^ 2 := by
      dsimp [rright, rleft]
      calc
        rplus + b ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) +
            a ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) ≤
            (1 - A) * (1 - B) * (1 - C) +
              (B + (1 / 10 : ℝ) / p) + (A + (1 / 10 : ℝ) / p) := by
          linarith only [hrplus, hbLower, haLower]
        _ ≤ 1 + s ^ 2 := by
          calc
            (1 - A) * (1 - B) * (1 - C) +
                  (B + (1 / 10 : ℝ) / p) + (A + (1 / 10 : ℝ) / p) =
                (1 - A) * (1 - B) * (1 - C) + s := by
              dsimp [s, C]
              ring
            _ ≤ (1 - s + s ^ 2) + s := by
              simpa only [add_comm] using add_le_add_right hproduct s
            _ = 1 + s ^ 2 := by ring
    have hxFactor : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc
      (rplus + rright + rleft) * (1 - x) ≤
          (1 + s ^ 2) * (1 - x) :=
        mul_le_mul_of_nonneg_right hbase hxFactor
      _ ≤ 1 - x + s ^ 2 := by
        nlinarith only [mul_nonneg (sq_nonneg s) hx0]
      _ < 1 - 3 * x / 4 := by linarith only [herror, hx0]
  by_cases hplus : rplus * (1 - x) < eplus
  · exact Or.inl (by simpa [rplus, x, t] using hplus)
  by_cases hright : rright * (1 - x) < eright
  · exact Or.inr (Or.inl (by simpa [rright, x, t] using hright))
  right
  right
  by_contra hleft
  have heplus : eplus ≤ rplus * (1 - x) := not_lt.mp hplus
  have heright : eright ≤ rright * (1 - x) := not_lt.mp hright
  have heleft : eleft ≤ rleft * (1 - x) := not_lt.mp (by
    simpa [rleft, x, t] using hleft)
  have hsumUpper : eplus + eright + eleft ≤
      (rplus + rright + rleft) * (1 - x) := by
    nlinarith only [heplus, heright, heleft]
  have hcore : 1 - 3 * x / 4 ≤ eplus + eright + eleft := by
    simpa [x, t, div_eq_mul_inv, mul_assoc] using hsum
  exact (not_lt_of_ge hcore) (hsumUpper.trans_lt hthresholdSum)

lemma rpow_nineTenths_pow_ten (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (9 / 10 : ℝ)) ^ 10 = x ^ 9 := by
  calc
    (x ^ (9 / 10 : ℝ)) ^ 10 = (x ^ (9 / 10 : ℝ)) ^ (10 : ℝ) :=
      (Real.rpow_natCast _ 10).symm
    _ = x ^ ((9 / 10 : ℝ) * 10) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (9 : ℝ) := by norm_num
    _ = x ^ 9 := Real.rpow_natCast _ _

lemma rpow_oneTenth_pow_ten (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 10 : ℝ)) ^ 10 = x := by
  calc
    (x ^ (1 / 10 : ℝ)) ^ 10 = (x ^ (1 / 10 : ℝ)) ^ (10 : ℝ) :=
      (Real.rpow_natCast _ 10).symm
    _ = x ^ ((1 / 10 : ℝ) * 10) := (Real.rpow_mul hx _ _).symm
    _ = x := by norm_num

lemma rpow_oneFifth_pow_ten (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 5 : ℝ)) ^ 10 = x ^ 2 := by
  calc
    (x ^ (1 / 5 : ℝ)) ^ 10 = (x ^ (1 / 5 : ℝ)) ^ (10 : ℝ) :=
      (Real.rpow_natCast _ 10).symm
    _ = x ^ ((1 / 5 : ℝ) * 10) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (2 : ℝ) := by norm_num
    _ = x ^ 2 := Real.rpow_natCast _ _

lemma sharpPlusCandidate_numeric_gain
    (a b leftRatio rightRatio y z edgeRatio : ℝ)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hleft : 0 < leftRatio) (hright : 0 < rightRatio)
    (hleftLe : leftRatio ≤ 1 - a) (hrightLe : rightRatio ≤ 1 - b)
    (hy : 0 < y) (hz : 0 < z)
    (hedge : (1 - a) ^ (9 / 10 : ℝ) * (1 - b) ^ (9 / 10 : ℝ) *
      y ^ (1 / 5 : ℝ) * z < edgeRatio) :
    1 < edgeRatio ^ 10 / (leftRatio ^ 9 * rightRatio ^ 9) /
      (y ^ 2 * z ^ 10) := by
  have hthreshold0 : 0 ≤
      (1 - a) ^ (9 / 10 : ℝ) * (1 - b) ^ (9 / 10 : ℝ) *
        y ^ (1 / 5 : ℝ) * z := by positivity
  have hpow := pow_lt_pow_left₀ hedge hthreshold0 (by norm_num : 10 ≠ 0)
  have hleftPow : leftRatio ^ 9 ≤ (1 - a) ^ 9 :=
    pow_le_pow_left₀ hleft.le hleftLe 9
  have hrightPow : rightRatio ^ 9 ≤ (1 - b) ^ 9 :=
    pow_le_pow_left₀ hright.le hrightLe 9
  have hdenLe : leftRatio ^ 9 * rightRatio ^ 9 * (y ^ 2 * z ^ 10) ≤
      (1 - a) ^ 9 * (1 - b) ^ 9 * (y ^ 2 * z ^ 10) := by
    gcongr
  have hthresholdPow :
      ((1 - a) ^ (9 / 10 : ℝ) * (1 - b) ^ (9 / 10 : ℝ) *
        y ^ (1 / 5 : ℝ) * z) ^ 10 =
        (1 - a) ^ 9 * (1 - b) ^ 9 * (y ^ 2 * z ^ 10) := by
    rw [mul_pow, mul_pow, mul_pow, rpow_nineTenths_pow_ten _ (by linarith),
      rpow_nineTenths_pow_ten _ (by linarith), rpow_oneFifth_pow_ten _ hy.le]
    ring
  rw [hthresholdPow] at hpow
  have hdenPos : 0 < leftRatio ^ 9 * rightRatio ^ 9 * (y ^ 2 * z ^ 10) := by
    positivity
  rw [div_div]
  apply (one_lt_div₀ hdenPos).2
  exact hdenLe.trans_lt hpow

lemma sharpLowerCandidate_numeric_gain
    (p : ℕ) (common lower z edgeRatio : ℝ)
    (hp : 0 < (p : ℝ)) (hcommon : 0 < common) (hcommonLe : common ≤ 1)
    (hlower : 0 < lower) (hz : 0 < z)
    (hedge : lower ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) * z <
      edgeRatio) :
    1 < edgeRatio ^ 10 / (common * lower) ^ 9 * ((p : ℝ) / z ^ 10) := by
  have hthreshold0 : 0 ≤
      lower ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) * z := by positivity
  have hpow := pow_lt_pow_left₀ hedge hthreshold0 (by norm_num : 10 ≠ 0)
  have hthresholdPow :
      (lower ^ (9 / 10 : ℝ) / (p : ℝ) ^ (1 / 10 : ℝ) * z) ^ 10 =
        lower ^ 9 / (p : ℝ) * z ^ 10 := by
    rw [mul_pow, div_pow, rpow_nineTenths_pow_ten lower hlower.le,
      rpow_oneTenth_pow_ten (p : ℝ) hp.le]
  rw [hthresholdPow] at hpow
  have hcommonPow : common ^ 9 ≤ 1 := pow_le_one₀ hcommon.le hcommonLe
  have hdenLe : (common * lower) ^ 9 * z ^ 10 ≤ lower ^ 9 * z ^ 10 := by
    calc
      (common * lower) ^ 9 * z ^ 10 =
          common ^ 9 * (lower ^ 9 * z ^ 10) := by rw [mul_pow]; ring
      _ ≤ 1 * (lower ^ 9 * z ^ 10) :=
        mul_le_mul_of_nonneg_right hcommonPow (by positivity)
      _ = lower ^ 9 * z ^ 10 := one_mul _
  have hpMul : lower ^ 9 * z ^ 10 < edgeRatio ^ 10 * (p : ℝ) := by
    apply (div_lt_iff₀ hp).mp
    calc
      lower ^ 9 * z ^ 10 / (p : ℝ) = lower ^ 9 / (p : ℝ) * z ^ 10 := by ring
      _ < edgeRatio ^ 10 := hpow
  have hdenPos : 0 < (common * lower) ^ 9 * z ^ 10 := by positivity
  calc
    (1 : ℝ) < edgeRatio ^ 10 * (p : ℝ) /
        ((common * lower) ^ 9 * z ^ 10) :=
      (one_lt_div₀ hdenPos).2 (hdenLe.trans_lt hpMul)
    _ = edgeRatio ^ 10 / (common * lower) ^ 9 * ((p : ℝ) / z ^ 10) := by
      field_simp

lemma adjoinPrime_primeFactor_ge_pow_of_ne (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes) (a b : ℕ)
    (V W : Finset ℕ) (S : PrimeAdjoinSpec G p a b V W) (hab : a ≠ b) :
    (p : ℝ) ^ valuationDistance a b ≤
      (G.adjoinPrime p hp hpnew a b V W S).primeFactor p := by
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hrpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpReal (by norm_num)
  have hbasePos : 0 < 1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (lt_trans zero_lt_one hrpow)).2
    simpa using hrpow
  have hbaseLe : 1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) ^ (31 / 30 : ℝ) := by positivity
    linarith
  have hdenPos : 0 < (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 :=
    pow_pos hbasePos 10
  have hdenLe : (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 ≤ 1 := by
    simpa using pow_le_pow_left₀ hbasePos.le hbaseLe 10
  simp only [primeFactor, adjoinPrime]
  simp only [Function.update_self, hab, false_and, if_false, sub_zero, one_pow, one_mul,
    natAbs_sub_eq_valuationDistance]
  apply (le_div_iff₀ hdenPos).2
  exact mul_le_of_le_one_right (by positivity) hdenLe

lemma adjoinPrime_primeFactor_eq_of_ne (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes) (a b : ℕ)
    (V W : Finset ℕ) (S : PrimeAdjoinSpec G p a b V W) (hab : a ≠ b) :
    (G.adjoinPrime p hp hpnew a b V W S).primeFactor p =
      (p : ℝ) ^ valuationDistance a b /
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 := by
  simp only [primeFactor, adjoinPrime, Function.update_self, hab, false_and,
    if_false, sub_zero, one_pow, one_mul, natAbs_sub_eq_valuationDistance]

lemma adjoinPrime_primeFactor_eq_same_pos (G : GraphData) (p k : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (V W : Finset ℕ) (S : PrimeAdjoinSpec G p k k V W) (hk : 1 ≤ k) :
    (G.adjoinPrime p hp hpnew k k V W S).primeFactor p =
      1 / ((1 - 1 / (p : ℝ)) ^ 2 *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10) := by
  simp [primeFactor, adjoinPrime, hk]

lemma adjoinPrime_primeFactor_eq_same_zero (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (V W : Finset ℕ) (S : PrimeAdjoinSpec G p 0 0 V W) :
    (G.adjoinPrime p hp hpnew 0 0 V W S).primeFactor p =
      1 / (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 := by
  simp [primeFactor, adjoinPrime]

lemma valuationFiber_density_ratio (G : GraphData) (p a b : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (ha : 0 < G.leftValuationMass p a) (hb : 0 < G.rightValuationMass p b) :
    (G.induced (G.leftValuationFiber p a)
        (G.rightValuationFiber p b)).toWeightedGraph.density /
        G.toWeightedGraph.density =
      (G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass) /
        (G.leftValuationFraction p a * G.rightValuationFraction p b) := by
  have hGleft := (G.leftMass_pos_of_edgeMass_pos hedge).ne'
  have hGright := (G.rightMass_pos_of_edgeMass_pos hedge).ne'
  have hGedge := hedge.ne'
  rw [WeightedGraph.density, WeightedGraph.density]
  rw [G.induced_leftMass_leftValuationFiber p a b,
    G.induced_rightMass_rightValuationFiber p a b]
  change (G.valuationFiberEdgeMass p a b /
      (G.leftValuationMass p a * G.rightValuationMass p b)) /
      (G.toWeightedGraph.edgeMass /
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) = _
  simp only [leftValuationFraction, rightValuationFraction]
  field_simp [hGleft, hGright, hGedge, ha.ne', hb.ne']

lemma adjoinPrimeGain_valuationFiber (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes) (a b : ℕ)
    (S : PrimeAdjoinSpec G p a b (G.leftValuationFiber p a)
      (G.rightValuationFiber p b))
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (ha : 0 < G.leftValuationMass p a) (hb : 0 < G.rightValuationMass p b) :
    G.adjoinPrimeGain p hp hpnew a b (G.leftValuationFiber p a)
        (G.rightValuationFiber p b) S =
      (G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass) ^ 10 /
        (G.leftValuationFraction p a * G.rightValuationFraction p b) ^ 9 *
        (G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
          (G.rightValuationFiber p b) S).primeFactor p := by
  have hGleft := (G.leftMass_pos_of_edgeMass_pos hedge).ne'
  have hGright := (G.rightMass_pos_of_edgeMass_pos hedge).ne'
  simp only [adjoinPrimeGain, valuationFiberEdgeMass,
    G.induced_leftMass_leftValuationFiber p a b,
    G.induced_rightMass_rightValuationFiber p a b,
    leftValuationFraction, rightValuationFraction]
  field_simp [hGleft, hGright, ha.ne', hb.ne']

lemma diagonal_ratio_lower_bounds (x e : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (he : x ^ (9 / 10 : ℝ) ≤ e) :
    1 ≤ e ^ 10 / x ^ 9 ∧ 1 ≤ e / x := by
  have hxRpow : x ≤ x ^ (9 / 10 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1
      (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hxe : x ≤ e := hxRpow.trans he
  have hpowIdentity : x ^ 9 = (x ^ (9 / 10 : ℝ)) ^ 10 := by
    calc
      x ^ 9 = x ^ (9 : ℝ) := (Real.rpow_natCast x 9).symm
      _ = x ^ ((9 / 10 : ℝ) * 10) := by norm_num
      _ = (x ^ (9 / 10 : ℝ)) ^ (10 : ℝ) := Real.rpow_mul hx.le _ _
      _ = (x ^ (9 / 10 : ℝ)) ^ 10 := Real.rpow_natCast _ 10
  have hpow : x ^ 9 ≤ e ^ 10 := by
    rw [hpowIdentity]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) he 10
  exact ⟨(one_le_div₀ (pow_pos hx 9)).2 hpow, (one_le_div₀ hx).2 hxe⟩

lemma offDiagonalPower_eq (p d : ℕ) :
    ((p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)) ^ d =
      (p : ℝ) ^ d / ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 11 := by
  have hden : ((2 : ℝ) ^ (11 / 20 : ℝ)) ^ d =
      ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 11 := by
    calc
      ((2 : ℝ) ^ (11 / 20 : ℝ)) ^ d =
          ((2 : ℝ) ^ (11 / 20 : ℝ)) ^ (d : ℝ) := by
            rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((11 / 20 : ℝ) * d) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (((d : ℝ) / 20) * 11) := by
            congr 1
            ring
      _ = ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ (11 : ℝ) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ((2 : ℝ) ^ ((d : ℝ) / 20)) ^ 11 := Real.rpow_natCast _ 11
  rw [div_pow, hden]

lemma offDiagonal_numeric_ratio_bound
    (x e defect z primePower : ℝ) (hx : 0 < x) (hdefect : x ≤ defect)
    (hz : 1 ≤ z) (he : defect / (1000 * z) ≤ e)
    (hprimePower : 0 ≤ primePower) :
    defect ^ 2 / (1000 ^ 11 * x) * (primePower / z ^ 11) ≤
      min (e ^ 10 / x ^ 9 * primePower)
        ((e / x) * (e ^ 10 / x ^ 9 * primePower)) := by
  have hdefectPos : 0 < defect := lt_of_lt_of_le hx hdefect
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hdenpos : 0 < 1000 * z := mul_pos (by norm_num) hzpos
  have hde : defect ≤ 1000 * z * e := by
    simpa [mul_comm] using (div_le_iff₀ hdenpos).1 he
  have hepos : 0 < e := by nlinarith [hdefectPos]
  have hx8 : x ^ 8 ≤ defect ^ 8 := pow_le_pow_left₀ hx.le hdefect 8
  have hx9 : x ^ 9 ≤ defect ^ 9 := pow_le_pow_left₀ hx.le hdefect 9
  have hde10 : defect ^ 10 ≤ (1000 * z * e) ^ 10 :=
    pow_le_pow_left₀ hdefectPos.le hde 10
  have hde11 : defect ^ 11 ≤ (1000 * z * e) ^ 11 :=
    pow_le_pow_left₀ hdefectPos.le hde 11
  have hpoly10 : defect ^ 2 * x ^ 8 ≤ 1000 ^ 11 * z ^ 11 * e ^ 10 := by
    calc
      defect ^ 2 * x ^ 8 ≤ defect ^ 2 * defect ^ 8 :=
        mul_le_mul_of_nonneg_left hx8 (sq_nonneg defect)
      _ = defect ^ 10 := by ring
      _ ≤ (1000 * z * e) ^ 10 := hde10
      _ = 1000 ^ 10 * z ^ 10 * e ^ 10 := by ring
      _ ≤ 1000 ^ 11 * z ^ 11 * e ^ 10 := by
        have hfactor : 1 ≤ 1000 * z := by nlinarith
        calc
          1000 ^ 10 * z ^ 10 * e ^ 10 ≤
              (1000 ^ 10 * z ^ 10 * e ^ 10) * (1000 * z) :=
            le_mul_of_one_le_right (by positivity) hfactor
          _ = _ := by ring
  have hpoly11 : defect ^ 2 * x ^ 9 ≤ 1000 ^ 11 * z ^ 11 * e ^ 11 := by
    calc
      defect ^ 2 * x ^ 9 ≤ defect ^ 2 * defect ^ 9 :=
        mul_le_mul_of_nonneg_left hx9 (sq_nonneg defect)
      _ = defect ^ 11 := by ring
      _ ≤ (1000 * z * e) ^ 11 := hde11
      _ = _ := by ring
  have hcross10 := mul_le_mul_of_nonneg_right hpoly10 hx.le
  have hcross11 := mul_le_mul_of_nonneg_right hpoly11 hx.le
  have hnorm10 : defect ^ 2 / (1000 ^ 11 * x) / z ^ 11 ≤ e ^ 10 / x ^ 9 := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (1000 ^ 11 * x) * z ^ 11)
      (by positivity : 0 < x ^ 9)).2
    ring_nf at hcross10 ⊢
    exact hcross10
  have hnorm11 : defect ^ 2 / (1000 ^ 11 * x) / z ^ 11 ≤ e ^ 11 / x ^ 10 := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (1000 ^ 11 * x) * z ^ 11)
      (by positivity : 0 < x ^ 10)).2
    ring_nf at hcross11 ⊢
    exact hcross11
  apply le_min
  · calc
      defect ^ 2 / (1000 ^ 11 * x) * (primePower / z ^ 11) =
          (defect ^ 2 / (1000 ^ 11 * x) / z ^ 11) * primePower := by ring
      _ ≤ (e ^ 10 / x ^ 9) * primePower :=
        mul_le_mul_of_nonneg_right hnorm10 hprimePower
  · calc
      defect ^ 2 / (1000 ^ 11 * x) * (primePower / z ^ 11) =
          (defect ^ 2 / (1000 ^ 11 * x) / z ^ 11) * primePower := by ring
      _ ≤ (e ^ 11 / x ^ 10) * primePower :=
        mul_le_mul_of_nonneg_right hnorm11 hprimePower
      _ = (e / x) * (e ^ 10 / x ^ 9 * primePower) := by ring

lemma diagonal_valuationFiber_profit (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes) (k : ℕ)
    (S : PrimeAdjoinSpec G p k k (G.leftValuationFiber p k)
      (G.rightValuationFiber p k))
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : k ∈ G.leftPositiveValuationLevels p)
    (hright : k ∈ G.rightPositiveValuationLevels p)
    (hbound : (G.leftValuationFraction p k * G.rightValuationFraction p k) ^
      (9 / 10 : ℝ) ≤ G.valuationFiberEdgeMass p k k / G.toWeightedGraph.edgeMass) :
    0 < (G.induced (G.leftValuationFiber p k)
        (G.rightValuationFiber p k)).toWeightedGraph.edgeMass ∧
      1 ≤ (G.induced (G.leftValuationFiber p k)
        (G.rightValuationFiber p k)).toWeightedGraph.density /
          G.toWeightedGraph.density ∧
      1 ≤ (G.adjoinPrime p hp hpnew k k (G.leftValuationFiber p k)
        (G.rightValuationFiber p k) S).quality / G.quality := by
  have hα := G.leftValuationFraction_pos_of_mem p k hedge hleft
  have hβ := G.rightValuationFraction_pos_of_mem p k hedge hright
  have hαle := G.leftValuationFraction_le_one p k hedge
  have hβle := G.rightValuationFraction_le_one p k hedge
  let x := G.leftValuationFraction p k * G.rightValuationFraction p k
  let e := G.valuationFiberEdgeMass p k k / G.toWeightedGraph.edgeMass
  have hx : 0 < x := mul_pos hα hβ
  have hxle : x ≤ 1 := by
    calc
      x ≤ G.leftValuationFraction p k * 1 :=
        mul_le_mul_of_nonneg_left hβle hα.le
      _ ≤ 1 := by simpa using hαle
  have hnumeric := diagonal_ratio_lower_bounds x e hx hxle
    (by simpa [x, e] using hbound)
  have hepos : 0 < e := lt_of_lt_of_le hx ((one_le_div₀ hx).mp hnumeric.2)
  have hfiber : 0 < G.valuationFiberEdgeMass p k k := by
    have hmul := mul_pos hepos hedge
    simpa [e, div_mul_cancel₀ _ hedge.ne'] using hmul
  have hleftMass : 0 < G.leftValuationMass p k := (Finset.mem_filter.mp hleft).2
  have hrightMass : 0 < G.rightValuationMass p k := (Finset.mem_filter.mp hright).2
  refine ⟨by simpa [valuationFiberEdgeMass] using hfiber, ?_, ?_⟩
  · rw [G.valuationFiber_density_ratio p k k hedge hleftMass hrightMass]
    exact hnumeric.2
  · rw [G.adjoinPrime_quality_ratio p hp hpnew k k _ _ S hedge
      (by simpa [valuationFiberEdgeMass] using hfiber)]
    rw [G.adjoinPrimeGain_valuationFiber p hp hpnew k k S hedge hleftMass hrightMass]
    have hfactor : 1 ≤ (G.adjoinPrime p hp hpnew k k
        (G.leftValuationFiber p k) (G.rightValuationFiber p k) S).primeFactor p :=
      le_of_lt ((G.adjoinPrime p hp hpnew k k
        (G.leftValuationFiber p k) (G.rightValuationFiber p k) S).primeFactor_one_lt hp)
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hnumeric.1 hfactor (by norm_num) (by positivity)

lemma offDiagonal_valuationFiber_ratio_bound (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes) (a b : ℕ)
    (S : PrimeAdjoinSpec G p a b (G.leftValuationFiber p a)
      (G.rightValuationFiber p b))
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : a ∈ G.leftPositiveValuationLevels p)
    (hright : b ∈ G.rightPositiveValuationLevels p) (hab : a ≠ b)
    (hbound :
      (G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
        G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
        G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
        G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)) /
        (1000 * (2 : ℝ) ^ ((valuationDistance a b : ℝ) / 20)) ≤
      G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass) :
    let defect :=
      G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
        G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
        G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
        G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)
    0 < (G.induced (G.leftValuationFiber p a)
        (G.rightValuationFiber p b)).toWeightedGraph.edgeMass ∧
      defect ^ 2 /
          (1000 ^ 11 * (G.leftValuationFraction p a * G.rightValuationFraction p b)) *
          ((p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)) ^ valuationDistance a b ≤
        min ((G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
          (G.rightValuationFiber p b) S).quality / G.quality)
          (((G.induced (G.leftValuationFiber p a)
              (G.rightValuationFiber p b)).toWeightedGraph.density /
              G.toWeightedGraph.density) *
            ((G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
              (G.rightValuationFiber p b) S).quality / G.quality)) := by
  dsimp only
  let αa := G.leftValuationFraction p a
  let αb := G.leftValuationFraction p b
  let βa := G.rightValuationFraction p a
  let βb := G.rightValuationFraction p b
  let x := αa * βb
  let defect := αa * (1 - βa) + βa * (1 - αa) +
    αb * (1 - βb) + βb * (1 - αb)
  let z := (2 : ℝ) ^ ((valuationDistance a b : ℝ) / 20)
  let e := G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass
  have hαa : 0 < αa := G.leftValuationFraction_pos_of_mem p a hedge hleft
  have hβb : 0 < βb := G.rightValuationFraction_pos_of_mem p b hedge hright
  have hx : 0 < x := mul_pos hαa hβb
  have hαaLe := G.leftValuationFraction_le_one p a hedge
  have hαbLe := G.leftValuationFraction_le_one p b hedge
  have hβaLe := G.rightValuationFraction_le_one p a hedge
  have hβbLe := G.rightValuationFraction_le_one p b hedge
  have hαaNonneg := G.leftValuationFraction_nonneg p a
  have hαbNonneg := G.leftValuationFraction_nonneg p b
  have hβaNonneg := G.rightValuationFraction_nonneg p a
  have hβbNonneg := G.rightValuationFraction_nonneg p b
  have hβpair := G.rightValuationFraction_add_le_one p a b hedge hab
  have hfirst : x ≤ αa * (1 - βa) := by
    apply mul_le_mul_of_nonneg_left _ hαaNonneg
    dsimp [βa, βb]
    linarith
  have hterm2 : 0 ≤ βa * (1 - αa) :=
    mul_nonneg hβaNonneg (sub_nonneg.mpr hαaLe)
  have hterm3 : 0 ≤ αb * (1 - βb) :=
    mul_nonneg hαbNonneg (sub_nonneg.mpr hβbLe)
  have hterm4 : 0 ≤ βb * (1 - αb) :=
    mul_nonneg hβbNonneg (sub_nonneg.mpr hαbLe)
  have hdefect : x ≤ defect := by
    dsimp [defect, αa, αb, βa, βb, x] at hfirst hterm2 hterm3 hterm4 ⊢
    linarith
  have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by positivity)
  have heBound : defect / (1000 * z) ≤ e := by
    simpa [defect, z, e, αa, αb, βa, βb, add_assoc] using hbound
  have hepos : 0 < e := lt_of_lt_of_le
    (div_pos (lt_of_lt_of_le hx hdefect)
      (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hz))) heBound
  have hfiber : 0 < G.valuationFiberEdgeMass p a b := by
    have hmul := mul_pos hepos hedge
    simpa [e, div_mul_cancel₀ _ hedge.ne'] using hmul
  have hleftMass : 0 < G.leftValuationMass p a := (Finset.mem_filter.mp hleft).2
  have hrightMass : 0 < G.rightValuationMass p b := (Finset.mem_filter.mp hright).2
  have hnumeric := offDiagonal_numeric_ratio_bound x e defect z
    ((p : ℝ) ^ valuationDistance a b) hx hdefect hz heBound (by positivity)
  rw [← offDiagonalPower_eq] at hnumeric
  refine ⟨by simpa [valuationFiberEdgeMass] using hfiber, ?_⟩
  rw [G.adjoinPrime_quality_ratio p hp hpnew a b _ _ S hedge
      (by simpa [valuationFiberEdgeMass] using hfiber)]
  rw [G.valuationFiber_density_ratio p a b hedge hleftMass hrightMass]
  rw [G.adjoinPrimeGain_valuationFiber p hp hpnew a b S hedge hleftMass hrightMass]
  have hfactor := G.adjoinPrime_primeFactor_ge_pow_of_ne p hp hpnew a b _ _ S hab
  have hqbase : e ^ 10 / x ^ 9 * (p : ℝ) ^ valuationDistance a b ≤
      e ^ 10 / x ^ 9 *
        (G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
          (G.rightValuationFiber p b) S).primeFactor p :=
    mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hdr : 0 ≤ e / x := div_nonneg hepos.le hx.le
  have hmin := min_le_min hqbase (mul_le_mul_of_nonneg_left hqbase hdr)
  simpa [x, e, defect, z, αa, αb, βa, βb, add_assoc] using hnumeric.trans hmin

lemma commonLevel_concentration_of_offDiagonal_smallGain
    (p d : ℕ) (αa αb βa βb : ℝ)
    (hpLarge : (10 ^ 40 : ℕ) < p) (hd : 0 < d)
    (hαa : 0 < αa) (hβb : 0 < βb)
    (hαa0 : 0 ≤ αa) (hαb0 : 0 ≤ αb) (hβa0 : 0 ≤ βa) (hβb0 : 0 ≤ βb)
    (hαa1 : αa ≤ 1) (hαb1 : αb ≤ 1) (hβa1 : βa ≤ 1) (hβb1 : βb ≤ 1)
    (hβpair : βa + βb ≤ 1)
    (hsmall :
      let defect := αa * (1 - βa) + βa * (1 - αa) +
        αb * (1 - βb) + βb * (1 - αb)
      defect ^ 2 / (1000 ^ 11 * (αa * βb)) *
          ((p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)) ^ d < 2) :
    (1 - (10 ^ 40 : ℝ) / p ≤ αa ∧ 1 - (10 ^ 40 : ℝ) / p ≤ βa) ∨
      (1 - (10 ^ 40 : ℝ) / p ≤ αb ∧ 1 - (10 ^ 40 : ℝ) / p ≤ βb) := by
  let x := αa * βb
  let defect := αa * (1 - βa) + βa * (1 - αa) +
    αb * (1 - βb) + βb * (1 - αb)
  let base := (p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)
  let q := defect ^ 2 / x
  have hpReal : (10 ^ 40 : ℝ) < p := by exact_mod_cast hpLarge
  have hpPos : 0 < (p : ℝ) := lt_trans (by positivity) hpReal
  have hx : 0 < x := mul_pos hαa hβb
  have hterm1 : 0 ≤ αa * (1 - βa) := mul_nonneg hαa0 (sub_nonneg.mpr hβa1)
  have hterm2 : 0 ≤ βa * (1 - αa) := mul_nonneg hβa0 (sub_nonneg.mpr hαa1)
  have hterm3 : 0 ≤ αb * (1 - βb) := mul_nonneg hαb0 (sub_nonneg.mpr hβb1)
  have hterm4 : 0 ≤ βb * (1 - αb) := mul_nonneg hβb0 (sub_nonneg.mpr hαb1)
  have hdefect0 : 0 ≤ defect := by
    dsimp [defect]
    positivity
  have hxdefect : x ≤ defect := by
    have hfirst : x ≤ αa * (1 - βa) := by
      apply mul_le_mul_of_nonneg_left _ hαa0
      linarith
    dsimp [defect, x] at hfirst ⊢
    linarith only [hfirst, hterm2, hterm3, hterm4]
  have hdefectPos : 0 < defect := lt_of_lt_of_le hx hxdefect
  have hdenRpowPos : 0 < (2 : ℝ) ^ (11 / 20 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hdenRpowLe : (2 : ℝ) ^ (11 / 20 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (11 / 20 : ℝ) ≤ 1)
  have hbaseLower : (p : ℝ) / 2 ≤ base := by
    dsimp [base]
    exact div_le_div_of_nonneg_left hpPos.le hdenRpowPos hdenRpowLe
  have hpTwo : (2 : ℝ) < p := lt_trans (by norm_num) hpReal
  have hbaseOne : 1 ≤ base := by
    exact ((one_lt_div₀ (by norm_num : (0 : ℝ) < 2)).2 hpTwo).le.trans hbaseLower
  have hbasePow : (p : ℝ) / 2 ≤ base ^ d :=
    hbaseLower.trans (by simpa using pow_le_pow_right₀ hbaseOne hd)
  have hcoeff0 : 0 ≤ defect ^ 2 / (1000 ^ 11 * x) := by positivity
  have hlower : defect ^ 2 / (1000 ^ 11 * x) * ((p : ℝ) / 2) ≤
      defect ^ 2 / (1000 ^ 11 * x) * base ^ d :=
    mul_le_mul_of_nonneg_left hbasePow hcoeff0
  have hsmall' : defect ^ 2 / (1000 ^ 11 * x) * base ^ d < 2 := by
    simpa [defect, base] using hsmall
  have hlowerSmall := lt_of_le_of_lt hlower hsmall'
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqLower : q / (1000 ^ 11 : ℝ) * ((p : ℝ) / 2) < 2 := by
    have hrewrite : q / (1000 ^ 11 : ℝ) =
        defect ^ 2 / (1000 ^ 11 * x) := by
      dsimp [q]
      ring
    rw [hrewrite]
    exact hlowerSmall
  have hqp : q * (p : ℝ) < 4 * 1000 ^ 11 := by
    norm_num [div_eq_mul_inv] at hqLower ⊢
    nlinarith only [hqLower]
  have hqSmall : q < 1 / 5 := by
    by_contra hnot
    have hqge : (1 / 5 : ℝ) ≤ q := not_lt.mp hnot
    have hmul : (1 / 5 : ℝ) * p ≤ q * p :=
      mul_le_mul_of_nonneg_right hqge hpPos.le
    have hlarge : 4 * (1000 : ℝ) ^ 11 < (1 / 5 : ℝ) * p := by
      calc
        4 * (1000 : ℝ) ^ 11 < (1 / 5 : ℝ) * (10 ^ 40 : ℝ) := by norm_num
        _ < (1 / 5 : ℝ) * p := mul_lt_mul_of_pos_left hpReal (by norm_num)
    linarith only [hqp, hmul, hlarge]
  have hdefectLeQ : defect ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hx).2
    have hmul := mul_le_mul_of_nonneg_left hxdefect hdefect0
    nlinarith only [hmul]
  have hdefectBound : defect ≤ (10 ^ 34 : ℝ) / p := by
    apply (le_div_iff₀ hpPos).2
    have hmul := mul_le_mul_of_nonneg_right hdefectLeQ hpPos.le
    have hconst : 4 * (1000 : ℝ) ^ 11 < (10 ^ 34 : ℝ) := by norm_num
    linarith only [hmul, hqp, hconst]
  have htwoDefectBound : 2 * defect ≤ (10 ^ 40 : ℝ) / p := by
    calc
      2 * defect ≤ 2 * ((10 ^ 34 : ℝ) / p) :=
        mul_le_mul_of_nonneg_left hdefectBound (by norm_num)
      _ = (2 * (10 ^ 34 : ℝ)) / p := by ring
      _ ≤ (10 ^ 40 : ℝ) / p :=
        div_le_div_of_nonneg_right (by norm_num) hpPos.le
  have htwoDefectHalf : 2 * defect < 1 / 2 := by
    calc
      2 * defect ≤ 2 * ((10 ^ 34 : ℝ) / p) :=
        mul_le_mul_of_nonneg_left hdefectBound (by norm_num)
      _ = (2 * (10 ^ 34 : ℝ)) / p := by ring
      _ < 1 / 2 := by
        apply (div_lt_iff₀ hpPos).2
        nlinarith only [hpReal]
  have hlargeLevel : (1 / 2 : ℝ) ≤ βa ∨ (1 / 2 : ℝ) ≤ αb := by
    by_contra hnot
    push Not at hnot
    have hpart : αa * (1 - βa) + βb * (1 - αb) ≤ defect := by
      dsimp [defect]
      linarith only [hterm2, hterm3]
    have hfirstLarge : αa / 2 < αa * (1 - βa) := by
      have hmul := mul_lt_mul_of_pos_left hnot.1 hαa
      linarith only [hmul]
    have hfourthLarge : βb / 2 < βb * (1 - αb) := by
      have hmul := mul_lt_mul_of_pos_left hnot.2 hβb
      linarith only [hmul]
    have hsum : (αa + βb) / 2 < defect := by
      linarith only [hpart, hfirstLarge, hfourthLarge]
    have hamgm : 4 * x ≤ (αa + βb) ^ 2 := by
      dsimp [x]
      nlinarith only [sq_nonneg (αa - βb)]
    have hxHalf : x ≤ ((αa + βb) / 2) ^ 2 := by
      nlinarith only [hamgm]
    have hsumPos : 0 < (αa + βb) / 2 := by positivity
    have hsquares := pow_lt_pow_left₀ hsum hsumPos.le (by norm_num : 2 ≠ 0)
    have hxSq : x < defect ^ 2 := hxHalf.trans_lt hsquares
    have hqOne : 1 < q := by
      dsimp [q]
      exact (one_lt_div₀ hx).2 hxSq
    linarith only [hqSmall, hqOne]
  rcases hlargeLevel with hβaHalf | hαbHalf
  · left
    have hαaDefect : 1 - αa ≤ 2 * defect := by
      have hterm : βa * (1 - αa) ≤ defect := by
        dsimp [defect]
        linarith only [hterm1, hterm3, hterm4]
      have hhalf : (1 / 2 : ℝ) * (1 - αa) ≤ βa * (1 - αa) :=
        mul_le_mul_of_nonneg_right hβaHalf (sub_nonneg.mpr hαa1)
      linarith only [hterm, hhalf]
    have hαaHalf : (1 / 2 : ℝ) ≤ αa := by
      linarith only [hαaDefect, htwoDefectHalf]
    have hβaDefect : 1 - βa ≤ 2 * defect := by
      have hterm : αa * (1 - βa) ≤ defect := by
        dsimp [defect]
        linarith only [hterm2, hterm3, hterm4]
      have hhalf : (1 / 2 : ℝ) * (1 - βa) ≤ αa * (1 - βa) :=
        mul_le_mul_of_nonneg_right hαaHalf (sub_nonneg.mpr hβa1)
      linarith only [hterm, hhalf]
    constructor <;> linarith only [hαaDefect, hβaDefect, htwoDefectBound]
  · right
    have hβbDefect : 1 - βb ≤ 2 * defect := by
      have hterm : αb * (1 - βb) ≤ defect := by
        dsimp [defect]
        linarith only [hterm1, hterm2, hterm4]
      have hhalf : (1 / 2 : ℝ) * (1 - βb) ≤ αb * (1 - βb) :=
        mul_le_mul_of_nonneg_right hαbHalf (sub_nonneg.mpr hβb1)
      linarith only [hterm, hhalf]
    have hβbHalf : (1 / 2 : ℝ) ≤ βb := by
      linarith only [hβbDefect, htwoDefectHalf]
    have hαbDefect : 1 - αb ≤ 2 * defect := by
      have hterm : βb * (1 - αb) ≤ defect := by
        dsimp [defect]
        linarith only [hterm1, hterm2, hterm3]
      have hhalf : (1 / 2 : ℝ) * (1 - αb) ≤ βb * (1 - αb) :=
        mul_le_mul_of_nonneg_right hβbHalf (sub_nonneg.mpr hαb1)
      linarith only [hterm, hhalf]
    constructor <;> linarith only [hαbDefect, hβbDefect, htwoDefectBound]

lemma commonLevel_nineTenths_of_offDiagonal_smallGain
    (p d : ℕ) (αa αb βa βb : ℝ)
    (hp : p.Prime) (hd : 0 < d)
    (hαa : 0 < αa) (hβb : 0 < βb)
    (hαa0 : 0 ≤ αa) (hαb0 : 0 ≤ αb) (hβa0 : 0 ≤ βa) (hβb0 : 0 ≤ βb)
    (hαa1 : αa ≤ 1) (hαb1 : αb ≤ 1) (hβa1 : βa ≤ 1) (hβb1 : βb ≤ 1)
    (hβpair : βa + βb ≤ 1)
    (hsmall :
      let defect := αa * (1 - βa) + βa * (1 - αa) +
        αb * (1 - βb) + βb * (1 - αb)
      defect ^ 2 / (1000 ^ 11 * (αa * βb)) *
          ((p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)) ^ d < 1 / 10 ^ 40) :
    (max (9 / 10 : ℝ) (1 - (10 ^ 40 : ℝ) / p) ≤ αa ∧
        max (9 / 10 : ℝ) (1 - (10 ^ 40 : ℝ) / p) ≤ βa) ∨
      (max (9 / 10 : ℝ) (1 - (10 ^ 40 : ℝ) / p) ≤ αb ∧
        max (9 / 10 : ℝ) (1 - (10 ^ 40 : ℝ) / p) ≤ βb) := by
  let x := αa * βb
  let defect := αa * (1 - βa) + βa * (1 - αa) +
    αb * (1 - βb) + βb * (1 - αb)
  let base := (p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)
  let q := defect ^ 2 / x
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpPos : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hpReal
  have hx : 0 < x := mul_pos hαa hβb
  have hterm1 : 0 ≤ αa * (1 - βa) := mul_nonneg hαa0 (sub_nonneg.mpr hβa1)
  have hterm2 : 0 ≤ βa * (1 - αa) := mul_nonneg hβa0 (sub_nonneg.mpr hαa1)
  have hterm3 : 0 ≤ αb * (1 - βb) := mul_nonneg hαb0 (sub_nonneg.mpr hβb1)
  have hterm4 : 0 ≤ βb * (1 - αb) := mul_nonneg hβb0 (sub_nonneg.mpr hαb1)
  have hdefect0 : 0 ≤ defect := by
    dsimp [defect]
    positivity
  have hxdefect : x ≤ defect := by
    have hfirst : x ≤ αa * (1 - βa) := by
      apply mul_le_mul_of_nonneg_left _ hαa0
      linarith
    dsimp [defect, x] at hfirst ⊢
    linarith only [hfirst, hterm2, hterm3, hterm4]
  have hdenRpowPos : 0 < (2 : ℝ) ^ (11 / 20 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hdenRpowLe : (2 : ℝ) ^ (11 / 20 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (11 / 20 : ℝ) ≤ 1)
  have hbaseOne : 1 ≤ base := by
    dsimp [base]
    apply (le_div_iff₀ hdenRpowPos).2
    simpa only [one_mul] using hdenRpowLe.trans hpReal
  have hbaseLower : (p : ℝ) / 2 ≤ base := by
    dsimp [base]
    exact div_le_div_of_nonneg_left hpPos.le hdenRpowPos hdenRpowLe
  have hbasePow : 1 ≤ base ^ d :=
    hbaseOne.trans (by simpa using pow_le_pow_right₀ hbaseOne hd)
  have hbasePowLower : (p : ℝ) / 2 ≤ base ^ d :=
    hbaseLower.trans (by simpa using pow_le_pow_right₀ hbaseOne hd)
  have hcoeff0 : 0 ≤ defect ^ 2 / (1000 ^ 11 * x) := by positivity
  have hlower : defect ^ 2 / (1000 ^ 11 * x) ≤
      defect ^ 2 / (1000 ^ 11 * x) * base ^ d := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbasePow hcoeff0
  have hsmall' : defect ^ 2 / (1000 ^ 11 * x) * base ^ d < 1 / 10 ^ 40 := by
    simpa [defect, base] using hsmall
  have hcoeffSmall := lt_of_le_of_lt hlower hsmall'
  have hlowerP : defect ^ 2 / (1000 ^ 11 * x) * ((p : ℝ) / 2) ≤
      defect ^ 2 / (1000 ^ 11 * x) * base ^ d :=
    mul_le_mul_of_nonneg_left hbasePowLower hcoeff0
  have hcoeffPSmall := lt_of_le_of_lt hlowerP hsmall'
  have hqSmall : q < 1 / 10 ^ 7 := by
    have hrewrite : q / (1000 ^ 11 : ℝ) =
        defect ^ 2 / (1000 ^ 11 * x) := by
      dsimp [q]
      ring
    rw [← hrewrite] at hcoeffSmall
    norm_num [div_eq_mul_inv] at hcoeffSmall ⊢
    linarith only [hcoeffSmall]
  have hqFifth : q < 1 / 5 := hqSmall.trans (by norm_num)
  have hqpSmall : q * (p : ℝ) < 1 := by
    have hrewrite : q / (1000 ^ 11 : ℝ) =
        defect ^ 2 / (1000 ^ 11 * x) := by
      dsimp [q]
      ring
    rw [← hrewrite] at hcoeffPSmall
    norm_num [div_eq_mul_inv] at hcoeffPSmall ⊢
    nlinarith only [hcoeffPSmall]
  have hdefectLeQ : defect ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hx).2
    have hmul := mul_le_mul_of_nonneg_left hxdefect hdefect0
    nlinarith only [hmul]
  have htwoDefectTenth : 2 * defect < 1 / 10 := by
    linarith only [hdefectLeQ, hqSmall]
  have htwoDefectBound : 2 * defect ≤ (10 ^ 40 : ℝ) / p := by
    apply (le_div_iff₀ hpPos).2
    have hmul := mul_le_mul_of_nonneg_right hdefectLeQ hpPos.le
    nlinarith only [hmul, hqpSmall]
  have hlargeLevel : (1 / 2 : ℝ) ≤ βa ∨ (1 / 2 : ℝ) ≤ αb := by
    by_contra hnot
    push Not at hnot
    have hpart : αa * (1 - βa) + βb * (1 - αb) ≤ defect := by
      dsimp [defect]
      linarith only [hterm2, hterm3]
    have hfirstLarge : αa / 2 < αa * (1 - βa) := by
      have hmul := mul_lt_mul_of_pos_left hnot.1 hαa
      linarith only [hmul]
    have hfourthLarge : βb / 2 < βb * (1 - αb) := by
      have hmul := mul_lt_mul_of_pos_left hnot.2 hβb
      linarith only [hmul]
    have hsum : (αa + βb) / 2 < defect := by
      linarith only [hpart, hfirstLarge, hfourthLarge]
    have hamgm : 4 * x ≤ (αa + βb) ^ 2 := by
      dsimp [x]
      nlinarith only [sq_nonneg (αa - βb)]
    have hxHalf : x ≤ ((αa + βb) / 2) ^ 2 := by
      nlinarith only [hamgm]
    have hsumPos : 0 < (αa + βb) / 2 := by positivity
    have hsquares := pow_lt_pow_left₀ hsum hsumPos.le (by norm_num : 2 ≠ 0)
    have hxSq : x < defect ^ 2 := hxHalf.trans_lt hsquares
    have hqOne : 1 < q := by
      dsimp [q]
      exact (one_lt_div₀ hx).2 hxSq
    linarith only [hqFifth, hqOne]
  rcases hlargeLevel with hβaHalf | hαbHalf
  · left
    have hαaDefect : 1 - αa ≤ 2 * defect := by
      have hterm : βa * (1 - αa) ≤ defect := by
        dsimp [defect]
        linarith only [hterm1, hterm3, hterm4]
      have hhalf : (1 / 2 : ℝ) * (1 - αa) ≤ βa * (1 - αa) :=
        mul_le_mul_of_nonneg_right hβaHalf (sub_nonneg.mpr hαa1)
      linarith only [hterm, hhalf]
    have hαaHalf : (1 / 2 : ℝ) ≤ αa := by
      linarith only [hαaDefect, htwoDefectTenth]
    have hβaDefect : 1 - βa ≤ 2 * defect := by
      have hterm : αa * (1 - βa) ≤ defect := by
        dsimp [defect]
        linarith only [hterm2, hterm3, hterm4]
      have hhalf : (1 / 2 : ℝ) * (1 - βa) ≤ αa * (1 - βa) :=
        mul_le_mul_of_nonneg_right hαaHalf (sub_nonneg.mpr hβa1)
      linarith only [hterm, hhalf]
    constructor
    · apply max_le
      · linarith only [hαaDefect, htwoDefectTenth]
      · linarith only [hαaDefect, htwoDefectBound]
    · apply max_le
      · linarith only [hβaDefect, htwoDefectTenth]
      · linarith only [hβaDefect, htwoDefectBound]
  · right
    have hβbDefect : 1 - βb ≤ 2 * defect := by
      have hterm : αb * (1 - βb) ≤ defect := by
        dsimp [defect]
        linarith only [hterm1, hterm2, hterm4]
      have hhalf : (1 / 2 : ℝ) * (1 - βb) ≤ αb * (1 - βb) :=
        mul_le_mul_of_nonneg_right hαbHalf (sub_nonneg.mpr hβb1)
      linarith only [hterm, hhalf]
    have hβbHalf : (1 / 2 : ℝ) ≤ βb := by
      linarith only [hβbDefect, htwoDefectTenth]
    have hαbDefect : 1 - αb ≤ 2 * defect := by
      have hterm : βb * (1 - αb) ≤ defect := by
        dsimp [defect]
        linarith only [hterm1, hterm2, hterm3]
      have hhalf : (1 / 2 : ℝ) * (1 - αb) ≤ βb * (1 - αb) :=
        mul_le_mul_of_nonneg_right hβbHalf (sub_nonneg.mpr hαb1)
      linarith only [hterm, hhalf]
    constructor
    · apply max_le
      · linarith only [hαbDefect, htwoDefectTenth]
      · linarith only [hαbDefect, htwoDefectBound]
    · apply max_le
      · linarith only [hβbDefect, htwoDefectTenth]
      · linarith only [hβbDefect, htwoDefectBound]

def ProfitableResidualPrimeInsertion (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes) : Prop :=
  ∃ leftLevel rightLevel,
    ∃ spec : PrimeAdjoinSpec G p leftLevel rightLevel
      (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel),
      0 < (G.induced (G.leftValuationFiber p leftLevel)
        (G.rightValuationFiber p rightLevel)).toWeightedGraph.edgeMass ∧
      (2 : ℝ) ^ (if leftLevel = rightLevel then 0 else 1) ≤
        min 1 ((G.induced (G.leftValuationFiber p leftLevel)
          (G.rightValuationFiber p rightLevel)).toWeightedGraph.density /
          G.toWeightedGraph.density) *
        ((G.adjoinPrime p (G.residualPrimes_prime hpResidual)
          (G.residualPrimes_fresh hpResidual) leftLevel rightLevel
          (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel)
          spec).quality / G.quality) ∧
      (G.adjoinPrime p (G.residualPrimes_prime hpResidual)
        (G.residualPrimes_fresh hpResidual) leftLevel rightLevel
        (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel)
        spec).residualPrimes.card < G.residualPrimes.card

def SmallLossPrimeInsertion (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) : Prop :=
  ∃ leftLevel rightLevel,
    ∃ spec : PrimeAdjoinSpec G p leftLevel rightLevel
      (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel),
      0 < (G.induced (G.leftValuationFiber p leftLevel)
        (G.rightValuationFiber p rightLevel)).toWeightedGraph.edgeMass ∧
      (1 / 10 ^ 40 : ℝ) ≤
        min 1 ((G.induced (G.leftValuationFiber p leftLevel)
          (G.rightValuationFiber p rightLevel)).toWeightedGraph.density /
          G.toWeightedGraph.density) *
        ((G.adjoinPrime p hp hpnew leftLevel rightLevel
          (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel)
          spec).quality / G.quality)

def SmallLossResidualPrimeInsertion (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes) : Prop :=
  SmallLossPrimeInsertion G p (G.residualPrimes_prime hpResidual)
    (G.residualPrimes_fresh hpResidual)

def BoundedLossPrimeInsertion (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) : Prop :=
  ∃ leftLevel rightLevel,
    ∃ spec : PrimeAdjoinSpec G p leftLevel rightLevel
      (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel),
      0 < G.valuationFiberEdgeMass p leftLevel rightLevel ∧
      (1 / 10 ^ 50 : ℝ) ≤
        (G.adjoinPrime p hp hpnew leftLevel rightLevel
          (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel)
          spec).quality / G.quality ∧
      (1 / 10 ^ 50 : ℝ) ≤
        ((G.adjoinPrime p hp hpnew leftLevel rightLevel
          (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel)
          spec).toWeightedGraph.density / G.toWeightedGraph.density) *
        ((G.adjoinPrime p hp hpnew leftLevel rightLevel
          (G.leftValuationFiber p leftLevel) (G.rightValuationFiber p rightLevel)
          spec).quality / G.quality)

theorem adjoinPrime_smallCompressionStep_of_prime (G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    SmallLossPrimeInsertion G p hp hpnew ∨
      ∃ k : ℕ,
        max (9 / 10 : ℝ) (1 - (10 ^ 40 : ℝ) / p) ≤
            G.leftValuationFraction p k ∧
        max (9 / 10 : ℝ) (1 - (10 ^ 40 : ℝ) / p) ≤
            G.rightValuationFraction p k := by
  obtain ⟨a, hleft, b, hright, hbound⟩ := G.exists_valuationFiber_edge_bound p hedge
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero a b
  by_cases hab : a = b
  · subst b
    have hdiagBound :
        (G.leftValuationFraction p a * G.rightValuationFraction p a) ^
          (9 / 10 : ℝ) ≤ G.valuationFiberEdgeMass p a a /
            G.toWeightedGraph.edgeMass := by
      simpa using hbound
    have hdiag := G.diagonal_valuationFiber_profit p hp hpnew a S hedge
      hleft hright hdiagBound
    left
    refine ⟨a, a, S, hdiag.1, ?_⟩
    have hmin : min 1
        ((G.induced (G.leftValuationFiber p a)
          (G.rightValuationFiber p a)).toWeightedGraph.density /
          G.toWeightedGraph.density) = 1 := min_eq_left hdiag.2.1
    have hone : (1 : ℝ) ≤
        min 1 ((G.induced (G.leftValuationFiber p a)
          (G.rightValuationFiber p a)).toWeightedGraph.density /
          G.toWeightedGraph.density) *
        ((G.adjoinPrime p hp hpnew a a (G.leftValuationFiber p a)
          (G.rightValuationFiber p a) S).quality / G.quality) := by
      simpa [hmin] using hdiag.2.2
    exact (by norm_num : (1 / 10 ^ 40 : ℝ) ≤ 1).trans hone
  · have hoffBound :
        (G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
          G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
          G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
          G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)) /
          (1000 * (2 : ℝ) ^ ((valuationDistance a b : ℝ) / 20)) ≤
        G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass := by
      simpa [hab] using hbound
    have hoff := G.offDiagonal_valuationFiber_ratio_bound p hp hpnew a b S hedge
      hleft hright hab hoffBound
    let H := G.induced (G.leftValuationFiber p a) (G.rightValuationFiber p b)
    let A := G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
      (G.rightValuationFiber p b) S
    let densityRatio := H.toWeightedGraph.density / G.toWeightedGraph.density
    let qualityRatio := A.quality / G.quality
    by_cases hprofit : (1 / 10 ^ 40 : ℝ) ≤ min 1 densityRatio * qualityRatio
    · left
      exact ⟨a, b, S, hoff.1, by simpa [densityRatio, qualityRatio, H, A] using hprofit⟩
    · right
      have hAedge : 0 < A.toWeightedGraph.edgeMass := by
        simpa [A, adjoinPrime] using hoff.1
      have hqualityRatioPos : 0 < qualityRatio := by
        exact div_pos (A.quality_pos_of_edgeMass_pos hAedge)
          (G.quality_pos_of_edgeMass_pos hedge)
      have hminEq : min 1 densityRatio * qualityRatio =
          min qualityRatio (densityRatio * qualityRatio) := by
        rw [min_mul_of_nonneg 1 densityRatio hqualityRatioPos.le, one_mul]
      have hsmallGain : min qualityRatio (densityRatio * qualityRatio) <
          (1 / 10 ^ 40 : ℝ) := by
        rw [← hminEq]
        exact lt_of_not_ge hprofit
      have hquantitative :
          let defect :=
            G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
              G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
              G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
              G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)
          defect ^ 2 /
              (1000 ^ 11 *
                (G.leftValuationFraction p a * G.rightValuationFraction p b)) *
              ((p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)) ^ valuationDistance a b <
            1 / 10 ^ 40 := by
        exact lt_of_le_of_lt hoff.2
          (by simpa [densityRatio, qualityRatio, H, A] using hsmallGain)
      have hconcentration := commonLevel_nineTenths_of_offDiagonal_smallGain
        p (valuationDistance a b)
        (G.leftValuationFraction p a) (G.leftValuationFraction p b)
        (G.rightValuationFraction p a) (G.rightValuationFraction p b)
        hp (valuationDistance_pos hab)
        (G.leftValuationFraction_pos_of_mem p a hedge hleft)
        (G.rightValuationFraction_pos_of_mem p b hedge hright)
        (G.leftValuationFraction_nonneg p a) (G.leftValuationFraction_nonneg p b)
        (G.rightValuationFraction_nonneg p a) (G.rightValuationFraction_nonneg p b)
        (G.leftValuationFraction_le_one p a hedge)
        (G.leftValuationFraction_le_one p b hedge)
        (G.rightValuationFraction_le_one p a hedge)
        (G.rightValuationFraction_le_one p b hedge)
        (G.rightValuationFraction_add_le_one p a b hedge hab) hquantitative
      rcases hconcentration with ha | hb
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩

theorem adjoinPrime_smallCompressionStep (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    SmallLossResidualPrimeInsertion G p hpResidual ∨
      ∃ k : ℕ,
        (9 / 10 : ℝ) ≤ G.leftValuationFraction p k ∧
        (9 / 10 : ℝ) ≤ G.rightValuationFraction p k := by
  rcases G.adjoinPrime_smallCompressionStep_of_prime p
      (G.residualPrimes_prime hpResidual) (G.residualPrimes_fresh hpResidual)
      hedge hleftNonzero hrightNonzero with hinsertion | ⟨k, hk⟩
  · exact Or.inl hinsertion
  · exact Or.inr ⟨k, (le_max_left _ _).trans hk.1,
      (le_max_left _ _).trans hk.2⟩

lemma SmallLossPrimeInsertion.toBoundedLoss {G : GraphData} {p : ℕ}
    {hp : p.Prime} {hpnew : p ∉ G.primes}
    (h : SmallLossPrimeInsertion G p hp hpnew)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    BoundedLossPrimeInsertion G p hp hpnew := by
  obtain ⟨a, b, S, hfiber, hgain⟩ := h
  let A := G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
    (G.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    change 0 < (G.induced (G.leftValuationFiber p a)
      (G.rightValuationFiber p b)).toWeightedGraph.edgeMass
    simpa only [valuationFiberEdgeMass] using hfiber
  have hqualityRatioPos : 0 < A.quality / G.quality :=
    div_pos (A.quality_pos_of_edgeMass_pos hAedge)
      (G.quality_pos_of_edgeMass_pos hedge)
  have hgain' : (1 / 10 ^ 40 : ℝ) ≤
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    simpa [A, adjoinPrime] using hgain
  have hquality40 : (1 / 10 ^ 40 : ℝ) ≤ A.quality / G.quality := by
    apply hgain'.trans
    simpa using mul_le_mul_of_nonneg_right (min_le_left 1
      (A.toWeightedGraph.density / G.toWeightedGraph.density)) hqualityRatioPos.le
  have hdensityQuality40 : (1 / 10 ^ 40 : ℝ) ≤
      (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    apply hgain'.trans
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hqualityRatioPos.le
  have hloss : (1 / 10 ^ 50 : ℝ) ≤ 1 / 10 ^ 40 := by norm_num
  exact ⟨a, b, S, hfiber, hloss.trans (by simpa [A] using hquality40),
    hloss.trans (by simpa [A] using hdensityQuality40)⟩

theorem adjoinPrime_compressionStep (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpLarge : (10 ^ 40 : ℕ) < p)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ProfitableResidualPrimeInsertion G p hpResidual ∨
      ∃ k : ℕ,
        1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k ∧
        1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k := by
  let hp : p.Prime := G.residualPrimes_prime hpResidual
  let hpnew : p ∉ G.primes := G.residualPrimes_fresh hpResidual
  obtain ⟨a, hleft, b, hright, hbound⟩ := G.exists_valuationFiber_edge_bound p hedge
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero a b
  by_cases hab : a = b
  · subst b
    have hdiagBound :
        (G.leftValuationFraction p a * G.rightValuationFraction p a) ^
          (9 / 10 : ℝ) ≤ G.valuationFiberEdgeMass p a a /
            G.toWeightedGraph.edgeMass := by
      simpa using hbound
    have hdiag := G.diagonal_valuationFiber_profit p hp hpnew a S hedge
      hleft hright hdiagBound
    left
    refine ⟨a, a, S, hdiag.1, ?_, ?_⟩
    · have hmin : min 1
          ((G.induced (G.leftValuationFiber p a)
            (G.rightValuationFiber p a)).toWeightedGraph.density /
            G.toWeightedGraph.density) = 1 := min_eq_left hdiag.2.1
      simpa [hmin] using hdiag.2.2
    · exact G.adjoinPrime_residualPrimes_card_lt p hp hpnew a a _ _ S hpResidual
  · have hoffBound :
        (G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
          G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
          G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
          G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)) /
          (1000 * (2 : ℝ) ^ ((valuationDistance a b : ℝ) / 20)) ≤
        G.valuationFiberEdgeMass p a b / G.toWeightedGraph.edgeMass := by
      simpa [hab] using hbound
    have hoff := G.offDiagonal_valuationFiber_ratio_bound p hp hpnew a b S hedge
      hleft hright hab hoffBound
    let H := G.induced (G.leftValuationFiber p a) (G.rightValuationFiber p b)
    let A := G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
      (G.rightValuationFiber p b) S
    let densityRatio := H.toWeightedGraph.density / G.toWeightedGraph.density
    let qualityRatio := A.quality / G.quality
    by_cases hprofit : 2 ≤ min 1 densityRatio * qualityRatio
    · left
      refine ⟨a, b, S, hoff.1, ?_, ?_⟩
      · simpa [densityRatio, qualityRatio, H, A, hab] using hprofit
      · exact G.adjoinPrime_residualPrimes_card_lt p hp hpnew a b _ _ S hpResidual
    · right
      have hAedge : 0 < A.toWeightedGraph.edgeMass := by
        simpa [A, adjoinPrime] using hoff.1
      have hqualityRatioPos : 0 < qualityRatio := by
        exact div_pos (A.quality_pos_of_edgeMass_pos hAedge)
          (G.quality_pos_of_edgeMass_pos hedge)
      have hminEq : min 1 densityRatio * qualityRatio =
          min qualityRatio (densityRatio * qualityRatio) := by
        rw [min_mul_of_nonneg 1 densityRatio hqualityRatioPos.le, one_mul]
      have hsmallGain : min qualityRatio (densityRatio * qualityRatio) < 2 := by
        rw [← hminEq]
        exact lt_of_not_ge hprofit
      have hquantitative :
          let defect :=
            G.leftValuationFraction p a * (1 - G.rightValuationFraction p a) +
              G.rightValuationFraction p a * (1 - G.leftValuationFraction p a) +
              G.leftValuationFraction p b * (1 - G.rightValuationFraction p b) +
              G.rightValuationFraction p b * (1 - G.leftValuationFraction p b)
          defect ^ 2 /
              (1000 ^ 11 *
                (G.leftValuationFraction p a * G.rightValuationFraction p b)) *
              ((p : ℝ) / (2 : ℝ) ^ (11 / 20 : ℝ)) ^ valuationDistance a b < 2 := by
        exact lt_of_le_of_lt hoff.2 (by simpa [densityRatio, qualityRatio, H, A] using hsmallGain)
      have hconcentration := commonLevel_concentration_of_offDiagonal_smallGain
        p (valuationDistance a b)
        (G.leftValuationFraction p a) (G.leftValuationFraction p b)
        (G.rightValuationFraction p a) (G.rightValuationFraction p b)
        hpLarge (valuationDistance_pos hab)
        (G.leftValuationFraction_pos_of_mem p a hedge hleft)
        (G.rightValuationFraction_pos_of_mem p b hedge hright)
        (G.leftValuationFraction_nonneg p a) (G.leftValuationFraction_nonneg p b)
        (G.rightValuationFraction_nonneg p a) (G.rightValuationFraction_nonneg p b)
        (G.leftValuationFraction_le_one p a hedge)
        (G.leftValuationFraction_le_one p b hedge)
        (G.rightValuationFraction_le_one p a hedge)
        (G.rightValuationFraction_le_one p b hedge)
        (G.rightValuationFraction_add_le_one p a b hedge hab) hquantitative
      rcases hconcentration with ha | hb
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩

lemma exists_profitableValuationFiber (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ a b V W, ∃ S : PrimeAdjoinSpec G p a b V W,
      V = leftValuationFiber G p a ∧ W = rightValuationFiber G p b ∧
      G.toWeightedGraph.edgeMass / G.toWeightedGraph.edges.card ≤
        (G.induced V W).toWeightedGraph.edgeMass ∧
      (G.induced V W).quality < (G.adjoinPrime p hp hpnew a b V W S).quality := by
  have hedges : G.toWeightedGraph.edges.Nonempty := by
    by_contra hempty
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hempty
    simp [WeightedGraph.edgeMass, hEmpty] at hedge
  obtain ⟨e, he, hmax⟩ := G.toWeightedGraph.edges.exists_max_image
    (fun e => G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2) hedges
  let a := multiplicity p e.1
  let b := multiplicity p e.2
  let V := leftValuationFiber G p a
  let W := rightValuationFiber G p b
  let S := valuationFiberSpec G p hp hleftNonzero hrightNonzero a b
  have heV : e.1 ∈ V := by
    exact Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_fst_mem e he, rfl⟩
  have heW : e.2 ∈ W := by
    exact Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_snd_mem e he, rfl⟩
  have heInduced : e ∈ (G.induced V W).toWeightedGraph.edges :=
    Finset.mem_filter.mpr ⟨he, heV, heW⟩
  have hsum := G.toWeightedGraph.edges.sum_le_card_nsmul
    (fun e => G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2)
    (G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2) hmax
  have hsum' : G.toWeightedGraph.edgeMass ≤
      (G.toWeightedGraph.edges.card : ℝ) *
        (G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2) := by
    simpa [WeightedGraph.edgeMass, nsmul_eq_mul, mul_comm] using hsum
  have hterm_le : G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 ≤
      (G.induced V W).toWeightedGraph.edgeMass := by
    change (G.induced V W).toWeightedGraph.weight e.1 *
        (G.induced V W).toWeightedGraph.weight e.2 ≤
      ∑ e' ∈ (G.induced V W).toWeightedGraph.edges,
        (G.induced V W).toWeightedGraph.weight e'.1 *
          (G.induced V W).toWeightedGraph.weight e'.2
    exact Finset.single_le_sum
      (s := (G.induced V W).toWeightedGraph.edges)
      (f := fun e' => (G.induced V W).toWeightedGraph.weight e'.1 *
        (G.induced V W).toWeightedGraph.weight e'.2)
      (fun e' _ => mul_nonneg ((G.induced V W).toWeightedGraph.weight_nonneg e'.1)
        ((G.induced V W).toWeightedGraph.weight_nonneg e'.2)) heInduced
  have hcardPos : 0 < (G.toWeightedGraph.edges.card : ℝ) := by
    exact_mod_cast hedges.card_pos
  have hfiber : G.toWeightedGraph.edgeMass / G.toWeightedGraph.edges.card ≤
      (G.induced V W).toWeightedGraph.edgeMass := by
    apply (div_le_iff₀ hcardPos).2
    exact hsum'.trans (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hterm_le hcardPos.le)
  have hfiberPos : 0 < (G.induced V W).toWeightedGraph.edgeMass :=
    lt_of_lt_of_le (div_pos hedge hcardPos) hfiber
  refine ⟨a, b, V, W, S, rfl, rfl, hfiber, ?_⟩
  exact G.adjoinPrime_quality_strict p hp hpnew a b V W S hfiberPos

lemma exists_dense_induced_qualityCore (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    ∃ V W : Finset ℕ,
      V ⊆ G.toWeightedGraph.left ∧ W ⊆ G.toWeightedGraph.right ∧
      G.toWeightedGraph.edgeMass / 2 ≤ (G.induced V W).toWeightedGraph.edgeMass ∧
      G.toWeightedGraph.density / 4 * G.toWeightedGraph.leftMass ≤
        (G.induced V W).toWeightedGraph.leftMass ∧
      G.toWeightedGraph.density / 4 * G.toWeightedGraph.rightMass ≤
        (G.induced V W).toWeightedGraph.rightMass ∧
      G.toWeightedGraph.density / 2 ≤ (G.induced V W).toWeightedGraph.density ∧
      (∀ v ∈ (G.induced V W).toWeightedGraph.left,
        0 < G.toWeightedGraph.weight v →
          G.toWeightedGraph.density / 4 * G.toWeightedGraph.rightMass ≤
            (G.induced V W).toWeightedGraph.leftDegreeMass v) ∧
      (∀ w ∈ (G.induced V W).toWeightedGraph.right,
        0 < G.toWeightedGraph.weight w →
          G.toWeightedGraph.density / 4 * G.toWeightedGraph.leftMass ≤
            (G.induced V W).toWeightedGraph.rightDegreeMass w) ∧
      G.toWeightedGraph.density ^ 2 / 16384 * G.quality ≤ (G.induced V W).quality := by
  obtain ⟨V, W, hV, hW, hedgeHalf, hleftMass, hrightMass, hdensity,
      hleftDegree, hrightDegree⟩ :=
    G.toWeightedGraph.exists_dense_induced_prunedCore hedge
  let H := G.induced V W
  have hpow : (G.toWeightedGraph.density / 2) ^ 10 ≤
      H.toWeightedGraph.density ^ 10 :=
    pow_le_pow_left₀ (div_nonneg G.toWeightedGraph.density_nonneg (by norm_num)) hdensity 10
  have hleftLower : 0 ≤
      G.toWeightedGraph.density / 4 * G.toWeightedGraph.leftMass :=
    mul_nonneg (div_nonneg G.toWeightedGraph.density_nonneg (by norm_num))
      G.toWeightedGraph.leftMass_nonneg
  have hrightLower : 0 ≤
      G.toWeightedGraph.density / 4 * G.toWeightedGraph.rightMass :=
    mul_nonneg (div_nonneg G.toWeightedGraph.density_nonneg (by norm_num))
      G.toWeightedGraph.rightMass_nonneg
  have hqualityBase :
      (G.toWeightedGraph.density / 2) ^ 10 *
          (G.toWeightedGraph.density / 4 * G.toWeightedGraph.leftMass) *
          (G.toWeightedGraph.density / 4 * G.toWeightedGraph.rightMass) ≤
        H.toWeightedGraph.density ^ 10 * H.toWeightedGraph.leftMass *
          H.toWeightedGraph.rightMass := by
    apply mul_le_mul
    · exact mul_le_mul hpow hleftMass hleftLower
        (pow_nonneg H.toWeightedGraph.density_nonneg 10)
    · exact hrightMass
    · exact hrightLower
    · exact mul_nonneg (pow_nonneg H.toWeightedGraph.density_nonneg 10)
        H.toWeightedGraph.leftMass_nonneg
  have hprimeProduct : 0 ≤ ∏ p ∈ G.primes, G.primeFactor p :=
    G.primeFactorProduct_pos.le
  have hquality := mul_le_mul_of_nonneg_right hqualityBase hprimeProduct
  refine ⟨V, W, hV, hW, hedgeHalf, hleftMass, hrightMass, hdensity,
    hleftDegree, hrightDegree, ?_⟩
  change G.toWeightedGraph.density ^ 2 / 16384 *
      (G.toWeightedGraph.density ^ 10 * G.toWeightedGraph.leftMass *
        G.toWeightedGraph.rightMass * ∏ p ∈ G.primes, G.primeFactor p) ≤
    H.toWeightedGraph.density ^ 10 * H.toWeightedGraph.leftMass *
      H.toWeightedGraph.rightMass * ∏ p ∈ G.primes, G.primeFactor p
  calc
    _ = (G.toWeightedGraph.density / 2) ^ 10 *
        (G.toWeightedGraph.density / 4 * G.toWeightedGraph.leftMass) *
        (G.toWeightedGraph.density / 4 * G.toWeightedGraph.rightMass) *
        ∏ p ∈ G.primes, G.primeFactor p := by ring
    _ ≤ _ := hquality

structure IsGCDSubgraph (H G : GraphData) : Prop where
  weight_eq : H.toWeightedGraph.weight = G.toWeightedGraph.weight
  left_subset : H.toWeightedGraph.left ⊆ G.toWeightedGraph.left
  right_subset : H.toWeightedGraph.right ⊆ G.toWeightedGraph.right
  edges_subset : H.toWeightedGraph.edges ⊆ G.toWeightedGraph.edges
  primes_mono : G.primes ⊆ H.primes
  primes_control : H.primes ⊆ G.primes ∪ G.residualPrimes
  leftExponent_eq : ∀ p ∈ G.primes, H.leftExponent p = G.leftExponent p
  rightExponent_eq : ∀ p ∈ G.primes, H.rightExponent p = G.rightExponent p

lemma isGCDSubgraph_refl (G : GraphData) : IsGCDSubgraph G G := by
  refine ⟨rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
    Finset.Subset.rfl, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  exact Finset.subset_union_left

lemma IsGCDSubgraph.residualPrimes_subset {H G : GraphData}
    (h : IsGCDSubgraph H G) : H.residualPrimes ⊆ G.residualPrimes := by
  intro p hp
  obtain ⟨e, he, hpFactor, hpFresh⟩ := mem_residualPrimes.mp hp
  exact mem_residualPrimes.mpr
    ⟨e, h.edges_subset he, hpFactor, fun hpG => hpFresh (h.primes_mono hpG)⟩

lemma IsGCDSubgraph.newPrimes_subset_residualPrimes {H G : GraphData}
    (h : IsGCDSubgraph H G) : H.primes \ G.primes ⊆ G.residualPrimes := by
  intro p hp
  have hp' := Finset.mem_sdiff.mp hp
  rcases Finset.mem_union.mp (h.primes_control hp'.1) with hpG | hpResidual
  · exact False.elim (hp'.2 hpG)
  · exact hpResidual

lemma IsGCDSubgraph.trans {K H G : GraphData}
    (hKH : IsGCDSubgraph K H) (hHG : IsGCDSubgraph H G) :
    IsGCDSubgraph K G := by
  refine ⟨hKH.weight_eq.trans hHG.weight_eq,
    fun _ h => hHG.left_subset (hKH.left_subset h),
    fun _ h => hHG.right_subset (hKH.right_subset h),
    fun _ h => hHG.edges_subset (hKH.edges_subset h),
    fun _ h => hKH.primes_mono (hHG.primes_mono h), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp (hKH.primes_control hp) with hpH | hpResidual
    · exact hHG.primes_control hpH
    · exact Finset.mem_union_right _ (hHG.residualPrimes_subset hpResidual)
  · intro p hp
    exact (hKH.leftExponent_eq p (hHG.primes_mono hp)).trans
      (hHG.leftExponent_eq p hp)
  · intro p hp
    exact (hKH.rightExponent_eq p (hHG.primes_mono hp)).trans
      (hHG.rightExponent_eq p hp)

lemma induced_isGCDSubgraph (G : GraphData) (V W : Finset ℕ) :
    IsGCDSubgraph (G.induced V W) G := by
  refine ⟨rfl, ?_, ?_, ?_, Finset.Subset.rfl, Finset.subset_union_left,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · intro v hv
    exact (Finset.mem_inter.mp hv).1
  · intro w hw
    exact (Finset.mem_inter.mp hw).1
  · intro e he
    exact (Finset.mem_filter.mp he).1

lemma restrictEdges_isGCDSubgraph (G : GraphData) (E : Finset (ℕ × ℕ)) :
    IsGCDSubgraph (G.restrictEdges E) G := by
  refine ⟨rfl, Finset.Subset.rfl, Finset.Subset.rfl, ?_,
    Finset.Subset.rfl, Finset.subset_union_left, fun _ _ => rfl, fun _ _ => rfl⟩
  intro e he
  exact (Finset.mem_inter.mp he).1

lemma adjoinPrime_isGCDSubgraph (G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpnew : p ∉ G.primes) (hpResidual : p ∈ G.residualPrimes)
    (a b : ℕ) (V W : Finset ℕ) (S : PrimeAdjoinSpec G p a b V W) :
    IsGCDSubgraph (G.adjoinPrime p hp hpnew a b V W S) G := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_inter.mp hv).1
  · intro w hw
    exact (Finset.mem_inter.mp hw).1
  · intro e he
    exact (Finset.mem_filter.mp he).1
  · intro q hq
    exact Finset.mem_insert.mpr (Or.inr hq)
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_union_right _ hpResidual
    · exact Finset.mem_union_left _ hq
  · intro q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hpnew hq
    simp [adjoinPrime, Function.update_of_ne hqp]
  · intro q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hpnew hq
    simp [adjoinPrime, Function.update_of_ne hqp]

lemma adjoinPrime_isGCDSubgraph_of_ancestor (H G : GraphData) (p : ℕ)
    (hp : p.Prime) (hpResidual : p ∈ G.residualPrimes)
    (hHG : IsGCDSubgraph H G) (hprimes : H.primes = G.primes)
    (a b : ℕ) (V W : Finset ℕ)
    (S : PrimeAdjoinSpec H p a b V W) :
    IsGCDSubgraph
      (H.adjoinPrime p hp (by simpa [hprimes] using G.residualPrimes_fresh hpResidual)
        a b V W S) G := by
  have hpnewG := G.residualPrimes_fresh hpResidual
  have hpnewH : p ∉ H.primes := by simpa [hprimes] using hpnewG
  refine ⟨hHG.weight_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact hHG.left_subset (Finset.mem_inter.mp hv).1
  · intro w hw
    exact hHG.right_subset (Finset.mem_inter.mp hw).1
  · intro e he
    exact hHG.edges_subset (Finset.mem_filter.mp he).1
  · intro q hq
    change q ∈ insert p H.primes
    exact Finset.mem_insert.mpr (Or.inr (by simpa [hprimes] using hq))
  · intro q hq
    change q ∈ insert p H.primes at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_union_right _ hpResidual
    · exact hHG.primes_control hq
  · intro q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hpnewG hq
    simp [adjoinPrime, Function.update_of_ne hqp, hHG.leftExponent_eq q hq]
  · intro q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hpnewG hq
    simp [adjoinPrime, Function.update_of_ne hqp, hHG.rightExponent_eq q hq]

lemma storePrimeAtZero_isGCDSubgraph_of_ancestor
    (H G : GraphData) (p : ℕ) (hp : p.Prime)
    (hpResidual : p ∈ G.residualPrimes) (hHG : IsGCDSubgraph H G)
    (hprimes : H.primes = G.primes) (hpNoResidual : p ∉ H.residualPrimes)
    (hleftNonzero : ∀ v ∈ H.toWeightedGraph.left, v ≠ 0) :
    IsGCDSubgraph
      (H.storePrimeAtZero p hp
        (by simpa [hprimes] using G.residualPrimes_fresh hpResidual)
        hpNoResidual hleftNonzero) G := by
  have hpnewG := G.residualPrimes_fresh hpResidual
  have hpnewH : p ∉ H.primes := by simpa [hprimes] using hpnewG
  refine ⟨hHG.weight_eq, hHG.left_subset, hHG.right_subset, hHG.edges_subset,
    ?_, ?_, ?_, ?_⟩
  · intro q hq
    change q ∈ insert p H.primes
    exact Finset.mem_insert.mpr (Or.inr (by simpa [hprimes] using hq))
  · intro q hq
    change q ∈ insert p H.primes at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_union_right _ hpResidual
    · exact hHG.primes_control hq
  · intro q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hpnewG hq
    simp [storePrimeAtZero, Function.update_of_ne hqp,
      hHG.leftExponent_eq q hq]
  · intro q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hpnewG hq
    simp [storePrimeAtZero, Function.update_of_ne hqp,
      hHG.rightExponent_eq q hq]

theorem exists_leftHighDegree_qualityCore (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      IsGCDSubgraph H G ∧
      H.primes = G.primes ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      G.toWeightedGraph.density ≤ H.toWeightedGraph.density ∧
      G.quality ≤ H.quality ∧
      ∀ v ∈ H.toWeightedGraph.left,
        (9 / 10 : ℝ) * H.toWeightedGraph.density * H.toWeightedGraph.rightMass ≤
          H.toWeightedGraph.leftDegreeMass v := by
  classical
  generalize hn : G.toWeightedGraph.left.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hhigh : ∀ v ∈ G.toWeightedGraph.left,
          (9 / 10 : ℝ) * G.toWeightedGraph.density *
              G.toWeightedGraph.rightMass ≤ G.toWeightedGraph.leftDegreeMass v
      · exact ⟨G, isGCDSubgraph_refl G, rfl, hedge, hleft, hright,
          le_rfl, le_rfl, hhigh⟩
      · push Not at hhigh
        obtain ⟨v, hv, hvLow⟩ := hhigh
        let next := G.induced (G.toWeightedGraph.left.erase v)
          G.toWeightedGraph.right
        have himprove := G.eraseLeft_lowDegree_improves v hv hedge hvLow
        have hnextEdge : 0 < next.toWeightedGraph.edgeMass := by
          simpa [next] using himprove.1
        have hnextDensity : G.toWeightedGraph.density ≤ next.toWeightedGraph.density := by
          simpa [next] using himprove.2.1
        have hnextQuality : G.quality ≤ next.quality := by
          simpa [next] using himprove.2.2
        have hnextLeft : ∀ u ∈ next.toWeightedGraph.left, u ≠ 0 := by
          intro u hu
          exact hleft u (Finset.mem_inter.mp hu).1
        have hnextRight : ∀ w ∈ next.toWeightedGraph.right, w ≠ 0 := by
          intro w hw
          exact hright w (Finset.mem_inter.mp hw).1
        have hnextCard : next.toWeightedGraph.left.card <
            G.toWeightedGraph.left.card := by
          have hleftEq : next.toWeightedGraph.left =
              G.toWeightedGraph.left.erase v := by
            ext u
            simp [next, GraphData.induced, WeightedGraph.induced]
          rw [hleftEq]
          exact Finset.card_erase_lt_of_mem hv
        obtain ⟨H, hHsubgraph, hHprimes, hHedge, hHleft, hHright, hHdensity,
            hHquality, hHhigh⟩ :=
          ih next.toWeightedGraph.left.card hnextCard next hnextEdge
            hnextLeft hnextRight rfl
        exact ⟨H, hHsubgraph.trans
            (G.induced_isGCDSubgraph (G.toWeightedGraph.left.erase v)
              G.toWeightedGraph.right),
          hHprimes, hHedge, hHleft, hHright, hnextDensity.trans hHdensity,
          hnextQuality.trans hHquality, hHhigh⟩

theorem exists_highDegree_qualityCore (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      IsGCDSubgraph H G ∧
      H.primes = G.primes ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      G.toWeightedGraph.density ≤ H.toWeightedGraph.density ∧
      G.quality ≤ H.quality ∧
      (∀ v ∈ H.toWeightedGraph.left,
        (9 / 10 : ℝ) * H.toWeightedGraph.density * H.toWeightedGraph.rightMass ≤
          H.toWeightedGraph.leftDegreeMass v) ∧
      ∀ w ∈ H.toWeightedGraph.right,
        (9 / 10 : ℝ) * H.toWeightedGraph.density * H.toWeightedGraph.leftMass ≤
          H.toWeightedGraph.rightDegreeMass w := by
  classical
  generalize hn : G.toWeightedGraph.left.card + G.toWeightedGraph.right.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hleftHigh : ∀ v ∈ G.toWeightedGraph.left,
          (9 / 10 : ℝ) * G.toWeightedGraph.density *
              G.toWeightedGraph.rightMass ≤ G.toWeightedGraph.leftDegreeMass v
      · by_cases hrightHigh : ∀ w ∈ G.toWeightedGraph.right,
            (9 / 10 : ℝ) * G.toWeightedGraph.density *
                G.toWeightedGraph.leftMass ≤ G.toWeightedGraph.rightDegreeMass w
        · exact ⟨G, isGCDSubgraph_refl G, rfl, hedge, hleft, hright,
            le_rfl, le_rfl, hleftHigh, hrightHigh⟩
        · push Not at hrightHigh
          obtain ⟨w, hw, hwLow⟩ := hrightHigh
          let next := G.induced G.toWeightedGraph.left
            (G.toWeightedGraph.right.erase w)
          have himprove := G.eraseRight_lowDegree_improves w hw hedge hwLow
          have hnextEdge : 0 < next.toWeightedGraph.edgeMass := by
            simpa [next] using himprove.1
          have hnextDensity : G.toWeightedGraph.density ≤ next.toWeightedGraph.density := by
            simpa [next] using himprove.2.1
          have hnextQuality : G.quality ≤ next.quality := by
            simpa [next] using himprove.2.2
          have hnextLeft : ∀ v ∈ next.toWeightedGraph.left, v ≠ 0 := by
            intro v hv
            exact hleft v (Finset.mem_inter.mp hv).1
          have hnextRight : ∀ u ∈ next.toWeightedGraph.right, u ≠ 0 := by
            intro u hu
            exact hright u (Finset.mem_inter.mp hu).1
          have hnextCard : next.toWeightedGraph.left.card +
              next.toWeightedGraph.right.card <
                G.toWeightedGraph.left.card + G.toWeightedGraph.right.card := by
            have hleftEq : next.toWeightedGraph.left = G.toWeightedGraph.left := by
              ext v
              simp [next, GraphData.induced, WeightedGraph.induced]
            have hrightEq : next.toWeightedGraph.right =
                G.toWeightedGraph.right.erase w := by
              ext u
              simp [next, GraphData.induced, WeightedGraph.induced]
            rw [hleftEq, hrightEq]
            exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hw) _
          obtain ⟨H, hHsubgraph, hHprimes, hHedge, hHleft, hHright,
              hHdensity, hHquality, hHleftHigh, hHrightHigh⟩ :=
            ih (next.toWeightedGraph.left.card + next.toWeightedGraph.right.card)
              hnextCard next hnextEdge hnextLeft hnextRight rfl
          exact ⟨H, hHsubgraph.trans
              (G.induced_isGCDSubgraph G.toWeightedGraph.left
                (G.toWeightedGraph.right.erase w)),
            hHprimes, hHedge, hHleft, hHright, hnextDensity.trans hHdensity,
            hnextQuality.trans hHquality, hHleftHigh, hHrightHigh⟩
      · push Not at hleftHigh
        obtain ⟨v, hv, hvLow⟩ := hleftHigh
        let next := G.induced (G.toWeightedGraph.left.erase v)
          G.toWeightedGraph.right
        have himprove := G.eraseLeft_lowDegree_improves v hv hedge hvLow
        have hnextEdge : 0 < next.toWeightedGraph.edgeMass := by
          simpa [next] using himprove.1
        have hnextDensity : G.toWeightedGraph.density ≤ next.toWeightedGraph.density := by
          simpa [next] using himprove.2.1
        have hnextQuality : G.quality ≤ next.quality := by
          simpa [next] using himprove.2.2
        have hnextLeft : ∀ u ∈ next.toWeightedGraph.left, u ≠ 0 := by
          intro u hu
          exact hleft u (Finset.mem_inter.mp hu).1
        have hnextRight : ∀ w ∈ next.toWeightedGraph.right, w ≠ 0 := by
          intro w hw
          exact hright w (Finset.mem_inter.mp hw).1
        have hnextCard : next.toWeightedGraph.left.card +
            next.toWeightedGraph.right.card <
              G.toWeightedGraph.left.card + G.toWeightedGraph.right.card := by
          have hleftEq : next.toWeightedGraph.left =
              G.toWeightedGraph.left.erase v := by
            ext u
            simp [next, GraphData.induced, WeightedGraph.induced]
          have hrightEq : next.toWeightedGraph.right = G.toWeightedGraph.right := by
            ext w
            simp [next, GraphData.induced, WeightedGraph.induced]
          rw [hleftEq, hrightEq]
          exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hv) _
        obtain ⟨H, hHsubgraph, hHprimes, hHedge, hHleft, hHright,
            hHdensity, hHquality, hHleftHigh, hHrightHigh⟩ :=
          ih (next.toWeightedGraph.left.card + next.toWeightedGraph.right.card)
            hnextCard next hnextEdge hnextLeft hnextRight rfl
        exact ⟨H, hHsubgraph.trans
            (G.induced_isGCDSubgraph (G.toWeightedGraph.left.erase v)
              G.toWeightedGraph.right),
          hHprimes, hHedge, hHleft, hHright, hnextDensity.trans hHdensity,
          hnextQuality.trans hHquality, hHleftHigh, hHrightHigh⟩

def sharpResidualPrimes (G : GraphData) : Finset ℕ := by
  classical
  exact G.residualPrimes.filter fun p => ∃ k : ℕ,
    1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k ∧
      1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k

def flatResidualPrimes (G : GraphData) : Finset ℕ :=
  G.residualPrimes \ G.sharpResidualPrimes

def smallResidualPrimes (G : GraphData) : Finset ℕ :=
  G.residualPrimes.filter fun p => p ≤ 10 ^ 2000

@[simp] lemma mem_sharpResidualPrimes {G : GraphData} {p : ℕ} :
    p ∈ G.sharpResidualPrimes ↔ p ∈ G.residualPrimes ∧
      ∃ k : ℕ, 1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k ∧
        1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k := by
  classical
  exact Finset.mem_filter

@[simp] lemma mem_flatResidualPrimes {G : GraphData} {p : ℕ} :
    p ∈ G.flatResidualPrimes ↔ p ∈ G.residualPrimes ∧
      ¬ ∃ k : ℕ, 1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k ∧
        1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k := by
  classical
  constructor
  · intro hp
    have hp' := Finset.mem_sdiff.mp hp
    exact ⟨hp'.1, fun hex => hp'.2 (mem_sharpResidualPrimes.mpr ⟨hp'.1, hex⟩)⟩
  · rintro ⟨hpResidual, hpConcentration⟩
    apply Finset.mem_sdiff.mpr
    exact ⟨hpResidual, fun hpSharp =>
      hpConcentration (mem_sharpResidualPrimes.mp hpSharp).2⟩

@[simp] lemma mem_smallResidualPrimes {G : GraphData} {p : ℕ} :
    p ∈ G.smallResidualPrimes ↔ p ∈ G.residualPrimes ∧ p ≤ 10 ^ 2000 := by
  exact Finset.mem_filter

lemma smallResidualPrimes_subset_of_residualPrimes_subset {G H : GraphData}
    (hsubset : H.residualPrimes ⊆ G.residualPrimes) :
    H.smallResidualPrimes ⊆ G.smallResidualPrimes := by
  intro p hp
  exact mem_smallResidualPrimes.mpr
    ⟨hsubset (mem_smallResidualPrimes.mp hp).1, (mem_smallResidualPrimes.mp hp).2⟩

structure SmallPrimeTransition (G next : GraphData) (p : ℕ) : Prop where
  subgraph : IsGCDSubgraph next G
  selected_mem : p ∈ G.residualPrimes
  edgeMass_pos : 0 < next.toWeightedGraph.edgeMass
  left_nonzero : ∀ v ∈ next.toWeightedGraph.left, v ≠ 0
  right_nonzero : ∀ w ∈ next.toWeightedGraph.right, w ≠ 0
  primes_eq : next.primes = insert p G.primes
  residual_subset : next.residualPrimes ⊆ G.residualPrimes
  selected_removed : p ∉ next.residualPrimes
  quality_bound : (1 / 10 ^ 50 : ℝ) * G.quality ≤ next.quality
  density_quality_bound :
    (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality ≤
      next.toWeightedGraph.density * next.quality

structure FlatLargePrimeTransition (G next : GraphData) (p a b : ℕ) : Prop where
  subgraph : IsGCDSubgraph next G
  selected_mem : p ∈ G.residualPrimes
  edgeMass_pos : 0 < next.toWeightedGraph.edgeMass
  left_nonzero : ∀ v ∈ next.toWeightedGraph.left, v ≠ 0
  right_nonzero : ∀ w ∈ next.toWeightedGraph.right, w ≠ 0
  primes_eq : next.primes = insert p G.primes
  leftExponent_eq : next.leftExponent p = a
  rightExponent_eq : next.rightExponent p = b
  residual_subset : next.residualPrimes ⊆ G.residualPrimes
  selected_removed : p ∉ next.residualPrimes
  exact_gain :
    (2 : ℝ) ^ (if a = b then 0 else 1) ≤
      min 1 (next.toWeightedGraph.density / G.toWeightedGraph.density) *
        (next.quality / G.quality)
  quality_gain :
    (2 : ℝ) ^ (if a = b then 0 else 1) * G.quality ≤ next.quality
  density_quality_gain :
    (2 : ℝ) ^ (if a = b then 0 else 1) *
        G.toWeightedGraph.density * G.quality ≤
      next.toWeightedGraph.density * next.quality

structure SharpLargePrimeTransition (G next : GraphData) (p : ℕ) : Prop where
  subgraph : IsGCDSubgraph next G
  selected_mem : p ∈ G.residualPrimes
  edgeMass_pos : 0 < next.toWeightedGraph.edgeMass
  left_nonzero : ∀ v ∈ next.toWeightedGraph.left, v ≠ 0
  right_nonzero : ∀ w ∈ next.toWeightedGraph.right, w ≠ 0
  primes_eq : next.primes = insert p G.primes
  residual_subset : next.residualPrimes ⊆ G.residualPrimes
  selected_removed : p ∉ next.residualPrimes
  quality_bound : G.quality ≤ next.quality

lemma SmallPrimeTransition.selected_fresh {G next : GraphData} {p : ℕ}
    (h : SmallPrimeTransition G next p) : p ∉ G.primes :=
  G.residualPrimes_fresh h.selected_mem

lemma SmallPrimeTransition.primes_ssubset {G next : GraphData} {p : ℕ}
    (h : SmallPrimeTransition G next p) : G.primes ⊂ next.primes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨h.subgraph.primes_mono, ?_⟩
  intro heq
  exact h.selected_fresh (heq ▸ (by simp [h.primes_eq] : p ∈ next.primes))

lemma SmallPrimeTransition.residual_ssubset {G next : GraphData} {p : ℕ}
    (h : SmallPrimeTransition G next p) : next.residualPrimes ⊂ G.residualPrimes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨h.residual_subset, ?_⟩
  intro heq
  exact h.selected_removed (heq ▸ h.selected_mem)

lemma SmallPrimeTransition.residual_card_lt {G next : GraphData} {p : ℕ}
    (h : SmallPrimeTransition G next p) :
    next.residualPrimes.card < G.residualPrimes.card :=
  Finset.card_lt_card h.residual_ssubset

lemma SmallPrimeTransition.next_ne {G next : GraphData} {p : ℕ}
    (h : SmallPrimeTransition G next p) : next ≠ G := by
  intro heq
  subst next
  exact (Finset.ssubset_iff_subset_ne.mp h.primes_ssubset).2 rfl

lemma FlatLargePrimeTransition.selected_fresh {G next : GraphData} {p a b : ℕ}
    (h : FlatLargePrimeTransition G next p a b) : p ∉ G.primes :=
  G.residualPrimes_fresh h.selected_mem

lemma FlatLargePrimeTransition.primes_ssubset {G next : GraphData} {p a b : ℕ}
    (h : FlatLargePrimeTransition G next p a b) : G.primes ⊂ next.primes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨h.subgraph.primes_mono, ?_⟩
  intro heq
  exact h.selected_fresh (heq ▸ (by simp [h.primes_eq] : p ∈ next.primes))

lemma FlatLargePrimeTransition.residual_ssubset {G next : GraphData} {p a b : ℕ}
    (h : FlatLargePrimeTransition G next p a b) :
    next.residualPrimes ⊂ G.residualPrimes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨h.residual_subset, ?_⟩
  intro heq
  exact h.selected_removed (heq ▸ h.selected_mem)

lemma FlatLargePrimeTransition.residual_card_lt {G next : GraphData} {p a b : ℕ}
    (h : FlatLargePrimeTransition G next p a b) :
    next.residualPrimes.card < G.residualPrimes.card :=
  Finset.card_lt_card h.residual_ssubset

lemma FlatLargePrimeTransition.next_ne {G next : GraphData} {p a b : ℕ}
    (h : FlatLargePrimeTransition G next p a b) : next ≠ G := by
  intro heq
  subst next
  exact (Finset.ssubset_iff_subset_ne.mp h.primes_ssubset).2 rfl

lemma SharpLargePrimeTransition.selected_fresh {G next : GraphData} {p : ℕ}
    (h : SharpLargePrimeTransition G next p) : p ∉ G.primes :=
  G.residualPrimes_fresh h.selected_mem

lemma SharpLargePrimeTransition.primes_ssubset {G next : GraphData} {p : ℕ}
    (h : SharpLargePrimeTransition G next p) : G.primes ⊂ next.primes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨h.subgraph.primes_mono, ?_⟩
  intro heq
  exact h.selected_fresh (heq ▸ (by simp [h.primes_eq] : p ∈ next.primes))

lemma SharpLargePrimeTransition.residual_ssubset {G next : GraphData} {p : ℕ}
    (h : SharpLargePrimeTransition G next p) :
    next.residualPrimes ⊂ G.residualPrimes := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨h.residual_subset, ?_⟩
  intro heq
  exact h.selected_removed (heq ▸ h.selected_mem)

lemma SharpLargePrimeTransition.residual_card_lt {G next : GraphData} {p : ℕ}
    (h : SharpLargePrimeTransition G next p) :
    next.residualPrimes.card < G.residualPrimes.card :=
  Finset.card_lt_card h.residual_ssubset

lemma SharpLargePrimeTransition.next_ne {G next : GraphData} {p : ℕ}
    (h : SharpLargePrimeTransition G next p) : next ≠ G := by
  intro heq
  subst next
  exact (Finset.ssubset_iff_subset_ne.mp h.primes_ssubset).2 rfl

lemma SharpLargePrimeTransition.liftToAncestor
    {G H next : GraphData} {p : ℕ}
    (h : SharpLargePrimeTransition H next p)
    (hHG : IsGCDSubgraph H G) (hprimes : H.primes = G.primes)
    (hpResidual : p ∈ G.residualPrimes) (hquality : G.quality ≤ H.quality) :
    SharpLargePrimeTransition G next p := by
  refine ⟨h.subgraph.trans hHG, hpResidual, h.edgeMass_pos, h.left_nonzero,
    h.right_nonzero, ?_, h.residual_subset.trans hHG.residualPrimes_subset,
    h.selected_removed, hquality.trans h.quality_bound⟩
  simpa [hprimes] using h.primes_eq

lemma sharpLargePrimeTransition_of_removedAncestor
    (G H : GraphData) (p : ℕ) (hpResidual : p ∈ G.residualPrimes)
    (hHG : IsGCDSubgraph H G) (hprimes : H.primes = G.primes)
    (hpNoResidual : p ∉ H.residualPrimes)
    (hHedge : 0 < H.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ H.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ H.toWeightedGraph.right, w ≠ 0)
    (hquality : G.quality ≤ H.quality) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  let hp := G.residualPrimes_prime hpResidual
  let hpnew : p ∉ H.primes := by
    simpa [hprimes] using G.residualPrimes_fresh hpResidual
  let next := H.storePrimeAtZero p hp hpnew hpNoResidual hleftNonzero
  have hnextQuality : H.quality ≤ next.quality := by
    simpa [next, hp, hpnew] using
      H.storePrimeAtZero_quality_le p hp hpnew hpNoResidual hleftNonzero hHedge
  refine ⟨next, ?_, hpResidual, ?_, ?_, ?_, ?_, ?_, ?_,
    hquality.trans hnextQuality⟩
  · exact H.storePrimeAtZero_isGCDSubgraph_of_ancestor G p hp hpResidual hHG
      hprimes hpNoResidual hleftNonzero
  · simpa [next, storePrimeAtZero] using hHedge
  · simpa [next, storePrimeAtZero] using hleftNonzero
  · simpa [next, storePrimeAtZero] using hrightNonzero
  · simp [next, hprimes]
  · exact (H.storePrimeAtZero_residualPrimes_subset p hp hpnew hpNoResidual
      hleftNonzero).trans hHG.residualPrimes_subset
  · exact H.storePrimeAtZero_not_mem_residualPrimes p hp hpnew hpNoResidual
      hleftNonzero

lemma sharpLargePrimeTransition_of_adjoinAncestor
    (G H : GraphData) (p a b : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hHG : IsGCDSubgraph H G) (hprimes : H.primes = G.primes)
    (V W : Finset ℕ) (S : PrimeAdjoinSpec H p a b V W)
    (hfiber : 0 < (H.induced V W).toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ H.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ H.toWeightedGraph.right, w ≠ 0)
    (hquality : G.quality ≤
      (H.adjoinPrime p (G.residualPrimes_prime hpResidual)
        (by simpa [hprimes] using G.residualPrimes_fresh hpResidual)
        a b V W S).quality) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  let hp := G.residualPrimes_prime hpResidual
  have hpnewH : p ∉ H.primes := by
    simpa [hprimes] using G.residualPrimes_fresh hpResidual
  let A := H.adjoinPrime p hp hpnewH a b V W S
  have hAleft : ∀ v ∈ A.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hleftNonzero v (Finset.mem_inter.mp hv).1
  have hAright : ∀ w ∈ A.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hrightNonzero w (Finset.mem_inter.mp hw).1
  refine ⟨A, ?_, hpResidual, by simpa [A, adjoinPrime] using hfiber,
    hAleft, hAright, ?_, ?_, ?_, by simpa [A, hp, hpnewH] using hquality⟩
  · exact H.adjoinPrime_isGCDSubgraph_of_ancestor G p hp hpResidual hHG hprimes
      a b V W S
  · simp [A, adjoinPrime, hprimes]
  · exact (H.adjoinPrime_residualPrimes_subset p hp hpnewH a b V W S) |>.trans
      hHG.residualPrimes_subset
  · exact H.adjoinPrime_not_mem_residualPrimes p hp hpnewH a b V W S

lemma profitableResidualPrimeSharpTransition (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hinsertion : ProfitableResidualPrimeInsertion G p hpResidual)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  obtain ⟨a, b, S, hfiber, hgain, _⟩ := hinsertion
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let A := G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
    (G.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    simpa [A, adjoinPrime] using hfiber
  have hqualityPos := A.quality_pos_of_edgeMass_pos hAedge
  have hratioPos : 0 < A.quality / G.quality :=
    div_pos hqualityPos (G.quality_pos_of_edgeMass_pos hedge)
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (if a = b then 0 else 1) := by
    split_ifs <;> norm_num
  have hratio : (1 : ℝ) ≤ A.quality / G.quality := by
    apply hone.trans
    apply hgain.trans
    calc
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) ≤ 1 * (A.quality / G.quality) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hratioPos.le
      _ = A.quality / G.quality := one_mul _
  have hquality : G.quality ≤ A.quality :=
    by simpa using (le_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
  exact G.sharpLargePrimeTransition_of_adjoinAncestor G p a b hpResidual
    G.isGCDSubgraph_refl rfl _ _ S hfiber hleftNonzero hrightNonzero
    (by simpa [A, hp, hpnew] using hquality)

lemma smallLossPrimeTransition (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hsmall : SmallLossResidualPrimeInsertion G p hpResidual)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SmallPrimeTransition G next p := by
  obtain ⟨a, b, S, hfiber, hgain⟩ := hsmall
  let A := G.adjoinPrime p (G.residualPrimes_prime hpResidual)
    (G.residualPrimes_fresh hpResidual) a b
    (G.leftValuationFiber p a) (G.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    simpa [A, adjoinPrime] using hfiber
  have hAleft : ∀ v ∈ A.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hleftNonzero v (Finset.mem_inter.mp hv).1
  have hAright : ∀ w ∈ A.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hrightNonzero w (Finset.mem_inter.mp hw).1
  have hGquality := G.quality_pos_of_edgeMass_pos hedge
  have hAquality := A.quality_pos_of_edgeMass_pos hAedge
  have hGmassProduct : 0 <
      G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGdensity : 0 < G.toWeightedGraph.density := div_pos hedge hGmassProduct
  have hqualityRatio : 0 < A.quality / G.quality := div_pos hAquality hGquality
  have hexactGain : (1 / 10 ^ 40 : ℝ) ≤
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    simpa [A, adjoinPrime] using hgain
  have hqualityGain : (1 / 10 ^ 40 : ℝ) * G.quality ≤ A.quality := by
    apply (le_div_iff₀ hGquality).mp
    apply hexactGain.trans
    calc
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) ≤ 1 * (A.quality / G.quality) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hqualityRatio.le
      _ = A.quality / G.quality := one_mul _
  have hdensityQualityGain :
      (1 / 10 ^ 40 : ℝ) * G.toWeightedGraph.density * G.quality ≤
        A.toWeightedGraph.density * A.quality := by
    have hratioGain : (1 / 10 ^ 40 : ℝ) ≤
        (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) :=
      hexactGain.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hqualityRatio.le)
    have hmul := mul_le_mul_of_nonneg_right hratioGain
      (mul_nonneg hGdensity.le hGquality.le)
    calc
      (1 / 10 ^ 40 : ℝ) * G.toWeightedGraph.density * G.quality =
          (1 / 10 ^ 40 : ℝ) *
            (G.toWeightedGraph.density * G.quality) := by ring
      _ ≤ (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) *
            (G.toWeightedGraph.density * G.quality) := hmul
      _ = A.toWeightedGraph.density * A.quality := by
        field_simp [hGdensity.ne', hGquality.ne']
  have hloss : (1 / 10 ^ 50 : ℝ) ≤ 1 / 10 ^ 40 := by norm_num
  have hqualityBound : (1 / 10 ^ 50 : ℝ) * G.quality ≤ A.quality :=
    (mul_le_mul_of_nonneg_right hloss hGquality.le).trans hqualityGain
  have hdensityQualityBound :
      (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality ≤
        A.toWeightedGraph.density * A.quality := by
    calc
      (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality =
          (1 / 10 ^ 50 : ℝ) *
            (G.toWeightedGraph.density * G.quality) := by ring
      _ ≤ (1 / 10 ^ 40 : ℝ) *
            (G.toWeightedGraph.density * G.quality) :=
        mul_le_mul_of_nonneg_right hloss
          (mul_nonneg hGdensity.le hGquality.le)
      _ ≤ A.toWeightedGraph.density * A.quality := by
        simpa [mul_assoc] using hdensityQualityGain
  refine ⟨A, G.adjoinPrime_isGCDSubgraph p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) hpResidual a b _ _ S,
    hpResidual, hAedge, hAleft, hAright, rfl, ?_, ?_, hqualityBound,
    hdensityQualityBound⟩
  · exact G.adjoinPrime_residualPrimes_subset p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) a b _ _ S
  · exact G.adjoinPrime_not_mem_residualPrimes p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) a b _ _ S

lemma boundedLossPrimeTransition (G : GraphData) (p a b : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (S : PrimeAdjoinSpec G p a b (G.leftValuationFiber p a)
      (G.rightValuationFiber p b))
    (hfiber : 0 < G.valuationFiberEdgeMass p a b)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hqualityRatio : (1 / 10 ^ 50 : ℝ) ≤
      (G.adjoinPrime p (G.residualPrimes_prime hpResidual)
        (G.residualPrimes_fresh hpResidual) a b (G.leftValuationFiber p a)
        (G.rightValuationFiber p b) S).quality / G.quality)
    (hdensityQualityRatio : (1 / 10 ^ 50 : ℝ) ≤
      ((G.adjoinPrime p (G.residualPrimes_prime hpResidual)
        (G.residualPrimes_fresh hpResidual) a b (G.leftValuationFiber p a)
        (G.rightValuationFiber p b) S).toWeightedGraph.density /
          G.toWeightedGraph.density) *
      ((G.adjoinPrime p (G.residualPrimes_prime hpResidual)
        (G.residualPrimes_fresh hpResidual) a b (G.leftValuationFiber p a)
        (G.rightValuationFiber p b) S).quality / G.quality)) :
    ∃ next : GraphData, SmallPrimeTransition G next p := by
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let A := G.adjoinPrime p hp hpnew a b (G.leftValuationFiber p a)
    (G.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    change 0 < (G.induced (G.leftValuationFiber p a)
      (G.rightValuationFiber p b)).toWeightedGraph.edgeMass
    simpa only [valuationFiberEdgeMass] using hfiber
  have hAleft : ∀ v ∈ A.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hleftNonzero v (Finset.mem_inter.mp hv).1
  have hAright : ∀ w ∈ A.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hrightNonzero w (Finset.mem_inter.mp hw).1
  have hGquality := G.quality_pos_of_edgeMass_pos hedge
  have hGmassProduct : 0 <
      G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGdensity : 0 < G.toWeightedGraph.density := div_pos hedge hGmassProduct
  have hqualityBound : (1 / 10 ^ 50 : ℝ) * G.quality ≤ A.quality := by
    exact (le_div_iff₀ hGquality).mp (by simpa [A, hp, hpnew] using hqualityRatio)
  have hdensityQualityBound :
      (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality ≤
        A.toWeightedGraph.density * A.quality := by
    have hratio : (1 / 10 ^ 50 : ℝ) ≤
        (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) := by
      simpa [A, hp, hpnew] using hdensityQualityRatio
    have hmul := mul_le_mul_of_nonneg_right hratio
      (mul_nonneg hGdensity.le hGquality.le)
    calc
      (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality =
          (1 / 10 ^ 50 : ℝ) *
            (G.toWeightedGraph.density * G.quality) := by ring
      _ ≤ (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) *
            (G.toWeightedGraph.density * G.quality) := hmul
      _ = A.toWeightedGraph.density * A.quality := by
        field_simp [hGdensity.ne', hGquality.ne']
  refine ⟨A, G.adjoinPrime_isGCDSubgraph p hp hpnew hpResidual a b _ _ S,
    hpResidual, hAedge, hAleft, hAright, rfl, ?_, ?_, hqualityBound,
    hdensityQualityBound⟩
  · exact G.adjoinPrime_residualPrimes_subset p hp hpnew a b _ _ S
  · exact G.adjoinPrime_not_mem_residualPrimes p hp hpnew a b _ _ S

lemma BoundedLossPrimeInsertion.liftToAncestor (G H : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hsubgraph : IsGCDSubgraph H G) (hprimes : H.primes = G.primes)
    (hGedge : 0 < G.toWeightedGraph.edgeMass)
    (hHedge : 0 < H.toWeightedGraph.edgeMass)
    (hHleft : ∀ v ∈ H.toWeightedGraph.left, v ≠ 0)
    (hHright : ∀ w ∈ H.toWeightedGraph.right, w ≠ 0)
    (hdensity : G.toWeightedGraph.density ≤ H.toWeightedGraph.density)
    (hquality : G.quality ≤ H.quality)
    (hinsertion : BoundedLossPrimeInsertion H p
      (G.residualPrimes_prime hpResidual)
      (by simpa [hprimes] using G.residualPrimes_fresh hpResidual)) :
    ∃ next : GraphData, SmallPrimeTransition G next p := by
  let hp := G.residualPrimes_prime hpResidual
  have hpnewG := G.residualPrimes_fresh hpResidual
  have hpnewH : p ∉ H.primes := by simpa [hprimes] using hpnewG
  obtain ⟨a, b, S, hfiber, hqualityRatio, hdensityQualityRatio⟩ := hinsertion
  let A := H.adjoinPrime p hp hpnewH a b (H.leftValuationFiber p a)
    (H.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    change 0 < (H.induced (H.leftValuationFiber p a)
      (H.rightValuationFiber p b)).toWeightedGraph.edgeMass
    simpa only [valuationFiberEdgeMass] using hfiber
  have hAleft : ∀ v ∈ A.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hHleft v (Finset.mem_inter.mp hv).1
  have hAright : ∀ w ∈ A.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hHright w (Finset.mem_inter.mp hw).1
  have hHqualityPos := H.quality_pos_of_edgeMass_pos hHedge
  have hHmassProduct : 0 <
      H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hHedge H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hHdensityPos : 0 < H.toWeightedGraph.density := div_pos hHedge hHmassProduct
  have hqualityH : (1 / 10 ^ 50 : ℝ) * H.quality ≤ A.quality := by
    exact (le_div_iff₀ hHqualityPos).mp (by simpa [A, hp] using hqualityRatio)
  have hdensityQualityH :
      (1 / 10 ^ 50 : ℝ) * H.toWeightedGraph.density * H.quality ≤
        A.toWeightedGraph.density * A.quality := by
    have hratio : (1 / 10 ^ 50 : ℝ) ≤
        (A.toWeightedGraph.density / H.toWeightedGraph.density) *
          (A.quality / H.quality) := by
      simpa [A, hp] using hdensityQualityRatio
    have hmul := mul_le_mul_of_nonneg_right hratio
      (mul_nonneg hHdensityPos.le hHqualityPos.le)
    calc
      (1 / 10 ^ 50 : ℝ) * H.toWeightedGraph.density * H.quality =
          (1 / 10 ^ 50 : ℝ) *
            (H.toWeightedGraph.density * H.quality) := by ring
      _ ≤ (A.toWeightedGraph.density / H.toWeightedGraph.density) *
          (A.quality / H.quality) *
            (H.toWeightedGraph.density * H.quality) := hmul
      _ = A.toWeightedGraph.density * A.quality := by
        field_simp [hHdensityPos.ne', hHqualityPos.ne']
  have hGqualityPos := G.quality_pos_of_edgeMass_pos hGedge
  have hqualityG : (1 / 10 ^ 50 : ℝ) * G.quality ≤ A.quality :=
    (mul_le_mul_of_nonneg_left hquality (by positivity)).trans hqualityH
  have hproduct : G.toWeightedGraph.density * G.quality ≤
      H.toWeightedGraph.density * H.quality :=
    mul_le_mul hdensity hquality hGqualityPos.le H.toWeightedGraph.density_nonneg
  have hdensityQualityG :
      (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality ≤
        A.toWeightedGraph.density * A.quality := by
    calc
      (1 / 10 ^ 50 : ℝ) * G.toWeightedGraph.density * G.quality =
          (1 / 10 ^ 50 : ℝ) *
            (G.toWeightedGraph.density * G.quality) := by ring
      _ ≤ (1 / 10 ^ 50 : ℝ) *
          (H.toWeightedGraph.density * H.quality) :=
        mul_le_mul_of_nonneg_left hproduct (by positivity)
      _ ≤ A.toWeightedGraph.density * A.quality := by
        simpa [mul_assoc] using hdensityQualityH
  have hAG : IsGCDSubgraph A G := by
    refine ⟨hsubgraph.weight_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact hsubgraph.left_subset (Finset.mem_inter.mp hv).1
    · intro w hw
      exact hsubgraph.right_subset (Finset.mem_inter.mp hw).1
    · intro e he
      exact hsubgraph.edges_subset (Finset.mem_filter.mp he).1
    · intro q hq
      simp [A, adjoinPrime, hprimes, hq]
    · intro q hq
      rcases Finset.mem_insert.mp (by simpa [A, adjoinPrime] using hq) with rfl | hqH
      · exact Finset.mem_union_right _ hpResidual
      · exact Finset.mem_union_left _ (hprimes ▸ hqH)
    · intro q hq
      have hqp : q ≠ p := fun heq => hpnewG (heq ▸ hq)
      simpa [A, adjoinPrime, Function.update_of_ne hqp] using hsubgraph.leftExponent_eq q hq
    · intro q hq
      have hqp : q ≠ p := fun heq => hpnewG (heq ▸ hq)
      simpa [A, adjoinPrime, Function.update_of_ne hqp] using hsubgraph.rightExponent_eq q hq
  refine ⟨A, hAG, hpResidual, hAedge, hAleft, hAright, ?_, ?_, ?_,
    hqualityG, hdensityQualityG⟩
  · simp [A, adjoinPrime, hprimes]
  · exact (H.adjoinPrime_residualPrimes_subset p hp hpnewH a b _ _ S).trans
      hsubgraph.residualPrimes_subset
  · exact H.adjoinPrime_not_mem_residualPrimes p hp hpnewH a b _ _ S

lemma farValuationFiber_smallPrimeInsertion (G : GraphData) (p k l : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hlRight : l ∈ G.rightPositiveValuationLevels p)
    (hdistance : 6645 ≤ valuationDistance k l)
    (hcommonRight : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k)
    (hedgeLarge : 1 /
      (300 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) *
        (p : ℝ) ^ (31 / 30 : ℝ)) <
      G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    SmallLossPrimeInsertion G p hp hpnew := by
  have hkl : k ≠ l := by
    intro heq
    subst l
    simp [valuationDistance] at hdistance
  have hrightPair := G.rightValuationFraction_add_le_one p k l hedge hkl
  have hβSmall : G.rightValuationFraction p l ≤ (10 ^ 40 : ℝ) / p := by
    linarith only [hrightPair, hcommonRight]
  have hα := G.leftValuationFraction_pos_of_mem p k hedge hkLeft
  have hβ := G.rightValuationFraction_pos_of_mem p l hedge hlRight
  have hαOne := G.leftValuationFraction_le_one p k hedge
  have hnumeric := farValuationFiber_numeric_gain p (valuationDistance k l)
    (G.leftValuationFraction p k) (G.rightValuationFraction p l)
    (G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass)
    hp hdistance hα hαOne hβ hβSmall hedgeLarge
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero k l
  let A := G.adjoinPrime p hp hpnew k l (G.leftValuationFiber p k)
    (G.rightValuationFiber p l) S
  let edgeRatio := G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass
  let massProduct := G.leftValuationFraction p k * G.rightValuationFraction p l
  have hpPosReal : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hedgeRatio : 0 < edgeRatio := by
    have hthreshold : (0 : ℝ) < 1 /
        (300 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) *
          (p : ℝ) ^ (31 / 30 : ℝ)) := by positivity
    exact hthreshold.trans (by simpa [edgeRatio] using hedgeLarge)
  have hfiber : 0 < G.valuationFiberEdgeMass p k l := by
    rcases (div_pos_iff.mp (by simpa [edgeRatio] using hedgeRatio)) with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge hedge.le hneg.2)
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    change 0 < (G.induced (G.leftValuationFiber p k)
      (G.rightValuationFiber p l)).toWeightedGraph.edgeMass
    simpa only [valuationFiberEdgeMass] using hfiber
  have hqualityEq : A.quality / G.quality =
      edgeRatio ^ 10 / massProduct ^ 9 * A.primeFactor p := by
    rw [G.adjoinPrime_quality_ratio p hp hpnew k l _ _ S hedge hfiber]
    rw [G.adjoinPrimeGain_valuationFiber p hp hpnew k l S hedge
      (Finset.mem_filter.mp hkLeft).2 (Finset.mem_filter.mp hlRight).2]
  have hprimeFactor : (p : ℝ) ^ valuationDistance k l ≤ A.primeFactor p := by
    exact G.adjoinPrime_primeFactor_ge_pow_of_ne p hp hpnew k l _ _ S hkl
  have hqualityLower :
      edgeRatio ^ 10 / massProduct ^ 9 * (p : ℝ) ^ valuationDistance k l ≤
        A.quality / G.quality := by
    rw [hqualityEq]
    exact mul_le_mul_of_nonneg_left hprimeFactor (by positivity)
  have hqualityTwo : (2 : ℝ) < A.quality / G.quality := by
    have hnumericQuality : (2 : ℝ) <
        edgeRatio ^ 10 / massProduct ^ 9 * (p : ℝ) ^ valuationDistance k l := by
      simpa [edgeRatio, massProduct] using hnumeric.1
    exact hnumericQuality.trans_le hqualityLower
  have hdensityEq : A.toWeightedGraph.density / G.toWeightedGraph.density =
      edgeRatio / massProduct := by
    simpa [A, adjoinPrime, edgeRatio, massProduct] using
      G.valuationFiber_density_ratio p k l hedge
        (Finset.mem_filter.mp hkLeft).2 (Finset.mem_filter.mp hlRight).2
  have hdensityQualityTwo : (2 : ℝ) <
      (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    rw [hdensityEq]
    have hdensityRatioPos : 0 < edgeRatio / massProduct :=
      div_pos hedgeRatio (mul_pos hα hβ)
    have hmul := mul_le_mul_of_nonneg_left hqualityLower hdensityRatioPos.le
    have hnumericDensityQuality : (2 : ℝ) < edgeRatio / massProduct *
        (edgeRatio ^ 10 / massProduct ^ 9 *
          (p : ℝ) ^ valuationDistance k l) := by
      simpa [edgeRatio, massProduct] using hnumeric.2
    exact hnumericDensityQuality.trans_le hmul
  have hqualityRatioPos : 0 < A.quality / G.quality :=
    lt_trans (by norm_num) hqualityTwo
  have hminEq :
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) =
        min (A.quality / G.quality)
          ((A.toWeightedGraph.density / G.toWeightedGraph.density) *
            (A.quality / G.quality)) := by
    rw [min_mul_of_nonneg 1 _ hqualityRatioPos.le, one_mul]
  have hsmall : SmallLossPrimeInsertion G p hp hpnew := by
    refine ⟨k, l, S, hfiber, ?_⟩
    change (1 / 10 ^ 40 : ℝ) ≤
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality)
    rw [hminEq]
    apply le_min
    · exact (by norm_num : (1 / 10 ^ 40 : ℝ) < 2).le.trans hqualityTwo.le
    · exact (by norm_num : (1 / 10 ^ 40 : ℝ) < 2).le.trans hdensityQualityTwo.le
  exact hsmall

lemma farValuationFiber_smallPrimeTransition (G : GraphData) (p k l : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hlRight : l ∈ G.rightPositiveValuationLevels p)
    (hdistance : 6645 ≤ valuationDistance k l)
    (hcommonRight : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k)
    (hedgeLarge : 1 /
      (300 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) *
        (p : ℝ) ^ (31 / 30 : ℝ)) <
      G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SmallPrimeTransition G next p := by
  have hinsertion := G.farValuationFiber_smallPrimeInsertion p k l
    (G.residualPrimes_prime hpResidual) (G.residualPrimes_fresh hpResidual)
    hkLeft hlRight hdistance hcommonRight hedgeLarge hedge hleftNonzero hrightNonzero
  exact G.smallLossPrimeTransition p hpResidual hinsertion hedge hleftNonzero hrightNonzero

lemma profitableResidualPrimeInsertion_of_valuationFiber_gain
    (G : GraphData) (p k l : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hlRight : l ∈ G.rightPositiveValuationLevels p)
    (hkl : k ≠ l)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hnumericQuality :
      2 < (G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass) ^ 10 /
        (G.leftValuationFraction p k * G.rightValuationFraction p l) ^ 9 *
          (p : ℝ) ^ valuationDistance k l)
    (hnumericDensityQuality :
      2 < ((G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass) /
          (G.leftValuationFraction p k * G.rightValuationFraction p l)) *
        ((G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass) ^ 10 /
          (G.leftValuationFraction p k * G.rightValuationFraction p l) ^ 9 *
            (p : ℝ) ^ valuationDistance k l)) :
    ProfitableResidualPrimeInsertion G p hpResidual := by
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero k l
  let A := G.adjoinPrime p hp hpnew k l (G.leftValuationFiber p k)
    (G.rightValuationFiber p l) S
  let edgeRatio := G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass
  let massProduct := G.leftValuationFraction p k * G.rightValuationFraction p l
  have hα := G.leftValuationFraction_pos_of_mem p k hedge hkLeft
  have hβ := G.rightValuationFraction_pos_of_mem p l hedge hlRight
  have hedgeRatio : 0 < edgeRatio := by
    have hmassProduct : 0 < massProduct := mul_pos hα hβ
    by_contra hnot
    have hzero : edgeRatio = 0 :=
      le_antisymm (not_lt.mp hnot) (div_nonneg
        (G.valuationFiberEdgeMass_nonneg p k l) hedge.le)
    change 2 < edgeRatio ^ 10 / massProduct ^ 9 *
      (p : ℝ) ^ valuationDistance k l at hnumericQuality
    rw [hzero] at hnumericQuality
    norm_num at hnumericQuality
  have hfiber : 0 < G.valuationFiberEdgeMass p k l := by
    rcases (div_pos_iff.mp (by simpa [edgeRatio] using hedgeRatio)) with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge hedge.le hneg.2)
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    change 0 < (G.induced (G.leftValuationFiber p k)
      (G.rightValuationFiber p l)).toWeightedGraph.edgeMass
    simpa only [valuationFiberEdgeMass] using hfiber
  have hqualityEq : A.quality / G.quality =
      edgeRatio ^ 10 / massProduct ^ 9 * A.primeFactor p := by
    rw [G.adjoinPrime_quality_ratio p hp hpnew k l _ _ S hedge hfiber]
    rw [G.adjoinPrimeGain_valuationFiber p hp hpnew k l S hedge
      (Finset.mem_filter.mp hkLeft).2 (Finset.mem_filter.mp hlRight).2]
  have hprimeFactor : (p : ℝ) ^ valuationDistance k l ≤ A.primeFactor p :=
    G.adjoinPrime_primeFactor_ge_pow_of_ne p hp hpnew k l _ _ S hkl
  have hqualityLower :
      edgeRatio ^ 10 / massProduct ^ 9 * (p : ℝ) ^ valuationDistance k l ≤
        A.quality / G.quality := by
    rw [hqualityEq]
    exact mul_le_mul_of_nonneg_left hprimeFactor (by positivity)
  have hqualityTwo : (2 : ℝ) < A.quality / G.quality := by
    have hnumeric : (2 : ℝ) <
        edgeRatio ^ 10 / massProduct ^ 9 * (p : ℝ) ^ valuationDistance k l := by
      simpa [edgeRatio, massProduct] using hnumericQuality
    exact hnumeric.trans_le hqualityLower
  have hdensityEq : A.toWeightedGraph.density / G.toWeightedGraph.density =
      edgeRatio / massProduct := by
    simpa [A, adjoinPrime, edgeRatio, massProduct] using
      G.valuationFiber_density_ratio p k l hedge
        (Finset.mem_filter.mp hkLeft).2 (Finset.mem_filter.mp hlRight).2
  have hdensityQualityTwo : (2 : ℝ) <
      (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    rw [hdensityEq]
    have hdensityRatioPos : 0 < edgeRatio / massProduct :=
      div_pos hedgeRatio (mul_pos hα hβ)
    have hmul := mul_le_mul_of_nonneg_left hqualityLower hdensityRatioPos.le
    have hnumeric : (2 : ℝ) < edgeRatio / massProduct *
        (edgeRatio ^ 10 / massProduct ^ 9 *
          (p : ℝ) ^ valuationDistance k l) := by
      simpa [edgeRatio, massProduct] using hnumericDensityQuality
    exact hnumeric.trans_le hmul
  have hqualityRatioPos : 0 < A.quality / G.quality :=
    lt_trans (by norm_num) hqualityTwo
  have hminEq :
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) =
        min (A.quality / G.quality)
          ((A.toWeightedGraph.density / G.toWeightedGraph.density) *
            (A.quality / G.quality)) := by
    rw [min_mul_of_nonneg 1 _ hqualityRatioPos.le, one_mul]
  refine ⟨k, l, S, hfiber, ?_, ?_⟩
  · have hgain : (2 : ℝ) ≤
        min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) := by
      rw [hminEq]
      exact le_min hqualityTwo.le hdensityQualityTwo.le
    simpa [A, adjoinPrime, hkl] using hgain
  · exact G.adjoinPrime_residualPrimes_card_lt p hp hpnew k l _ _ S hpResidual

lemma largePrime_farRightFiber_profitable (G : GraphData) (p k l : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hlRight : l ∈ G.rightPositiveValuationLevels p)
    (hdistance : 2 ≤ valuationDistance k l)
    (hcommonRight : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k)
    (hedgeLarge : 1 /
      (400 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) *
        (p : ℝ) ^ (31 / 30 : ℝ)) <
      G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ProfitableResidualPrimeInsertion G p hpResidual := by
  have hkl : k ≠ l := by
    intro heq
    subst l
    simp [valuationDistance] at hdistance
  have hrightPair := G.rightValuationFraction_add_le_one p k l hedge hkl
  have hβSmall : G.rightValuationFraction p l ≤ (10 ^ 40 : ℝ) / p := by
    linarith only [hrightPair, hcommonRight]
  have hnumeric := largePrime_farValuationFiber_numeric_gain p
    (valuationDistance k l) (G.leftValuationFraction p k)
    (G.rightValuationFraction p l)
    (G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass)
    (G.residualPrimes_prime hpResidual) hpHuge hdistance
    (G.leftValuationFraction_pos_of_mem p k hedge hkLeft)
    (G.leftValuationFraction_le_one p k hedge)
    (G.rightValuationFraction_pos_of_mem p l hedge hlRight)
    hβSmall hedgeLarge
  exact G.profitableResidualPrimeInsertion_of_valuationFiber_gain p k l
    hpResidual hkLeft hlRight hkl hedge hleftNonzero hrightNonzero
    hnumeric.1 hnumeric.2

lemma largePrime_farLeftFiber_profitable (G : GraphData) (p k l : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hlLeft : l ∈ G.leftPositiveValuationLevels p)
    (hkRight : k ∈ G.rightPositiveValuationLevels p)
    (hdistance : 2 ≤ valuationDistance k l)
    (hcommonLeft : 1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k)
    (hedgeLarge : 1 /
      (400 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) *
        (p : ℝ) ^ (31 / 30 : ℝ)) <
      G.valuationFiberEdgeMass p l k / G.toWeightedGraph.edgeMass)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ProfitableResidualPrimeInsertion G p hpResidual := by
  have hlk : l ≠ k := by
    intro heq
    subst l
    simp [valuationDistance] at hdistance
  have hleftPair := G.leftValuationFraction_add_le_one p k l hedge (Ne.symm hlk)
  have hβSmall : G.leftValuationFraction p l ≤ (10 ^ 40 : ℝ) / p := by
    linarith only [hleftPair, hcommonLeft]
  have hnumeric := largePrime_farValuationFiber_numeric_gain p
    (valuationDistance k l) (G.rightValuationFraction p k)
    (G.leftValuationFraction p l)
    (G.valuationFiberEdgeMass p l k / G.toWeightedGraph.edgeMass)
    (G.residualPrimes_prime hpResidual) hpHuge hdistance
    (G.rightValuationFraction_pos_of_mem p k hedge hkRight)
    (G.rightValuationFraction_le_one p k hedge)
    (G.leftValuationFraction_pos_of_mem p l hedge hlLeft)
    hβSmall hedgeLarge
  apply G.profitableResidualPrimeInsertion_of_valuationFiber_gain p l k
    hpResidual hlLeft hkRight hlk hedge hleftNonzero hrightNonzero
  · simpa [valuationDistance_comm, mul_comm] using hnumeric.1
  · simpa [valuationDistance_comm, mul_comm] using hnumeric.2

lemma largePrime_farRightFibers_profitable_or_small
    (G : GraphData) (p k : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hcommonRight : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ProfitableResidualPrimeInsertion G p hpResidual ∨
      ∑ l ∈ G.rightPositiveValuationLevels p |>.filter
          (fun l => 2 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p k l ≤
        G.toWeightedGraph.edgeMass /
          (4 * (p : ℝ) ^ (31 / 30 : ℝ)) := by
  let far := G.rightPositiveValuationLevels p |>.filter
    (fun l => 2 ≤ valuationDistance k l)
  let t := (p : ℝ) ^ (31 / 30 : ℝ)
  by_cases hlarge : ∃ l ∈ far,
      1 / (400 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) * t) <
        G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass
  · obtain ⟨l, hlFar, hlLarge⟩ := hlarge
    left
    exact G.largePrime_farRightFiber_profitable p k l hpResidual hpHuge hkLeft
      (Finset.mem_filter.mp hlFar).1 (Finset.mem_filter.mp hlFar).2
      hcommonRight (by simpa [t] using hlLarge) hedge hleftNonzero hrightNonzero
  · right
    push Not at hlarge
    have hkernel :
        ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤ 100 := by
      calc
        ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤
            ∑ l ∈ (G.rightPositiveValuationLevels p).filter (fun l => l ≠ k),
              1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            have hl' := Finset.mem_filter.mp hl
            apply Finset.mem_filter.mpr
            refine ⟨hl'.1, ?_⟩
            intro heq
            subst l
            simp [valuationDistance] at hl'
          · intro l _ _
            positivity
        _ ≤ 100 := sum_valuationKernel_ne_le _ _
    have hnormalized :
        (∑ l ∈ far, G.valuationFiberEdgeMass p k l) /
            G.toWeightedGraph.edgeMass ≤ 1 / (4 * t) := by
      calc
        (∑ l ∈ far, G.valuationFiberEdgeMass p k l) /
              G.toWeightedGraph.edgeMass =
            ∑ l ∈ far,
              G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass := by
          rw [Finset.sum_div]
        _ ≤ ∑ l ∈ far,
            (1 / (400 * t)) *
              (1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) := by
          apply Finset.sum_le_sum
          intro l hl
          calc
            G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass ≤
                1 / (400 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) * t) :=
              hlarge l hl
            _ = (1 / (400 * t)) *
                (1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) := by ring
        _ = (1 / (400 * t)) *
            ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          rw [Finset.mul_sum]
        _ ≤ (1 / (400 * t)) * 100 :=
          mul_le_mul_of_nonneg_left hkernel (by positivity)
        _ = 1 / (4 * t) := by ring
    have hsum := (div_le_iff₀ hedge).mp hnormalized
    change ∑ l ∈ far, G.valuationFiberEdgeMass p k l ≤
      G.toWeightedGraph.edgeMass / (4 * t)
    simpa [div_eq_mul_inv, mul_comm] using hsum

lemma largePrime_farLeftFibers_profitable_or_small
    (G : GraphData) (p k : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hkRight : k ∈ G.rightPositiveValuationLevels p)
    (hcommonLeft : 1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ProfitableResidualPrimeInsertion G p hpResidual ∨
      ∑ l ∈ G.leftPositiveValuationLevels p |>.filter
          (fun l => 2 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p l k ≤
        G.toWeightedGraph.edgeMass /
          (4 * (p : ℝ) ^ (31 / 30 : ℝ)) := by
  let far := G.leftPositiveValuationLevels p |>.filter
    (fun l => 2 ≤ valuationDistance k l)
  let t := (p : ℝ) ^ (31 / 30 : ℝ)
  by_cases hlarge : ∃ l ∈ far,
      1 / (400 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) * t) <
        G.valuationFiberEdgeMass p l k / G.toWeightedGraph.edgeMass
  · obtain ⟨l, hlFar, hlLarge⟩ := hlarge
    left
    exact G.largePrime_farLeftFiber_profitable p k l hpResidual hpHuge
      (Finset.mem_filter.mp hlFar).1 hkRight (Finset.mem_filter.mp hlFar).2
      hcommonLeft (by simpa [t] using hlLarge) hedge hleftNonzero hrightNonzero
  · right
    push Not at hlarge
    have hkernel :
        ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤ 100 := by
      calc
        ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤
            ∑ l ∈ (G.leftPositiveValuationLevels p).filter (fun l => l ≠ k),
              1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            have hl' := Finset.mem_filter.mp hl
            apply Finset.mem_filter.mpr
            refine ⟨hl'.1, ?_⟩
            intro heq
            subst l
            simp [valuationDistance] at hl'
          · intro l _ _
            positivity
        _ ≤ 100 := sum_valuationKernel_ne_le _ _
    have hnormalized :
        (∑ l ∈ far, G.valuationFiberEdgeMass p l k) /
            G.toWeightedGraph.edgeMass ≤ 1 / (4 * t) := by
      calc
        (∑ l ∈ far, G.valuationFiberEdgeMass p l k) /
              G.toWeightedGraph.edgeMass =
            ∑ l ∈ far,
              G.valuationFiberEdgeMass p l k / G.toWeightedGraph.edgeMass := by
          rw [Finset.sum_div]
        _ ≤ ∑ l ∈ far,
            (1 / (400 * t)) *
              (1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) := by
          apply Finset.sum_le_sum
          intro l hl
          calc
            G.valuationFiberEdgeMass p l k / G.toWeightedGraph.edgeMass ≤
                1 / (400 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) * t) :=
              hlarge l hl
            _ = (1 / (400 * t)) *
                (1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) := by ring
        _ = (1 / (400 * t)) *
            ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          rw [Finset.mul_sum]
        _ ≤ (1 / (400 * t)) * 100 :=
          mul_le_mul_of_nonneg_left hkernel (by positivity)
        _ = 1 / (4 * t) := by ring
    have hsum := (div_le_iff₀ hedge).mp hnormalized
    change ∑ l ∈ far, G.valuationFiberEdgeMass p l k ≤
      G.toWeightedGraph.edgeMass / (4 * t)
    simpa [div_eq_mul_inv, mul_comm] using hsum

def sharpPlusEdges (G : GraphData) (p k : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e =>
    (multiplicity p e.1 = k ∧
      (multiplicity p e.2 = k ∨ multiplicity p e.2 = k + 1)) ∨
    (multiplicity p e.1 = k + 1 ∧ multiplicity p e.2 = k)

def sharpLowerRightEdges (G : GraphData) (p k : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e =>
    multiplicity p e.1 = k ∧ multiplicity p e.2 + 1 = k

def sharpLowerLeftEdges (G : GraphData) (p k : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e =>
    multiplicity p e.1 + 1 = k ∧ multiplicity p e.2 = k

def sharpBothOutsideEdges (G : GraphData) (p k : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e =>
    multiplicity p e.1 ≠ k ∧ multiplicity p e.2 ≠ k

def sharpFarRightEdges (G : GraphData) (p k : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e =>
    multiplicity p e.1 = k ∧ 2 ≤ valuationDistance k (multiplicity p e.2)

def sharpFarLeftEdges (G : GraphData) (p k : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e =>
    multiplicity p e.2 = k ∧ 2 ≤ valuationDistance k (multiplicity p e.1)

def leftOutsideValuationFiber (G : GraphData) (p k : ℕ) : Finset ℕ :=
  G.toWeightedGraph.left.filter fun v => multiplicity p v ≠ k

def rightOutsideValuationFiber (G : GraphData) (p k : ℕ) : Finset ℕ :=
  G.toWeightedGraph.right.filter fun w => multiplicity p w ≠ k

def sharpPlusLeftVertices (G : GraphData) (p k : ℕ) : Finset ℕ :=
  G.leftValuationFiber p k ∪ G.leftValuationFiber p (k + 1)

def sharpPlusRightVertices (G : GraphData) (p k : ℕ) : Finset ℕ :=
  G.rightValuationFiber p k ∪ G.rightValuationFiber p (k + 1)

lemma sharpPlusSpec (G : GraphData) (p k : ℕ) (hp : p.Prime)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    PrimeAdjoinSpec (G.restrictEdges (G.sharpPlusEdges p k)) p k k
      (G.sharpPlusLeftVertices p k) (G.sharpPlusRightVertices p k) where
  left_dvd := by
    letI : Fact p.Prime := ⟨hp⟩
    intro v hv
    have hvLeft : v ∈ G.toWeightedGraph.left := (Finset.mem_inter.mp hv).1
    have hvPlus := Finset.mem_union.mp (Finset.mem_inter.mp hv).2
    apply (padicValNat_dvd_iff_le (hleftNonzero v hvLeft)).2
    rcases hvPlus with hv | hv
    · exact (Finset.mem_filter.mp hv).2.ge
    · have hv' := (Finset.mem_filter.mp hv).2
      omega
  right_dvd := by
    letI : Fact p.Prime := ⟨hp⟩
    intro w hw
    have hwRight : w ∈ G.toWeightedGraph.right := (Finset.mem_inter.mp hw).1
    have hwPlus := Finset.mem_union.mp (Finset.mem_inter.mp hw).2
    apply (padicValNat_dvd_iff_le (hrightNonzero w hwRight)).2
    rcases hwPlus with hw | hw
    · exact (Finset.mem_filter.mp hw).2.ge
    · have hw' := (Finset.mem_filter.mp hw).2
      omega
  edge_gcd_exact := by
    intro e he
    have heRestricted := (Finset.mem_filter.mp he).1
    have heOriginal := (Finset.mem_inter.mp heRestricted).1
    have hePlus := Finset.mem_filter.mp (Finset.mem_inter.mp heRestricted).2
    rw [padicValNat_gcd p hp
      (hleftNonzero e.1 (G.toWeightedGraph.edge_fst_mem e heOriginal))
      (hrightNonzero e.2 (G.toWeightedGraph.edge_snd_mem e heOriginal))]
    rcases hePlus.2 with h | h
    · rcases h with ⟨hleft, hright | hright⟩ <;> simp [hleft, hright]
    · rcases h with ⟨hleft, hright⟩
      simp [hleft, hright]
  left_exact_of_ne := by simp
  right_exact_of_ne := by simp

lemma sharpPlus_induced_edgeMass (G : GraphData) (p k : ℕ) :
    (((G.restrictEdges (G.sharpPlusEdges p k)).induced
      (G.sharpPlusLeftVertices p k)
      (G.sharpPlusRightVertices p k)).toWeightedGraph.edgeMass) =
      (G.restrictEdges (G.sharpPlusEdges p k)).toWeightedGraph.edgeMass := by
  classical
  change (∑ e ∈ (G.toWeightedGraph.edges ∩ G.sharpPlusEdges p k).filter
      (fun e => e.1 ∈ G.sharpPlusLeftVertices p k ∧
        e.2 ∈ G.sharpPlusRightVertices p k),
      G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2) = _
  have hall : ∀ e ∈ G.toWeightedGraph.edges ∩ G.sharpPlusEdges p k,
      e.1 ∈ G.sharpPlusLeftVertices p k ∧
        e.2 ∈ G.sharpPlusRightVertices p k := by
    intro e he
    have hePlus := Finset.mem_filter.mp (Finset.mem_inter.mp he).2
    rcases hePlus.2 with h | h
    · rcases h with ⟨hleft, hright | hright⟩
      · constructor
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_fst_mem e hePlus.1, hleft⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_snd_mem e hePlus.1, hright⟩)
      · constructor
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_fst_mem e hePlus.1, hleft⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_snd_mem e hePlus.1, hright⟩)
    · rcases h with ⟨hleft, hright⟩
      constructor
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_fst_mem e hePlus.1, hleft⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨G.toWeightedGraph.edge_snd_mem e hePlus.1, hright⟩)
  rw [Finset.filter_eq_self.mpr hall]
  rfl

lemma valuationFiberEdgeMass_eq_sum_if (G : GraphData) (p a b : ℕ) :
    G.valuationFiberEdgeMass p a b =
      ∑ e ∈ G.toWeightedGraph.edges,
        if multiplicity p e.1 = a ∧ multiplicity p e.2 = b then
          G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
  classical
  simp only [valuationFiberEdgeMass, WeightedGraph.edgeMass, GraphData.induced,
    WeightedGraph.induced]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  simp [leftValuationFiber, rightValuationFiber,
    G.toWeightedGraph.edge_fst_mem e he, G.toWeightedGraph.edge_snd_mem e he]

lemma sum_rightPositive_valuationFiberEdgeMass_filter
    (G : GraphData) (p a : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ b ∈ (G.rightPositiveValuationLevels p).filter P,
        G.valuationFiberEdgeMass p a b =
      ∑ e ∈ G.toWeightedGraph.edges,
        if multiplicity p e.1 = a ∧ P (multiplicity p e.2) then
          G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
  classical
  have hsubset : (G.rightPositiveValuationLevels p).filter P ⊆
      (G.rightValuationLevels p).filter P := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb'.1).1, hb'.2⟩
  calc
    _ = ∑ b ∈ (G.rightValuationLevels p).filter P,
        G.valuationFiberEdgeMass p a b := by
      apply Finset.sum_subset hsubset
      intro b hb hbNot
      have hbNotPositive : b ∉ G.rightPositiveValuationLevels p := fun hbPos =>
        hbNot (Finset.mem_filter.mpr ⟨hbPos, (Finset.mem_filter.mp hb).2⟩)
      have hnotpos : ¬0 < G.rightValuationMass p b := fun hpos =>
        hbNotPositive (G.mem_rightPositiveValuationLevels_of_mass_pos p b hpos)
      exact G.valuationFiberEdgeMass_eq_zero_of_rightMass_eq_zero p a b
        (le_antisymm (not_lt.mp hnotpos) (G.rightValuationMass_nonneg p b))
    _ = ∑ b ∈ (G.rightValuationLevels p).filter P,
        ∑ e ∈ G.toWeightedGraph.edges,
          if multiplicity p e.1 = a ∧ multiplicity p e.2 = b then
            G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      exact G.valuationFiberEdgeMass_eq_sum_if p a b
    _ = ∑ e ∈ G.toWeightedGraph.edges,
        ∑ b ∈ (G.rightValuationLevels p).filter P,
          if multiplicity p e.1 = a ∧ multiplicity p e.2 = b then
            G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      have hlevel : multiplicity p e.2 ∈ G.rightValuationLevels p := by
        exact Finset.mem_image.mpr
          ⟨e.2, G.toWeightedGraph.edge_snd_mem e he, rfl⟩
      by_cases hleft : multiplicity p e.1 = a
      · by_cases hP : P (multiplicity p e.2)
        · simp [hleft, hP, hlevel]
        · simp [hleft, hP]
      · simp [hleft]

lemma sum_leftPositive_valuationFiberEdgeMass_filter
    (G : GraphData) (p b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ a ∈ (G.leftPositiveValuationLevels p).filter P,
        G.valuationFiberEdgeMass p a b =
      ∑ e ∈ G.toWeightedGraph.edges,
        if multiplicity p e.2 = b ∧ P (multiplicity p e.1) then
          G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
  classical
  have hsubset : (G.leftPositiveValuationLevels p).filter P ⊆
      (G.leftValuationLevels p).filter P := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'.1).1, ha'.2⟩
  calc
    _ = ∑ a ∈ (G.leftValuationLevels p).filter P,
        G.valuationFiberEdgeMass p a b := by
      apply Finset.sum_subset hsubset
      intro a ha haNot
      have haNotPositive : a ∉ G.leftPositiveValuationLevels p := fun haPos =>
        haNot (Finset.mem_filter.mpr ⟨haPos, (Finset.mem_filter.mp ha).2⟩)
      have hnotpos : ¬0 < G.leftValuationMass p a := fun hpos =>
        haNotPositive (G.mem_leftPositiveValuationLevels_of_mass_pos p a hpos)
      exact G.valuationFiberEdgeMass_eq_zero_of_leftMass_eq_zero p a b
        (le_antisymm (not_lt.mp hnotpos) (G.leftValuationMass_nonneg p a))
    _ = ∑ a ∈ (G.leftValuationLevels p).filter P,
        ∑ e ∈ G.toWeightedGraph.edges,
          if multiplicity p e.1 = a ∧ multiplicity p e.2 = b then
            G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact G.valuationFiberEdgeMass_eq_sum_if p a b
    _ = ∑ e ∈ G.toWeightedGraph.edges,
        ∑ a ∈ (G.leftValuationLevels p).filter P,
          if multiplicity p e.1 = a ∧ multiplicity p e.2 = b then
            G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      have hlevel : multiplicity p e.1 ∈ G.leftValuationLevels p := by
        exact Finset.mem_image.mpr
          ⟨e.1, G.toWeightedGraph.edge_fst_mem e he, rfl⟩
      by_cases hright : multiplicity p e.2 = b
      · by_cases hP : P (multiplicity p e.1)
        · simp [hright, hP, hlevel, and_comm]
        · simp [hright, hP]
      · simp [hright]

lemma restrictEdges_filtered_edgeMass (G : GraphData)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (G.restrictEdges (G.toWeightedGraph.edges.filter P)).toWeightedGraph.edgeMass =
      ∑ e ∈ G.toWeightedGraph.edges, if P e then
        G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0 := by
  change ∑ e ∈ G.toWeightedGraph.edges ∩ G.toWeightedGraph.edges.filter P,
      G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 = _
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rw [Finset.sum_filter]

lemma sharpFarRightEdges_edgeMass (G : GraphData) (p k : ℕ) :
    (G.restrictEdges (G.sharpFarRightEdges p k)).toWeightedGraph.edgeMass =
      ∑ l ∈ (G.rightPositiveValuationLevels p).filter
          (fun l => 2 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p k l := by
  classical
  unfold sharpFarRightEdges
  rw [G.restrictEdges_filtered_edgeMass]
  symm
  exact G.sum_rightPositive_valuationFiberEdgeMass_filter p k
    (fun l => 2 ≤ valuationDistance k l)

lemma sharpFarLeftEdges_edgeMass (G : GraphData) (p k : ℕ) :
    (G.restrictEdges (G.sharpFarLeftEdges p k)).toWeightedGraph.edgeMass =
      ∑ l ∈ (G.leftPositiveValuationLevels p).filter
          (fun l => 2 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p l k := by
  classical
  unfold sharpFarLeftEdges
  rw [G.restrictEdges_filtered_edgeMass]
  symm
  exact G.sum_leftPositive_valuationFiberEdgeMass_filter p k
    (fun l => 2 ≤ valuationDistance k l)

lemma sharpLowerRightEdges_edgeMass (G : GraphData) (p k : ℕ) (hk : 1 ≤ k) :
    (G.restrictEdges (G.sharpLowerRightEdges p k)).toWeightedGraph.edgeMass =
      G.valuationFiberEdgeMass p k (k - 1) := by
  classical
  unfold sharpLowerRightEdges
  rw [G.restrictEdges_filtered_edgeMass, G.valuationFiberEdgeMass_eq_sum_if]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hleft : multiplicity p e.1 = k
  · simp only [hleft, true_and]
    have hiff : multiplicity p e.2 + 1 = k ↔ multiplicity p e.2 = k - 1 := by
      omega
    simp only [hiff]
  · simp [hleft]

lemma sharpLowerLeftEdges_edgeMass (G : GraphData) (p k : ℕ) (hk : 1 ≤ k) :
    (G.restrictEdges (G.sharpLowerLeftEdges p k)).toWeightedGraph.edgeMass =
      G.valuationFiberEdgeMass p (k - 1) k := by
  classical
  unfold sharpLowerLeftEdges
  rw [G.restrictEdges_filtered_edgeMass, G.valuationFiberEdgeMass_eq_sum_if]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hright : multiplicity p e.2 = k
  · simp only [hright, and_true]
    have hiff : multiplicity p e.1 + 1 = k ↔ multiplicity p e.1 = k - 1 := by
      omega
    simp only [hiff]
  · simp [hright]

lemma sharpBothOutsideEdges_edgeMass (G : GraphData) (p k : ℕ) :
    (G.restrictEdges (G.sharpBothOutsideEdges p k)).toWeightedGraph.edgeMass =
      (G.induced (G.leftOutsideValuationFiber p k)
        (G.rightOutsideValuationFiber p k)).toWeightedGraph.edgeMass := by
  classical
  unfold sharpBothOutsideEdges
  rw [G.restrictEdges_filtered_edgeMass]
  simp only [WeightedGraph.edgeMass, GraphData.induced, WeightedGraph.induced]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  simp [leftOutsideValuationFiber, rightOutsideValuationFiber,
    G.toWeightedGraph.edge_fst_mem e he, G.toWeightedGraph.edge_snd_mem e he]

lemma induced_leftOutsideValuationFiber_leftMass (G : GraphData) (p k : ℕ) :
    (G.induced (G.leftOutsideValuationFiber p k)
      G.toWeightedGraph.right).toWeightedGraph.leftMass =
      G.toWeightedGraph.leftMass - G.leftValuationMass p k := by
  classical
  change (∑ v ∈ G.toWeightedGraph.left ∩ G.leftOutsideValuationFiber p k,
      G.toWeightedGraph.weight v) = _
  have hsubset : G.leftOutsideValuationFiber p k ⊆ G.toWeightedGraph.left := by
    exact Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsubset]
  have hpartition := Finset.sum_filter_add_sum_filter_not G.toWeightedGraph.left
    (fun v => multiplicity p v = k) G.toWeightedGraph.weight
  have hpartition' : G.leftValuationMass p k +
      (∑ v ∈ G.leftOutsideValuationFiber p k, G.toWeightedGraph.weight v) =
        G.toWeightedGraph.leftMass := by
    simpa [leftOutsideValuationFiber, leftValuationMass, leftValuationFiber,
      WeightedGraph.leftMass] using hpartition
  linarith only [hpartition']

lemma induced_rightOutsideValuationFiber_rightMass (G : GraphData) (p k : ℕ) :
    (G.induced G.toWeightedGraph.left
      (G.rightOutsideValuationFiber p k)).toWeightedGraph.rightMass =
      G.toWeightedGraph.rightMass - G.rightValuationMass p k := by
  classical
  change (∑ w ∈ G.toWeightedGraph.right ∩ G.rightOutsideValuationFiber p k,
      G.toWeightedGraph.weight w) = _
  have hsubset : G.rightOutsideValuationFiber p k ⊆ G.toWeightedGraph.right := by
    exact Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsubset]
  have hpartition := Finset.sum_filter_add_sum_filter_not G.toWeightedGraph.right
    (fun w => multiplicity p w = k) G.toWeightedGraph.weight
  have hpartition' : G.rightValuationMass p k +
      (∑ w ∈ G.rightOutsideValuationFiber p k, G.toWeightedGraph.weight w) =
        G.toWeightedGraph.rightMass := by
    simpa [rightOutsideValuationFiber, rightValuationMass, rightValuationFiber,
      WeightedGraph.rightMass] using hpartition
  linarith only [hpartition']

lemma sharpPlus_leftRatio_le (G : GraphData) (p k : ℕ) (hk : 1 ≤ k)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    (((G.restrictEdges (G.sharpPlusEdges p k)).induced
      (G.sharpPlusLeftVertices p k)
      (G.sharpPlusRightVertices p k)).toWeightedGraph.leftMass /
        G.toWeightedGraph.leftMass) ≤
      1 - G.leftValuationFraction p (k - 1) := by
  let H := (G.restrictEdges (G.sharpPlusEdges p k)).induced
    (G.sharpPlusLeftVertices p k) (G.sharpPlusRightVertices p k)
  have hGleft := G.leftMass_pos_of_edgeMass_pos hedge
  have hsubset : G.sharpPlusLeftVertices p k ⊆
      G.leftOutsideValuationFiber p (k - 1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have hv' := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv'.1, by omega⟩
    · have hv' := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv'.1, by omega⟩
  have hmass : H.toWeightedGraph.leftMass ≤
      (G.induced (G.leftOutsideValuationFiber p (k - 1))
        G.toWeightedGraph.right).toWeightedGraph.leftMass := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        hsubset (Finset.mem_inter.mp hv).2⟩
    · intro v _ _
      exact G.toWeightedGraph.weight_nonneg v
  rw [G.induced_leftOutsideValuationFiber_leftMass p (k - 1)] at hmass
  apply (div_le_iff₀ hGleft).2
  have hrewrite :
      (1 - G.leftValuationFraction p (k - 1)) * G.toWeightedGraph.leftMass =
        G.toWeightedGraph.leftMass - G.leftValuationMass p (k - 1) := by
    simp only [leftValuationFraction]
    field_simp [hGleft.ne']
  rw [hrewrite]
  exact hmass

lemma sharpPlus_rightRatio_le (G : GraphData) (p k : ℕ) (hk : 1 ≤ k)
    (hedge : 0 < G.toWeightedGraph.edgeMass) :
    (((G.restrictEdges (G.sharpPlusEdges p k)).induced
      (G.sharpPlusLeftVertices p k)
      (G.sharpPlusRightVertices p k)).toWeightedGraph.rightMass /
        G.toWeightedGraph.rightMass) ≤
      1 - G.rightValuationFraction p (k - 1) := by
  let H := (G.restrictEdges (G.sharpPlusEdges p k)).induced
    (G.sharpPlusLeftVertices p k) (G.sharpPlusRightVertices p k)
  have hGright := G.rightMass_pos_of_edgeMass_pos hedge
  have hsubset : G.sharpPlusRightVertices p k ⊆
      G.rightOutsideValuationFiber p (k - 1) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · have hw' := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw'.1, by omega⟩
    · have hw' := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw'.1, by omega⟩
  have hmass : H.toWeightedGraph.rightMass ≤
      (G.induced G.toWeightedGraph.left
        (G.rightOutsideValuationFiber p (k - 1))).toWeightedGraph.rightMass := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        hsubset (Finset.mem_inter.mp hw).2⟩
    · intro w _ _
      exact G.toWeightedGraph.weight_nonneg w
  rw [G.induced_rightOutsideValuationFiber_rightMass p (k - 1)] at hmass
  apply (div_le_iff₀ hGright).2
  have hrewrite :
      (1 - G.rightValuationFraction p (k - 1)) * G.toWeightedGraph.rightMass =
        G.toWeightedGraph.rightMass - G.rightValuationMass p (k - 1) := by
    simp only [rightValuationFraction]
    field_simp [hGright.ne']
  rw [hrewrite]
  exact hmass

set_option maxHeartbeats 1600000 in
lemma sharpEdgeMass_cover (G : GraphData) (p k : ℕ) :
    G.toWeightedGraph.edgeMass ≤
      (G.restrictEdges (G.sharpPlusEdges p k)).toWeightedGraph.edgeMass +
      (G.restrictEdges (G.sharpLowerRightEdges p k)).toWeightedGraph.edgeMass +
      (G.restrictEdges (G.sharpLowerLeftEdges p k)).toWeightedGraph.edgeMass +
      (G.restrictEdges (G.sharpBothOutsideEdges p k)).toWeightedGraph.edgeMass +
      (G.restrictEdges (G.sharpFarRightEdges p k)).toWeightedGraph.edgeMass +
      (G.restrictEdges (G.sharpFarLeftEdges p k)).toWeightedGraph.edgeMass := by
  classical
  simp only [sharpPlusEdges, sharpLowerRightEdges, sharpLowerLeftEdges,
    sharpBothOutsideEdges, sharpFarRightEdges, sharpFarLeftEdges]
  rw [G.restrictEdges_filtered_edgeMass (fun e =>
      (multiplicity p e.1 = k ∧
        (multiplicity p e.2 = k ∨ multiplicity p e.2 = k + 1)) ∨
      (multiplicity p e.1 = k + 1 ∧ multiplicity p e.2 = k)),
    G.restrictEdges_filtered_edgeMass (fun e =>
      multiplicity p e.1 = k ∧ multiplicity p e.2 + 1 = k),
    G.restrictEdges_filtered_edgeMass (fun e =>
      multiplicity p e.1 + 1 = k ∧ multiplicity p e.2 = k),
    G.restrictEdges_filtered_edgeMass (fun e =>
      multiplicity p e.1 ≠ k ∧ multiplicity p e.2 ≠ k),
    G.restrictEdges_filtered_edgeMass (fun e =>
      multiplicity p e.1 = k ∧ 2 ≤ valuationDistance k (multiplicity p e.2)),
    G.restrictEdges_filtered_edgeMass (fun e =>
      multiplicity p e.2 = k ∧ 2 ≤ valuationDistance k (multiplicity p e.1))]
  simp only [WeightedGraph.edgeMass]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  let a := multiplicity p e.1
  let b := multiplicity p e.2
  have hcover :
      (a = k ∧ (b = k ∨ b = k + 1)) ∨ (a = k + 1 ∧ b = k) ∨
      (a = k ∧ b + 1 = k) ∨ (a + 1 = k ∧ b = k) ∨
      (a ≠ k ∧ b ≠ k) ∨
      (a = k ∧ 2 ≤ valuationDistance k b) ∨
      (b = k ∧ 2 ≤ valuationDistance k a) := by
    dsimp [a, b]
    simp only [valuationDistance]
    omega
  rcases hcover with hplus | hplus | hlowerRight | hlowerLeft | houtside |
      hfarRight | hfarLeft
  all_goals
    split_ifs <;> simp_all [a, b, valuationDistance] <;>
      nlinarith [mul_nonneg (G.toWeightedGraph.weight_nonneg e.1)
        (G.toWeightedGraph.weight_nonneg e.2)]

lemma sharpBothOutsideEdges_le (G : GraphData) (p k : ℕ) (η : ℝ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hsmall : G.HasNoSmallSetEdges η)
    (hleft : 1 - η ≤ G.leftValuationFraction p k)
    (hright : 1 - η ≤ G.rightValuationFraction p k) :
    (G.restrictEdges (G.sharpBothOutsideEdges p k)).toWeightedGraph.edgeMass ≤
      η ^ (9 / 5 : ℝ) * G.toWeightedGraph.edgeMass := by
  let L := G.leftOutsideValuationFiber p k
  let R := G.rightOutsideValuationFiber p k
  have hGleft := G.leftMass_pos_of_edgeMass_pos hedge
  have hGright := G.rightMass_pos_of_edgeMass_pos hedge
  have hleftBound : (G.induced L R).toWeightedGraph.leftMass ≤
      η * G.toWeightedGraph.leftMass := by
    have hscaled := (le_div_iff₀ hGleft).mp hleft
    have houtside : (G.induced L R).toWeightedGraph.leftMass =
        G.toWeightedGraph.leftMass - G.leftValuationMass p k := by
      change (∑ v ∈ G.toWeightedGraph.left ∩ L,
        G.toWeightedGraph.weight v) = _
      have houtside' := G.induced_leftOutsideValuationFiber_leftMass p k
      change (∑ v ∈ G.toWeightedGraph.left ∩ G.leftOutsideValuationFiber p k,
        G.toWeightedGraph.weight v) = _ at houtside'
      simpa only [L] using houtside'
    rw [houtside]
    linarith only [hscaled]
  have hrightBound : (G.induced L R).toWeightedGraph.rightMass ≤
      η * G.toWeightedGraph.rightMass := by
    have hscaled := (le_div_iff₀ hGright).mp hright
    have houtside : (G.induced L R).toWeightedGraph.rightMass =
        G.toWeightedGraph.rightMass - G.rightValuationMass p k := by
      change (∑ w ∈ G.toWeightedGraph.right ∩ R,
        G.toWeightedGraph.weight w) = _
      have houtside' := G.induced_rightOutsideValuationFiber_rightMass p k
      change (∑ w ∈ G.toWeightedGraph.right ∩ G.rightOutsideValuationFiber p k,
        G.toWeightedGraph.weight w) = _ at houtside'
      simpa only [R] using houtside'
    rw [houtside]
    linarith only [hscaled]
  rw [G.sharpBothOutsideEdges_edgeMass p k]
  exact hsmall L R (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    hleftBound hrightBound

lemma sharpPlusCandidateTransition (G : GraphData) (p k : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (_hpHuge : 10 ^ 2000 < p)
    (hk : 1 ≤ k) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hthreshold :
      (1 - G.leftValuationFraction p (k - 1)) ^ (9 / 10 : ℝ) *
        (1 - G.rightValuationFraction p (k - 1)) ^ (9 / 10 : ℝ) *
        (1 - 1 / (p : ℝ)) ^ (1 / 5 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) <
      (G.restrictEdges (G.sharpPlusEdges p k)).toWeightedGraph.edgeMass /
        G.toWeightedGraph.edgeMass) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  let R := G.restrictEdges (G.sharpPlusEdges p k)
  let V := G.sharpPlusLeftVertices p k
  let W := G.sharpPlusRightVertices p k
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let S := G.sharpPlusSpec p k hp hleftNonzero hrightNonzero
  let H := R.induced V W
  let A := R.adjoinPrime p hp hpnew k k V W S
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hy : 0 < 1 - 1 / (p : ℝ) := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).2 hpReal)
  have hpRpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpReal (by norm_num)
  have hz : 0 < 1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).2 hpRpow)
  have hleftDefect : 0 ≤ 1 - G.leftValuationFraction p (k - 1) :=
    sub_nonneg.mpr (G.leftValuationFraction_le_one p (k - 1) hedge)
  have hrightDefect : 0 ≤ 1 - G.rightValuationFraction p (k - 1) :=
    sub_nonneg.mpr (G.rightValuationFraction_le_one p (k - 1) hedge)
  have hthreshold0 : 0 ≤
      (1 - G.leftValuationFraction p (k - 1)) ^ (9 / 10 : ℝ) *
        (1 - G.rightValuationFraction p (k - 1)) ^ (9 / 10 : ℝ) *
        (1 - 1 / (p : ℝ)) ^ (1 / 5 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hleftDefect _)
          (Real.rpow_nonneg hrightDefect _))
        (Real.rpow_nonneg hy.le _)) hz.le
  have hRedgeRatio : 0 < R.toWeightedGraph.edgeMass /
      G.toWeightedGraph.edgeMass := lt_of_le_of_lt hthreshold0 hthreshold
  have hRedge : 0 < R.toWeightedGraph.edgeMass := by
    rcases div_pos_iff.mp hRedgeRatio with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge hedge.le hneg.2)
  have hHedge : 0 < H.toWeightedGraph.edgeMass := by
    simpa [H, R, V, W, G.sharpPlus_induced_edgeMass p k] using hRedge
  have hleftRatio : 0 < H.toWeightedGraph.leftMass /
      G.toWeightedGraph.leftMass :=
    div_pos (H.leftMass_pos_of_edgeMass_pos hHedge)
      (G.leftMass_pos_of_edgeMass_pos hedge)
  have hrightRatio : 0 < H.toWeightedGraph.rightMass /
      G.toWeightedGraph.rightMass :=
    div_pos (H.rightMass_pos_of_edgeMass_pos hHedge)
      (G.rightMass_pos_of_edgeMass_pos hedge)
  have hnumeric := sharpPlusCandidate_numeric_gain
    (G.leftValuationFraction p (k - 1))
    (G.rightValuationFraction p (k - 1))
    (H.toWeightedGraph.leftMass / G.toWeightedGraph.leftMass)
    (H.toWeightedGraph.rightMass / G.toWeightedGraph.rightMass)
    (1 - 1 / (p : ℝ)) (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ))
    (H.toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass)
    (G.leftValuationFraction_le_one p (k - 1) hedge)
    (G.rightValuationFraction_le_one p (k - 1) hedge)
    hleftRatio hrightRatio
    (by simpa [H, R, V, W] using G.sharpPlus_leftRatio_le p k hk hedge)
    (by simpa [H, R, V, W] using G.sharpPlus_rightRatio_le p k hk hedge)
    hy hz (by simpa [H, R, V, W, G.sharpPlus_induced_edgeMass p k] using hthreshold)
  have hratio : 1 < A.quality / G.quality := by
    rw [G.restrictEdges_adjoinPrime_quality_ratio
      (G.sharpPlusEdges p k) p hp hpnew k k V W S hedge hHedge]
    rw [R.adjoinPrime_primeFactor_eq_same_pos p k hp hpnew V W S hk]
    simpa [A, H, R, V, W, div_eq_mul_inv, mul_assoc] using hnumeric
  have hquality : G.quality ≤ A.quality := by
    have := (lt_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
    nlinarith only [this]
  exact G.sharpLargePrimeTransition_of_adjoinAncestor R p k k hpResidual
    (G.restrictEdges_isGCDSubgraph (G.sharpPlusEdges p k)) rfl V W S hHedge
    (by intro v hv; exact hleftNonzero v hv)
    (by intro w hw; exact hrightNonzero w hw)
    (by simpa [A, hp, hpnew] using hquality)

lemma sharpPlusZeroCandidateTransition (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hthreshold :
      1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) <
        (G.restrictEdges (G.sharpPlusEdges p 0)).toWeightedGraph.edgeMass /
          G.toWeightedGraph.edgeMass) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  let R := G.restrictEdges (G.sharpPlusEdges p 0)
  let V := G.sharpPlusLeftVertices p 0
  let W := G.sharpPlusRightVertices p 0
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let S := G.sharpPlusSpec p 0 hp hleftNonzero hrightNonzero
  let H := R.induced V W
  let A := R.adjoinPrime p hp hpnew 0 0 V W S
  have hpOne : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpRpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpOne (by norm_num)
  have hz : 0 < 1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).2 hpRpow)
  have hRedgeRatio : 0 < R.toWeightedGraph.edgeMass /
      G.toWeightedGraph.edgeMass := hz.trans hthreshold
  have hRedge : 0 < R.toWeightedGraph.edgeMass := by
    rcases div_pos_iff.mp hRedgeRatio with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge hedge.le hneg.2)
  have hHedge : 0 < H.toWeightedGraph.edgeMass := by
    simpa [H, R, V, W, G.sharpPlus_induced_edgeMass p 0] using hRedge
  have hleftRatio : 0 < H.toWeightedGraph.leftMass /
      G.toWeightedGraph.leftMass :=
    div_pos (H.leftMass_pos_of_edgeMass_pos hHedge)
      (G.leftMass_pos_of_edgeMass_pos hedge)
  have hrightRatio : 0 < H.toWeightedGraph.rightMass /
      G.toWeightedGraph.rightMass :=
    div_pos (H.rightMass_pos_of_edgeMass_pos hHedge)
      (G.rightMass_pos_of_edgeMass_pos hedge)
  have hleftRatioLe : H.toWeightedGraph.leftMass /
      G.toWeightedGraph.leftMass ≤ 1 := by
    apply (div_le_one (G.leftMass_pos_of_edgeMass_pos hedge)).2
    calc
      H.toWeightedGraph.leftMass ≤ R.toWeightedGraph.leftMass :=
        R.toWeightedGraph.induced_leftMass_le V W
      _ = G.toWeightedGraph.leftMass := rfl
  have hrightRatioLe : H.toWeightedGraph.rightMass /
      G.toWeightedGraph.rightMass ≤ 1 := by
    apply (div_le_one (G.rightMass_pos_of_edgeMass_pos hedge)).2
    calc
      H.toWeightedGraph.rightMass ≤ R.toWeightedGraph.rightMass :=
        R.toWeightedGraph.induced_rightMass_le V W
      _ = G.toWeightedGraph.rightMass := rfl
  have hnumeric := sharpPlusCandidate_numeric_gain 0 0
    (H.toWeightedGraph.leftMass / G.toWeightedGraph.leftMass)
    (H.toWeightedGraph.rightMass / G.toWeightedGraph.rightMass)
    1 (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ))
    (H.toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass)
    (by norm_num) (by norm_num) hleftRatio hrightRatio
    (by simpa using hleftRatioLe) (by simpa using hrightRatioLe)
    (by norm_num) hz
    (by simpa [H, R, V, W, G.sharpPlus_induced_edgeMass p 0] using hthreshold)
  have hratio : 1 < A.quality / G.quality := by
    rw [G.restrictEdges_adjoinPrime_quality_ratio
      (G.sharpPlusEdges p 0) p hp hpnew 0 0 V W S hedge hHedge]
    rw [R.adjoinPrime_primeFactor_eq_same_zero p hp hpnew V W S]
    simpa [A, H, R, V, W, div_eq_mul_inv, mul_assoc] using hnumeric
  have hquality : G.quality ≤ A.quality := by
    have := (lt_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
    nlinarith only [this]
  exact G.sharpLargePrimeTransition_of_adjoinAncestor R p 0 0 hpResidual
    (G.restrictEdges_isGCDSubgraph (G.sharpPlusEdges p 0)) rfl V W S hHedge
    (by intro v hv; exact hleftNonzero v hv)
    (by intro w hw; exact hrightNonzero w hw)
    (by simpa [A, hp, hpnew] using hquality)

lemma sharpLowerRightCandidateTransition (G : GraphData) (p k : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hk : 1 ≤ k)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hthreshold :
      G.rightValuationFraction p (k - 1) ^ (9 / 10 : ℝ) /
          (p : ℝ) ^ (1 / 10 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) <
      (G.restrictEdges (G.sharpLowerRightEdges p k)).toWeightedGraph.edgeMass /
        G.toWeightedGraph.edgeMass) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero k (k - 1)
  let A := G.adjoinPrime p hp hpnew k (k - 1) (G.leftValuationFiber p k)
    (G.rightValuationFiber p (k - 1)) S
  let edgeRatio := G.valuationFiberEdgeMass p k (k - 1) /
    G.toWeightedGraph.edgeMass
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpOne : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpRpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpOne (by norm_num)
  have hz : 0 < 1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).2 hpRpow)
  have hthreshold0 : 0 ≤
      G.rightValuationFraction p (k - 1) ^ (9 / 10 : ℝ) /
          (p : ℝ) ^ (1 / 10 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) := by
    exact mul_nonneg
      (div_nonneg
        (Real.rpow_nonneg (G.rightValuationFraction_nonneg p (k - 1)) _)
        (Real.rpow_nonneg hpReal.le _)) hz.le
  have hedgeRatio : 0 < edgeRatio := by
    rw [G.sharpLowerRightEdges_edgeMass p k hk] at hthreshold
    exact lt_of_le_of_lt hthreshold0 hthreshold
  have hfiber : 0 < G.valuationFiberEdgeMass p k (k - 1) := by
    rcases div_pos_iff.mp hedgeRatio with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge hedge.le hneg.2)
  have hHedge : 0 < (G.induced (G.leftValuationFiber p k)
      (G.rightValuationFiber p (k - 1))).toWeightedGraph.edgeMass := by
    simpa only [valuationFiberEdgeMass] using hfiber
  have hleftMass : 0 < G.leftValuationMass p k := by
    rw [← G.induced_leftMass_leftValuationFiber p k (k - 1)]
    exact (G.induced (G.leftValuationFiber p k)
      (G.rightValuationFiber p (k - 1))).leftMass_pos_of_edgeMass_pos hHedge
  have hrightMass : 0 < G.rightValuationMass p (k - 1) := by
    rw [← G.induced_rightMass_rightValuationFiber p k (k - 1)]
    exact (G.induced (G.leftValuationFiber p k)
      (G.rightValuationFiber p (k - 1))).rightMass_pos_of_edgeMass_pos hHedge
  have hcommon : 0 < G.leftValuationFraction p k :=
    div_pos hleftMass (G.leftMass_pos_of_edgeMass_pos hedge)
  have hlower : 0 < G.rightValuationFraction p (k - 1) :=
    div_pos hrightMass (G.rightMass_pos_of_edgeMass_pos hedge)
  have hnumeric := sharpLowerCandidate_numeric_gain p
    (G.leftValuationFraction p k) (G.rightValuationFraction p (k - 1))
    (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) edgeRatio hpReal hcommon
    (G.leftValuationFraction_le_one p k hedge) hlower hz
    (by
      rw [G.sharpLowerRightEdges_edgeMass p k hk] at hthreshold
      exact hthreshold)
  have hdistance : valuationDistance k (k - 1) = 1 := by
    simp only [valuationDistance]
    omega
  have hratio : 1 < A.quality / G.quality := by
    rw [G.adjoinPrime_quality_ratio p hp hpnew k (k - 1) _ _ S hedge hHedge]
    rw [G.adjoinPrimeGain_valuationFiber p hp hpnew k (k - 1) S hedge
      hleftMass hrightMass]
    rw [G.adjoinPrime_primeFactor_eq_of_ne p hp hpnew k (k - 1) _ _ S
      (by omega), hdistance, pow_one]
    simpa [A, edgeRatio] using hnumeric
  have hquality : G.quality ≤ A.quality := by
    have := (lt_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
    nlinarith only [this]
  exact G.sharpLargePrimeTransition_of_adjoinAncestor G p k (k - 1) hpResidual
    G.isGCDSubgraph_refl rfl _ _ S hHedge hleftNonzero hrightNonzero
    (by simpa [A, hp, hpnew] using hquality)

lemma sharpLowerLeftCandidateTransition (G : GraphData) (p k : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hk : 1 ≤ k)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hthreshold :
      G.leftValuationFraction p (k - 1) ^ (9 / 10 : ℝ) /
          (p : ℝ) ^ (1 / 10 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) <
      (G.restrictEdges (G.sharpLowerLeftEdges p k)).toWeightedGraph.edgeMass /
        G.toWeightedGraph.edgeMass) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  let hp := G.residualPrimes_prime hpResidual
  let hpnew := G.residualPrimes_fresh hpResidual
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero (k - 1) k
  let A := G.adjoinPrime p hp hpnew (k - 1) k
    (G.leftValuationFiber p (k - 1)) (G.rightValuationFiber p k) S
  let edgeRatio := G.valuationFiberEdgeMass p (k - 1) k /
    G.toWeightedGraph.edgeMass
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpOne : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpRpow : 1 < (p : ℝ) ^ (31 / 30 : ℝ) :=
    Real.one_lt_rpow hpOne (by norm_num)
  have hz : 0 < 1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ) := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).2 hpRpow)
  have hthreshold0 : 0 ≤
      G.leftValuationFraction p (k - 1) ^ (9 / 10 : ℝ) /
          (p : ℝ) ^ (1 / 10 : ℝ) *
        (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) := by
    exact mul_nonneg
      (div_nonneg
        (Real.rpow_nonneg (G.leftValuationFraction_nonneg p (k - 1)) _)
        (Real.rpow_nonneg hpReal.le _)) hz.le
  have hedgeRatio : 0 < edgeRatio := by
    rw [G.sharpLowerLeftEdges_edgeMass p k hk] at hthreshold
    exact lt_of_le_of_lt hthreshold0 hthreshold
  have hfiber : 0 < G.valuationFiberEdgeMass p (k - 1) k := by
    rcases div_pos_iff.mp hedgeRatio with hpos | hneg
    · exact hpos.1
    · exact False.elim (not_lt_of_ge hedge.le hneg.2)
  have hHedge : 0 < (G.induced (G.leftValuationFiber p (k - 1))
      (G.rightValuationFiber p k)).toWeightedGraph.edgeMass := by
    simpa only [valuationFiberEdgeMass] using hfiber
  have hleftMass : 0 < G.leftValuationMass p (k - 1) := by
    rw [← G.induced_leftMass_leftValuationFiber p (k - 1) k]
    exact (G.induced (G.leftValuationFiber p (k - 1))
      (G.rightValuationFiber p k)).leftMass_pos_of_edgeMass_pos hHedge
  have hrightMass : 0 < G.rightValuationMass p k := by
    rw [← G.induced_rightMass_rightValuationFiber p (k - 1) k]
    exact (G.induced (G.leftValuationFiber p (k - 1))
      (G.rightValuationFiber p k)).rightMass_pos_of_edgeMass_pos hHedge
  have hcommon : 0 < G.rightValuationFraction p k :=
    div_pos hrightMass (G.rightMass_pos_of_edgeMass_pos hedge)
  have hlower : 0 < G.leftValuationFraction p (k - 1) :=
    div_pos hleftMass (G.leftMass_pos_of_edgeMass_pos hedge)
  have hnumeric := sharpLowerCandidate_numeric_gain p
    (G.rightValuationFraction p k) (G.leftValuationFraction p (k - 1))
    (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) edgeRatio hpReal hcommon
    (G.rightValuationFraction_le_one p k hedge) hlower hz
    (by
      rw [G.sharpLowerLeftEdges_edgeMass p k hk] at hthreshold
      exact hthreshold)
  have hdistance : valuationDistance (k - 1) k = 1 := by
    simp only [valuationDistance]
    omega
  have hratio : 1 < A.quality / G.quality := by
    rw [G.adjoinPrime_quality_ratio p hp hpnew (k - 1) k _ _ S hedge hHedge]
    rw [G.adjoinPrimeGain_valuationFiber p hp hpnew (k - 1) k S hedge
      hleftMass hrightMass]
    rw [G.adjoinPrime_primeFactor_eq_of_ne p hp hpnew (k - 1) k _ _ S
      (by omega), hdistance, pow_one]
    simpa [A, edgeRatio, mul_comm] using hnumeric
  have hquality : G.quality ≤ A.quality := by
    have := (lt_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
    nlinarith only [this]
  exact G.sharpLargePrimeTransition_of_adjoinAncestor G p (k - 1) k hpResidual
    G.isGCDSubgraph_refl rfl _ _ S hHedge hleftNonzero hrightNonzero
    (by simpa [A, hp, hpnew] using hquality)

theorem sharpLargePrimeTransition_of_noSmallSet (G : GraphData) (p : ℕ)
    (hpSharp : p ∈ G.sharpResidualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hsmall : G.HasNoSmallSetEdges ((10 ^ 40 : ℝ) / p)) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  have hpResidual := (mem_sharpResidualPrimes.mp hpSharp).1
  obtain ⟨k, hleftCommon, hrightCommon⟩ :=
    (mem_sharpResidualPrimes.mp hpSharp).2
  have hp := G.residualPrimes_prime hpResidual
  have hpLarge : (10 ^ 40 : ℕ) < p :=
    lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hpHuge
  have hpLargeReal : (10 ^ 40 : ℝ) < p := by exact_mod_cast hpLarge
  have hpRealPos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hηPos : 0 < (10 ^ 40 : ℝ) / p := div_pos (by positivity) hpRealPos
  have hηLtOne : (10 ^ 40 : ℝ) / p < 1 :=
    (div_lt_one hpRealPos).2 hpLargeReal
  have hcommonPos : 0 < 1 - (10 ^ 40 : ℝ) / p := sub_pos.mpr hηLtOne
  have hkLeft : k ∈ G.leftPositiveValuationLevels p := by
    by_contra hk
    rw [G.leftValuationFraction_eq_zero_of_not_mem_positive p k hk] at hleftCommon
    linarith
  have hkRight : k ∈ G.rightPositiveValuationLevels p := by
    by_contra hk
    rw [G.rightValuationFraction_eq_zero_of_not_mem_positive p k hk] at hrightCommon
    linarith
  rcases G.largePrime_farRightFibers_profitable_or_small p k hpResidual hpHuge
      hkLeft hrightCommon hedge hleftNonzero hrightNonzero with
    hprofitable | hfarRight
  · exact G.profitableResidualPrimeSharpTransition p hpResidual hprofitable hedge
      hleftNonzero hrightNonzero
  rcases G.largePrime_farLeftFibers_profitable_or_small p k hpResidual hpHuge
      hkRight hleftCommon hedge hleftNonzero hrightNonzero with
    hprofitable | hfarLeft
  · exact G.profitableResidualPrimeSharpTransition p hpResidual hprofitable hedge
      hleftNonzero hrightNonzero
  let edgeMass := G.toWeightedGraph.edgeMass
  let scale := (p : ℝ) ^ (31 / 30 : ℝ)
  let plusMass :=
    (G.restrictEdges (G.sharpPlusEdges p k)).toWeightedGraph.edgeMass
  let lowerRightMass :=
    (G.restrictEdges (G.sharpLowerRightEdges p k)).toWeightedGraph.edgeMass
  let lowerLeftMass :=
    (G.restrictEdges (G.sharpLowerLeftEdges p k)).toWeightedGraph.edgeMass
  let outsideMass :=
    (G.restrictEdges (G.sharpBothOutsideEdges p k)).toWeightedGraph.edgeMass
  let farRightMass :=
    (G.restrictEdges (G.sharpFarRightEdges p k)).toWeightedGraph.edgeMass
  let farLeftMass :=
    (G.restrictEdges (G.sharpFarLeftEdges p k)).toWeightedGraph.edgeMass
  have houtside : outsideMass ≤ edgeMass / (4 * scale) := by
    calc
      outsideMass ≤ ((10 ^ 40 : ℝ) / p) ^ (9 / 5 : ℝ) * edgeMass := by
        simpa [outsideMass, edgeMass] using
          G.sharpBothOutsideEdges_le p k ((10 ^ 40 : ℝ) / p) hedge hsmall
            hleftCommon hrightCommon
      _ ≤ (1 / (4 * scale)) * edgeMass :=
        mul_le_mul_of_nonneg_right (largePrime_smallSetPower_le p hpHuge)
          G.toWeightedGraph.edgeMass_nonneg
      _ = edgeMass / (4 * scale) := by ring
  have hfarRightMass : farRightMass ≤ edgeMass / (4 * scale) := by
    simpa [farRightMass, edgeMass, scale, G.sharpFarRightEdges_edgeMass p k]
      using hfarRight
  have hfarLeftMass : farLeftMass ≤ edgeMass / (4 * scale) := by
    simpa [farLeftMass, edgeMass, scale, G.sharpFarLeftEdges_edgeMass p k]
      using hfarLeft
  have hcover : edgeMass ≤ plusMass + lowerRightMass + lowerLeftMass +
      outsideMass + farRightMass + farLeftMass := by
    simpa [edgeMass, plusMass, lowerRightMass, lowerLeftMass, outsideMass,
      farRightMass, farLeftMass] using G.sharpEdgeMass_cover p k
  have hcoreMass :
      (1 - 3 / (4 * scale)) * edgeMass ≤
        plusMass + lowerRightMass + lowerLeftMass := by
    have hnuisance : outsideMass + farRightMass + farLeftMass ≤
        3 * (edgeMass / (4 * scale)) := by
      linarith
    calc
      (1 - 3 / (4 * scale)) * edgeMass =
          edgeMass - 3 * (edgeMass / (4 * scale)) := by ring
      _ ≤ edgeMass - (outsideMass + farRightMass + farLeftMass) :=
        sub_le_sub_left hnuisance edgeMass
      _ ≤ plusMass + lowerRightMass + lowerLeftMass := by linarith
  have hcoreRatio :
      1 - 3 / (4 * scale) ≤
        plusMass / edgeMass + lowerRightMass / edgeMass +
          lowerLeftMass / edgeMass := by
    rw [← add_div, ← add_div]
    exact (le_div_iff₀ (by simpa [edgeMass] using hedge)).2 hcoreMass
  rcases k.eq_zero_or_pos with rfl | hk
  · have hplusRatio :
        1 - 3 / (4 * scale) ≤ plusMass / edgeMass := by
      have hlowerRight : lowerRightMass = 0 := by
        simp [lowerRightMass, sharpLowerRightEdges, GraphData.restrictEdges,
          WeightedGraph.edgeMass]
      have hlowerLeft : lowerLeftMass = 0 := by
        simp [lowerLeftMass, sharpLowerLeftEdges, GraphData.restrictEdges,
          WeightedGraph.edgeMass]
      simpa [hlowerRight, hlowerLeft] using hcoreRatio
    have hthreshold : 1 - 1 / scale < plusMass / edgeMass := by
      have hscalePos : 0 < scale := by positivity
      have : 3 / (4 * scale) < 1 / scale := by
        rw [div_lt_div_iff₀ (by positivity) hscalePos]
        nlinarith
      linarith
    apply G.sharpPlusZeroCandidateTransition p hpResidual hedge hleftNonzero
      hrightNonzero
    simpa [plusMass, edgeMass, scale] using hthreshold
  · have hkOne : 1 ≤ k := hk
    have hkm : k - 1 ≠ k := by omega
    have hleftPair := G.leftValuationFraction_add_le_one p (k - 1) k hedge hkm
    have hrightPair := G.rightValuationFraction_add_le_one p (k - 1) k hedge hkm
    have hleftLower : G.leftValuationFraction p (k - 1) ≤
        (10 ^ 40 : ℝ) / p := by
      linarith
    have hrightLower : G.rightValuationFraction p (k - 1) ≤
        (10 ^ 40 : ℝ) / p := by
      linarith
    have hcandidates := sharpThreeCandidate_threshold p
      (G.leftValuationFraction p (k - 1))
      (G.rightValuationFraction p (k - 1))
      (plusMass / edgeMass) (lowerRightMass / edgeMass)
      (lowerLeftMass / edgeMass) hpHuge
      (G.leftValuationFraction_nonneg p (k - 1))
      (G.rightValuationFraction_nonneg p (k - 1))
      hleftLower hrightLower (by simpa [scale] using hcoreRatio)
    rcases hcandidates with hplus | hright | hleft
    · apply G.sharpPlusCandidateTransition p k hpResidual hpHuge hkOne hedge
        hleftNonzero hrightNonzero
      simpa [plusMass, edgeMass] using hplus
    · apply G.sharpLowerRightCandidateTransition p k hpResidual hkOne hedge
        hleftNonzero hrightNonzero
      simpa [lowerRightMass, edgeMass] using hright
    · apply G.sharpLowerLeftCandidateTransition p k hpResidual hkOne hedge
        hleftNonzero hrightNonzero
      simpa [lowerLeftMass, edgeMass] using hleft

lemma farValuationFibers_insertion_or_small (G : GraphData) (p k : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hcommonRight : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    SmallLossPrimeInsertion G p hp hpnew ∨
      ∑ l ∈ G.rightPositiveValuationLevels p |>.filter
          (fun l => 6645 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p k l ≤ G.toWeightedGraph.edgeMass / 3 := by
  let far := G.rightPositiveValuationLevels p |>.filter
    (fun l => 6645 ≤ valuationDistance k l)
  let t := (p : ℝ) ^ (31 / 30 : ℝ)
  by_cases hlarge : ∃ l ∈ far,
      1 / (300 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) * t) <
        G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass
  · obtain ⟨l, hlFar, hlLarge⟩ := hlarge
    left
    exact G.farValuationFiber_smallPrimeInsertion p k l hp hpnew hkLeft
      (Finset.mem_filter.mp hlFar).1 (Finset.mem_filter.mp hlFar).2 hcommonRight
      (by simpa [t] using hlLarge) hedge hleftNonzero hrightNonzero
  · right
    push Not at hlarge
    have hpReal : (2 : ℝ) ≤ p := by
      exact_mod_cast hp.two_le
    have htOne : (1 : ℝ) ≤ t := by
      dsimp [t]
      exact Real.one_le_rpow (le_trans (by norm_num) hpReal) (by norm_num)
    have hkernel :
        ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤ 100 := by
      calc
        ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) ≤
            ∑ l ∈ (G.rightPositiveValuationLevels p).filter (fun l => l ≠ k),
              1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            have hl' := Finset.mem_filter.mp hl
            apply Finset.mem_filter.mpr
            refine ⟨hl'.1, ?_⟩
            intro heq
            subst l
            simp [valuationDistance] at hl'
          · intro l _ _
            positivity
        _ ≤ 100 := sum_valuationKernel_ne_le _ _
    have hnormalized :
        (∑ l ∈ far, G.valuationFiberEdgeMass p k l) /
            G.toWeightedGraph.edgeMass ≤ 1 / 3 := by
      calc
        (∑ l ∈ far, G.valuationFiberEdgeMass p k l) /
              G.toWeightedGraph.edgeMass =
            ∑ l ∈ far,
              G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass := by
          rw [Finset.sum_div]
        _ ≤ ∑ l ∈ far,
            (1 / (300 * t)) *
              (1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) := by
          apply Finset.sum_le_sum
          intro l hl
          have hterm := hlarge l hl
          calc
            G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass ≤
                1 / (300 * (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) * t) :=
              hterm
            _ = (1 / (300 * t)) *
                (1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20)) := by ring
        _ = (1 / (300 * t)) *
            ∑ l ∈ far, 1 / (2 : ℝ) ^ ((valuationDistance k l : ℝ) / 20) := by
          rw [Finset.mul_sum]
        _ ≤ (1 / (300 * t)) * 100 :=
          mul_le_mul_of_nonneg_left hkernel (by positivity)
        _ = 1 / (3 * t) := by ring
        _ ≤ 1 / 3 := by
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by nlinarith only [htOne])
    have hsum := (div_le_iff₀ hedge).mp hnormalized
    change ∑ l ∈ far, G.valuationFiberEdgeMass p k l ≤ G.toWeightedGraph.edgeMass / 3
    simpa [div_eq_mul_inv, mul_comm] using hsum

lemma farValuationFibers_transition_or_small (G : GraphData) (p k : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hcommonRight : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    (∃ next : GraphData, SmallPrimeTransition G next p) ∨
      ∑ l ∈ G.rightPositiveValuationLevels p |>.filter
          (fun l => 6645 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p k l ≤ G.toWeightedGraph.edgeMass / 3 := by
  rcases G.farValuationFibers_insertion_or_small p k
      (G.residualPrimes_prime hpResidual) (G.residualPrimes_fresh hpResidual)
      hkLeft hcommonRight hedge hleftNonzero hrightNonzero with hinsertion | hsmall
  · left
    exact G.smallLossPrimeTransition p hpResidual hinsertion hedge
      hleftNonzero hrightNonzero
  · exact Or.inr hsmall

lemma exists_nearValuationFiber_edgeMass (G : GraphData) (p k : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hhigh : ∀ v ∈ G.toWeightedGraph.left,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.rightMass ≤
        G.toWeightedGraph.leftDegreeMass v)
    (hleftCommon : (9 / 10 : ℝ) ≤ G.leftValuationFraction p k)
    (hfar :
      ∑ l ∈ G.rightPositiveValuationLevels p |>.filter
          (fun l => 6645 ≤ valuationDistance k l),
          G.valuationFiberEdgeMass p k l ≤ G.toWeightedGraph.edgeMass / 3) :
    ∃ l ∈ G.rightPositiveValuationLevels p,
      valuationDistance k l < 6645 ∧
      G.toWeightedGraph.edgeMass / 32000 ≤ G.valuationFiberEdgeMass p k l := by
  let far := G.rightPositiveValuationLevels p |>.filter
    (fun l => 6645 ≤ valuationDistance k l)
  let near := G.rightPositiveValuationLevels p |>.filter
    (fun l => ¬ 6645 ≤ valuationDistance k l)
  have hmassProduct : 0 <
      G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hleftMass := G.leftMass_pos_of_edgeMass_pos hedge
  have hdensityMass : G.toWeightedGraph.density * G.toWeightedGraph.leftMass *
      G.toWeightedGraph.rightMass = G.toWeightedGraph.edgeMass :=
    G.toWeightedGraph.density_mul_masses hmassProduct.ne'
  have hleftFiberMass : (9 / 10 : ℝ) * G.toWeightedGraph.leftMass ≤
      G.leftValuationMass p k := by
    exact (le_div_iff₀ hleftMass).mp (by
      simpa [leftValuationFraction] using hleftCommon)
  have hleftFiberSubset : G.leftValuationFiber p k ⊆ G.toWeightedGraph.left := by
    intro v hv
    exact (Finset.mem_filter.mp hv).1
  have hleftEdges : (81 / 100 : ℝ) * G.toWeightedGraph.edgeMass ≤
      (G.induced (G.leftValuationFiber p k)
        G.toWeightedGraph.right).toWeightedGraph.edgeMass := by
    change (81 / 100 : ℝ) * G.toWeightedGraph.edgeMass ≤
      (G.toWeightedGraph.induced (G.leftValuationFiber p k)
        G.toWeightedGraph.right).edgeMass
    rw [G.toWeightedGraph.induced_left_edgeMass_eq,
      Finset.inter_eq_right.mpr hleftFiberSubset]
    calc
      (81 / 100 : ℝ) * G.toWeightedGraph.edgeMass =
          (9 / 10 : ℝ) * G.toWeightedGraph.density *
            G.toWeightedGraph.rightMass *
              ((9 / 10 : ℝ) * G.toWeightedGraph.leftMass) := by
        rw [← hdensityMass]
        ring
      _ ≤ (9 / 10 : ℝ) * G.toWeightedGraph.density *
          G.toWeightedGraph.rightMass * G.leftValuationMass p k :=
        mul_le_mul_of_nonneg_left hleftFiberMass
          (mul_nonneg (mul_nonneg (by norm_num) G.toWeightedGraph.density_nonneg)
            G.toWeightedGraph.rightMass_nonneg)
      _ = ∑ v ∈ G.leftValuationFiber p k,
          G.toWeightedGraph.weight v *
            ((9 / 10 : ℝ) * G.toWeightedGraph.density *
              G.toWeightedGraph.rightMass) := by
        rw [leftValuationMass, ← Finset.sum_mul]
        ring
      _ ≤ ∑ v ∈ G.leftValuationFiber p k,
          G.toWeightedGraph.weight v * G.toWeightedGraph.leftDegreeMass v := by
        apply Finset.sum_le_sum
        intro v hv
        exact mul_le_mul_of_nonneg_left (hhigh v (hleftFiberSubset hv))
          (G.toWeightedGraph.weight_nonneg v)
  have hpartition :
      (∑ l ∈ far, G.valuationFiberEdgeMass p k l) +
        ∑ l ∈ near, G.valuationFiberEdgeMass p k l =
          (G.induced (G.leftValuationFiber p k)
            G.toWeightedGraph.right).toWeightedGraph.edgeMass := by
    calc
      _ = ∑ l ∈ G.rightPositiveValuationLevels p,
          G.valuationFiberEdgeMass p k l := by
        simpa [far, near] using Finset.sum_filter_add_sum_filter_not
          (G.rightPositiveValuationLevels p)
          (fun l => 6645 ≤ valuationDistance k l)
          (fun l => G.valuationFiberEdgeMass p k l)
      _ = _ := G.sum_rightPositive_valuationFiberEdgeMass p k
  have hnearMass : (47 / 100 : ℝ) * G.toWeightedGraph.edgeMass ≤
      ∑ l ∈ near, G.valuationFiberEdgeMass p k l := by
    have hfar' : ∑ l ∈ far, G.valuationFiberEdgeMass p k l ≤
        G.toWeightedGraph.edgeMass / 3 := by simpa [far] using hfar
    norm_num [div_eq_mul_inv] at hfar' ⊢
    linarith only [hleftEdges, hpartition, hfar', hedge]
  have hnearSubset : near ⊆ Finset.Icc (k - 6644) (k + 6644) := by
    intro l hl
    have hdistance := not_le.mp (Finset.mem_filter.mp hl).2
    apply Finset.mem_Icc.mpr
    simp only [valuationDistance] at hdistance
    omega
  have hnearCardNat : near.card ≤ 13289 := by
    calc
      near.card ≤ (Finset.Icc (k - 6644) (k + 6644)).card :=
        Finset.card_le_card hnearSubset
      _ = k + 6644 + 1 - (k - 6644) := Nat.card_Icc _ _
      _ ≤ 13289 := by omega
  have hnearCard : (near.card : ℝ) ≤ 13289 := by exact_mod_cast hnearCardNat
  have hnearNonempty : near.Nonempty := by
    by_contra hempty
    have hzero : near = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [hzero] at hnearMass
    simp at hnearMass
    nlinarith only [hedge, hnearMass]
  have hconstantSum :
      ∑ _l ∈ near, G.toWeightedGraph.edgeMass / 32000 ≤
        ∑ l ∈ near, G.valuationFiberEdgeMass p k l := by
    calc
      ∑ _l ∈ near, G.toWeightedGraph.edgeMass / 32000 =
          (near.card : ℝ) * (G.toWeightedGraph.edgeMass / 32000) := by
        simp [nsmul_eq_mul]
      _ ≤ (47 / 100 : ℝ) * G.toWeightedGraph.edgeMass := by
        have hmul := mul_le_mul_of_nonneg_right hnearCard hedge.le
        calc
          (near.card : ℝ) * (G.toWeightedGraph.edgeMass / 32000) =
              ((near.card : ℝ) * G.toWeightedGraph.edgeMass) * (1 / 32000) := by ring
          _ ≤ (13289 * G.toWeightedGraph.edgeMass) * (1 / 32000) :=
            mul_le_mul_of_nonneg_right hmul (by norm_num)
          _ ≤ (47 / 100 : ℝ) * G.toWeightedGraph.edgeMass := by
            nlinarith only [hedge]
      _ ≤ ∑ l ∈ near, G.valuationFiberEdgeMass p k l := hnearMass
  obtain ⟨l, hlNear, hlMass⟩ := Finset.exists_le_of_sum_le hnearNonempty hconstantSum
  have hl' := Finset.mem_filter.mp hlNear
  exact ⟨l, hl'.1, not_le.mp hl'.2, hlMass⟩

lemma nearValuationFiber_boundedLossInsertion (G : GraphData) (p k l : ℕ)
    (hp : p.Prime) (hpnew : p ∉ G.primes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hlRight : l ∈ G.rightPositiveValuationLevels p)
    (hedgeBound : G.toWeightedGraph.edgeMass / 32000 ≤
      G.valuationFiberEdgeMass p k l)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    BoundedLossPrimeInsertion G p hp hpnew := by
  let S := G.valuationFiberSpec p hp hleftNonzero hrightNonzero k l
  let A := G.adjoinPrime p hp hpnew k l (G.leftValuationFiber p k)
    (G.rightValuationFiber p l) S
  let edgeRatio := G.valuationFiberEdgeMass p k l / G.toWeightedGraph.edgeMass
  let massProduct := G.leftValuationFraction p k * G.rightValuationFraction p l
  have hfiber : 0 < G.valuationFiberEdgeMass p k l :=
    (div_pos hedge (by norm_num)).trans_le hedgeBound
  have hα := G.leftValuationFraction_pos_of_mem p k hedge hkLeft
  have hβ := G.rightValuationFraction_pos_of_mem p l hedge hlRight
  have hmassProduct : 0 < massProduct := mul_pos hα hβ
  have hmassProductOne : massProduct ≤ 1 := by
    dsimp [massProduct]
    calc
      G.leftValuationFraction p k * G.rightValuationFraction p l ≤ 1 * 1 :=
        mul_le_mul (G.leftValuationFraction_le_one p k hedge)
          (G.rightValuationFraction_le_one p l hedge)
          (G.rightValuationFraction_nonneg p l) (by norm_num)
      _ = 1 := one_mul _
  have hedgeRatio : (1 / 32000 : ℝ) ≤ edgeRatio := by
    dsimp [edgeRatio]
    apply (le_div_iff₀ hedge).2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hedgeBound
  have hedgeRatioPos : 0 < edgeRatio := lt_of_lt_of_le (by norm_num) hedgeRatio
  have hqualityEq : A.quality / G.quality =
      edgeRatio ^ 10 / massProduct ^ 9 * A.primeFactor p := by
    rw [G.adjoinPrime_quality_ratio p hp hpnew k l _ _ S hedge hfiber]
    rw [G.adjoinPrimeGain_valuationFiber p hp hpnew k l S hedge
      (Finset.mem_filter.mp hkLeft).2 (Finset.mem_filter.mp hlRight).2]
  have hprimeFactor : (1 : ℝ) ≤ A.primeFactor p :=
    (A.primeFactor_one_lt hp).le
  have hdivQuality : edgeRatio ^ 10 ≤ edgeRatio ^ 10 / massProduct ^ 9 := by
    apply (le_div_iff₀ (pow_pos hmassProduct 9)).2
    have hmassPow : massProduct ^ 9 ≤ 1 :=
      pow_le_one₀ hmassProduct.le hmassProductOne
    nlinarith only [hmassPow, pow_nonneg hedgeRatioPos.le 10]
  have hqualityLower : edgeRatio ^ 10 ≤ A.quality / G.quality := by
    rw [hqualityEq]
    exact hdivQuality.trans
      (le_mul_of_one_le_right (by positivity) hprimeFactor)
  have hqualityRatio : (1 / 10 ^ 50 : ℝ) ≤ A.quality / G.quality := by
    calc
      (1 / 10 ^ 50 : ℝ) ≤ (1 / 32000 : ℝ) ^ 10 := by norm_num
      _ ≤ edgeRatio ^ 10 := pow_le_pow_left₀ (by norm_num) hedgeRatio 10
      _ ≤ A.quality / G.quality := hqualityLower
  have hdensityEq : A.toWeightedGraph.density / G.toWeightedGraph.density =
      edgeRatio / massProduct := by
    simpa [A, adjoinPrime, edgeRatio, massProduct] using
      G.valuationFiber_density_ratio p k l hedge
        (Finset.mem_filter.mp hkLeft).2 (Finset.mem_filter.mp hlRight).2
  have hdensityLower : edgeRatio ≤
      A.toWeightedGraph.density / G.toWeightedGraph.density := by
    rw [hdensityEq]
    apply (le_div_iff₀ hmassProduct).2
    nlinarith only [hmassProductOne, hedgeRatioPos]
  have hdensityQualityLower : edgeRatio ^ 11 ≤
      (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    calc
      edgeRatio ^ 11 = edgeRatio * edgeRatio ^ 10 := by ring
      _ ≤ (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) :=
        mul_le_mul hdensityLower hqualityLower (pow_nonneg hedgeRatioPos.le 10)
          (div_nonneg A.toWeightedGraph.density_nonneg
            G.toWeightedGraph.density_nonneg)
  have hdensityQualityRatio : (1 / 10 ^ 50 : ℝ) ≤
      (A.toWeightedGraph.density / G.toWeightedGraph.density) *
        (A.quality / G.quality) := by
    calc
      (1 / 10 ^ 50 : ℝ) ≤ (1 / 32000 : ℝ) ^ 11 := by norm_num
      _ ≤ edgeRatio ^ 11 := pow_le_pow_left₀ (by norm_num) hedgeRatio 11
      _ ≤ _ := hdensityQualityLower
  exact ⟨k, l, S, hfiber, by simpa [A] using hqualityRatio,
    by simpa [A] using hdensityQualityRatio⟩

lemma nearValuationFiber_smallPrimeTransition (G : GraphData) (p k l : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hkLeft : k ∈ G.leftPositiveValuationLevels p)
    (hlRight : l ∈ G.rightPositiveValuationLevels p)
    (hedgeBound : G.toWeightedGraph.edgeMass / 32000 ≤
      G.valuationFiberEdgeMass p k l)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SmallPrimeTransition G next p := by
  obtain ⟨a, b, S, hfiber, hquality, hdensityQuality⟩ :=
    G.nearValuationFiber_boundedLossInsertion p k l
      (G.residualPrimes_prime hpResidual) (G.residualPrimes_fresh hpResidual)
      hkLeft hlRight hedgeBound hedge hleftNonzero hrightNonzero
  exact G.boundedLossPrimeTransition p a b hpResidual S hfiber hedge
    hleftNonzero hrightNonzero hquality hdensityQuality

theorem smallPrimeTransition (G : GraphData) (p : ℕ)
    (hpSmall : p ∈ G.smallResidualPrimes)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SmallPrimeTransition G next p := by
  have hpResidual := (mem_smallResidualPrimes.mp hpSmall).1
  let hp := G.residualPrimes_prime hpResidual
  let hpnewG := G.residualPrimes_fresh hpResidual
  obtain ⟨H, hHsubgraph, hHprimes, hHedge, hHleft, hHright, hHdensity,
      hHquality, hHhigh⟩ := G.exists_leftHighDegree_qualityCore hedge hleft hright
  have hpnewH : p ∉ H.primes := by simpa [hHprimes] using hpnewG
  have hlift (hinsertion : BoundedLossPrimeInsertion H p hp hpnewH) :
      ∃ next : GraphData, SmallPrimeTransition G next p := by
    exact hinsertion.liftToAncestor G H p hpResidual hHsubgraph hHprimes
      hedge hHedge hHleft hHright hHdensity hHquality
  rcases H.adjoinPrime_smallCompressionStep_of_prime p hp hpnewH hHedge
      hHleft hHright with hinsertion | ⟨k, hkLeft, hkRight⟩
  · exact hlift (hinsertion.toBoundedLoss hHedge)
  · have hkLeftPos : 0 < H.leftValuationFraction p k :=
      lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hkLeft)
    have hkRightPos : 0 < H.rightValuationFraction p k :=
      lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hkRight)
    have hkLeftLevel : k ∈ H.leftPositiveValuationLevels p := by
      apply H.mem_leftPositiveValuationLevels_of_mass_pos p k
      rw [leftValuationFraction] at hkLeftPos
      rcases div_pos_iff.mp hkLeftPos with hpos | hneg
      · exact hpos.1
      · exact False.elim
          (not_lt_of_ge H.toWeightedGraph.leftMass_nonneg hneg.2)
    have hkRightSharp : 1 - (10 ^ 40 : ℝ) / p ≤
        H.rightValuationFraction p k := (le_max_right _ _).trans hkRight
    rcases H.farValuationFibers_insertion_or_small p k hp hpnewH hkLeftLevel
        hkRightSharp hHedge hHleft hHright with hinsertion | hfar
    · exact hlift (hinsertion.toBoundedLoss hHedge)
    · obtain ⟨l, hlRight, hlNear, hedgeBound⟩ :=
        H.exists_nearValuationFiber_edgeMass p k hHedge hHhigh
          ((le_max_left _ _).trans hkLeft) hfar
      have hnear := H.nearValuationFiber_boundedLossInsertion p k l hp hpnewH
        hkLeftLevel hlRight hedgeBound hHedge hHleft hHright
      exact hlift hnear

theorem exists_smallResidualPrimes_empty (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      H.smallResidualPrimes = ∅ ∧
      IsGCDSubgraph H G ∧
      H.primes ⊆ G.primes ∪ Finset.Icc 1 (10 ^ 2000) ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      (1 / 10 ^ 50 : ℝ) ^ G.smallResidualPrimes.card * G.quality ≤ H.quality ∧
      (1 / 10 ^ 50 : ℝ) ^ G.smallResidualPrimes.card *
          G.toWeightedGraph.density * G.quality ≤
        H.toWeightedGraph.density * H.quality := by
  let loss : ℝ := 1 / 10 ^ 50
  have hloss0 : 0 ≤ loss := by positivity
  have hloss1 : loss ≤ 1 := by norm_num [loss]
  generalize hn : G.smallResidualPrimes.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hsmall : G.smallResidualPrimes.Nonempty
      · obtain ⟨p, hpSmall⟩ := hsmall
        obtain ⟨next, hstep⟩ := G.smallPrimeTransition p hpSmall hedge hleft hright
        have hnextSubset : next.smallResidualPrimes ⊆ G.smallResidualPrimes :=
          smallResidualPrimes_subset_of_residualPrimes_subset hstep.residual_subset
        have hpNext : p ∉ next.smallResidualPrimes := fun hp =>
          hstep.selected_removed (mem_smallResidualPrimes.mp hp).1
        have hcard : next.smallResidualPrimes.card < G.smallResidualPrimes.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hnextSubset, ?_⟩
          intro heq
          exact hpNext (heq ▸ hpSmall)
        obtain ⟨H, hHsmall, hHsubgraph, hHprimes, hHedge, hHleft, hHright,
            hHquality, hHdensityQuality⟩ :=
          ih next.smallResidualPrimes.card hcard next hstep.edgeMass_pos
            hstep.left_nonzero hstep.right_nonzero rfl
        have hsubgraph := hHsubgraph.trans hstep.subgraph
        have hcard' : next.smallResidualPrimes.card + 1 ≤
            G.smallResidualPrimes.card := Nat.add_one_le_iff.mpr hcard
        have hpow : loss ^ G.smallResidualPrimes.card ≤
            loss ^ (next.smallResidualPrimes.card + 1) :=
          pow_le_pow_of_le_one hloss0 hloss1 hcard'
        have hpIcc : p ∈ Finset.Icc 1 (10 ^ 2000) := by
          exact Finset.mem_Icc.mpr
            ⟨(G.residualPrimes_prime (mem_smallResidualPrimes.mp hpSmall).1).one_le,
              (mem_smallResidualPrimes.mp hpSmall).2⟩
        have hprimes : H.primes ⊆ G.primes ∪ Finset.Icc 1 (10 ^ 2000) := by
          intro q hq
          rcases Finset.mem_union.mp (hHprimes hq) with hqNext | hqSmall
          · rw [hstep.primes_eq] at hqNext
            rcases Finset.mem_insert.mp hqNext with rfl | hqG
            · exact Finset.mem_union_right _ hpIcc
            · exact Finset.mem_union_left _ hqG
          · exact Finset.mem_union_right _ hqSmall
        refine ⟨H, hHsmall, hsubgraph, hprimes, hHedge, hHleft, hHright, ?_, ?_⟩
        · change loss ^ G.smallResidualPrimes.card * G.quality ≤ H.quality
          calc
            loss ^ G.smallResidualPrimes.card * G.quality ≤
                loss ^ (next.smallResidualPrimes.card + 1) * G.quality :=
              mul_le_mul_of_nonneg_right hpow
                (G.quality_pos_of_edgeMass_pos hedge).le
            _ = loss ^ next.smallResidualPrimes.card * (loss * G.quality) := by
              rw [pow_succ]
              ring
            _ ≤ loss ^ next.smallResidualPrimes.card * next.quality :=
              mul_le_mul_of_nonneg_left (by simpa [loss] using hstep.quality_bound)
                (pow_nonneg hloss0 _)
            _ ≤ H.quality := by simpa [loss] using hHquality
        · change loss ^ G.smallResidualPrimes.card *
              G.toWeightedGraph.density * G.quality ≤
            H.toWeightedGraph.density * H.quality
          calc
            loss ^ G.smallResidualPrimes.card *
                G.toWeightedGraph.density * G.quality ≤
              loss ^ (next.smallResidualPrimes.card + 1) *
                G.toWeightedGraph.density * G.quality := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow G.toWeightedGraph.density_nonneg)
                (G.quality_pos_of_edgeMass_pos hedge).le
            _ = loss ^ next.smallResidualPrimes.card *
                (loss * G.toWeightedGraph.density * G.quality) := by
              rw [pow_succ]
              ring
            _ ≤ loss ^ next.smallResidualPrimes.card *
                (next.toWeightedGraph.density * next.quality) :=
              mul_le_mul_of_nonneg_left
                (by simpa [loss] using hstep.density_quality_bound)
                (pow_nonneg hloss0 _)
            _ ≤ H.toWeightedGraph.density * H.quality := by
              simpa [loss, mul_assoc] using hHdensityQuality
      · have hempty : G.smallResidualPrimes = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hsmall
        refine ⟨G, hempty, isGCDSubgraph_refl G, Finset.subset_union_left,
          hedge, hleft, hright, ?_, ?_⟩
        · simp [hempty]
        · simp [hempty]

lemma smallResidualPrimes_card_le (G : GraphData) :
    G.smallResidualPrimes.card ≤ 10 ^ 2000 := by
  have hsubset : G.smallResidualPrimes ⊆ Finset.Icc 1 (10 ^ 2000) := by
    intro p hp
    have hp' := mem_smallResidualPrimes.mp hp
    exact Finset.mem_Icc.mpr
      ⟨(G.residualPrimes_prime hp'.1).one_lt.le, hp'.2⟩
  calc
    G.smallResidualPrimes.card ≤ (Finset.Icc 1 (10 ^ 2000)).card :=
      Finset.card_le_card hsubset
    _ = 10 ^ 2000 + 1 - 1 := Nat.card_Icc _ _
    _ = 10 ^ 2000 := by omega

lemma fixedSmallPrimeLoss_le (n : ℕ) (hn : n ≤ 10 ^ 2000) :
    (1 / 10 ^ (10 ^ 3000) : ℝ) ≤ (1 / 10 ^ 50 : ℝ) ^ n := by
  let loss : ℝ := 1 / 10 ^ 50
  have hloss0 : 0 ≤ loss := by positivity
  have hloss1 : loss ≤ 1 := by norm_num [loss]
  have h50 : 50 ≤ 10 ^ 1000 := by
    have hpow : 10 ^ 2 ≤ 10 ^ 1000 := by
      set_option exponentiation.threshold 1001 in
        exact Nat.pow_le_pow_right (by decide) (by decide)
    exact (by norm_num : 50 ≤ 10 ^ 2).trans hpow
  have hexponent : 50 * 10 ^ 2000 ≤ 10 ^ 3000 := by
    calc
      50 * 10 ^ 2000 ≤ 10 ^ 1000 * 10 ^ 2000 :=
        Nat.mul_le_mul_right _ h50
      _ = 10 ^ 3000 := by rw [← pow_add]
  have hdenominator : (10 : ℝ) ^ (50 * 10 ^ 2000) ≤
      (10 : ℝ) ^ (10 ^ 3000) :=
    pow_le_pow_right₀ (by norm_num) hexponent
  have hfixed : (1 / 10 ^ (10 ^ 3000) : ℝ) ≤ loss ^ (10 ^ 2000) := by
    calc
      (1 / 10 ^ (10 ^ 3000) : ℝ) ≤
          1 / (10 : ℝ) ^ (50 * 10 ^ 2000) :=
        one_div_le_one_div_of_le (by positivity) hdenominator
      _ = loss ^ (10 ^ 2000) := by
        change 1 / (10 : ℝ) ^ (50 * 10 ^ 2000) =
          (1 / (10 : ℝ) ^ 50) ^ (10 ^ 2000)
        rw [div_pow, one_pow, ← pow_mul]
  exact hfixed.trans (pow_le_pow_of_le_one hloss0 hloss1 hn)

theorem exists_smallResidualPrimes_empty_fixed (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      H.smallResidualPrimes = ∅ ∧
      IsGCDSubgraph H G ∧
      H.primes ⊆ G.primes ∪ Finset.Icc 1 (10 ^ 2000) ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      (1 / 10 ^ (10 ^ 3000) : ℝ) * G.quality ≤ H.quality ∧
      (1 / 10 ^ (10 ^ 3000) : ℝ) *
          G.toWeightedGraph.density * G.quality ≤
        H.toWeightedGraph.density * H.quality := by
  obtain ⟨H, hHsmall, hHsubgraph, hHprimes, hHedge, hHleft, hHright,
      hHquality, hHdensityQuality⟩ :=
    G.exists_smallResidualPrimes_empty hedge hleft hright
  have hloss := fixedSmallPrimeLoss_le G.smallResidualPrimes.card
    G.smallResidualPrimes_card_le
  refine ⟨H, hHsmall, hHsubgraph, hHprimes, hHedge, hHleft, hHright, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hloss
      (G.quality_pos_of_edgeMass_pos hedge).le).trans hHquality
  · calc
      (1 / 10 ^ (10 ^ 3000) : ℝ) *
          G.toWeightedGraph.density * G.quality =
          (1 / 10 ^ (10 ^ 3000) : ℝ) *
            (G.toWeightedGraph.density * G.quality) := mul_assoc _ _ _
      _ ≤ (1 / 10 ^ 50 : ℝ) ^ G.smallResidualPrimes.card *
          (G.toWeightedGraph.density * G.quality) :=
        mul_le_mul_of_nonneg_right hloss
          (mul_nonneg G.toWeightedGraph.density_nonneg
            (G.quality_pos_of_edgeMass_pos hedge).le)
      _ ≤ H.toWeightedGraph.density * H.quality := by
        simpa [mul_assoc] using hHdensityQuality

def newPrimes (G H : GraphData) : Finset ℕ :=
  H.primes \ G.primes

def unequalNewPrimes (G H : GraphData) : Finset ℕ :=
  (G.newPrimes H).filter fun p => H.leftExponent p ≠ H.rightExponent p

@[simp] lemma mem_newPrimes {G H : GraphData} {p : ℕ} :
    p ∈ G.newPrimes H ↔ p ∈ H.primes ∧ p ∉ G.primes := by
  simp [newPrimes]

@[simp] lemma mem_unequalNewPrimes {G H : GraphData} {p : ℕ} :
    p ∈ G.unequalNewPrimes H ↔
      p ∈ H.primes ∧ p ∉ G.primes ∧
        H.leftExponent p ≠ H.rightExponent p := by
  constructor
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hpNew := Finset.mem_sdiff.mp hp'.1
    exact ⟨hpNew.1, hpNew.2, hp'.2⟩
  · rintro ⟨hpH, hpG, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpH, hpG⟩, hne⟩

lemma unequalNewPrimes_adjoin (G A H : GraphData) (p : ℕ)
    (hprimes : A.primes = insert p G.primes) (hpnew : p ∉ G.primes)
    (hsubgraph : IsGCDSubgraph H A) :
    G.unequalNewPrimes H =
      if H.leftExponent p = H.rightExponent p then A.unequalNewPrimes H
      else insert p (A.unequalNewPrimes H) := by
  classical
  ext q
  by_cases hqp : q = p
  · subst q
    have hpA : p ∈ A.primes := by simp [hprimes]
    have hpH : p ∈ H.primes := hsubgraph.primes_mono hpA
    by_cases heq : H.leftExponent p = H.rightExponent p
    · simp [heq, hpH, hpnew, hpA]
    · simp [heq, hpH, hpnew, hpA]
  · by_cases heq : H.leftExponent p = H.rightExponent p
    · simp [heq, hprimes, hqp]
    · simp [heq, hprimes, hqp]

lemma flatResidualPrime_profitable (G : GraphData) (p : ℕ)
    (hpFlat : p ∈ G.flatResidualPrimes) (hpLarge : (10 ^ 40 : ℕ) < p)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ProfitableResidualPrimeInsertion G p (mem_flatResidualPrimes.mp hpFlat).1 := by
  have hpResidual := (mem_flatResidualPrimes.mp hpFlat).1
  rcases G.adjoinPrime_compressionStep p hpResidual hpLarge hedge
      hleftNonzero hrightNonzero with hprofit | hconcentrated
  · exact hprofit
  · exact False.elim ((mem_flatResidualPrimes.mp hpFlat).2 hconcentrated)

theorem flatLargePrimeTransition (G : GraphData) (p : ℕ)
    (hpFlat : p ∈ G.flatResidualPrimes) (hpLarge : (10 ^ 40 : ℕ) < p)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, ∃ a b : ℕ, FlatLargePrimeTransition G next p a b := by
  have hpResidual := (mem_flatResidualPrimes.mp hpFlat).1
  obtain ⟨a, b, S, hfiber, hgain, _⟩ :=
    G.flatResidualPrime_profitable p hpFlat hpLarge hedge hleftNonzero hrightNonzero
  let A := G.adjoinPrime p (G.residualPrimes_prime hpResidual)
    (G.residualPrimes_fresh hpResidual) a b
    (G.leftValuationFiber p a) (G.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    simpa [A, adjoinPrime] using hfiber
  have hAleft : ∀ v ∈ A.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hleftNonzero v (Finset.mem_inter.mp hv).1
  have hAright : ∀ w ∈ A.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hrightNonzero w (Finset.mem_inter.mp hw).1
  have hGquality := G.quality_pos_of_edgeMass_pos hedge
  have hAquality := A.quality_pos_of_edgeMass_pos hAedge
  have hGmassProduct : 0 <
      G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hGdensity : 0 < G.toWeightedGraph.density := div_pos hedge hGmassProduct
  have hqualityRatio : 0 < A.quality / G.quality := div_pos hAquality hGquality
  have hexactGain :
      (2 : ℝ) ^ (if a = b then 0 else 1) ≤
        min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) := by
    simpa [A, adjoinPrime] using hgain
  have hqualityGain :
      (2 : ℝ) ^ (if a = b then 0 else 1) * G.quality ≤ A.quality := by
    apply (le_div_iff₀ hGquality).mp
    apply hexactGain.trans
    calc
      min 1 (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) ≤ 1 * (A.quality / G.quality) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hqualityRatio.le
      _ = A.quality / G.quality := one_mul _
  have hdensityQualityGain :
      (2 : ℝ) ^ (if a = b then 0 else 1) *
          G.toWeightedGraph.density * G.quality ≤
        A.toWeightedGraph.density * A.quality := by
    have hratioGain :
        (2 : ℝ) ^ (if a = b then 0 else 1) ≤
          (A.toWeightedGraph.density / G.toWeightedGraph.density) *
            (A.quality / G.quality) :=
      hexactGain.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hqualityRatio.le)
    have hmul := mul_le_mul_of_nonneg_right hratioGain
      (mul_nonneg hGdensity.le hGquality.le)
    calc
      (2 : ℝ) ^ (if a = b then 0 else 1) *
          G.toWeightedGraph.density * G.quality =
          (2 : ℝ) ^ (if a = b then 0 else 1) *
            (G.toWeightedGraph.density * G.quality) := by ring
      _ ≤ (A.toWeightedGraph.density / G.toWeightedGraph.density) *
          (A.quality / G.quality) *
            (G.toWeightedGraph.density * G.quality) := hmul
      _ = A.toWeightedGraph.density * A.quality := by
        field_simp [hGdensity.ne', hGquality.ne']
  refine ⟨A, a, b, ?_⟩
  refine ⟨G.adjoinPrime_isGCDSubgraph p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) hpResidual a b _ _ S,
    hpResidual, hAedge, hAleft, hAright, rfl, ?_, ?_, ?_, ?_, hexactGain,
    hqualityGain, hdensityQualityGain⟩
  · simp [A, adjoinPrime]
  · simp [A, adjoinPrime]
  · exact G.adjoinPrime_residualPrimes_subset p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) a b _ _ S
  · exact G.adjoinPrime_not_mem_residualPrimes p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) a b _ _ S

theorem exists_flatResidualPrimes_empty (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hlarge : ∀ p ∈ G.residualPrimes, (10 ^ 40 : ℕ) < p) :
    ∃ H : GraphData,
      H.flatResidualPrimes = ∅ ∧
      IsGCDSubgraph H G ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      (2 : ℝ) ^ (G.unequalNewPrimes H).card * G.quality ≤ H.quality ∧
      (2 : ℝ) ^ (G.unequalNewPrimes H).card *
          G.toWeightedGraph.density * G.quality ≤
        H.toWeightedGraph.density * H.quality := by
  generalize hn : G.residualPrimes.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hflat : G.flatResidualPrimes.Nonempty
      · obtain ⟨p, hpFlat⟩ := hflat
        obtain ⟨next, a, b, hstep⟩ :=
          G.flatLargePrimeTransition p hpFlat
            (hlarge p (mem_flatResidualPrimes.mp hpFlat).1) hedge hleft hright
        have hpResidual := (mem_flatResidualPrimes.mp hpFlat).1
        have hcard : next.residualPrimes.card < G.residualPrimes.card :=
          hstep.residual_card_lt
        have hnextLarge : ∀ q ∈ next.residualPrimes, (10 ^ 40 : ℕ) < q := by
          intro q hq
          exact hlarge q (hstep.residual_subset hq)
        obtain ⟨H, hHflat, hHsubgraph, hHedge, hHleft, hHright,
            hHquality, hHdensityQuality⟩ :=
          ih next.residualPrimes.card hcard next hstep.edgeMass_pos
            hstep.left_nonzero hstep.right_nonzero hnextLarge rfl
        have hsubgraph : IsGCDSubgraph H G := hHsubgraph.trans hstep.subgraph
        have hpNext : p ∈ next.primes := by simp [hstep.primes_eq]
        have hleftP : H.leftExponent p = a :=
          (hHsubgraph.leftExponent_eq p hpNext).trans hstep.leftExponent_eq
        have hrightP : H.rightExponent p = b :=
          (hHsubgraph.rightExponent_eq p hpNext).trans hstep.rightExponent_eq
        have heq : H.leftExponent p = H.rightExponent p ↔ a = b := by
          rw [hleftP, hrightP]
        have hdecomp := unequalNewPrimes_adjoin G next H p hstep.primes_eq
          (G.residualPrimes_fresh hpResidual) hHsubgraph
        have hpTail : p ∉ next.unequalNewPrimes H := by
          intro hp
          exact (mem_unequalNewPrimes.mp hp).2.1 hpNext
        have hcardUnequal : (G.unequalNewPrimes H).card =
            (next.unequalNewPrimes H).card + (if a = b then 0 else 1) := by
          by_cases hab : a = b
          · have hHpEq := heq.mpr hab
            rw [if_pos hHpEq] at hdecomp
            rw [hdecomp, if_pos hab]
            simp
          · have hHpNe : H.leftExponent p ≠ H.rightExponent p :=
              fun h => hab (heq.mp h)
            rw [if_neg hHpNe] at hdecomp
            rw [hdecomp, if_neg hab, Finset.card_insert_of_notMem hpTail]
        refine ⟨H, hHflat, hsubgraph, hHedge, hHleft, hHright, ?_, ?_⟩
        · calc
            (2 : ℝ) ^ (G.unequalNewPrimes H).card * G.quality =
                (2 : ℝ) ^ (next.unequalNewPrimes H).card *
                  ((2 : ℝ) ^ (if a = b then 0 else 1) * G.quality) := by
              rw [hcardUnequal, pow_add]
              ring
            _ ≤ (2 : ℝ) ^ (next.unequalNewPrimes H).card * next.quality :=
              mul_le_mul_of_nonneg_left hstep.quality_gain (by positivity)
            _ ≤ H.quality := hHquality
        · calc
            (2 : ℝ) ^ (G.unequalNewPrimes H).card *
                G.toWeightedGraph.density * G.quality =
                (2 : ℝ) ^ (next.unequalNewPrimes H).card *
                  ((2 : ℝ) ^ (if a = b then 0 else 1) *
                    G.toWeightedGraph.density * G.quality) := by
              rw [hcardUnequal, pow_add]
              ring
            _ ≤ (2 : ℝ) ^ (next.unequalNewPrimes H).card *
                (next.toWeightedGraph.density * next.quality) :=
              mul_le_mul_of_nonneg_left hstep.density_quality_gain (by positivity)
            _ ≤ H.toWeightedGraph.density * H.quality := by
              simpa [mul_assoc] using hHdensityQuality
      · have hflatEmpty : G.flatResidualPrimes = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hflat
        have hunequalEmpty : G.unequalNewPrimes G = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨p, hp⟩
          have hp' := mem_unequalNewPrimes.mp hp
          exact hp'.2.1 hp'.1
        refine ⟨G, hflatEmpty, isGCDSubgraph_refl G, hedge, hleft, hright, ?_, ?_⟩
        · simp [hunequalEmpty]
        · simp [hunequalEmpty]

theorem exists_smallAndFlatResidualPrimes_empty_fixed (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ A H : GraphData,
      A.smallResidualPrimes = ∅ ∧
      IsGCDSubgraph A G ∧
      A.primes ⊆ G.primes ∪ Finset.Icc 1 (10 ^ 2000) ∧
      H.smallResidualPrimes = ∅ ∧
      H.flatResidualPrimes = ∅ ∧
      IsGCDSubgraph H A ∧
      IsGCDSubgraph H G ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (1 / 10 ^ (10 ^ 3000) : ℝ) * G.quality ≤ H.quality ∧
      (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (1 / 10 ^ (10 ^ 3000) : ℝ) *
          G.toWeightedGraph.density * G.quality ≤
        H.toWeightedGraph.density * H.quality := by
  obtain ⟨A, hAsmall, hAsubgraph, hAprimes, hAedge, hAleft, hAright,
      hAquality, hAdensityQuality⟩ :=
    G.exists_smallResidualPrimes_empty_fixed hedge hleft hright
  have hlarge : ∀ p ∈ A.residualPrimes, (10 ^ 40 : ℕ) < p := by
    intro p hp
    have hpHuge : (10 ^ 2000 : ℕ) < p := by
      apply lt_of_not_ge
      intro hpSmall
      have : p ∈ A.smallResidualPrimes :=
        mem_smallResidualPrimes.mpr ⟨hp, hpSmall⟩
      rw [hAsmall] at this
      simp at this
    exact lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hpHuge
  obtain ⟨H, hHflat, hHsubgraph, hHedge, hHleft, hHright,
      hHquality, hHdensityQuality⟩ :=
    A.exists_flatResidualPrimes_empty hAedge hAleft hAright hlarge
  have hHsmallSubset : H.smallResidualPrimes ⊆ A.smallResidualPrimes :=
    smallResidualPrimes_subset_of_residualPrimes_subset
      hHsubgraph.residualPrimes_subset
  rw [hAsmall] at hHsmallSubset
  have hHsmall : H.smallResidualPrimes = ∅ :=
    Finset.subset_empty.mp hHsmallSubset
  have hHGsubgraph : IsGCDSubgraph H G := hHsubgraph.trans hAsubgraph
  refine ⟨A, H, hAsmall, hAsubgraph, hAprimes, hHsmall, hHflat, hHsubgraph,
    hHGsubgraph, hHedge, hHleft, hHright, ?_, ?_⟩
  · calc
      (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (1 / 10 ^ (10 ^ 3000) : ℝ) * G.quality =
          (2 : ℝ) ^ (A.unequalNewPrimes H).card *
            ((1 / 10 ^ (10 ^ 3000) : ℝ) * G.quality) := by
        simp only [mul_assoc]
      _ ≤ (2 : ℝ) ^ (A.unequalNewPrimes H).card * A.quality :=
        mul_le_mul_of_nonneg_left hAquality (by positivity)
      _ ≤ H.quality := hHquality
  · calc
      (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (1 / 10 ^ (10 ^ 3000) : ℝ) *
          G.toWeightedGraph.density * G.quality =
          (2 : ℝ) ^ (A.unequalNewPrimes H).card *
            ((1 / 10 ^ (10 ^ 3000) : ℝ) *
              G.toWeightedGraph.density * G.quality) := by
        simp only [mul_assoc]
      _ ≤ (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (A.toWeightedGraph.density * A.quality) :=
        mul_le_mul_of_nonneg_left hAdensityQuality (by positivity)
      _ ≤ H.toWeightedGraph.density * H.quality := by
        simpa [mul_assoc] using hHdensityQuality

def ResidualPrimeTransition (G : GraphData) (p : ℕ) (loss : ℝ) : Prop :=
  ∃ next : GraphData,
    0 < next.toWeightedGraph.edgeMass ∧
    (∀ v ∈ next.toWeightedGraph.left, v ≠ 0) ∧
    (∀ w ∈ next.toWeightedGraph.right, w ≠ 0) ∧
    next.residualPrimes ⊆ G.residualPrimes ∧
    p ∉ next.residualPrimes ∧
    loss * G.quality ≤ next.quality

lemma cleanup_residualPrime (G : GraphData) (p : ℕ)
    (_hpResidual : p ∈ G.residualPrimes) (η : ℝ)
    (hedge : 0 < G.toWeightedGraph.edgeMass) (hη : 0 < η)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ResidualPrimeTransition G p 1 ∨
      ∃ V W : Finset ℕ,
        V ⊆ G.toWeightedGraph.left ∧ W ⊆ G.toWeightedGraph.right ∧
        0 < (G.induced V W).toWeightedGraph.edgeMass ∧
        G.quality ≤ (G.induced V W).quality ∧
        (G.induced V W).HasNoSmallSetEdges η ∧
        p ∈ (G.induced V W).residualPrimes := by
  obtain ⟨V, W, hV, hW, hpositive, hquality, hsmallSets⟩ :=
    G.exists_induced_hasNoSmallSetEdges η hedge hη
  by_cases hpNext : p ∈ (G.induced V W).residualPrimes
  · exact Or.inr ⟨V, W, hV, hW, hpositive, hquality, hsmallSets, hpNext⟩
  · left
    refine ⟨G.induced V W, hpositive, ?_, ?_,
      G.induced_residualPrimes_subset V W, hpNext, ?_⟩
    · intro v hv
      exact hleftNonzero v (Finset.mem_inter.mp hv).1
    · intro w hw
      exact hrightNonzero w (Finset.mem_inter.mp hw).1
    · simpa using hquality

lemma SharpLargePrimeTransition.toResidualPrimeTransition
    {G next : GraphData} {p : ℕ} (h : SharpLargePrimeTransition G next p) :
    ResidualPrimeTransition G p 1 := by
  exact ⟨next, h.edgeMass_pos, h.left_nonzero, h.right_nonzero,
    h.residual_subset, h.selected_removed, by simpa using h.quality_bound⟩

theorem sharpLargePrimeTransition (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  have hpLarge : (10 ^ 40 : ℕ) < p :=
    lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hpHuge
  have hpRealPos : (0 : ℝ) < p := by
    exact_mod_cast (G.residualPrimes_prime hpResidual).pos
  have hηPos : 0 < (10 ^ 40 : ℝ) / p := div_pos (by positivity) hpRealPos
  obtain ⟨V, W, _, _, hHedge, hquality, hsmall⟩ :=
    G.exists_induced_hasNoSmallSetEdges ((10 ^ 40 : ℝ) / p) hedge hηPos
  let H := G.induced V W
  have hHG : IsGCDSubgraph H G := G.induced_isGCDSubgraph V W
  have hHleft : ∀ v ∈ H.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hleftNonzero v (Finset.mem_inter.mp hv).1
  have hHright : ∀ w ∈ H.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hrightNonzero w (Finset.mem_inter.mp hw).1
  have hHedge' : 0 < H.toWeightedGraph.edgeMass := by simpa [H] using hHedge
  have hquality' : G.quality ≤ H.quality := by simpa [H] using hquality
  have hsmall' : H.HasNoSmallSetEdges ((10 ^ 40 : ℝ) / p) := by
    simpa [H] using hsmall
  by_cases hpH : p ∈ H.residualPrimes
  · by_cases hpSharp : p ∈ H.sharpResidualPrimes
    · obtain ⟨next, hnext⟩ := H.sharpLargePrimeTransition_of_noSmallSet p
        hpSharp hpHuge hHedge' hHleft hHright hsmall'
      exact ⟨next, hnext.liftToAncestor hHG rfl hpResidual hquality'⟩
    · have hpFlat : p ∈ H.flatResidualPrimes := by
        apply mem_flatResidualPrimes.mpr
        refine ⟨hpH, ?_⟩
        intro hconcentrated
        exact hpSharp (mem_sharpResidualPrimes.mpr ⟨hpH, hconcentrated⟩)
      have hprofitable := H.flatResidualPrime_profitable p hpFlat hpLarge hHedge'
        hHleft hHright
      obtain ⟨next, hnext⟩ := H.profitableResidualPrimeSharpTransition p hpH
        hprofitable hHedge' hHleft hHright
      exact ⟨next, hnext.liftToAncestor hHG rfl hpResidual hquality'⟩
  · exact G.sharpLargePrimeTransition_of_removedAncestor H p hpResidual hHG rfl
      hpH hHedge' hHleft hHright hquality'

theorem largeResidualPrimeTransition (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes) (hpHuge : 10 ^ 2000 < p)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ResidualPrimeTransition G p 1 := by
  obtain ⟨next, hnext⟩ := G.sharpLargePrimeTransition p hpResidual hpHuge hedge
    hleftNonzero hrightNonzero
  exact hnext.toResidualPrimeTransition

theorem sharpLargePrimeTransition_after_smallAndFlatPrelude
    (G : GraphData) (p : ℕ)
    (hsmallEmpty : G.smallResidualPrimes = ∅)
    (hflatEmpty : G.flatResidualPrimes = ∅)
    (hpResidual : p ∈ G.residualPrimes)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ next : GraphData, SharpLargePrimeTransition G next p := by
  have hpHuge : (10 ^ 2000 : ℕ) < p := by
    apply lt_of_not_ge
    intro hpSmall
    have : p ∈ G.smallResidualPrimes :=
      mem_smallResidualPrimes.mpr ⟨hpResidual, hpSmall⟩
    rw [hsmallEmpty] at this
    simp at this
  by_cases hpSharp : p ∈ G.sharpResidualPrimes
  · exact G.sharpLargePrimeTransition p hpResidual hpHuge hedge
      hleftNonzero hrightNonzero
  · have hpFlat : p ∈ G.flatResidualPrimes := by
      apply mem_flatResidualPrimes.mpr
      refine ⟨hpResidual, ?_⟩
      intro hconcentrated
      exact hpSharp (mem_sharpResidualPrimes.mpr ⟨hpResidual, hconcentrated⟩)
    rw [hflatEmpty] at hpFlat
    simp at hpFlat

theorem exists_terminal_sharpResidualPrimes_empty (G : GraphData)
    (hsmallEmpty : G.smallResidualPrimes = ∅)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ K : GraphData,
      K.residualPrimes = ∅ ∧
      IsGCDSubgraph K G ∧
      0 < K.toWeightedGraph.edgeMass ∧
      (∀ v ∈ K.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ K.toWeightedGraph.right, w ≠ 0) ∧
      G.quality ≤ K.quality := by
  generalize hn : G.residualPrimes.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hres : G.residualPrimes.Nonempty
      · obtain ⟨p, hpResidual⟩ := hres
        have hpHuge : (10 ^ 2000 : ℕ) < p := by
          apply lt_of_not_ge
          intro hpSmall
          have : p ∈ G.smallResidualPrimes :=
            mem_smallResidualPrimes.mpr ⟨hpResidual, hpSmall⟩
          rw [hsmallEmpty] at this
          simp at this
        obtain ⟨next, hnext⟩ := G.sharpLargePrimeTransition p hpResidual hpHuge
          hedge hleftNonzero hrightNonzero
        have hnextSmallSubset : next.smallResidualPrimes ⊆ G.smallResidualPrimes :=
          smallResidualPrimes_subset_of_residualPrimes_subset hnext.residual_subset
        rw [hsmallEmpty] at hnextSmallSubset
        have hnextSmall : next.smallResidualPrimes = ∅ :=
          Finset.subset_empty.mp hnextSmallSubset
        obtain ⟨K, hterminal, hKG, hKedge, hKleft, hKright, hKquality⟩ :=
          ih next.residualPrimes.card hnext.residual_card_lt next hnextSmall
            hnext.edgeMass_pos hnext.left_nonzero hnext.right_nonzero rfl
        exact ⟨K, hterminal, hKG.trans hnext.subgraph, hKedge, hKleft, hKright,
          hnext.quality_bound.trans hKquality⟩
      · have hempty : G.residualPrimes = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hres
        exact ⟨G, hempty, isGCDSubgraph_refl G, hedge, hleftNonzero,
          hrightNonzero, le_rfl⟩

theorem exists_terminal_threeStageGCDSubgraph (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ A H K : GraphData,
      A.smallResidualPrimes = ∅ ∧
      IsGCDSubgraph A G ∧
      A.primes ⊆ G.primes ∪ Finset.Icc 1 (10 ^ 2000) ∧
      H.smallResidualPrimes = ∅ ∧
      H.flatResidualPrimes = ∅ ∧
      IsGCDSubgraph H A ∧
      IsGCDSubgraph H G ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      K.residualPrimes = ∅ ∧
      IsGCDSubgraph K H ∧
      IsGCDSubgraph K G ∧
      0 < K.toWeightedGraph.edgeMass ∧
      (∀ v ∈ K.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ K.toWeightedGraph.right, w ≠ 0) ∧
      (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (1 / 10 ^ (10 ^ 3000) : ℝ) * G.quality ≤ H.quality ∧
      (2 : ℝ) ^ (A.unequalNewPrimes H).card *
          (1 / 10 ^ (10 ^ 3000) : ℝ) *
          G.toWeightedGraph.density * G.quality ≤
        H.toWeightedGraph.density * H.quality ∧
      H.quality ≤ K.quality := by
  obtain ⟨A, H, hAsmall, hAG, hAprimes, hHsmall, hHflat, hHA, hHG, hHedge,
      hHleft, hHright, hHquality, hHdensityQuality⟩ :=
    G.exists_smallAndFlatResidualPrimes_empty_fixed hedge hleftNonzero
      hrightNonzero
  obtain ⟨K, hKterminal, hKH, hKedge, hKleft, hKright, hKquality⟩ :=
    H.exists_terminal_sharpResidualPrimes_empty hHsmall hHedge hHleft hHright
  exact ⟨A, H, K, hAsmall, hAG, hAprimes, hHsmall, hHflat, hHA, hHG, hHedge,
    hHleft, hHright, hKterminal, hKH, hKH.trans hHG, hKedge, hKleft,
    hKright, hHquality, hHdensityQuality, hKquality⟩

def leftStoredPart (G : GraphData) : ℕ :=
  ∏ p ∈ G.primes, p ^ G.leftExponent p

def rightStoredPart (G : GraphData) : ℕ :=
  ∏ p ∈ G.primes, p ^ G.rightExponent p

def leftCofactor (G : GraphData) (v : ℕ) : ℕ :=
  v / G.leftStoredPart

def rightCofactor (G : GraphData) (w : ℕ) : ℕ :=
  w / G.rightStoredPart

private lemma prod_primePowers_dvd {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (exponent : ℕ → ℕ) {n : ℕ}
    (hdvd : ∀ p ∈ s, p ^ exponent p ∣ n) :
    (∏ p ∈ s, p ^ exponent p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
      rw [Finset.prod_insert hpnot]
      have hpPrime : p.Prime := hs p (by simp)
      have hsPrime : ∀ q ∈ s, q.Prime := by
        intro q hq
        exact hs q (by simp [hq])
      have hcoprime : (p ^ exponent p).Coprime
          (∏ q ∈ s, q ^ exponent q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hpq : p ≠ q := by
          intro heq
          subst q
          exact hpnot hq
        exact ((Nat.coprime_primes hpPrime (hsPrime q hq)).mpr hpq).pow _ _
      apply hcoprime.mul_dvd_of_dvd_of_dvd
      · exact hdvd p (by simp)
      · apply ih hsPrime
        intro q hq
        exact hdvd q (by simp [hq])

lemma leftStoredPart_dvd (G : GraphData) {v : ℕ}
    (hv : v ∈ G.toWeightedGraph.left) : G.leftStoredPart ∣ v := by
  apply prod_primePowers_dvd G.primes_prime G.leftExponent
  intro p hp
  exact G.left_dvd p hp v hv

lemma rightStoredPart_dvd (G : GraphData) {w : ℕ}
    (hw : w ∈ G.toWeightedGraph.right) : G.rightStoredPart ∣ w := by
  apply prod_primePowers_dvd G.primes_prime G.rightExponent
  intro p hp
  exact G.right_dvd p hp w hw

lemma leftStoredPart_mul_leftCofactor (G : GraphData) {v : ℕ}
    (hv : v ∈ G.toWeightedGraph.left) :
    G.leftStoredPart * G.leftCofactor v = v := by
  exact Nat.mul_div_cancel' (G.leftStoredPart_dvd hv)

lemma rightStoredPart_mul_rightCofactor (G : GraphData) {w : ℕ}
    (hw : w ∈ G.toWeightedGraph.right) :
    G.rightStoredPart * G.rightCofactor w = w := by
  exact Nat.mul_div_cancel' (G.rightStoredPart_dvd hw)

lemma leftStoredPart_pos (G : GraphData) : 0 < G.leftStoredPart := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (G.primes_prime p hp).pos _

lemma rightStoredPart_pos (G : GraphData) : 0 < G.rightStoredPart := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (G.primes_prime p hp).pos _

lemma leftCofactor_ne_zero (G : GraphData) {v : ℕ}
    (hv : v ∈ G.toWeightedGraph.left) (hv0 : v ≠ 0) :
    G.leftCofactor v ≠ 0 := by
  have hdiv := G.leftStoredPart_dvd hv
  have hle : G.leftStoredPart ≤ v := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdiv
  exact Nat.ne_of_gt (Nat.div_pos hle G.leftStoredPart_pos)

lemma rightCofactor_ne_zero (G : GraphData) {w : ℕ}
    (hw : w ∈ G.toWeightedGraph.right) (hw0 : w ≠ 0) :
    G.rightCofactor w ≠ 0 := by
  have hdiv := G.rightStoredPart_dvd hw
  have hle : G.rightStoredPart ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hdiv
  exact Nat.ne_of_gt (Nat.div_pos hle G.rightStoredPart_pos)

lemma leftCofactor_coprime_rightCofactor_of_residualPrimes_empty
    (G : GraphData) (hterminal : G.residualPrimes = ∅) {e : ℕ × ℕ}
    (he : e ∈ G.toWeightedGraph.edges) (hleft : e.1 ≠ 0) (hright : e.2 ≠ 0) :
    (G.leftCofactor e.1).Coprime (G.rightCofactor e.2) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hgcd
  obtain ⟨p, hpPrime, hpCofactorGcd⟩ := Nat.exists_prime_and_dvd hgcd
  have hpLeftCofactor : p ∣ G.leftCofactor e.1 :=
    hpCofactorGcd.trans (Nat.gcd_dvd_left _ _)
  have hpRightCofactor : p ∣ G.rightCofactor e.2 :=
    hpCofactorGcd.trans (Nat.gcd_dvd_right _ _)
  have heLeft := G.toWeightedGraph.edge_fst_mem e he
  have heRight := G.toWeightedGraph.edge_snd_mem e he
  have hpLeft : p ∣ e.1 := by
    rw [← G.leftStoredPart_mul_leftCofactor heLeft]
    exact dvd_mul_of_dvd_right hpLeftCofactor _
  have hpRight : p ∣ e.2 := by
    rw [← G.rightStoredPart_mul_rightCofactor heRight]
    exact dvd_mul_of_dvd_right hpRightCofactor _
  have hpGcd : p ∣ e.1.gcd e.2 := Nat.dvd_gcd hpLeft hpRight
  have hgcdNonzero : e.1.gcd e.2 ≠ 0 := Nat.gcd_ne_zero_left hleft
  have hpFactor : p ∈ (e.1.gcd e.2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpPrime, hpGcd, hgcdNonzero⟩
  have hpStored : p ∈ G.primes := by
    by_contra hpFresh
    have hpResidual : p ∈ G.residualPrimes :=
      mem_residualPrimes.mpr ⟨e, he, hpFactor, hpFresh⟩
    rw [hterminal] at hpResidual
    simp at hpResidual
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hpLeftPart : p ^ G.leftExponent p ∣ G.leftStoredPart :=
    Finset.dvd_prod_of_mem (fun q => q ^ G.leftExponent q) hpStored
  have hpRightPart : p ^ G.rightExponent p ∣ G.rightStoredPart :=
    Finset.dvd_prod_of_mem (fun q => q ^ G.rightExponent q) hpStored
  have hpLeftSucc : p ^ (G.leftExponent p + 1) ∣ e.1 := by
    rw [pow_succ, ← G.leftStoredPart_mul_leftCofactor heLeft]
    exact Nat.mul_dvd_mul hpLeftPart hpLeftCofactor
  have hpRightSucc : p ^ (G.rightExponent p + 1) ∣ e.2 := by
    rw [pow_succ, ← G.rightStoredPart_mul_rightCofactor heRight]
    exact Nat.mul_dvd_mul hpRightPart hpRightCofactor
  have hleftVal : G.leftExponent p + 1 ≤ multiplicity p e.1 :=
    (padicValNat_dvd_iff_le hleft).mp hpLeftSucc
  have hrightVal : G.rightExponent p + 1 ≤ multiplicity p e.2 :=
    (padicValNat_dvd_iff_le hright).mp hpRightSucc
  have hminVal : min (G.leftExponent p) (G.rightExponent p) + 1 ≤
      multiplicity p (e.1.gcd e.2) := by
    rw [padicValNat_gcd p hpPrime hleft hright]
    omega
  have hexact := G.edge_gcd_exact p hpStored e he
  omega

def kernelPrimeEdges (G : GraphData) (p : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e => p ∣ Overlap.reducedKernel e.1 e.2

def highResidualPrimeSum (G : GraphData) (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ p ∈ G.residualPrimes.filter (fun p => T ^ 50 ≤ p),
    if p ∣ Overlap.reducedKernel e.1 e.2 then 1 / (p : ℝ) else 0

def highKernelResidualPrimeSum (G : GraphData) (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ p ∈ (Overlap.reducedKernel e.1 e.2).primeFactors.filter
      (fun p => T ^ 50 ≤ p ∧ p ∈ G.residualPrimes), 1 / (p : ℝ)

def mediumPrimeSum (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ p ∈ (Overlap.reducedKernel e.1 e.2).primeFactors.filter
      (fun p => T ≤ p ∧ p < T ^ 50), 1 / (p : ℝ)

def nonResidualLargePrimeSum (G : GraphData) (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ p ∈ (Overlap.reducedKernel e.1 e.2).primeFactors.filter
      (fun p => T ≤ p ∧ p ∉ G.residualPrimes), 1 / (p : ℝ)

def unsafeStoredPrimeSum (A H : GraphData) (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ p ∈ (Overlap.reducedKernel e.1 e.2).primeFactors.filter
      (fun p => T ≤ p ∧ p ∈ A.unequalNewPrimes H), 1 / (p : ℝ)

def safeLargePrimeSum (A H : GraphData) (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ p ∈ (Overlap.reducedKernel e.1 e.2).primeFactors.filter
      (fun p => T ≤ p ∧ p ∉ H.residualPrimes ∧ p ∉ A.unequalNewPrimes H),
    1 / (p : ℝ)

def HasMediumPrimeBound (T : ℕ) : Prop :=
  ∀ q r : ℕ, q ≠ 0 → r ≠ 0 → mediumPrimeSum T (q, r) ≤ mediumPrimeBound

theorem hasMediumPrimeBound_of_large (T : ℕ) (hTlarge : 10 ^ 2000 < T) :
    HasMediumPrimeBound T := by
  intro q r _ _
  calc
    mediumPrimeSum T (q, r) ≤ PrimeReciprocal.intervalSum T (T ^ 50) := by
      rw [mediumPrimeSum, PrimeReciprocal.intervalSum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.2.1, hp.2.2.le⟩, Nat.prime_of_mem_primeFactors hp.1⟩
      · intro p hp _
        have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
        positivity
    _ ≤ mediumPrimeBound := by
      simpa [mediumPrimeBound] using PrimeReciprocal.intervalSum_pow_fifty_le T hTlarge

def cosmeticEdges (G : GraphData) (T : ℕ) : Finset (ℕ × ℕ) :=
  G.toWeightedGraph.edges.filter fun e => G.highResidualPrimeSum T e ≤ 1

lemma highResidualPrimeSum_nonneg (G : GraphData) (T : ℕ) (e : ℕ × ℕ) :
    0 ≤ G.highResidualPrimeSum T e := by
  apply Finset.sum_nonneg
  intro p hp
  by_cases hdiv : p ∣ Overlap.reducedKernel e.1 e.2
  · rw [if_pos hdiv]
    have hpPrime := G.residualPrimes_prime (Finset.mem_filter.mp hp).1
    positivity
  · rw [if_neg hdiv]

lemma highKernelResidualPrimeSum_nonneg (G : GraphData) (T : ℕ) (e : ℕ × ℕ) :
    0 ≤ G.highKernelResidualPrimeSum T e := by
  apply Finset.sum_nonneg
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  positivity

lemma mediumPrimeSum_nonneg (T : ℕ) (e : ℕ × ℕ) :
    0 ≤ mediumPrimeSum T e := by
  apply Finset.sum_nonneg
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  positivity

lemma nonResidualLargePrimeSum_nonneg (G : GraphData) (T : ℕ) (e : ℕ × ℕ) :
    0 ≤ G.nonResidualLargePrimeSum T e := by
  apply Finset.sum_nonneg
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  positivity

lemma unsafeStoredPrimeSum_nonneg (A H : GraphData) (T : ℕ) (e : ℕ × ℕ) :
    0 ≤ A.unsafeStoredPrimeSum H T e := by
  apply Finset.sum_nonneg
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  positivity

lemma safeLargePrimeSum_nonneg (A H : GraphData) (T : ℕ) (e : ℕ × ℕ) :
    0 ≤ A.safeLargePrimeSum H T e := by
  apply Finset.sum_nonneg
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  positivity

lemma highResidualPrimeSum_eq_highKernelResidualPrimeSum (G : GraphData)
    (T : ℕ) {e : ℕ × ℕ} (hleft : e.1 ≠ 0) (hright : e.2 ≠ 0) :
    G.highResidualPrimeSum T e = G.highKernelResidualPrimeSum T e := by
  classical
  have hkernel : Overlap.reducedKernel e.1 e.2 ≠ 0 :=
    (Overlap.reducedKernel_pos (Nat.pos_of_ne_zero hleft)
      (Nat.pos_of_ne_zero hright)).ne'
  rw [highResidualPrimeSum, highKernelResidualPrimeSum]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpResidual, hpLarge⟩, hpDiv⟩
      exact ⟨Nat.mem_primeFactors.mpr
        ⟨G.residualPrimes_prime hpResidual, hpDiv, hkernel⟩, hpLarge, hpResidual⟩
    · rintro ⟨hpFactor, hpLarge, hpResidual⟩
      exact ⟨⟨hpResidual, hpLarge⟩, Nat.dvd_of_mem_primeFactors hpFactor⟩
  · intro p hp
    rfl

lemma largePrimeSum_le_partition (G : GraphData) (T : ℕ) (e : ℕ × ℕ) :
    Overlap.largePrimeSum (T : ℝ) e.1 e.2 ≤
      G.nonResidualLargePrimeSum T e + mediumPrimeSum T e +
        G.highKernelResidualPrimeSum T e := by
  classical
  simp only [Overlap.largePrimeSum, nonResidualLargePrimeSum, mediumPrimeSum,
    highKernelResidualPrimeSum, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hthreshold : (T : ℝ) ≤ (p : ℝ) ↔ T ≤ p := by norm_cast
  simp only [hthreshold]
  by_cases hpLarge : T ≤ p
  · by_cases hpResidual : p ∈ G.residualPrimes
    · by_cases hpHuge : T ^ 50 ≤ p
      · simp [hpLarge, hpResidual, hpHuge]
        split_ifs <;> positivity
      · have hpMedium : p < T ^ 50 := Nat.lt_of_not_ge hpHuge
        simp [hpLarge, hpResidual, hpHuge, hpMedium]
    · simp [hpLarge, hpResidual]
      positivity
  · simp [hpLarge]
    split_ifs <;> positivity

lemma five_le_nonResidualLargePrimeSum (G : GraphData) (T : ℕ)
    (hmedium : HasMediumPrimeBound T) {e : ℕ × ℕ}
    (hleft : e.1 ≠ 0) (hright : e.2 ≠ 0)
    (hlarge : exceptionalPrimeThreshold ≤ Overlap.largePrimeSum (T : ℝ) e.1 e.2)
    (hhigh : G.highResidualPrimeSum T e ≤ 1) :
    5 ≤ G.nonResidualLargePrimeSum T e := by
  have hpartition := G.largePrimeSum_le_partition T e
  have hmediumBound := hmedium e.1 e.2 hleft hright
  have hhighKernel : G.highKernelResidualPrimeSum T e ≤ 1 := by
    rw [← G.highResidualPrimeSum_eq_highKernelResidualPrimeSum T hleft hright]
    exact hhigh
  norm_num [exceptionalPrimeThreshold, mediumPrimeBound] at hlarge hmediumBound
  linarith

lemma nonResidualLargePrimeSum_le_safe_add_unsafe (A H : GraphData)
    (T : ℕ) (e : ℕ × ℕ) :
    H.nonResidualLargePrimeSum T e ≤
      A.safeLargePrimeSum H T e + A.unsafeStoredPrimeSum H T e := by
  classical
  simp only [nonResidualLargePrimeSum, safeLargePrimeSum, unsafeStoredPrimeSum,
    Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hpLarge : T ≤ p
  · by_cases hpResidual : p ∈ H.residualPrimes
    · simp [hpLarge, hpResidual]
      split_ifs <;> positivity
    · by_cases hpUnequal : p ∈ A.unequalNewPrimes H
      · simp [hpLarge, hpResidual, hpUnequal]
      · simp [hpLarge, hpResidual, hpUnequal]
  · simp [hpLarge]

lemma unsafeStoredPrimeSum_le_card_div (A H : GraphData) (T : ℕ)
    (hT : 1 ≤ T) (e : ℕ × ℕ) :
    A.unsafeStoredPrimeSum H T e ≤
      (A.unequalNewPrimes H).card / (T : ℝ) := by
  classical
  let selected := (Overlap.reducedKernel e.1 e.2).primeFactors.filter
    (fun p => T ≤ p ∧ p ∈ A.unequalNewPrimes H)
  have hterm : ∀ p ∈ selected, (1 / (p : ℝ)) ≤ 1 / (T : ℝ) := by
    intro p hp
    have hpLower := (Finset.mem_filter.mp hp).2.1
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpLower)
  have hcard : selected.card ≤ (A.unequalNewPrimes H).card := by
    apply Finset.card_le_card
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  calc
    A.unsafeStoredPrimeSum H T e = ∑ p ∈ selected, 1 / (p : ℝ) := rfl
    _ ≤ ∑ p ∈ selected, 1 / (T : ℝ) := Finset.sum_le_sum hterm
    _ = selected.card / (T : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (A.unequalNewPrimes H).card / (T : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      calc
        (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

lemma card_le_of_two_pow_le_pow_fifty {N T : ℕ} (hT : 20000 ≤ T)
    (hpow : 2 ^ N ≤ T ^ 50) : N ≤ T := by
  let n := T / 100
  have hn : 200 ≤ n := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    norm_num
    exact hT
  have hTn : T ≤ n ^ 2 := by
    have hupper := Nat.lt_mul_div_succ T (by norm_num : 0 < 100)
    change T < 100 * (n + 1) at hupper
    have : 100 * (n + 1) ≤ n ^ 2 := by nlinarith
    omega
  have hTtwo : T ≤ 2 ^ n := hTn.trans (sq_le_two_pow (by omega))
  have hpowT : T ^ 50 ≤ 2 ^ T := by
    calc
      T ^ 50 ≤ (2 ^ n) ^ 50 := pow_le_pow_left' hTtwo 50
      _ = 2 ^ (n * 50) := by rw [← pow_mul]
      _ ≤ 2 ^ T := by
        apply pow_le_pow_right₀ (by norm_num)
        have hlower := Nat.mul_div_le T 100
        change 100 * n ≤ T at hlower
        omega
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hpow.trans hpowT)

lemma sum_inv_sq_le_of_le {s : Finset ℕ} {T : ℕ} (hT : 1 ≤ T)
    (hs : ∀ p ∈ s, T ≤ p) :
    ∑ p ∈ s, 1 / (p : ℝ) ^ 2 ≤ 2 / (T : ℝ) := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  have hsubset : s ⊆ Finset.Ioo (T - 1) N := by
    intro p hp
    have hpLower := hs p hp
    exact Finset.mem_Ioo.mpr ⟨by omega, Finset.mem_range.mp (hN hp)⟩
  calc
    _ ≤ ∑ p ∈ Finset.Ioo (T - 1) N, 1 / (p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p hp hps
      positivity
    _ = ∑ p ∈ Finset.Ioo (T - 1) N, ((p : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [one_div]
    _ ≤ 2 / ((T - 1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le (T - 1) N
    _ = 2 / (T : ℝ) := by
      congr 1
      norm_cast
      omega

lemma padicValNat_ne_of_dvd_reducedKernel {p q r : ℕ} (hp : p.Prime)
    (hq : q ≠ 0) (hr : r ≠ 0) (hdiv : p ∣ Overlap.reducedKernel q r) :
    multiplicity p q ≠ multiplicity p r := by
  letI : Fact p.Prime := ⟨hp⟩
  have hkernel : Overlap.reducedKernel q r ≠ 0 :=
    (Overlap.reducedKernel_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hr)).ne'
  have hgcd : q.gcd r ≠ 0 := Nat.gcd_ne_zero_left hq
  have hidentity := congrArg (multiplicity p) (Overlap.gcd_sq_mul_reducedKernel q r)
  rw [padicValNat.mul (pow_ne_zero 2 hgcd) hkernel, padicValNat.pow,
    padicValNat.mul hq hr, padicValNat_gcd p hp hq hr] at hidentity
  have hkernelVal : multiplicity p (Overlap.reducedKernel q r) ≠ 0 :=
    (dvd_iff_padicValNat_ne_zero hkernel).mp hdiv
  intro heq
  omega

lemma dvd_reducedKernel_of_padicValNat_ne {p q r : ℕ} (hp : p.Prime)
    (hq : q ≠ 0) (hr : r ≠ 0)
    (hne : multiplicity p q ≠ multiplicity p r) :
    p ∣ Overlap.reducedKernel q r := by
  letI : Fact p.Prime := ⟨hp⟩
  have hkernel : Overlap.reducedKernel q r ≠ 0 :=
    (Overlap.reducedKernel_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hr)).ne'
  have hgcd : q.gcd r ≠ 0 := Nat.gcd_ne_zero_left hq
  have hidentity := congrArg (multiplicity p) (Overlap.gcd_sq_mul_reducedKernel q r)
  rw [padicValNat.mul (pow_ne_zero 2 hgcd) hkernel, padicValNat.pow,
    padicValNat.mul hq hr, padicValNat_gcd p hp hq hr] at hidentity
  apply (dvd_iff_padicValNat_ne_zero hkernel).mpr
  intro hzero
  omega

lemma padicValNat_leftStoredPart (G : GraphData) {p : ℕ} (hp : p ∈ G.primes) :
    multiplicity p G.leftStoredPart = G.leftExponent p := by
  have hpPrime := G.primes_prime p hp
  rw [← Nat.factorization_def G.leftStoredPart hpPrime]
  rw [leftStoredPart, Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single p]
    · simp [hpPrime.factorization_pow]
    · intro q hq hqp
      have hqPrime := G.primes_prime q hq
      rw [hqPrime.factorization_pow]
      simp [hqp]
    · simp [hp]
  · intro q hq
    exact pow_ne_zero _ (G.primes_prime q hq).ne_zero

lemma padicValNat_rightStoredPart (G : GraphData) {p : ℕ} (hp : p ∈ G.primes) :
    multiplicity p G.rightStoredPart = G.rightExponent p := by
  have hpPrime := G.primes_prime p hp
  rw [← Nat.factorization_def G.rightStoredPart hpPrime]
  rw [rightStoredPart, Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single p]
    · simp [hpPrime.factorization_pow]
    · intro q hq hqp
      have hqPrime := G.primes_prime q hq
      rw [hqPrime.factorization_pow]
      simp [hqp]
    · simp [hp]
  · intro q hq
    exact pow_ne_zero _ (G.primes_prime q hq).ne_zero

lemma padicValNat_leftStoredPart_eq_zero (G : GraphData) {p : ℕ}
    (hpPrime : p.Prime) (hp : p ∉ G.primes) :
    multiplicity p G.leftStoredPart = 0 := by
  rw [← Nat.factorization_def G.leftStoredPart hpPrime]
  rw [leftStoredPart, Nat.factorization_prod_apply]
  · apply Finset.sum_eq_zero
    intro q hq
    have hqPrime := G.primes_prime q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hp hq
    rw [hqPrime.factorization_pow]
    simp [hqp]
  · intro q hq
    exact pow_ne_zero _ (G.primes_prime q hq).ne_zero

lemma padicValNat_rightStoredPart_eq_zero (G : GraphData) {p : ℕ}
    (hpPrime : p.Prime) (hp : p ∉ G.primes) :
    multiplicity p G.rightStoredPart = 0 := by
  rw [← Nat.factorization_def G.rightStoredPart hpPrime]
  rw [rightStoredPart, Nat.factorization_prod_apply]
  · apply Finset.sum_eq_zero
    intro q hq
    have hqPrime := G.primes_prime q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hp hq
    rw [hqPrime.factorization_pow]
    simp [hqp]
  · intro q hq
    exact pow_ne_zero _ (G.primes_prime q hq).ne_zero

lemma gcd_eq_gcd_storedParts_of_residualPrimes_empty
    (G : GraphData) (hterminal : G.residualPrimes = ∅) {e : ℕ × ℕ}
    (he : e ∈ G.toWeightedGraph.edges) (hleft : e.1 ≠ 0) (hright : e.2 ≠ 0) :
    e.1.gcd e.2 = G.leftStoredPart.gcd G.rightStoredPart := by
  apply Nat.eq_of_factorization_eq
      (Nat.gcd_ne_zero_left hleft)
      (Nat.gcd_ne_zero_left G.leftStoredPart_pos.ne')
  intro p
  by_cases hpPrime : p.Prime
  · rw [Nat.factorization_def _ hpPrime, Nat.factorization_def _ hpPrime,
      padicValNat_gcd p hpPrime hleft hright,
      padicValNat_gcd p hpPrime G.leftStoredPart_pos.ne' G.rightStoredPart_pos.ne']
    by_cases hpStored : p ∈ G.primes
    · rw [← padicValNat_gcd p hpPrime hleft hright,
        G.edge_gcd_exact p hpStored e he,
        G.padicValNat_leftStoredPart hpStored,
        G.padicValNat_rightStoredPart hpStored]
    · have hpNotDvd : ¬p ∣ e.1.gcd e.2 := by
        intro hpDvd
        have hpFactor : p ∈ (e.1.gcd e.2).primeFactors :=
          Nat.mem_primeFactors.mpr
            ⟨hpPrime, hpDvd, Nat.gcd_ne_zero_left hleft⟩
        have hpResidual : p ∈ G.residualPrimes :=
          mem_residualPrimes.mpr ⟨e, he, hpFactor, hpStored⟩
        rw [hterminal] at hpResidual
        simp at hpResidual
      letI : Fact p.Prime := ⟨hpPrime⟩
      have hpGcdVal : multiplicity p (e.1.gcd e.2) = 0 := by
        simpa only [not_ne_iff] using
          mt (dvd_iff_padicValNat_ne_zero (Nat.gcd_ne_zero_left hleft)).mpr hpNotDvd
      rw [← padicValNat_gcd p hpPrime hleft hright, hpGcdVal,
        G.padicValNat_leftStoredPart_eq_zero hpPrime hpStored,
        G.padicValNat_rightStoredPart_eq_zero hpPrime hpStored]
      simp
  · simp [Nat.factorization_eq_zero_of_not_prime, hpPrime]

lemma IsGCDSubgraph.leftStoredPart_eq_of_primes_eq {K H : GraphData}
    (hKH : IsGCDSubgraph K H) (hprimes : K.primes = H.primes) :
    K.leftStoredPart = H.leftStoredPart := by
  unfold leftStoredPart
  apply Finset.prod_congr hprimes
  intro p hp
  rw [hKH.leftExponent_eq p (hprimes ▸ hp)]

lemma IsGCDSubgraph.rightStoredPart_eq_of_primes_eq {K H : GraphData}
    (hKH : IsGCDSubgraph K H) (hprimes : K.primes = H.primes) :
    K.rightStoredPart = H.rightStoredPart := by
  unfold rightStoredPart
  apply Finset.prod_congr hprimes
  intro p hp
  rw [hKH.rightExponent_eq p (hprimes ▸ hp)]

lemma IsGCDSubgraph.leftCofactor_eq_of_primes_eq {K H : GraphData}
    (hKH : IsGCDSubgraph K H) (hprimes : K.primes = H.primes) (v : ℕ) :
    K.leftCofactor v = H.leftCofactor v := by
  simp only [leftCofactor, hKH.leftStoredPart_eq_of_primes_eq hprimes]

lemma IsGCDSubgraph.rightCofactor_eq_of_primes_eq {K H : GraphData}
    (hKH : IsGCDSubgraph K H) (hprimes : K.primes = H.primes) (w : ℕ) :
    K.rightCofactor w = H.rightCofactor w := by
  simp only [rightCofactor, hKH.rightStoredPart_eq_of_primes_eq hprimes]

lemma safeLargePrimeSum_le_cofactorLargePrimeSum (A H K : GraphData) (T : ℕ)
    (hTlarge : 10 ^ 2000 < T)
    (hAprimes : A.primes ⊆ Finset.Icc 1 (10 ^ 2000))
    (hKH : IsGCDSubgraph K H)
    {e : ℕ × ℕ} (he : e ∈ K.toWeightedGraph.edges)
    (hleft : e.1 ≠ 0) (hright : e.2 ≠ 0) :
    A.safeLargePrimeSum H T e ≤
      Overlap.largePrimeSum (T : ℝ) (K.leftCofactor e.1) (K.rightCofactor e.2) := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpData := Finset.mem_filter.mp hp
    have hpFactor := hpData.1
    have hpLarge := hpData.2.1
    have hpNotResidual := hpData.2.2.1
    have hpNotUnequal := hpData.2.2.2
    have hpPrime := Nat.prime_of_mem_primeFactors hpFactor
    have hpValNe := padicValNat_ne_of_dvd_reducedKernel hpPrime hleft hright
      (Nat.dvd_of_mem_primeFactors hpFactor)
    have heLeft := K.toWeightedGraph.edge_fst_mem e he
    have heRight := K.toWeightedGraph.edge_snd_mem e he
    have hleftCofactor := K.leftCofactor_ne_zero heLeft hleft
    have hrightCofactor := K.rightCofactor_ne_zero heRight hright
    have hstoredValEq : multiplicity p K.leftStoredPart =
        multiplicity p K.rightStoredPart := by
      by_cases hpK : p ∈ K.primes
      · have hpH : p ∈ H.primes := by
          rcases Finset.mem_union.mp (hKH.primes_control hpK) with hpH | hpResidual
          · exact hpH
          · exact False.elim (hpNotResidual hpResidual)
        have hpNotA : p ∉ A.primes := by
          intro hpA
          have hpSmall := (Finset.mem_Icc.mp (hAprimes hpA)).2
          omega
        have hexponents : H.leftExponent p = H.rightExponent p := by
          by_contra hne
          exact hpNotUnequal (mem_unequalNewPrimes.mpr ⟨hpH, hpNotA, hne⟩)
        rw [K.padicValNat_leftStoredPart hpK, K.padicValNat_rightStoredPart hpK,
          hKH.leftExponent_eq p hpH, hKH.rightExponent_eq p hpH, hexponents]
      · rw [K.padicValNat_leftStoredPart_eq_zero hpPrime hpK,
          K.padicValNat_rightStoredPart_eq_zero hpPrime hpK]
    letI : Fact p.Prime := ⟨hpPrime⟩
    have hleftVal := congrArg (multiplicity p)
      (K.leftStoredPart_mul_leftCofactor heLeft)
    rw [padicValNat.mul K.leftStoredPart_pos.ne' hleftCofactor] at hleftVal
    have hrightVal := congrArg (multiplicity p)
      (K.rightStoredPart_mul_rightCofactor heRight)
    rw [padicValNat.mul K.rightStoredPart_pos.ne' hrightCofactor] at hrightVal
    have hcofactorValNe : multiplicity p (K.leftCofactor e.1) ≠
        multiplicity p (K.rightCofactor e.2) := by
      intro heq
      apply hpValNe
      omega
    have hpCofactorKernel : p ∣ Overlap.reducedKernel (K.leftCofactor e.1)
        (K.rightCofactor e.2) :=
      dvd_reducedKernel_of_padicValNat_ne hpPrime hleftCofactor hrightCofactor
        hcofactorValNe
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hpPrime, hpCofactorKernel, ?_⟩, ?_⟩
    · exact (Overlap.reducedKernel_pos (Nat.pos_of_ne_zero hleftCofactor)
        (Nat.pos_of_ne_zero hrightCofactor)).ne'
    · exact_mod_cast hpLarge
  · intro p hp hnot
    have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    positivity

lemma kernelPrimeEdges_edgeMass_le_of_concentrated (G : GraphData) (p k : ℕ)
    (hp : p.Prime) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hleft : 1 - (10 ^ 40 : ℝ) / p ≤ G.leftValuationFraction p k)
    (hright : 1 - (10 ^ 40 : ℝ) / p ≤ G.rightValuationFraction p k) :
    (G.restrictEdges (G.kernelPrimeEdges p)).toWeightedGraph.edgeMass ≤
      2 * ((10 ^ 40 : ℝ) / p) *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) := by
  classical
  let leftEdges := G.toWeightedGraph.edges.filter fun e => multiplicity p e.1 ≠ k
  let rightEdges := G.toWeightedGraph.edges.filter fun e => multiplicity p e.2 ≠ k
  have hleftEdgeMass :
      (G.restrictEdges leftEdges).toWeightedGraph.edgeMass =
        (G.induced (G.leftOutsideValuationFiber p k)
          G.toWeightedGraph.right).toWeightedGraph.edgeMass := by
    rw [G.restrictEdges_filtered_edgeMass]
    simp only [WeightedGraph.edgeMass, GraphData.induced, WeightedGraph.induced]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    simp [leftOutsideValuationFiber, G.toWeightedGraph.edge_fst_mem e he,
      G.toWeightedGraph.edge_snd_mem e he]
  have hrightEdgeMass :
      (G.restrictEdges rightEdges).toWeightedGraph.edgeMass =
        (G.induced G.toWeightedGraph.left
          (G.rightOutsideValuationFiber p k)).toWeightedGraph.edgeMass := by
    rw [G.restrictEdges_filtered_edgeMass]
    simp only [WeightedGraph.edgeMass, GraphData.induced, WeightedGraph.induced]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    simp [rightOutsideValuationFiber, G.toWeightedGraph.edge_fst_mem e he,
      G.toWeightedGraph.edge_snd_mem e he]
  have hcover : (G.restrictEdges (G.kernelPrimeEdges p)).toWeightedGraph.edgeMass ≤
      (G.restrictEdges leftEdges).toWeightedGraph.edgeMass +
        (G.restrictEdges rightEdges).toWeightedGraph.edgeMass := by
    simp only [kernelPrimeEdges]
    rw [G.restrictEdges_filtered_edgeMass, G.restrictEdges_filtered_edgeMass,
      G.restrictEdges_filtered_edgeMass]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    let edgeWeight := G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2
    have hweight : 0 ≤ edgeWeight :=
      mul_nonneg (G.toWeightedGraph.weight_nonneg e.1)
        (G.toWeightedGraph.weight_nonneg e.2)
    by_cases hkernel : p ∣ Overlap.reducedKernel e.1 e.2
    · have hne := padicValNat_ne_of_dvd_reducedKernel hp
        (hleftNonzero e.1 (G.toWeightedGraph.edge_fst_mem e he))
        (hrightNonzero e.2 (G.toWeightedGraph.edge_snd_mem e he)) hkernel
      by_cases hleftOutside : multiplicity p e.1 ≠ k
      · simp only [hkernel, if_true]
        split_ifs <;> dsimp [edgeWeight] at hweight ⊢ <;> linarith
      · have hrightOutside : multiplicity p e.2 ≠ k := by
          intro heq
          exact hne ((not_not.mp hleftOutside).trans heq.symm)
        simp [hkernel, hleftOutside, hrightOutside]
    · simp only [hkernel, if_false]
      split_ifs <;> dsimp [edgeWeight] at hweight ⊢ <;> linarith
  have hleftMassPos := G.leftMass_pos_of_edgeMass_pos hedge
  have hrightMassPos := G.rightMass_pos_of_edgeMass_pos hedge
  have hleftOutside : G.toWeightedGraph.leftMass - G.leftValuationMass p k ≤
      (10 ^ 40 : ℝ) / p * G.toWeightedGraph.leftMass := by
    rw [leftValuationFraction] at hleft
    have hscaled := (le_div_iff₀ hleftMassPos).mp hleft
    linarith
  have hrightOutside : G.toWeightedGraph.rightMass - G.rightValuationMass p k ≤
      (10 ^ 40 : ℝ) / p * G.toWeightedGraph.rightMass := by
    rw [rightValuationFraction] at hright
    have hscaled := (le_div_iff₀ hrightMassPos).mp hright
    linarith
  have hleftBound : (G.restrictEdges leftEdges).toWeightedGraph.edgeMass ≤
      (10 ^ 40 : ℝ) / p *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) := by
    rw [hleftEdgeMass]
    calc
      _ ≤ (G.induced (G.leftOutsideValuationFiber p k)
          G.toWeightedGraph.right).toWeightedGraph.leftMass *
          (G.induced (G.leftOutsideValuationFiber p k)
            G.toWeightedGraph.right).toWeightedGraph.rightMass :=
        (G.induced (G.leftOutsideValuationFiber p k)
          G.toWeightedGraph.right).toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
      _ = (G.toWeightedGraph.leftMass - G.leftValuationMass p k) *
          G.toWeightedGraph.rightMass := by
        rw [G.induced_leftOutsideValuationFiber_leftMass]
        simp [GraphData.induced, WeightedGraph.induced, WeightedGraph.rightMass]
      _ ≤ ((10 ^ 40 : ℝ) / p * G.toWeightedGraph.leftMass) *
          G.toWeightedGraph.rightMass :=
        mul_le_mul_of_nonneg_right hleftOutside G.toWeightedGraph.rightMass_nonneg
      _ = _ := by ring
  have hrightBound : (G.restrictEdges rightEdges).toWeightedGraph.edgeMass ≤
      (10 ^ 40 : ℝ) / p *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) := by
    rw [hrightEdgeMass]
    calc
      _ ≤ (G.induced G.toWeightedGraph.left
          (G.rightOutsideValuationFiber p k)).toWeightedGraph.leftMass *
          (G.induced G.toWeightedGraph.left
            (G.rightOutsideValuationFiber p k)).toWeightedGraph.rightMass :=
        (G.induced G.toWeightedGraph.left
          (G.rightOutsideValuationFiber p k)).toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
      _ = G.toWeightedGraph.leftMass *
          (G.toWeightedGraph.rightMass - G.rightValuationMass p k) := by
        rw [G.induced_rightOutsideValuationFiber_rightMass]
        simp [GraphData.induced, WeightedGraph.induced, WeightedGraph.leftMass]
      _ ≤ G.toWeightedGraph.leftMass *
          ((10 ^ 40 : ℝ) / p * G.toWeightedGraph.rightMass) :=
        mul_le_mul_of_nonneg_left hrightOutside G.toWeightedGraph.leftMass_nonneg
      _ = _ := by ring
  calc
    _ ≤ (G.restrictEdges leftEdges).toWeightedGraph.edgeMass +
        (G.restrictEdges rightEdges).toWeightedGraph.edgeMass := hcover
    _ ≤ (10 ^ 40 : ℝ) / p *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) +
        (10 ^ 40 : ℝ) / p *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) :=
      add_le_add hleftBound hrightBound
    _ = _ := by ring

lemma weighted_highResidualPrimeSum_le (G : GraphData) (T : ℕ)
    (hT : 1 ≤ T) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hflat : G.flatResidualPrimes = ∅) :
    ∑ e ∈ G.toWeightedGraph.edges,
        G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 *
          G.highResidualPrimeSum T e ≤
      4 * (10 ^ 40 : ℝ) / (T : ℝ) ^ 50 *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) := by
  classical
  let highPrimes := G.residualPrimes.filter fun p => T ^ 50 ≤ p
  have htail : ∑ p ∈ highPrimes, 1 / (p : ℝ) ^ 2 ≤
      2 / (T : ℝ) ^ 50 := by
    have hbound := sum_inv_sq_le_of_le (s := highPrimes) (T := T ^ 50)
      (one_le_pow₀ hT) (by
        intro p hp
        exact (Finset.mem_filter.mp hp).2)
    simpa [Nat.cast_pow] using hbound
  have hprimeBound : ∀ p ∈ highPrimes,
      (∑ e ∈ G.toWeightedGraph.edges,
        G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 *
          (if p ∣ Overlap.reducedKernel e.1 e.2 then 1 / (p : ℝ) else 0)) ≤
        (2 * (10 ^ 40 : ℝ) *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) *
            (1 / (p : ℝ) ^ 2) := by
    intro p hpHigh
    have hpResidual := (Finset.mem_filter.mp hpHigh).1
    have hpPrime := G.residualPrimes_prime hpResidual
    have hpSharp : p ∈ G.sharpResidualPrimes := by
      by_contra hpNotSharp
      have hpFlat : p ∈ G.flatResidualPrimes := by
        apply mem_flatResidualPrimes.mpr
        refine ⟨hpResidual, ?_⟩
        intro hexists
        exact hpNotSharp (mem_sharpResidualPrimes.mpr ⟨hpResidual, hexists⟩)
      rw [hflat] at hpFlat
      simp at hpFlat
    obtain ⟨k, hleft, hright⟩ := (mem_sharpResidualPrimes.mp hpSharp).2
    have hkernelBound := G.kernelPrimeEdges_edgeMass_le_of_concentrated p k hpPrime
      hedge hleftNonzero hrightNonzero hleft hright
    have hkernelMass :
        (∑ e ∈ G.toWeightedGraph.edges,
          if p ∣ Overlap.reducedKernel e.1 e.2 then
            G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 else 0) =
          (G.restrictEdges (G.kernelPrimeEdges p)).toWeightedGraph.edgeMass := by
      symm
      simpa [kernelPrimeEdges] using
        G.restrictEdges_filtered_edgeMass
          (fun e => p ∣ Overlap.reducedKernel e.1 e.2)
    have hpReal : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    calc
      _ = (1 / (p : ℝ)) *
          (G.restrictEdges (G.kernelPrimeEdges p)).toWeightedGraph.edgeMass := by
        rw [← hkernelMass]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hdiv : p ∣ Overlap.reducedKernel e.1 e.2
        · simp [hdiv]
          ring
        · simp [hdiv]
      _ ≤ (1 / (p : ℝ)) *
          (2 * ((10 ^ 40 : ℝ) / p) *
            (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) :=
        mul_le_mul_of_nonneg_left hkernelBound (by positivity)
      _ = (2 * (10 ^ 40 : ℝ) *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) *
            (1 / (p : ℝ) ^ 2) := by
        field_simp [hpReal.ne']
  calc
    _ = ∑ p ∈ highPrimes,
        ∑ e ∈ G.toWeightedGraph.edges,
          G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 *
            (if p ∣ Overlap.reducedKernel e.1 e.2 then 1 / (p : ℝ) else 0) := by
      simp only [highResidualPrimeSum, highPrimes]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ highPrimes,
        (2 * (10 ^ 40 : ℝ) *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) *
            (1 / (p : ℝ) ^ 2) := by
      exact Finset.sum_le_sum hprimeBound
    _ = (2 * (10 ^ 40 : ℝ) *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) *
        (∑ p ∈ highPrimes, 1 / (p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ (2 * (10 ^ 40 : ℝ) *
          (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass)) *
        (2 / (T : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left htail (mul_nonneg (by positivity)
        (mul_nonneg G.toWeightedGraph.leftMass_nonneg
          G.toWeightedGraph.rightMass_nonneg))
    _ = 4 * (10 ^ 40 : ℝ) / (T : ℝ) ^ 50 *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) := by ring

lemma weighted_highResidualPrimeSum_le_edgeMass_div (G : GraphData) (T : ℕ)
    (hT : 1 ≤ T) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hflat : G.flatResidualPrimes = ∅)
    (hdensity : ((10 : ℝ) / T) ^ 50 ≤ G.toWeightedGraph.density) :
    ∑ e ∈ G.toWeightedGraph.edges,
        G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2 *
          G.highResidualPrimeSum T e ≤ G.toWeightedGraph.edgeMass / 100 := by
  have hmean := G.weighted_highResidualPrimeSum_le T hT hedge hleftNonzero
    hrightNonzero hflat
  have hcoefficient : 4 * (10 ^ 40 : ℝ) / (T : ℝ) ^ 50 ≤
      G.toWeightedGraph.density / 100 := by
    calc
      _ ≤ ((10 : ℝ) / T) ^ 50 / 100 := by
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        rw [div_pow]
        field_simp [hT0]
        norm_num
      _ ≤ G.toWeightedGraph.density / 100 :=
        div_le_div_of_nonneg_right hdensity (by norm_num)
  have hproduct : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  calc
    _ ≤ 4 * (10 ^ 40 : ℝ) / (T : ℝ) ^ 50 *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) := hmean
    _ ≤ G.toWeightedGraph.density / 100 *
        (G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass) :=
      mul_le_mul_of_nonneg_right hcoefficient hproduct.le
    _ = G.toWeightedGraph.edgeMass / 100 := by
      rw [← G.toWeightedGraph.density_mul_masses hproduct.ne']
      ring

theorem exists_cosmeticRestriction (G : GraphData) (T : ℕ)
    (hT : 1 ≤ T) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hflat : G.flatResidualPrimes = ∅)
    (hdensity : ((10 : ℝ) / T) ^ 50 ≤ G.toWeightedGraph.density) :
    ∃ H : GraphData,
      H = G.restrictEdges (G.cosmeticEdges T) ∧
      IsGCDSubgraph H G ∧
      H.primes = G.primes ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (99 / 100 : ℝ) * G.toWeightedGraph.edgeMass ≤
        H.toWeightedGraph.edgeMass ∧
      G.quality / 2 ≤ H.quality ∧
      ∀ e ∈ H.toWeightedGraph.edges, G.highResidualPrimeSum T e ≤ 1 := by
  classical
  let H := G.restrictEdges (G.cosmeticEdges T)
  let edgeWeight : ℕ × ℕ → ℝ := fun e =>
    G.toWeightedGraph.weight e.1 * G.toWeightedGraph.weight e.2
  let good : ℕ × ℕ → Prop := fun e => G.highResidualPrimeSum T e ≤ 1
  have hmean := G.weighted_highResidualPrimeSum_le_edgeMass_div T hT hedge
    hleftNonzero hrightNonzero hflat hdensity
  have hbad : ∑ e ∈ G.toWeightedGraph.edges.filter (fun e => ¬ good e), edgeWeight e ≤
      ∑ e ∈ G.toWeightedGraph.edges,
        edgeWeight e * G.highResidualPrimeSum T e := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e he
    have hweight : 0 ≤ edgeWeight e :=
      mul_nonneg (G.toWeightedGraph.weight_nonneg e.1)
        (G.toWeightedGraph.weight_nonneg e.2)
    by_cases hgood : good e
    · simp only [hgood, not_true_eq_false, if_false]
      exact mul_nonneg hweight (G.highResidualPrimeSum_nonneg T e)
    · simp only [hgood, not_false_eq_true, if_true]
      have hsum : 1 < G.highResidualPrimeSum T e := lt_of_not_ge hgood
      calc
        edgeWeight e = edgeWeight e * 1 := by ring
        _ ≤ edgeWeight e * G.highResidualPrimeSum T e :=
          mul_le_mul_of_nonneg_left hsum.le hweight
  have hpartition := Finset.sum_filter_add_sum_filter_not G.toWeightedGraph.edges
    good edgeWeight
  have hHmass : H.toWeightedGraph.edgeMass =
      ∑ e ∈ G.toWeightedGraph.edges.filter good, edgeWeight e := by
    change (G.restrictEdges (G.cosmeticEdges T)).toWeightedGraph.edgeMass = _
    simp only [cosmeticEdges, good]
    rw [G.restrictEdges_filtered_edgeMass, Finset.sum_filter]
  have hedgeRetained : (99 / 100 : ℝ) * G.toWeightedGraph.edgeMass ≤
      H.toWeightedGraph.edgeMass := by
    rw [hHmass]
    have hbad' : ∑ e ∈ G.toWeightedGraph.edges.filter (fun e => ¬ good e),
        edgeWeight e ≤ G.toWeightedGraph.edgeMass / 100 := hbad.trans hmean
    have hpartition' : (∑ e ∈ G.toWeightedGraph.edges.filter good, edgeWeight e) +
        (∑ e ∈ G.toWeightedGraph.edges.filter (fun e => ¬ good e), edgeWeight e) =
          G.toWeightedGraph.edgeMass := by
      calc
        _ = ∑ e ∈ G.toWeightedGraph.edges, edgeWeight e := hpartition
        _ = G.toWeightedGraph.edgeMass := rfl
    linarith [hpartition']
  have hHedge : 0 < H.toWeightedGraph.edgeMass :=
    lt_of_lt_of_le (mul_pos (by norm_num) hedge) hedgeRetained
  have hedgeRatio : (99 / 100 : ℝ) ≤
      H.toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass := by
    exact (le_div_iff₀ hedge).2 hedgeRetained
  have hratioNonneg : 0 ≤ H.toWeightedGraph.edgeMass /
      G.toWeightedGraph.edgeMass := div_nonneg H.toWeightedGraph.edgeMass_nonneg hedge.le
  have hpow : (1 / 2 : ℝ) ≤
      (H.toWeightedGraph.edgeMass / G.toWeightedGraph.edgeMass) ^ 10 := by
    calc
      (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hedgeRatio 10
  have hqualityRatio := G.restrictEdges_quality_ratio (G.cosmeticEdges T) hedge
  have hquality : G.quality / 2 ≤ H.quality := by
    have hratio : (1 / 2 : ℝ) ≤ H.quality / G.quality := by
      rw [show H = G.restrictEdges (G.cosmeticEdges T) by rfl]
      rw [hqualityRatio]
      exact hpow
    have hqualityPos := G.quality_pos_of_edgeMass_pos hedge
    have := (le_div_iff₀ hqualityPos).mp hratio
    nlinarith
  refine ⟨H, rfl, G.restrictEdges_isGCDSubgraph (G.cosmeticEdges T), rfl,
    hHedge, hedgeRetained, hquality, ?_⟩
  intro e he
  have heCosmetic := (Finset.mem_inter.mp he).2
  exact (Finset.mem_filter.mp heCosmetic).2

theorem exists_goodGCDSubgraph (G : GraphData) (T : ℕ)
    (hGprimes : G.primes = ∅)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hTlarge : 10 ^ 2000 < T)
    (hlarge : ∀ e ∈ G.toWeightedGraph.edges,
      exceptionalPrimeThreshold ≤ Overlap.largePrimeSum (T : ℝ) e.1 e.2) :
    ∃ L : GraphData,
      IsGCDSubgraph L G ∧
      L.residualPrimes = ∅ ∧
      0 < L.toWeightedGraph.edgeMass ∧
      (∀ v ∈ L.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ L.toWeightedGraph.right, w ≠ 0) ∧
      (∀ v ∈ L.toWeightedGraph.left,
        (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.rightMass ≤
          L.toWeightedGraph.leftDegreeMass v) ∧
      (∀ w ∈ L.toWeightedGraph.right,
        (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.leftMass ≤
          L.toWeightedGraph.rightDegreeMass w) ∧
      (((T : ℝ) / 10) ^ 50 * G.toWeightedGraph.density *
          (1 / 10 ^ (10 ^ 3000) : ℝ) * G.quality ≤ L.quality ∨
        ((1 / 10 ^ (10 ^ 3000) : ℝ) / 2 * G.quality ≤ L.quality ∧
          ∀ e ∈ L.toWeightedGraph.edges,
            4 ≤ Overlap.largePrimeSum (T : ℝ)
              (L.leftCofactor e.1) (L.rightCofactor e.2))) := by
  let smallLoss : ℝ := 1 / 10 ^ (10 ^ 3000)
  have hmedium : HasMediumPrimeBound T := hasMediumPrimeBound_of_large T hTlarge
  obtain ⟨A, H, K₀, hAsmall, hAG, hAprimes, hHsmall, hHflat, hHA, hHG,
      hHedge, hHleft, hHright, hK₀terminal, hK₀H, hK₀G, hK₀edge,
      hK₀left, hK₀right, hHquality, hHdensityQuality, hK₀quality⟩ :=
    G.exists_terminal_threeStageGCDSubgraph hedge hleftNonzero hrightNonzero
  let N := (A.unequalNewPrimes H).card
  let threshold := ((T : ℝ) / 10) ^ 50 * G.toWeightedGraph.density *
    smallLoss * G.quality
  by_cases hqualityCase : threshold ≤ H.quality
  · obtain ⟨L, hLK, hLprimes, hLedge, hLleft, hLright, hLdensity,
        hLquality, hLleftDegree, hLrightDegree⟩ :=
      K₀.exists_highDegree_qualityCore hK₀edge hK₀left hK₀right
    have hLterminal : L.residualPrimes = ∅ := by
      apply Finset.subset_empty.mp
      rw [← hK₀terminal]
      exact hLK.residualPrimes_subset
    refine ⟨L, hLK.trans hK₀G, hLterminal, hLedge, hLleft, hLright,
      hLleftDegree, hLrightDegree, Or.inl ?_⟩
    exact hqualityCase.trans (hK₀quality.trans hLquality)
  · have hqualityLow : H.quality < threshold := lt_of_not_ge hqualityCase
    have hTone : 1 ≤ T := by omega
    have hTreal : (0 : ℝ) < T := by positivity
    have hGproduct : 0 < G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
      lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
    have hGdensity : 0 < G.toWeightedGraph.density := div_pos hedge hGproduct
    have hGquality := G.quality_pos_of_edgeMass_pos hedge
    have hHproduct : 0 < H.toWeightedGraph.leftMass * H.toWeightedGraph.rightMass :=
      lt_of_lt_of_le hHedge H.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
    have hHdensity : 0 < H.toWeightedGraph.density := div_pos hHedge hHproduct
    have hXpos : 0 < smallLoss * G.toWeightedGraph.density * G.quality := by
      exact mul_pos (mul_pos (by positivity) hGdensity) hGquality
    have hbaseDensity : smallLoss * G.toWeightedGraph.density * G.quality ≤
        H.toWeightedGraph.density * H.quality := by
      calc
        _ ≤ (2 : ℝ) ^ N * (smallLoss * G.toWeightedGraph.density * G.quality) :=
          le_mul_of_one_le_left hXpos.le (one_le_pow₀ (by norm_num))
        _ = (2 : ℝ) ^ (A.unequalNewPrimes H).card * smallLoss *
            G.toWeightedGraph.density * G.quality := by
          dsimp [N]
          simp only [mul_assoc]
        _ ≤ H.toWeightedGraph.density * H.quality := by
          change (2 : ℝ) ^ (A.unequalNewPrimes H).card * smallLoss *
            G.toWeightedGraph.density * G.quality ≤
              H.toWeightedGraph.density * H.quality at hHdensityQuality
          exact hHdensityQuality
    have hscalePos : 0 < ((T : ℝ) / 10) ^ 50 := by positivity
    have hHqualityUpper : H.quality < ((T : ℝ) / 10) ^ 50 *
        (smallLoss * G.toWeightedGraph.density * G.quality) := by
      simpa [threshold, mul_assoc, mul_left_comm, mul_comm] using hqualityLow
    have hscaledDensity :
        smallLoss * G.toWeightedGraph.density * G.quality <
          (H.toWeightedGraph.density * ((T : ℝ) / 10) ^ 50) *
            (smallLoss * G.toWeightedGraph.density * G.quality) := by
      calc
        _ ≤ H.toWeightedGraph.density * H.quality := hbaseDensity
        _ < H.toWeightedGraph.density *
            (((T : ℝ) / 10) ^ 50 *
              (smallLoss * G.toWeightedGraph.density * G.quality)) :=
          mul_lt_mul_of_pos_left hHqualityUpper hHdensity
        _ = _ := by simp only [mul_assoc]
    have honeDensity : 1 < H.toWeightedGraph.density * ((T : ℝ) / 10) ^ 50 := by
      apply lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hscaledDensity) hXpos.le
    have hcosmeticDensity : ((10 : ℝ) / T) ^ 50 ≤ H.toWeightedGraph.density := by
      have hreciprocal : ((10 : ℝ) / T) ^ 50 =
          1 / (((T : ℝ) / 10) ^ 50) := by
        field_simp [hTreal.ne']
      rw [hreciprocal]
      exact (le_of_lt ((div_lt_iff₀ hscalePos).2 (by
        simpa [mul_comm] using honeDensity)))
    obtain ⟨J, hJdef, hJH, hJprimes, hJedge, hJedgeRetained, hJquality,
        hJcosmetic⟩ :=
      H.exists_cosmeticRestriction T hTone hHedge hHleft hHright hHflat
        hcosmeticDensity
    have hJleft : ∀ v ∈ J.toWeightedGraph.left, v ≠ 0 := by
      rw [hJdef]
      exact hHleft
    have hJright : ∀ w ∈ J.toWeightedGraph.right, w ≠ 0 := by
      rw [hJdef]
      exact hHright
    have hJsmall : J.smallResidualPrimes = ∅ := by
      apply Finset.subset_empty.mp
      rw [← hHsmall]
      exact smallResidualPrimes_subset_of_residualPrimes_subset hJH.residualPrimes_subset
    obtain ⟨K, hKterminal, hKJ, hKedge, hKleft, hKright, hKquality⟩ :=
      J.exists_terminal_sharpResidualPrimes_empty hJsmall hJedge hJleft hJright
    have hKH : IsGCDSubgraph K H := hKJ.trans hJH
    have hKG : IsGCDSubgraph K G := hKH.trans hHG
    have hAprimesSmall : A.primes ⊆ Finset.Icc 1 (10 ^ 2000) := by
      intro p hp
      rcases Finset.mem_union.mp (hAprimes hp) with hpG | hpSmall
      · rw [hGprimes] at hpG
        simp at hpG
      · exact hpSmall
    have hGdensityOne := G.toWeightedGraph.density_le_one_of_edgeMass_pos hedge
    change (2 : ℝ) ^ N * smallLoss * G.quality ≤ H.quality at hHquality
    have hYpos : 0 < smallLoss * G.quality := mul_pos (by positivity) hGquality
    have htwoPowReal : (2 : ℝ) ^ N < (T : ℝ) ^ 50 := by
      have hlower : (2 : ℝ) ^ N * (smallLoss * G.quality) ≤ H.quality := by
        simpa only [mul_assoc] using hHquality
      have hupper : H.quality <
          ((((T : ℝ) / 10) ^ 50 * G.toWeightedGraph.density) *
            (smallLoss * G.quality)) := by
        simpa [threshold, mul_assoc] using hqualityLow
      have hcancel : (2 : ℝ) ^ N <
          ((T : ℝ) / 10) ^ 50 * G.toWeightedGraph.density := by
        exact lt_of_mul_lt_mul_right (hlower.trans_lt hupper) hYpos.le
      calc
        (2 : ℝ) ^ N < ((T : ℝ) / 10) ^ 50 * G.toWeightedGraph.density := hcancel
        _ ≤ ((T : ℝ) / 10) ^ 50 := by
          exact mul_le_of_le_one_right (by positivity) hGdensityOne
        _ ≤ (T : ℝ) ^ 50 := by
          apply pow_le_pow_left₀ (by positivity) (by
            apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).2
            nlinarith [hTreal]) 50
    have htwoPowNat : 2 ^ N ≤ T ^ 50 := by
      exact_mod_cast (Nat.le_of_lt (by exact_mod_cast htwoPowReal : 2 ^ N < T ^ 50))
    have hTtwentyThousand : 20000 ≤ T := by
      have : 20000 < 10 ^ 2000 := by
        set_option exponentiation.threshold 3000 in
          norm_num
      omega
    have hNleT : N ≤ T := card_le_of_two_pow_le_pow_fifty hTtwentyThousand htwoPowNat
    have hunsafeBound : ∀ e : ℕ × ℕ,
        A.unsafeStoredPrimeSum H T e ≤ 1 := by
      intro e
      calc
        A.unsafeStoredPrimeSum H T e ≤ N / (T : ℝ) := by
          simpa [N] using A.unsafeStoredPrimeSum_le_card_div H T hTone e
        _ ≤ 1 := by
          exact (div_le_one₀ hTreal).2 (by exact_mod_cast hNleT)
    have hKcofactor : ∀ e ∈ K.toWeightedGraph.edges,
        4 ≤ Overlap.largePrimeSum (T : ℝ)
          (K.leftCofactor e.1) (K.rightCofactor e.2) := by
      intro e he
      have heJ := hKJ.edges_subset he
      have heH := hJH.edges_subset heJ
      have heG := hHG.edges_subset heH
      have heLeft := hKleft e.1 (K.toWeightedGraph.edge_fst_mem e he)
      have heRight := hKright e.2 (K.toWeightedGraph.edge_snd_mem e he)
      have hnonResidual : 5 ≤ H.nonResidualLargePrimeSum T e :=
        H.five_le_nonResidualLargePrimeSum T hmedium heLeft heRight
          (hlarge e heG) (hJcosmetic e heJ)
      have hpartition := A.nonResidualLargePrimeSum_le_safe_add_unsafe H T e
      have hsafe : 4 ≤ A.safeLargePrimeSum H T e := by
        linarith [hunsafeBound e]
      exact hsafe.trans (A.safeLargePrimeSum_le_cofactorLargePrimeSum H K T
        hTlarge hAprimesSmall hKH he heLeft heRight)
    obtain ⟨L, hLK, hLprimes, hLedge, hLleft, hLright, hLdensity,
        hLquality, hLleftDegree, hLrightDegree⟩ :=
      K.exists_highDegree_qualityCore hKedge hKleft hKright
    have hLterminal : L.residualPrimes = ∅ := by
      apply Finset.subset_empty.mp
      rw [← hKterminal]
      exact hLK.residualPrimes_subset
    have hLcofactor : ∀ e ∈ L.toWeightedGraph.edges,
        4 ≤ Overlap.largePrimeSum (T : ℝ)
          (L.leftCofactor e.1) (L.rightCofactor e.2) := by
      intro e he
      have hbound := hKcofactor e (hLK.edges_subset he)
      rwa [← hLK.leftCofactor_eq_of_primes_eq hLprimes,
        ← hLK.rightCofactor_eq_of_primes_eq hLprimes] at hbound
    have hcaseTwoQuality : smallLoss / 2 * G.quality ≤ L.quality := by
      calc
        smallLoss / 2 * G.quality ≤ H.quality / 2 := by
          have hbase : smallLoss * G.quality ≤ H.quality := by
            calc
              _ ≤ (2 : ℝ) ^ N * (smallLoss * G.quality) :=
                le_mul_of_one_le_left hYpos.le (one_le_pow₀ (by norm_num))
              _ ≤ H.quality := by simpa only [mul_assoc] using hHquality
          have hbaseDiv := div_le_div_of_nonneg_right hbase (by norm_num : (0 : ℝ) ≤ 2)
          simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbaseDiv
        _ ≤ J.quality := hJquality
        _ ≤ K.quality := hKquality
        _ ≤ L.quality := hLquality
    exact ⟨L, hLK.trans hKG, hLterminal, hLedge, hLleft, hLright,
      hLleftDegree, hLrightDegree, Or.inr ⟨hcaseTwoQuality, hLcofactor⟩⟩

lemma residualPrimeTransition_card_lt (G : GraphData) (p : ℕ) (loss : ℝ)
    (hpResidual : p ∈ G.residualPrimes)
    (hstep : ResidualPrimeTransition G p loss) :
    ∃ next : GraphData,
      0 < next.toWeightedGraph.edgeMass ∧
      (∀ v ∈ next.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ next.toWeightedGraph.right, w ≠ 0) ∧
      next.residualPrimes.card < G.residualPrimes.card ∧
      loss * G.quality ≤ next.quality := by
  obtain ⟨next, hedge, hleft, hright, hsubset, hpNext, hquality⟩ := hstep
  refine ⟨next, hedge, hleft, hright, ?_, hquality⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsubset, ?_⟩
  intro heq
  exact hpNext (heq ▸ hpResidual)

lemma residualPrimeTransition_weaken (G : GraphData) (p : ℕ)
    {smallLoss largeLoss : ℝ} (hsmall : smallLoss ≤ largeLoss)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hstep : ResidualPrimeTransition G p largeLoss) :
    ResidualPrimeTransition G p smallLoss := by
  obtain ⟨next, hnext, hleft, hright, hsubset, hpNext, hquality⟩ := hstep
  refine ⟨next, hnext, hleft, hright, hsubset, hpNext, ?_⟩
  exact (mul_le_mul_of_nonneg_right hsmall
    (G.quality_pos_of_edgeMass_pos hedge).le).trans hquality

lemma profitableResidualPrimeTransition (G : GraphData) (p : ℕ)
    (hpResidual : p ∈ G.residualPrimes)
    (hprofit : ProfitableResidualPrimeInsertion G p hpResidual)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ResidualPrimeTransition G p 1 := by
  obtain ⟨a, b, S, hfiber, hgain, _⟩ := hprofit
  let A := G.adjoinPrime p (G.residualPrimes_prime hpResidual)
    (G.residualPrimes_fresh hpResidual) a b
    (G.leftValuationFiber p a) (G.rightValuationFiber p b) S
  have hAedge : 0 < A.toWeightedGraph.edgeMass := by
    simpa [A, adjoinPrime] using hfiber
  have hAleft : ∀ v ∈ A.toWeightedGraph.left, v ≠ 0 := by
    intro v hv
    exact hleftNonzero v (Finset.mem_inter.mp hv).1
  have hAright : ∀ w ∈ A.toWeightedGraph.right, w ≠ 0 := by
    intro w hw
    exact hrightNonzero w (Finset.mem_inter.mp hw).1
  have hqualityRatioPos : 0 < A.quality / G.quality :=
    div_pos (A.quality_pos_of_edgeMass_pos hAedge)
      (G.quality_pos_of_edgeMass_pos hedge)
  have hfactorOne : (1 : ℝ) ≤ (2 : ℝ) ^ (if a = b then 0 else 1) := by
    split <;> norm_num
  have hproduct : 1 ≤
      min 1 ((G.induced (G.leftValuationFiber p a)
        (G.rightValuationFiber p b)).toWeightedGraph.density /
        G.toWeightedGraph.density) * (A.quality / G.quality) := by
    exact hfactorOne.trans (by simpa [A] using hgain)
  have hratio : 1 ≤ A.quality / G.quality := by
    apply hproduct.trans
    calc
      min 1 ((G.induced (G.leftValuationFiber p a)
          (G.rightValuationFiber p b)).toWeightedGraph.density /
          G.toWeightedGraph.density) * (A.quality / G.quality) ≤
          1 * (A.quality / G.quality) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hqualityRatioPos.le
      _ = A.quality / G.quality := one_mul _
  have hquality : G.quality ≤ A.quality := by
    have hbound := (le_div_iff₀ (G.quality_pos_of_edgeMass_pos hedge)).mp hratio
    simpa using hbound
  refine ⟨A, hAedge, hAleft, hAright, ?_, ?_, ?_⟩
  · exact G.adjoinPrime_residualPrimes_subset p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) a b _ _ S
  · exact G.adjoinPrime_not_mem_residualPrimes p (G.residualPrimes_prime hpResidual)
      (G.residualPrimes_fresh hpResidual) a b _ _ S
  · simpa using hquality

theorem exists_terminal_residualPrimeIteration_of_transition
    (loss : ℝ) (hloss0 : 0 ≤ loss) (hloss1 : loss ≤ 1)
    (step : ∀ (H : GraphData) (p : ℕ),
      p ∈ H.residualPrimes →
      0 < H.toWeightedGraph.edgeMass →
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) →
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) →
      ResidualPrimeTransition H p loss)
    (G : GraphData) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      H.residualPrimes = ∅ ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      loss ^ G.residualPrimes.card * G.quality ≤ H.quality := by
  generalize hn : G.residualPrimes.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hres : G.residualPrimes.Nonempty
      · obtain ⟨p, hpResidual⟩ := hres
        obtain ⟨next, hnext, hnextLeft, hnextRight, hcard, hquality⟩ :=
          G.residualPrimeTransition_card_lt p loss hpResidual
            (step G p hpResidual hedge hleft hright)
        obtain ⟨H, hterminal, hHedge, hHleft, hHright, hHquality⟩ :=
          ih next.residualPrimes.card hcard next hnext hnextLeft hnextRight rfl
        refine ⟨H, hterminal, hHedge, hHleft, hHright, ?_⟩
        have hcard' : next.residualPrimes.card + 1 ≤ G.residualPrimes.card :=
          Nat.add_one_le_iff.mpr hcard
        have hpow : loss ^ G.residualPrimes.card ≤
            loss ^ (next.residualPrimes.card + 1) :=
          pow_le_pow_of_le_one hloss0 hloss1 hcard'
        calc
          loss ^ G.residualPrimes.card * G.quality ≤
              loss ^ (next.residualPrimes.card + 1) * G.quality :=
            mul_le_mul_of_nonneg_right hpow
              (G.quality_pos_of_edgeMass_pos hedge).le
          _ = loss ^ next.residualPrimes.card * (loss * G.quality) := by
            rw [pow_succ]
            ring
          _ ≤ loss ^ next.residualPrimes.card * next.quality :=
            mul_le_mul_of_nonneg_left hquality (pow_nonneg hloss0 _)
          _ ≤ H.quality := hHquality
      · have hempty : G.residualPrimes = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hres
        refine ⟨G, hempty, hedge, hleft, hright, ?_⟩
        simp [hempty]

theorem exists_terminal_residualPrimeIteration
    (smallStep : ∀ (H : GraphData) (p : ℕ),
      p ∈ H.residualPrimes → p ≤ 10 ^ 2000 →
      0 < H.toWeightedGraph.edgeMass →
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) →
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) →
      ResidualPrimeTransition H p (1 / 10 ^ 50))
    (sharpStep : ∀ (H : GraphData) (p : ℕ),
      p ∈ H.sharpResidualPrimes → 10 ^ 2000 < p →
      0 < H.toWeightedGraph.edgeMass →
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) →
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) →
      ResidualPrimeTransition H p 1)
    (G : GraphData) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      H.residualPrimes = ∅ ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      (1 / 10 ^ 50 : ℝ) ^ G.residualPrimes.card * G.quality ≤ H.quality := by
  apply exists_terminal_residualPrimeIteration_of_transition
    (1 / 10 ^ 50) (by positivity) (by norm_num) _ G hedge hleft hright
  intro H p hpResidual hHedge hHleft hHright
  by_cases hpSmall : p ≤ 10 ^ 2000
  · exact smallStep H p hpResidual hpSmall hHedge hHleft hHright
  · have hpHuge : 10 ^ 2000 < p := lt_of_not_ge hpSmall
    have hpLarge : (10 ^ 40 : ℕ) < p :=
      lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hpHuge
    by_cases hpSharp : p ∈ H.sharpResidualPrimes
    · exact H.residualPrimeTransition_weaken p (by norm_num) hHedge
        (sharpStep H p hpSharp hpHuge hHedge hHleft hHright)
    · have hpFlat : p ∈ H.flatResidualPrimes := by
        apply mem_flatResidualPrimes.mpr
        refine ⟨hpResidual, ?_⟩
        intro hconcentrated
        exact hpSharp (mem_sharpResidualPrimes.mpr ⟨hpResidual, hconcentrated⟩)
      have hprofit := H.flatResidualPrime_profitable p hpFlat hpLarge
        hHedge hHleft hHright
      exact H.residualPrimeTransition_weaken p (by norm_num) hHedge
        (H.profitableResidualPrimeTransition p
          (mem_flatResidualPrimes.mp hpFlat).1 hprofit hHedge hHleft hHright)

theorem exists_terminal_residualPrimeIteration_smallCount
    (smallStep : ∀ (H : GraphData) (p : ℕ),
      p ∈ H.residualPrimes → p ≤ 10 ^ 2000 →
      0 < H.toWeightedGraph.edgeMass →
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) →
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) →
      ResidualPrimeTransition H p (1 / 10 ^ 50))
    (sharpStep : ∀ (H : GraphData) (p : ℕ),
      p ∈ H.sharpResidualPrimes → 10 ^ 2000 < p →
      0 < H.toWeightedGraph.edgeMass →
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) →
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) →
      ResidualPrimeTransition H p 1)
    (G : GraphData) (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleft : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hright : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0) :
    ∃ H : GraphData,
      H.residualPrimes = ∅ ∧
      0 < H.toWeightedGraph.edgeMass ∧
      (∀ v ∈ H.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ H.toWeightedGraph.right, w ≠ 0) ∧
      (1 / 10 ^ 50 : ℝ) ^ G.smallResidualPrimes.card * G.quality ≤ H.quality := by
  let loss : ℝ := 1 / 10 ^ 50
  have hloss0 : 0 ≤ loss := by positivity
  have hloss1 : loss ≤ 1 := by norm_num [loss]
  generalize hn : G.residualPrimes.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
      subst n
      by_cases hres : G.residualPrimes.Nonempty
      · obtain ⟨p, hpResidual⟩ := hres
        by_cases hpSmall : p ≤ 10 ^ 2000
        · obtain ⟨next, hnext, hnextLeft, hnextRight, hsubset, hpNext, hquality⟩ :=
            smallStep G p hpResidual hpSmall hedge hleft hright
          have hcard : next.residualPrimes.card < G.residualPrimes.card := by
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hsubset, ?_⟩
            intro heq
            exact hpNext (heq ▸ hpResidual)
          obtain ⟨H, hterminal, hHedge, hHleft, hHright, hHquality⟩ :=
            ih next.residualPrimes.card hcard next hnext hnextLeft hnextRight rfl
          refine ⟨H, hterminal, hHedge, hHleft, hHright, ?_⟩
          have hsmallSubset : next.smallResidualPrimes ⊆ G.smallResidualPrimes :=
            smallResidualPrimes_subset_of_residualPrimes_subset hsubset
          have hpSmallResidual : p ∈ G.smallResidualPrimes :=
            mem_smallResidualPrimes.mpr ⟨hpResidual, hpSmall⟩
          have hpNextSmall : p ∉ next.smallResidualPrimes := fun hp =>
            hpNext (mem_smallResidualPrimes.mp hp).1
          have hsmallCard : next.smallResidualPrimes.card < G.smallResidualPrimes.card := by
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hsmallSubset, ?_⟩
            intro heq
            exact hpNextSmall (heq ▸ hpSmallResidual)
          have hsmallCard' : next.smallResidualPrimes.card + 1 ≤
              G.smallResidualPrimes.card := Nat.add_one_le_iff.mpr hsmallCard
          have hpow : loss ^ G.smallResidualPrimes.card ≤
              loss ^ (next.smallResidualPrimes.card + 1) :=
            pow_le_pow_of_le_one hloss0 hloss1 hsmallCard'
          change loss ^ G.smallResidualPrimes.card * G.quality ≤ H.quality
          calc
            loss ^ G.smallResidualPrimes.card * G.quality ≤
                loss ^ (next.smallResidualPrimes.card + 1) * G.quality :=
              mul_le_mul_of_nonneg_right hpow
                (G.quality_pos_of_edgeMass_pos hedge).le
            _ = loss ^ next.smallResidualPrimes.card * (loss * G.quality) := by
              rw [pow_succ]
              ring
            _ ≤ loss ^ next.smallResidualPrimes.card * next.quality :=
              mul_le_mul_of_nonneg_left hquality (pow_nonneg hloss0 _)
            _ ≤ H.quality := by simpa [loss] using hHquality
        · have hpHuge : 10 ^ 2000 < p := lt_of_not_ge hpSmall
          have hpLarge : (10 ^ 40 : ℕ) < p :=
            lt_trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) hpHuge
          have hstep : ResidualPrimeTransition G p 1 := by
            by_cases hpSharp : p ∈ G.sharpResidualPrimes
            · exact sharpStep G p hpSharp hpHuge hedge hleft hright
            · have hpFlat : p ∈ G.flatResidualPrimes := by
                apply mem_flatResidualPrimes.mpr
                refine ⟨hpResidual, ?_⟩
                intro hconcentrated
                exact hpSharp
                  (mem_sharpResidualPrimes.mpr ⟨hpResidual, hconcentrated⟩)
              exact G.profitableResidualPrimeTransition p
                (mem_flatResidualPrimes.mp hpFlat).1
                (G.flatResidualPrime_profitable p hpFlat hpLarge hedge hleft hright)
                hedge hleft hright
          obtain ⟨next, hnext, hnextLeft, hnextRight, hsubset, hpNext, hquality⟩ :=
            hstep
          have hcard : next.residualPrimes.card < G.residualPrimes.card := by
            apply Finset.card_lt_card
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hsubset, ?_⟩
            intro heq
            exact hpNext (heq ▸ hpResidual)
          obtain ⟨H, hterminal, hHedge, hHleft, hHright, hHquality⟩ :=
            ih next.residualPrimes.card hcard next hnext hnextLeft hnextRight rfl
          refine ⟨H, hterminal, hHedge, hHleft, hHright, ?_⟩
          have hsmallSubset : next.smallResidualPrimes ⊆ G.smallResidualPrimes :=
            smallResidualPrimes_subset_of_residualPrimes_subset hsubset
          have hsmallCard : next.smallResidualPrimes.card ≤ G.smallResidualPrimes.card :=
            Finset.card_le_card hsmallSubset
          have hpow : loss ^ G.smallResidualPrimes.card ≤
              loss ^ next.smallResidualPrimes.card :=
            pow_le_pow_of_le_one hloss0 hloss1 hsmallCard
          have hquality' : G.quality ≤ next.quality := by simpa using hquality
          change loss ^ G.smallResidualPrimes.card * G.quality ≤ H.quality
          calc
            loss ^ G.smallResidualPrimes.card * G.quality ≤
                loss ^ next.smallResidualPrimes.card * G.quality :=
              mul_le_mul_of_nonneg_right hpow
                (G.quality_pos_of_edgeMass_pos hedge).le
            _ ≤ loss ^ next.smallResidualPrimes.card * next.quality :=
              mul_le_mul_of_nonneg_left hquality' (pow_nonneg hloss0 _)
            _ ≤ H.quality := by simpa [loss] using hHquality
      · have hempty : G.residualPrimes = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hres
        have hsmallEmpty : G.smallResidualPrimes = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨p, hp⟩
          have hpResidual := (mem_smallResidualPrimes.mp hp).1
          rw [hempty] at hpResidual
          simp at hpResidual
        refine ⟨G, hempty, hedge, hleft, hright, ?_⟩
        simp [hsmallEmpty]

end GraphData

end

end Submission.GCDGraph
