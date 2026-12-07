-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/LabelledVertices.lean.
-- Adapted from LOT o012/x0027, 5eaff61, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/LabelledVertices.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices
import Submission.Lib.TetrahedronTorus

/-!
# The labelled torus period from four local vertex evaluations

The type-I bodies occupy spatial regions. Each type-II family uses its
own circle coordinate followed by the spatial coordinates. Their product
is exactly the labelled chamber of the normalized cut-torus integral.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices

open RoundLink VertexRows MeasureTheory Set Function
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronLocalization Submission.Lib.TetrahedronTorus

noncomputable section

def timeFiber (t : ℝ) (x : E) : Local 5 := Fin.cons t x.ofLp

private theorem timeFiber_cont (k : Base × E → ℝ) (hk : Continuous k) :
    Continuous (fun z : Base × E ↦ timeFiber (k z) z.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [timeFiber] using hk
  · simpa [timeFiber,Function.comp_def] using (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.comp
      (continuous_snd : Continuous (Prod.snd : Base × E → E))

structure Domains where
  a : Set (Local 4)
  b : Set (Local 4)
  c : Set (Local 5)
  d : Set (Local 5)

def Domains.pieces (S : Domains) : Fin 4 → Set (Base × E) :=
  ![(fun z : Base × E ↦ z.2.ofLp) ⁻¹' S.a,(fun z : Base × E ↦ z.2.ofLp) ⁻¹' S.b,
    (fun z : Base × E ↦ timeFiber z.1.1 z.2) ⁻¹' S.c,(fun z : Base × E ↦ timeFiber z.1.2 z.2) ⁻¹' S.d]

structure Domains.Admissible (S : Domains) : Prop where
  measurable_a : MeasurableSet S.a
  measurable_b : MeasurableSet S.b
  measurable_c : MeasurableSet S.c
  measurable_d : MeasurableSet S.d
  time_c : ∀ x ∈ S.c, x 0 ∈ Icc 0 1
  time_d : ∀ x ∈ S.d, x 0 ∈ Icc 0 1
  separated : ∀ i j, i ≠ j → Disjoint (S.pieces i) (S.pieces j)

def Domains.regions (S : Domains) (h : S.Admissible) : Regions where
  piece := S.pieces
  measurable i := by
    have h₄ : Continuous (fun z : Base × E ↦ z.2.ofLp) := (PiLp.continuous_ofLp 2 _).comp continuous_snd
    fin_cases i
    · exact h.measurable_a.preimage h₄.measurable
    · exact h.measurable_b.preimage h₄.measurable
    · exact h.measurable_c.preimage (timeFiber_cont _ (continuous_fst.comp continuous_fst)).measurable
    · exact h.measurable_d.preimage (timeFiber_cont _ (continuous_snd.comp continuous_fst)).measurable
  disjoint := h.separated

def Domains.product (S : Domains) : Set Total := vertexChart ⁻¹' ((S.a ×ˢ S.b) ×ˢ (S.c ×ˢ S.d))

private theorem coordinates (z : Total) :
    (vertexChart z).1.1 = (vertex z 0).ofLp ∧ (vertexChart z).1.2 = (vertex z 1).ofLp ∧
    (vertexChart z).2.1 = timeFiber (parameter z).1 (vertex z 2) ∧
    (vertexChart z).2.2 = timeFiber (parameter z).2 (vertex z 3) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := restrict_vertexChart z
  rw [h₀,h₁,h₂,h₃]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem chamber_eq_product (S : Domains) (h : S.Admissible) :
    chamber (S.regions h).piece 1 = S.product := by
  ext z
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coordinates z
  have hm : z ∈ S.product ↔ ∀ i, (parameter z,vertex z i) ∈ S.pieces i := by
    change ((_ ∈ S.a ∧ _ ∈ S.b) ∧ _ ∈ S.c ∧ _ ∈ S.d) ↔ _
    rw [h₀,h₁,h₂,h₃]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc,hd⟩ i
      fin_cases i
      exacts [ha,hb,hc,hd]
    · exact fun q ↦ ⟨⟨q 0,q 1⟩,q 2,q 3⟩
  change (z ∈ configurations ∧ ∀ i, (parameter z,vertex z i) ∈ S.pieces i) ↔ _
  rw [hm]
  refine ⟨And.right,fun hz ↦ ⟨⟨⟨h.time_c _ (hz 2),h.time_d _ (hz 3)⟩,?_⟩,hz⟩⟩
  intro i j he
  by_contra hn
  exact Set.disjoint_left.mp (h.separated i j hn) (hz i) (he ▸ hz j)

end

end Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices
