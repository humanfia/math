import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Frames
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set Function AffineMap LeanEval.KnotTheory
open Submission.Lib.KirbyBands

noncomputable section

variable {ι : Type} {m : ι → ℕ} [∀ i, NeZero (m i)]

def castLinear : Point →ₗ[ℚ] R3 where
  toFun := realPoint
  map_add' := by intro a b; ext k; exact Rat.cast_add ..
  map_smul' := by intro c a; ext k; exact Rat.cast_mul ..

def ratHeight (L : R3 →L[ℝ] ℝ) : Height :=
  ((L.toLinearMap.restrictScalars ℚ).comp castLinear).toAffineMap

theorem ratHeight_apply (L : R3 →L[ℝ] ℝ) (a : Point) : ratHeight L a = L (realPoint a) := rfl

/-- Neighborhoods of the vertices, a rising height at each corner, and
separating heights between the vertices of any two nonincident edges. -/
structure FrameBox (m : ι → ℕ) [∀ i, NeZero (m i)] where
  U : Vtx m → Set R3
  isOpen_U : ∀ k, IsOpen (U k)
  H : Vtx m → R3 →L[ℝ] ℝ
  rise : ∀ e, ∀ a ∈ U e, ∀ b ∈ U (cycleNext e),
    H e a < H e b ∧ H (cycleNext e) a < H (cycleNext e) b
  apart : ∀ e f, Disjoint (ends e) (ends f) → ∃ L : R3 →L[ℝ] ℝ,
    ∀ i ∈ ends e, ∀ j ∈ ends f, ∀ a ∈ U i, ∀ b ∈ U j, L a < L b

namespace FrameBox

variable (B : FrameBox m)

def Fits (x : Vtx m → Point) : Prop := ∀ k, realPoint (x k) ∈ B.U k

theorem rises {x : Vtx m → Point} (hx : B.Fits x) (e : Vtx m) :
    ratHeight (B.H e) (x e) < ratHeight (B.H e) (x (cycleNext e)) ∧
    ratHeight (B.H (cycleNext e)) (x e) < ratHeight (B.H (cycleNext e)) (x (cycleNext e)) :=
  B.rise e _ (hx _) _ (hx _)

/-- Test a disk that replaces the edge at e. Its extra vertex is in one of
the two endpoint neighborhoods and stays between the two corner-height cuts. -/
theorem clear {x : Vtx m → Point} (hx : B.Fits x) (e : Vtx m) (w : Point)
    (hw : ∃ k ∈ ends e, realPoint w ∈ B.U k)
    (hs : ratHeight (B.H e) (x e) ≤ ratHeight (B.H e) w)
    (ht : ratHeight (B.H (cycleNext e)) w ≤ ratHeight (B.H (cycleNext e)) (x (cycleNext e)))
    {f : Vtx m} (hef : f ≠ e) {u : ℚ} (hu : u ∈ Icc 0 1)
    (hit : lineMap (x f) (x (cycleNext f)) u ∈ convexHull ℚ ({x e,x (cycleNext e),w}:Set Point)) :
    (u = 0 ∧ f = cycleNext e) ∨ (u = 1 ∧ cycleNext f = e) := by
  let D := convexHull ℚ ({x e,x (cycleNext e),w}:Set Point)
  let z := lineMap (x f) (x (cycleNext f)) u
  have sep (L : Height) (S : Set ℝ) (hS : Convex ℚ S)
      (h₁ : L (x e) ∈ S) (h₂ : L (x (cycleNext e)) ∈ S) (h₃ : L w ∈ S) : L z ∈ S :=
    convexHull_min (t := L ⁻¹' S) (by rintro _ (rfl|rfl|rfl) <;> assumption)
      (hS.affine_preimage L) hit
  by_cases h : f = cycleNext e
  · let L := ratHeight (B.H (cycleNext e))
    have hle : L z ≤ L (x f) := by
      rw [h]
      exact sep L (Iic _) (convex_Iic _) (B.rises hx e).2.le (by simp) ht
    have inc := mono_height (L := L) (show L (x f) < L (x (cycleNext f)) from h ▸ (B.rises hx _).1)
    refine Or.inl ⟨le_antisymm (inc.le_iff_le.mp ?_) hu.1,h⟩
    simpa [z] using hle
  by_cases h' : cycleNext f = e
  · let L := ratHeight (B.H e)
    have hge : L (x (cycleNext f)) ≤ L z := by
      rw [h']
      exact sep L (Ici _) (convex_Ici _) (by simp) (B.rises hx e).1.le hs
    have inc := mono_height (L := L) (show L (x f) < L (x (cycleNext f)) by
      simpa [L,← h'] using (B.rises hx f).2)
    refine Or.inr ⟨le_antisymm hu.2 (inc.le_iff_le.mp ?_),h'⟩
    simpa [z] using hge
  exfalso
  have disj : Disjoint (ends e) (ends f) := by
    apply Set.disjoint_left.mpr
    rintro k (rfl|rfl) (he|he)
    · exact hef he.symm
    · exact h' he.symm
    · exact h he.symm
    · exact hef (cycleNext_inj he).symm
  obtain ⟨T, hT⟩ := B.apart _ _ disj
  let L := ratHeight T
  obtain ⟨k,hk,hw⟩ := hw
  have hz (j) (hj : j ∈ ends f) : L z < L (x j) :=
    sep L _ (convex_Iio _) (hT _ (by simp [ends]) j hj _ (hx _) _ (hx _))
      (hT _ (by simp [ends]) j hj _ (hx _) _ (hx _)) (hT _ hk j hj _ hw _ (hx _))
  have hl : L z ∈ Ioi (L z) := by
    have hm := (convex_Ioi (L z) (𝕜 := ℚ)).lineMap_mem
      (hz f (by simp [ends])) (hz (cycleNext f) (by simp [ends])) hu
    change (lineMap (L (x f)) (L (x (cycleNext f))) u) ∈ Ioi (L z) at hm
    rwa [← L.apply_lineMap] at hm
  exact (lt_irrefl (L z)) hl

theorem simple_valid {x : Vtx m → Point} (hx : B.Fits x) (hm : ∀ i, 3 ≤ m i) :
    LinkValid (linkLoops x) := by
  have core (e f : Vtx m) (h : f ≠ e) {s t : ℚ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (he : lineMap (x e) (x (cycleNext e)) s = lineMap (x f) (x (cycleNext f)) t) :
      (t = 0 ∧ f = cycleNext e) ∨ (t = 1 ∧ cycleNext f = e) := by
    apply B.clear hx e (x e) ⟨e,by simp [ends],hx e⟩ le_rfl (B.rises hx e).2.le h ht
    rw [← he]
    exact (convex_convexHull ..).lineMap_mem (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) hs
  constructor
  · intro i
    refine simple_edges.mpr ⟨by simpa [linkLoops] using hm i,?_,?_⟩
    · intro f hf
      obtain ⟨j,rfl⟩ := mem_edges_ofFn.mp hf
      exact ne_of_apply_ne _ (B.rises hx ⟨i,j⟩).1.ne
    rw [edges_ofFn,List.pairwise_iff_getElem]
    intro j k hj hk hjk
    simp only [List.length_ofFn] at hj hk
    let e : Vtx m := ⟨i,⟨j,hj⟩⟩
    let f : Vtx m := ⟨i,⟨k,hk⟩⟩
    simp only [List.getElem_ofFn]
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hf : f ≠ e := by simpa [f,e] using hjk.ne'
    rcases core e f hf ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ he.symm with ⟨rfl,H⟩ | ⟨rfl,_⟩
    · have eq : x (cycleNext e) = lineMap (x e) (x (cycleNext e)) s := by
        change lineMap (x f) (x (cycleNext f)) 0 = lineMap (x e) (x (cycleNext e)) s at he
        simpa [H] using he
      have hh := (height_half (B.rises hx e).1 ⟨s,hs,eq.symm⟩).2
      exact hh.false
    · exact ht.2.false
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    obtain ⟨l,rfl⟩ := mem_edges_ofFn.mp ha
    obtain ⟨k,rfl⟩ := mem_edges_ofFn.mp hb
    rw [segment_eq_image_lineMap] at ha' hb'
    obtain ⟨s,hs,rfl⟩ := ha'
    obtain ⟨t,ht,he⟩ := hb'
    have hf : (⟨j,k⟩ : Vtx m) ≠ ⟨i,l⟩ := fun h => hij (congrArg Sigma.fst h).symm
    rcases core _ _ hf hs ht he.symm with ⟨_,h⟩ | ⟨_,h⟩ <;> exact hij (congrArg Sigma.fst h).symm

end FrameBox
end
end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
