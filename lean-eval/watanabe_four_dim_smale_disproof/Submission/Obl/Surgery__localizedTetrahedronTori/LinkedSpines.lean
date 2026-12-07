import Submission.Lib.TetrahedronTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A simultaneous longitudinal arrangement of the tetrahedron's linked
leaves. At each vertex a single oriented line joins its three leaf blocks.
Smooth transverse translations separate the four systems of connecting
intervals. Both ends of each edge retain their standard round coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace LinkedSpines

open Submission.Lib.TetrahedronIntegral Set Metric Filter
open scoped ContDiff Topology

noncomputable section

/-- The height order is 02, 03, 12, 01, 13, 23. A true incidence is a tail circle. -/
abbrev Leaf := Bool × Fin 6

def tailOwner : Fin 6 → Fin 4 := ![0,3,1,0,1,2]
def headOwner : Fin 6 → Fin 4 := ![2,0,2,1,3,3]
def owner (l : Leaf) := if l.1 then tailOwner l.2 else headOwner l.2
def layer (e : Fin 6) := 8 * (e.val:ℝ)
def center (l : Leaf) := layer l.2 + if l.1 then 1 else 0
def radius (l : Leaf) : ℝ := if l.1 then 1/2 else 1
def other (l : Leaf) : Leaf := (!l.1,l.2)

private def spatial (l : Leaf) (z : E) : Prop :=
  if l.1 then z 1 = 0 ∧ z 2 = 0 else z 3 = 0

private def radialSq (l : Leaf) (z : E) : ℝ :=
  (z 0-center l)^2 + z 1^2 + z 2^2 + z 3^2

/-- Fillings add the interior of the bounded meridian disk or spherical ball. -/
def block (l : Leaf) (filled : Bool) : Set E :=
  {z | spatial l z ∧ if filled then radialSq l z ≤ radius l^2 else radialSq l z = radius l^2}

theorem radius_pos (l : Leaf) : 0 < radius l := by rcases l with ⟨b,e⟩; cases b <;> norm_num [radius]

private theorem block_sq_le {l : Leaf} {b : Bool} {z : E} (hz : z ∈ block l b) :
    radialSq l z ≤ radius l^2 := by
  cases b
  · exact (show radialSq l z = radius l^2 from hz.2).le
  · exact hz.2

theorem block_height {l : Leaf} {b : Bool} {z : E} (hz : z ∈ block l b) :
    |z 0-center l| ≤ radius l := by
  have hh := block_sq_le hz
  apply (sq_le_sq₀ (abs_nonneg _) (radius_pos l).le).mp
  rw [sq_abs]
  dsimp [radialSq] at hh
  nlinarith [sq_nonneg (z 1),sq_nonneg (z 2),sq_nonneg (z 3)]

private theorem different_layers {e f : Fin 6} (h : |layer e-layer f| ≤ 4) : e = f := by
  have ⟨hl,hr⟩ := abs_le.mp h
  dsimp [layer] at hl hr
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : (e.val:ℝ)+1 ≤ f.val := by exact_mod_cast h
    linarith
  · have hh : (f.val:ℝ)+1 ≤ e.val := by exact_mod_cast h
    linarith

private theorem in_layer {l : Leaf} {b : Bool} {z : E} (hz : z ∈ block l b) : |z 0-layer l.2| ≤ 2 := by
  have hh := abs_le.mp (block_height hz)
  obtain ⟨t,e⟩ := l
  cases t <;> simp only [center,radius,Bool.false_eq_true,ite_false,ite_true,add_zero] at hh <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem block_layer_unique {l m : Leaf} {a b : Bool} {z : E} (hl : z ∈ block l a) (hm : z ∈ block m b) :
    l.2 = m.2 := by
  apply different_layers
  have ⟨ha,hb⟩ := abs_le.mp (in_layer hl)
  have ⟨hc,hd⟩ := abs_le.mp (in_layer hm)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem opposite_blocks_disjoint (l : Leaf) : Disjoint (block l false) (block (other l) false) := by
  have h (e : Fin 6) : Disjoint (block (true,e) false) (block (false,e) false) := by
    apply disjoint_left.mpr
    intro z ⟨hc,ht⟩ ⟨hs,hh⟩
    change z 1 = 0 ∧ z 2 = 0 at hc
    change z 3 = 0 at hs
    change (z 0-(layer e+1))^2 + z 1^2 + z 2^2 + z 3^2 = (1/2)^2 at ht
    change (z 0-(layer e+0))^2 + z 1^2 + z 2^2 + z 3^2 = 1^2 at hh
    rw [hc.1,hc.2,hs] at ht hh
    nlinarith [sq_nonneg ((z 0-layer e)-1/2)]
  obtain ⟨t,e⟩ := l
  cases t
  · exact (h e).symm
  · exact h e

theorem compact_block (l : Leaf) (b : Bool) : IsCompact (block l b) := by
  have hr : Continuous (radialSq l) := by unfold radialSq; fun_prop
  have hc (i : Fin 4) : IsClosed {z : E | z i = 0} := isClosed_eq (by fun_prop) continuous_const
  have hsp : IsClosed {z | spatial l z} := by
    cases h : l.1
    · simpa [spatial,h] using hc 3
    · simpa [spatial,h,Set.ofPred_and] using (hc 1).inter (hc 2)
  have hclosed : IsClosed (block l b) := by
    cases b
    · exact hsp.inter (isClosed_eq hr continuous_const)
    · exact hsp.inter (isClosed_le hr continuous_const)
  let c : E := EuclideanSpace.single 0 (center l)
  have hb : block l b ⊆ closedBall c (radius l) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (radius_pos _).le).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
    simpa [c,PiLp.sub_apply,radialSq] using block_sq_le hz
  exact (isCompact_closedBall c (radius l)).of_isClosed_subset hclosed hb

/-- A gap function vanishes on all three closed leaf intervals of its vertex. -/
def gap (i : Fin 4) (t : ℝ) : ℝ :=
  ∏ l : Leaf, if owner l = i then Real.smoothTransition ((t-center l)^2-radius l^2) else 1

theorem smooth_gap (i : Fin 4) : ContDiff ℝ ∞ (gap i) := by
  let f (l : Leaf) (t : ℝ) := if owner l = i then Real.smoothTransition ((t-center l)^2-radius l^2) else 1
  have hf (l : Leaf) : ContDiff ℝ ∞ (f l) := by
    dsimp only [f]
    split
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · exact contDiff_const
  have h (S : Finset Leaf) : ContDiff ℝ ∞ (fun t ↦ ∏ l ∈ S, f l t) := by
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1:ℝ)) : ContDiff ℝ ∞ (fun _ : ℝ ↦ (1:ℝ)))
    | insert l S hl ih => simpa [Finset.prod_insert hl] using (hf l).mul ih
  exact h Finset.univ

theorem gap_nonneg (i : Fin 4) (t : ℝ) : 0 ≤ gap i t :=
  Finset.prod_nonneg fun _ _ ↦ by split <;> first | exact Real.smoothTransition.nonneg _ | norm_num

theorem gap_zero_iff {i : Fin 4} {t : ℝ} : gap i t = 0 ↔ ∃ l, owner l = i ∧ (t-center l)^2 ≤ radius l^2 := by
  classical
  simp only [gap,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
  apply exists_congr
  intro l
  by_cases hl : owner l = i <;> simp [hl,Real.smoothTransition.zero_iff_nonpos]

private def point (t y z w : ℝ) : E := WithLp.toLp 2 ![t,y,z,w]

def connector (i : Fin 4) (t : ℝ) : E := point t (gap i t) ((i:ℝ)*gap i t) (gap i t)

theorem smooth_connector (i : Fin 4) : ContDiff ℝ ∞ (connector i) := by
  apply contDiff_euclidean.mpr
  intro j
  fin_cases j
  · exact contDiff_id
  · exact smooth_gap i
  · exact contDiff_const.mul (smooth_gap i)
  · exact smooth_gap i

def wireTimes (i : Fin 4) : Set ℝ :=
  Icc (-3) 44 ∩ {t | ∀ l : Leaf, owner l = i → radius l ^2 ≤ (t-center l)^2}

theorem compact_wireTimes (i : Fin 4) : IsCompact (wireTimes i) :=
  by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro l
    apply isClosed_iInter
    intro _
    exact isClosed_le continuous_const (by fun_prop)

/-- A vertex spine with arbitrary filled leaves, joined along its own displaced wire. -/
def spine (i : Fin 4) (filled : Leaf → Bool) : Set E :=
  (⋃ l : {l : Leaf // owner l = i}, block l.val (filled l.val)) ∪ (connector i '' wireTimes i)

theorem compact_spine (i : Fin 4) (filled : Leaf → Bool) : IsCompact (spine i filled) :=
  (isCompact_iUnion fun l : {l : Leaf // owner l = i} ↦ compact_block l.val (filled l.val)).union
    ((compact_wireTimes i).image (smooth_connector i).continuous)

private theorem connector_positive_not_block (i : Fin 4) {t : ℝ} (h : 0 < gap i t)
    (l : Leaf) (b : Bool) : connector i t ∉ block l b := by
  intro hm
  have hs := hm.1
  cases e : l.1
  · exact h.ne' (show gap i t = 0 by simpa [spatial,e,connector,point] using hs)
  · have h12 : gap i t = 0 ∧ (i:ℝ)*gap i t = 0 := by simpa [spatial,e,connector,point] using hs
    exact h.ne' h12.1

private theorem endpoint_in_block {i : Fin 4} {t : ℝ} (ht : t ∈ wireTimes i) (hg : gap i t = 0)
    (filled : Leaf → Bool) : ∃ l, owner l = i ∧ connector i t ∈ block l (filled l) := by
  obtain ⟨l,hl,h⟩ := gap_zero_iff.mp hg
  have hq := h.antisymm (ht.2 l hl)
  refine ⟨l,hl,?_⟩
  have hsp : spatial l (connector i t) := by cases e : l.1 <;> simp [spatial,e,connector,point,hg]
  have hs : radialSq l (connector i t) = radius l^2 := by simpa [radialSq,connector,point,hg] using hq
  exact ⟨hsp,by cases filled l <;> simp [hs]⟩

private theorem spine_cases {i : Fin 4} {f : Leaf → Bool} {z : E} (hz : z ∈ spine i f) :
    (∃ l, owner l = i ∧ z ∈ block l (f l)) ∨ (∃ t, 0 < gap i t ∧ z = connector i t) := by
  rcases hz with hz | ⟨t,ht,rfl⟩
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hz
    exact Or.inl ⟨l,l.property,hl⟩
  · rcases (gap_nonneg i t).eq_or_lt with h | h
    · exact Or.inl (endpoint_in_block ht h.symm f)
    · exact Or.inr ⟨t,h,rfl⟩

/-- Only filling the actual edge between these two vertices can destroy disjointness. -/
theorem disjoint_spines {i j : Fin 4} (hij : i ≠ j) {f g : Leaf → Bool}
    (h : ∀ l, owner l = i → owner (other l) = j → f l = false ∧ g (other l) = false) :
    Disjoint (spine i f) (spine j g) := by
  apply disjoint_left.mpr
  intro z hi hj
  rcases spine_cases hi with ⟨l,hl,hL⟩ | ⟨s,hS,rfl⟩
  · rcases spine_cases hj with ⟨m,hm,hM⟩ | ⟨t,ht,rfl⟩
    · have he := block_layer_unique hL hM
      have hne : l ≠ m := fun e ↦ hij (hl.symm.trans (e ▸ hm))
      have hop : m = other l := by
        obtain ⟨b,e⟩ := l
        obtain ⟨d,k⟩ := m
        change e = k at he
        subst k
        cases b <;> cases d <;> simp_all [other]
      subst m
      obtain ⟨hf,hg⟩ := h l hl hm
      rw [hf] at hL
      rw [hg] at hM
      exact disjoint_left.mp (opposite_blocks_disjoint l) hL hM
    · exact connector_positive_not_block _ ht _ _ hL
  · rcases spine_cases hj with ⟨m,_,hm⟩ | ⟨t,ht,he⟩
    · exact connector_positive_not_block _ hS _ _ hm
    · have h₁ : gap i s = gap j t := congrArg (fun x : E ↦ x 1) he
      have h₂ : (i:ℝ)*gap i s = (j:ℝ)*gap j t := congrArg (fun x : E ↦ x 2) he
      rw [← h₁,mul_right_cancel_iff_of_pos hS] at h₂
      apply hij
      exact Fin.ext (by exact_mod_cast h₂)

end
end LinkedSpines
end Submission.Obl.Surgery__localizedTetrahedronTori
