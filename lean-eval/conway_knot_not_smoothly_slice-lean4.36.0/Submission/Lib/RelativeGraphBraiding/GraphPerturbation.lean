-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.IndexedDisplacement

namespace Submission.Lib.RelativeGraphBraiding.GraphPerturbation

open LeanEval.KnotTheory Set Function AffineMap Metric
open scoped NNReal Topology

noncomputable section

/-- The rays through the two distinct incident segments have a uniform
angle bound, including when the segments continue through the vertex on
opposite rays of the same line. -/
private theorem incident_bound {p a b : R3} (ha : a ≠ p) (hb : b ≠ p)
    (onlyJoint : segment ℝ p a ∩ segment ℝ p b ⊆ {p}) :
    ∃ c > (0:ℝ), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      c * (s+t) ≤ ‖s • (a-p) - t • (b-p)‖ := by
  let f (u : ℝ) := ‖u • (a-p) - (1-u) • (b-p)‖
  have hf : Continuous f := by unfold f; fun_prop
  have pos (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < f u := by
    apply norm_pos_iff.mpr
    intro he
    have eq := sub_eq_zero.mp he
    have hpoint : lineMap p a u = lineMap p b (1-u) := by
      simp only [lineMap_apply_module',eq]
    have hmem := onlyJoint (a := lineMap p a u) ⟨lineMap_mem_segment ℝ _ _ hu,
      hpoint ▸ lineMap_mem_segment ℝ _ _ ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩⟩
    have h₀ : u = 0 := lineMap_injective (k := ℝ) ha.symm (hmem.trans (lineMap_apply_zero ..).symm)
    have h₁ : 1-u = 0 := lineMap_injective (k := ℝ) hb.symm
      (hpoint.symm.trans (hmem.trans (lineMap_apply_zero ..).symm))
    linarith
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  refine ⟨f u,pos _ hu,fun s t hs ht => ?_⟩
  rcases (add_nonneg hs ht).eq_or_lt with e | ep
  · have se : s = 0 := by linarith
    have te : t = 0 := by linarith
    simp [se,te]
  let r := s/(s+t)
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs ep.le,(div_le_one ep).mpr (le_add_of_nonneg_right ht)⟩
  have normEq : s • (a-p) - t • (b-p) = (s+t) • (r • (a-p) - (1-r) • (b-p)) := by
    rw [smul_sub (s+t),smul_smul,smul_smul,show (s+t)*r = s by dsimp [r]; field_simp]
    congr 2
    dsimp [r]
    field_simp
    ring
  rw [normEq,norm_smul,Real.norm_eq_abs,abs_of_pos ep,mul_comm (s+t)]
  exact mul_le_mul_of_nonneg_right (hmin hr) ep.le

private theorem norm_mix (d : R3 → R3) {ε : ℝ} {a b : R3}
    (ha : ‖d a‖ ≤ ε) (hb : ‖d b‖ ≤ ε) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖lineMap (d a) (d b) t‖ ≤ ε := by
  rw [lineMap_apply_module]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
    mul_nonneg ht.1 (sub_nonneg.mpr hb)]

private def PairBound (a b p q : R3) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ (d : R3 → R3) (ε : ℝ), 0 ≤ ε →
    ‖d a‖ ≤ ε → ‖d b‖ ≤ ε → ‖d p‖ ≤ ε → ‖d q‖ ≤ ε →
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (lineMap (d a) (d b) s) (lineMap (d p) (d q) t) ≤
        K * ε * dist (lineMap a b s) (lineMap p q t)

private theorem PairBound.reverseLeft {a b p q : R3} (h : PairBound a b p q) : PairBound b a p q := by
  obtain ⟨K,hK,est⟩ := h
  refine ⟨K,hK,fun d ε hε hb ha hp hq s hs t ht => ?_⟩
  simpa only [lineMap_apply_one_sub] using est d ε hε ha hb hp hq (1-s)
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ t ht

private theorem PairBound.reverseRight {a b p q : R3} (h : PairBound a b p q) : PairBound a b q p := by
  obtain ⟨K,hK,est⟩ := h
  refine ⟨K,hK,fun d ε hε ha hb hq hp s hs t ht => ?_⟩
  simpa only [lineMap_apply_one_sub] using est d ε hε ha hb hp hq s hs (1-t)
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

private theorem PairBound.disjoint {a b p q : R3} (away : Disjoint (segment ℝ a b) (segment ℝ p q)) :
    PairBound a b p q := by
  let f (t : ℝ × ℝ) := dist (lineMap a b t.1) (lineMap p q t.2)
  have hf : Continuous f := (lineMap a b : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.comp
    continuous_fst |>.dist ((lineMap p q : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.comp continuous_snd)
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1).Nonempty from ⟨(0,0),h0,h0⟩) hf.continuousOn
  have pos : 0 < f t := dist_pos.mpr fun eq => Set.disjoint_left.mp away
    (lineMap_mem_segment ℝ _ _ ht.1) (eq.symm ▸ lineMap_mem_segment ℝ _ _ ht.2)
  refine ⟨2/(f t),by positivity,fun d ε hε ha hb hp hq s hs u hu => ?_⟩
  have bound := norm_sub_le (lineMap (d a) (d b) s) (lineMap (d p) (d q) u)
  rw [dist_eq_norm]
  apply bound.trans
  have low : f t ≤ dist (lineMap a b s) (lineMap p q u) := hmin (a := (s,u)) ⟨hs,hu⟩
  calc
    _ ≤ ε + ε := add_le_add (norm_mix d ha hb s hs) (norm_mix d hp hq u hu)
    _ = 2/f t * ε * f t := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

private theorem PairBound.incident {p a b : R3} (ha : a ≠ p) (hb : b ≠ p)
    (touch : segment ℝ p a ∩ segment ℝ p b ⊆ {p}) : PairBound p a p b := by
  obtain ⟨c,hc,lower⟩ := incident_bound ha hb touch
  refine ⟨2/c,by positivity,fun d ε hε hp ha' _ hb' s hs t ht => ?_⟩
  have form (P A B : R3) : dist (lineMap P A s) (lineMap P B t) = ‖s • (A-P) - t • (B-P)‖ := by
    rw [dist_eq_norm,lineMap_apply_module',lineMap_apply_module',add_sub_add_right_eq_sub]
  rw [form,form]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg ht.1]
  have da := (norm_sub_le (d a) (d p)).trans (add_le_add ha' hp)
  have db := (norm_sub_le (d b) (d p)).trans (add_le_add hb' hp)
  calc
    _ ≤ s*(ε+ε) + t*(ε+ε) := add_le_add (mul_le_mul_of_nonneg_left da hs.1) (mul_le_mul_of_nonneg_left db ht.1)
    _ = 2/c * ε * (c*(s+t)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower _ _ hs.1 ht.1) (by positivity)

private theorem PairBound.same {a b : R3} (ne : a ≠ b) : PairBound a b a b := by
  have pos : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  refine ⟨2/‖b-a‖,by positivity,fun d ε _ ha hb _ _ s _ t _ => ?_⟩
  have form (P Q : R3) : dist (lineMap P Q s) (lineMap P Q t) = |s-t| * ‖Q-P‖ := by
    rw [dist_eq_norm,lineMap_apply_module',lineMap_apply_module',add_sub_add_right_eq_sub,
      ← sub_smul,norm_smul,Real.norm_eq_abs]
  rw [form,form]
  have eq : 2/‖b-a‖ * ε * (|s-t| * ‖b-a‖) = |s-t| * (ε+ε) := by field_simp; ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb ha)) (abs_nonneg _)

/-- Distinct straight pieces of an embedded spatial graph meet only at a
common endpoint. The vertex labels may have any valence. -/
structure EmbeddedEdges {ι : Type*} (first last : ι → R3) : Prop where
  nondegenerate : ∀ i, first i ≠ last i
  distinct : ∀ i j, i ≠ j →
    (segment ℝ (first i) (last i) ∩ segment ℝ (first j) (last j)).Subsingleton
  endpoints : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (first i) (last i) ∩ segment ℝ (first j) (last j),
    (x = first i ∨ x = last i) ∧ (x = first j ∨ x = last j)

private theorem embedded_pair {a b p q : R3} (hab : a ≠ b) (hpq : p ≠ q)
    (single : (segment ℝ a b ∩ segment ℝ p q).Subsingleton)
    (ends : ∀ x ∈ segment ℝ a b ∩ segment ℝ p q, (x = a ∨ x = b) ∧ (x = p ∨ x = q)) :
    PairBound a b p q := by
  by_cases d : Disjoint (segment ℝ a b) (segment ℝ p q)
  · exact PairBound.disjoint d
  obtain ⟨x,hx⟩ := not_disjoint_iff_nonempty_inter.mp d
  have touch : segment ℝ a b ∩ segment ℝ p q ⊆ {x} := fun _ hy => single hy hx
  rcases ends x hx with ⟨rfl | rfl, hp | hq⟩
  · subst p
    exact PairBound.incident hab.symm hpq.symm touch
  · subst q
    apply PairBound.reverseRight
    exact PairBound.incident hab.symm hpq (segment_symm ℝ p x ▸ touch)
  · subst p
    apply PairBound.reverseLeft
    exact PairBound.incident hab hpq.symm (segment_symm ℝ a x ▸ touch)
  · subst q
    apply PairBound.reverseLeft
    apply PairBound.reverseRight
    rw [segment_symm ℝ a x,segment_symm ℝ p x] at touch
    exact PairBound.incident hab hpq touch

private theorem uniform_bound {ι : Type*} [Finite ι] {first last : ι → R3}
    (embed : EmbeddedEdges first last) :
    ∃ L ≥ (0:ℝ), ∀ (d : R3 → R3) (ε : ℝ), 0 ≤ ε →
      (∀ i, ‖d (first i)‖ ≤ ε ∧ ‖d (last i)‖ ≤ ε) →
      ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        dist (lineMap (d (first i)) (d (last i)) s) (lineMap (d (first j)) (d (last j)) t) ≤
          L * ε * dist (lineMap (first i) (last i) s) (lineMap (first j) (last j) t) := by
  classical
  have per (e : ι × ι) : PairBound (first e.1) (last e.1) (first e.2) (last e.2) := by
    rcases e with ⟨i,j⟩
    rcases eq_or_ne i j with rfl | h
    · exact PairBound.same (embed.nondegenerate _)
    · exact embedded_pair (embed.nondegenerate _) (embed.nondegenerate _)
        (embed.distinct _ _ h) (embed.endpoints _ _ h)
  choose K _ bound using per
  obtain ⟨L,hL,upp⟩ := (finite_range K).bddAbove.exists_ge 0
  refine ⟨L,hL,fun d ε hε h i j s hs t ht =>
    (bound (i,j) d ε hε (h i).1 (h i).2 (h j).1 (h j).2 s hs t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (upp _ (mem_range_self (i,j))) hε) dist_nonneg

private theorem small_extension (A : Type*) (L : ℝ) (hL : 0 ≤ L) :
    ∃ ε > (0:ℝ), ∀ f e : A → R3, (∀ x y, dist (e x) (e y) ≤ L*ε*dist (f x) (f y)) →
      ∃ Φ : TopAmbientIsotopy, ∀ t : unitInterval, ∀ a, Φ.H t (f a) = f a + (t:ℝ) • e a := by
  let M := lipschitzExtensionConstant R3
  let k : ℝ≥0 := ⟨1 / (2*((M:ℝ)+1)), by positivity⟩
  have hk : 0 < (k:ℝ) := by change 0 < 1 / (2*((M:ℝ)+1)); positivity
  let ε := (k:ℝ)/(L+1)
  have hε : 0 < ε := div_pos hk (by linarith)
  have small : M*k ≤ (1/2:ℝ≥0) := by
    change (M:ℝ)*(1/(2*((M:ℝ)+1))) ≤ ((1/2:ℝ≥0):ℝ)
    push_cast
    field_simp
    linarith [M.2]
  have hLε : L*ε ≤ k := by
    rw [show L * ε = (k:ℝ)*L/(L+1) from by dsimp [ε]; ring,div_le_iff₀ (by linarith)]
    nlinarith only [hk.le]
  exact ⟨ε,hε,fun f e h => motion_of_displacement_bound f e k small (fun x y =>
    (h x y).trans (mul_le_mul_of_nonneg_right hLε dist_nonneg))⟩

/-- Fix a whole neighborhood of a compact set while moving the graph.
Every edge touching this set must have both of its endpoints fixed. -/
theorem relative_graph_perturbation {ι : Type*} [Finite ι] {first last : ι → R3}
    (embed : EmbeddedEdges first last) {P F : Set R3} (compact : IsCompact P)
    (near : ∀ i x, x ∈ P → x ∈ segment ℝ (first i) (last i) → first i ∈ F ∧ last i ∈ F) :
    ∃ ε > (0:ℝ), ∃ U : Set R3, IsOpen U ∧ P ⊆ U ∧
      ∀ d : R3 → R3, (∀ i, ‖d (first i)‖ ≤ ε ∧ ‖d (last i)‖ ≤ ε) → (∀ x ∈ F, d x = 0) →
      ∃ Φ : TopAmbientIsotopy, (∀ t : unitInterval, EqOn (Φ.H t) id U) ∧
        ∀ t : unitInterval, ∀ i, ∀ s ∈ Icc (0:ℝ) 1, Φ.H t (lineMap (first i) (last i) s) =
          lineMap (first i + (t:ℝ) • d (first i)) (last i + (t:ℝ) • d (last i)) s := by
  classical
  let moving := ⋃ i : {i // ¬(first i ∈ F ∧ last i ∈ F)}, segment ℝ (first i) (last i)
  have hm : IsCompact moving := isCompact_iUnion (fun i => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (lineMap (first i) (last i) : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional)
  have clear : P ⊆ movingᶜ := by
    intro x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact i.property (near i x hx hi)
  obtain ⟨δ,hδ,hW⟩ := compact.exists_cthickening_subset_open hm.isClosed.isOpen_compl clear
  let W := cthickening δ P
  obtain ⟨r,hr,hgap⟩ := exists_pos_forall_lt_edist hm (show IsClosed W from isClosed_cthickening)
    (by apply Set.disjoint_left.mpr; intro x hx hy; exact hW hy hx)
  have hr' : 0 < (r:ℝ) := hr
  have gap {x y : R3} (hx : x ∈ moving) (hy : y ∈ W) : (r:ℝ) ≤ dist x y := by
    have h := hgap _ hx _ hy
    rw [edist_nndist] at h
    exact_mod_cast h.le
  obtain ⟨L,hL,bound⟩ := uniform_bound embed
  let D := max L (1/(r:ℝ))
  have hD : 0 ≤ D := hL.trans (le_max_left ..)
  obtain ⟨ε,hε,get⟩ := small_extension ((ι × unitInterval) ⊕ W) D hD
  refine ⟨ε,hε,thickening δ P,isOpen_thickening,self_subset_thickening hδ P,fun d h fix => ?_⟩
  let a (u : ι × unitInterval) := lineMap (first u.1) (last u.1) (u.2:ℝ)
  let b (u : ι × unitInterval) := lineMap (d (first u.1)) (d (last u.1)) (u.2:ℝ)
  have mixed (u : ι × unitInterval) (y : W) : dist (b u) 0 ≤ D * ε * dist (a u) y.val := by
    rw [dist_zero_right]
    by_cases stay : first u.1 ∈ F ∧ last u.1 ∈ F
    · simp only [b,fix _ stay.1,fix _ stay.2,lineMap_same_apply,norm_zero]
      positivity
    · have hx : a u ∈ moving := mem_iUnion.mpr ⟨⟨u.1,stay⟩,lineMap_mem_segment ℝ _ _ u.2.property⟩
      calc
        _ ≤ ε := norm_mix d (h u.1).1 (h u.1).2 _ u.2.property
        _ = (1/(r:ℝ)) * ε * r := by field_simp
        _ ≤ D * ε * dist (a u) y.val := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) hε.le) (gap hx y.property)
            r.2 (mul_nonneg hD hε.le)
  obtain ⟨Φ,hΦ⟩ := get (Sum.elim a Subtype.val) (Sum.elim b (fun _ => 0)) (by
    rintro (u | u) (v | v)
    · exact (bound d ε hε.le h u.1 v.1 _ u.2.property _ v.2.property).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hε.le) dist_nonneg)
    · exact mixed u v
    · simpa only [Sum.elim_inl,Sum.elim_inr,dist_comm] using mixed v u
    · simpa only [Sum.elim_inr,dist_self] using
        (show 0 ≤ D * ε * dist u.val v.val from by positivity))
  refine ⟨Φ,?_,fun t i s hs => (hΦ t (Sum.inl (i,⟨s,hs⟩))).trans ?_⟩
  · intro t x hx
    simpa using hΦ t (Sum.inr ⟨x,thickening_subset_cthickening _ _ hx⟩)
  · simp only [Sum.elim_inl,a,b,lineMap_apply_module]
    module

/-- Every sufficiently small simultaneous displacement of the vertices of a finite
embedded spatial graph extends to an ambient isotopy which is exactly affine on
each segment for the entire interpolation. Edges with fixed endpoints stay fixed. -/
theorem ambient_graph_perturbation {ι : Type*} [Finite ι] {first last : ι → R3}
    (embed : EmbeddedEdges first last) :
    ∃ ε > (0:ℝ), ∀ d : R3 → R3, (∀ i, ‖d (first i)‖ ≤ ε ∧ ‖d (last i)‖ ≤ ε) →
      ∃ Φ : TopAmbientIsotopy, ∀ t : unitInterval, ∀ i, ∀ s ∈ Icc (0:ℝ) 1,
        Φ.H t (lineMap (first i) (last i) s) =
          lineMap (first i + (t:ℝ) • d (first i)) (last i + (t:ℝ) • d (last i)) s := by
  obtain ⟨ε,hε,_,_,_,get⟩ := relative_graph_perturbation embed (P := ∅) (F := ∅) isCompact_empty (by simp)
  refine ⟨ε,hε,fun d h => ?_⟩
  obtain ⟨Φ,_,edges⟩ := get d h (by simp)
  exact ⟨Φ,edges⟩

end
end Submission.Lib.RelativeGraphBraiding.GraphPerturbation
