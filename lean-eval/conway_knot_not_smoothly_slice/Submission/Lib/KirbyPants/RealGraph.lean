import Submission.Lib.KirbyRealization.RationalEdges
import Submission.Lib.KirbyIsotopy.RealEdges

/-! Scalar extension of the finite graph in a pants certificate. -/
namespace Submission.Lib.KirbyPants

open Set Filter Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands
open Submission.Lib.MarkedHandles (loopImage)
open scoped Topology

noncomputable section

abbrev RealPlane := ℝ × ℝ
abbrev Vertex := Plane × Point
abbrev RealVertex := RealPlane × R3

def castPlane (u : Plane) : RealPlane := (u.1, u.2)

def castVertex : Vertex →+ RealVertex where
  toFun p := (castPlane p.1, realPoint p.2)
  map_zero' := by ext <;> simp [castPlane, realPoint]
  map_add' x y := by ext <;> simp [castPlane, realPoint]

def graph (faces : List Patch) : Set Vertex :=
  {z | ∃ t ∈ faces, z ∈ convexHull ℚ (range t)}

def realGraph (faces : List Patch) : Set RealVertex :=
  {z | ∃ t ∈ faces, z ∈ convexHull ℝ (range (castVertex ∘ t))}

def realRectangle (a b c d : ℚ) : Set RealPlane :=
  Icc (a : ℝ) b ×ˢ Icc (c : ℝ) d

def realInside (a b c d : ℚ) : Set RealPlane :=
  Ioo (a : ℝ) b ×ˢ Ioo (c : ℝ) d

def realRim (a b c d : ℚ) : Set RealPlane :=
  realRectangle a b c d \ realInside a b c d

def realPants : Set RealPlane :=
  realRectangle 0 5 0 3 \ (realInside 1 2 1 2 ∪ realInside 3 4 1 2)

private def approxRat (s : Finset ℝ) : ℝ →ₗ[ℚ] ℚ :=
  (Submission.Lib.KirbyRealization.rationalFunctional_on s).choose

private theorem approx_one (s : Finset ℝ) : approxRat s 1 = 1 :=
  (Submission.Lib.KirbyRealization.rationalFunctional_on s).choose_spec.1

private theorem approx_mul (s : Finset ℝ) (x : ℝ) (q : ℚ) :
    approxRat s (x * (q : ℝ)) = approxRat s x * q := by
  simpa only [Rat.smul_def, smul_eq_mul, mul_comm, Rat.cast_id] using (approxRat s).map_smul q x

private theorem approx_cast (s : Finset ℝ) (q : ℚ) : approxRat s (q : ℝ) = q := by
  simpa only [one_mul, approx_one] using approx_mul s 1 q

private theorem eventually_lt (x y : ℝ) :
    ∀ᶠ s in atTop, approxRat s x < approxRat s y ↔ x < y := by
  classical
  filter_upwards [eventually_ge_atTop ({x,y} : Finset ℝ)] with s hs
  have hm := (Submission.Lib.KirbyRealization.rationalFunctional_on s).choose_spec.2
  exact hm.lt_iff_lt (hs (by simp)) (hs (by simp))

private theorem eventually_le (x y : ℝ) :
    ∀ᶠ s in atTop, approxRat s x ≤ approxRat s y ↔ x ≤ y := by
  filter_upwards [eventually_lt y x] with s hs
  simpa only [not_lt] using not_congr hs

private theorem approx_tendsto (x : ℝ) : Tendsto (fun s => (approxRat s x : ℝ)) atTop (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn ha
    filter_upwards [eventually_lt (q : ℝ) x] with s hs
    have := hs.mpr hqx
    rw [approx_cast] at this
    exact hq.trans (by exact_mod_cast this)
  · intro b hb
    obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hb
    filter_upwards [eventually_lt x (q : ℝ)] with s hs
    have := hs.mpr hxq
    rw [approx_cast] at this
    exact lt_trans (by exact_mod_cast this) hq

private def ratPlane (s : Finset ℝ) (p : RealPlane) : Plane := (approxRat s p.1, approxRat s p.2)

private def ratPoint (s : Finset ℝ) (p : R3) : Point := fun i => approxRat s (p i)

private def ratVertex (s : Finset ℝ) : RealVertex →+ Vertex where
  toFun p := (ratPlane s p.1, ratPoint s p.2)
  map_zero' := by ext <;> simp [ratPlane, ratPoint]
  map_add' x y := by ext <;> simp [ratPlane, ratPoint]

private theorem tendsto_plane (x : RealPlane) :
    Tendsto (fun s => castPlane (ratPlane s x)) atTop (𝓝 x) :=
  (approx_tendsto x.1).prodMk_nhds (approx_tendsto x.2)

private theorem tendsto_point (x : R3) :
    Tendsto (fun s => realPoint (ratPoint s x)) atTop (𝓝 x) :=
  ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => approx_tendsto (x i))

private theorem rat_smul (s : Finset ℝ) (x : ℝ) (p : Vertex) :
    ratVertex s (x • castVertex p) = approxRat s x • p := by
  ext <;> simp [ratVertex, castVertex, ratPlane, ratPoint, castPlane, realPoint, approx_mul]

private theorem cast_smul (q : ℚ) (p : Vertex) : castVertex (q • p) = (q : ℝ) • castVertex p := by
  ext <;> simp [castVertex, castPlane, realPoint]

theorem cast_mem_graph {faces : List Patch} {p : Vertex} (hp : p ∈ graph faces) :
    castVertex p ∈ realGraph faces := by
  obtain ⟨t, ht, hx⟩ := hp
  obtain ⟨ι, _, w, v, hw, hw1, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  refine ⟨t, ht, mem_convexHull_of_exists_fintype (fun i => (w i : ℝ)) (fun i => castVertex (v i))
    (fun i => by exact_mod_cast hw i) (by exact_mod_cast hw1) ?_ ?_⟩
  · intro i
    obtain ⟨k, hk⟩ := hv i
    exact ⟨k, congrArg castVertex hk⟩
  · simp only [map_sum, cast_smul]

private theorem eventually_mem_graph {faces : List Patch} {p : RealVertex} (hp : p ∈ realGraph faces) :
    ∀ᶠ s in atTop, ratVertex s p ∈ graph faces := by
  obtain ⟨t, ht, hx⟩ := hp
  obtain ⟨ι, _, w, v, hw, hw1, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose k hk using hv
  have hw' : ∀ᶠ s in atTop, ∀ i, 0 ≤ approxRat s (w i) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_le 0 (w i)] with s hs
    simpa only [map_zero] using hs.mpr (hw i)
  filter_upwards [hw'] with s hs
  refine ⟨t, ht, mem_convexHull_of_exists_fintype (fun i => approxRat s (w i)) (fun i => t (k i))
    hs (by rw [← map_sum, hw1, approx_one]) (fun i => mem_range_self _) ?_⟩
  simp only [← hk, comp_apply, map_sum, rat_smul]

theorem isCompact_realGraph (faces : List Patch) : IsCompact (realGraph faces) := by
  induction faces with
  | nil => simp [realGraph]
  | cons t ts ih =>
    have h : realGraph (t :: ts) = convexHull ℝ (range (castVertex ∘ t)) ∪ realGraph ts := by
      ext p
      simp [realGraph, or_and_right, exists_or]
    rw [h]
    exact ((finite_range _).isCompact_convexHull ℝ).union ih

private theorem tendsto_vertex (p : RealVertex) :
    Tendsto (fun s => castVertex (ratVertex s p)) atTop (𝓝 p) :=
  (tendsto_plane p.1).prodMk_nhds (tendsto_point p.2)

theorem fst_injOn_realGraph {faces : List Patch} (h : InjOn Prod.fst (graph faces)) :
    InjOn Prod.fst (realGraph faces) := by
  intro x hx y hy he
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_vertex x) (tendsto_vertex y)
  filter_upwards [eventually_mem_graph hx, eventually_mem_graph hy] with s hs ht
  exact congrArg castVertex (h hs ht (congrArg (ratPlane s) he))

theorem snd_injOn_realGraph {faces : List Patch} (h : InjOn Prod.snd (graph faces)) :
    InjOn Prod.snd (realGraph faces) := by
  intro x hx y hy he
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_vertex x) (tendsto_vertex y)
  filter_upwards [eventually_mem_graph hx, eventually_mem_graph hy] with s hs ht
  exact congrArg castVertex (h hs ht (congrArg (ratPoint s) he))

private theorem eventually_locus {p : Loop} {x : R3} (hx : x ∈ loopImage p) :
    ∀ᶠ s in atTop, ratPoint s x ∈ locus p := by
  rw [Submission.Lib.KirbyIsotopy.loopImage_carrier] at hx
  obtain ⟨e, he, u, v, hu, hv, huv, rfl⟩ := hx
  filter_upwards [eventually_le 0 u, eventually_le 0 v] with s h₁ h₂
  refine ⟨e, he, approxRat s u, approxRat s v, ?_, ?_, ?_, ?_⟩
  · simpa only [map_zero] using h₁.mpr hu
  · simpa only [map_zero] using h₂.mpr hv
  · rw [← map_add, huv, approx_one]
  · ext i
    simp [ratPoint, realPoint, approx_mul]

theorem disjoint_realGraph_loopImage {faces : List Patch} {p : Loop}
    (h : Disjoint (Prod.snd '' graph faces) (locus p)) :
    Disjoint (Prod.snd '' realGraph faces) (loopImage p) := by
  apply disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ hx
  obtain ⟨s, hs, ht⟩ := ((eventually_mem_graph hz).and (eventually_locus hx)).exists
  exact disjoint_left.mp h (mem_image_of_mem Prod.snd hs) ht

private theorem eventually_rectangle (a b c d : ℚ) (x : RealPlane) :
    ∀ᶠ s in atTop, ratPlane s x ∈ rectangle a b c d ↔ x ∈ realRectangle a b c d := by
  filter_upwards [eventually_le (a : ℝ) x.1, eventually_le x.1 (b : ℝ),
    eventually_le (c : ℝ) x.2, eventually_le x.2 (d : ℝ)] with s h₁ h₂ h₃ h₄
  simp only [approx_cast] at h₁ h₂ h₃ h₄
  exact and_congr (and_congr h₁ h₂) (and_congr h₃ h₄)

private theorem eventually_inside (a b c d : ℚ) (x : RealPlane) :
    ∀ᶠ s in atTop, ratPlane s x ∈ inside a b c d ↔ x ∈ realInside a b c d := by
  filter_upwards [eventually_lt (a : ℝ) x.1, eventually_lt x.1 (b : ℝ),
    eventually_lt (c : ℝ) x.2, eventually_lt x.2 (d : ℝ)] with s h₁ h₂ h₃ h₄
  simp only [approx_cast] at h₁ h₂ h₃ h₄
  exact and_congr (and_congr h₁ h₂) (and_congr h₃ h₄)

private theorem eventually_rim (a b c d : ℚ) (x : RealPlane) :
    ∀ᶠ s in atTop, ratPlane s x ∈ rim a b c d ↔ x ∈ realRim a b c d := by
  filter_upwards [eventually_rectangle a b c d x, eventually_inside a b c d x] with s hr hi
  exact and_congr hr (not_congr hi)

private theorem eventually_pants (x : RealPlane) :
    ∀ᶠ s in atTop, ratPlane s x ∈ pants ↔ x ∈ realPants := by
  filter_upwards [eventually_rectangle 0 5 0 3 x, eventually_inside 1 2 1 2 x,
    eventually_inside 3 4 1 2 x] with s hr h₁ h₂
  exact and_congr hr (not_congr (or_congr h₁ h₂))

theorem realGraph_domain {faces : List Patch} (h : Prod.fst '' graph faces = pants) :
    Prod.fst '' realGraph faces = realPants := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs, ht⟩ := ((eventually_mem_graph hp).and (eventually_pants p.1)).exists
    exact ht.mp (h ▸ mem_image_of_mem Prod.fst hs)
  · intro x hx
    apply ((isCompact_realGraph faces).image continuous_fst).isClosed.mem_of_tendsto (tendsto_plane x)
    filter_upwards [eventually_pants x] with s hs
    obtain ⟨p, hp, he⟩ := h.symm ▸ hs.mpr hx
    exact ⟨castVertex p, cast_mem_graph hp, congrArg castPlane he⟩

def imageOver {X Y : Type*} (G : Set (X × Y)) (A : Set X) : Set Y :=
  Prod.snd '' (G ∩ Prod.fst ⁻¹' A)

theorem realGraph_cuff {faces : List Patch} {a b c d : ℚ} {p : Loop}
    (h : imageOver (graph faces) (rim a b c d) = locus p) :
    imageOver (realGraph faces) (realRim a b c d) = loopImage p := by
  apply Subset.antisymm
  · rintro _ ⟨z, ⟨hz, hr⟩, rfl⟩
    rw [Submission.Lib.KirbyIsotopy.loopImage_closure]
    apply isClosed_closure.mem_of_tendsto (tendsto_point z.2)
    filter_upwards [eventually_mem_graph hz, eventually_rim a b c d z.1] with s hs ht
    apply subset_closure
    exact mem_image_of_mem realPoint (h ▸ (show (ratVertex s z).2 ∈ imageOver (graph faces) (rim a b c d)
      from ⟨ratVertex s z, ⟨hs, ht.mpr hr⟩, rfl⟩))
  · intro x hx
    have hcl : IsClosed (realRim a b c d) :=
      (isClosed_Icc.prod isClosed_Icc).inter (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl
    apply (((isCompact_realGraph faces).inter_right (hcl.preimage continuous_fst)).image
      continuous_snd).isClosed.mem_of_tendsto (tendsto_point x)
    filter_upwards [eventually_locus hx] with s hs
    obtain ⟨z, ⟨hg, hr⟩, he⟩ := h.symm ▸ hs
    refine ⟨castVertex z, ⟨cast_mem_graph hg, ?_⟩, congrArg realPoint he⟩
    change castPlane z.1 ∈ realRim a b c d
    simpa only [realRim, realRectangle, realInside, rim, rectangle, inside, Set.mem_sdiff,
      mem_prod, mem_Icc, mem_Ioo, castPlane, Rat.cast_le, Rat.cast_lt, mem_preimage] using hr

/-- The same list of triangles defines a compact real graph, injective over both factors.
Its spatial projection avoids the real dotted polygon and its restrictions to the three
boundary rectangles give the prescribed knots in the order of the slide. -/
theorem realGraph_of_slide {r b g b' : Loop} (h : Slide r b g b') :
    ∃ faces : List Patch,
      Prod.fst '' realGraph faces = realPants ∧ InjOn Prod.fst (realGraph faces) ∧
      InjOn Prod.snd (realGraph faces) ∧ Disjoint (Prod.snd '' realGraph faces) (loopImage r) ∧
      imageOver (realGraph faces) (realRim 1 2 1 2) = loopImage b ∧
      imageOver (realGraph faces) (realRim 3 4 1 2) = loopImage g ∧
      imageOver (realGraph faces) (realRim 0 5 0 3) = loopImage b' := by
  obtain ⟨faces, hd, h₁, h₂, hr, hb, hg, ho, _⟩ := h
  exact ⟨faces, realGraph_domain hd, fst_injOn_realGraph h₁, snd_injOn_realGraph h₂,
    disjoint_realGraph_loopImage hr, realGraph_cuff hb, realGraph_cuff hg, realGraph_cuff ho⟩

end
end Submission.Lib.KirbyPants
