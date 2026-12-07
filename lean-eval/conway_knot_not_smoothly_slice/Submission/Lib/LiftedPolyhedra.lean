-- Adapted from: here:o022
import Mathlib
import Submission.Lib.CubicalNeighborhood
import Submission.Lib.PolyhedralRegions.Polytopes

/-! Compact regular neighborhoods of lifted polyhedra in Hausdorff three-manifolds.
A local homeomorphism to three-space can have any number of sheets. A finite
family of lifted, affinely projected simplices has compact neighborhoods in any
prescribed open set. They strongly retract onto the exact union of the images,
have ambient half-space charts and a two-sided product collar, and their open
interiors are homotopy equivalent to the marked union by inclusion. -/


open Set Function
open scoped Topology unitInterval

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nonnegative barycentric coordinates of total mass one. -/
abbrev simplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- A closed face of the standard simplex in the common vertex space. -/
def face (s : Finset V) : Set (V → ℝ) :=
  {w | w ∈ simplex V ∧ ∀ i ∉ s, w i = 0}

def body (C : Finset (Finset V)) : Set (V → ℝ) := ⋃ s ∈ C, face s

set_option linter.deprecated false in
theorem compact_face (s : Finset V) : IsCompact (face s) := by
  have eq : face s = simplex V ∩ ⋂ i ∈ sᶜ, {w | w i = (0:ℝ)} := by
    ext w; simp [face]
  rw [eq]
  exact (isCompact_stdSimplex ℝ V).inter_right (isClosed_biInter (fun i _ => isClosed_eq (continuous_apply i) continuous_const))

theorem compact_body (C : Finset (Finset V)) : IsCompact (body C) :=
  C.finite_toSet.isCompact_biUnion fun s _ => compact_face s

def mass (M : Finset V) (w : V → ℝ) : ℝ := ∑ i ∈ M, w i

omit [Fintype V] [DecidableEq V] in
theorem continuous_mass (M : Finset V) : Continuous (mass M) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem mass_add_compl (M : Finset V) {w : V → ℝ} (hw : w ∈ simplex V) :
    mass M w + mass Mᶜ w = 1 := (Finset.sum_add_sum_compl M w).trans hw.2

theorem mass_unit (M : Finset V) {w : V → ℝ} (hw : w ∈ simplex V) :
    mass M w ∈ Icc (0:ℝ) 1 := by
  have pos (s : Finset V) : 0 ≤ mass s w := Finset.sum_nonneg fun i _ => hw.1 i
  exact ⟨pos M,by linarith [mass_add_compl M hw,pos Mᶜ]⟩

/-- Retain just the weights on the marked vertices and normalize their sum. -/
noncomputable def project (M : Finset V) (w : V → ℝ) (i : V) : ℝ := if i ∈ M then w i / mass M w else 0

theorem sum_project (M : Finset V) {w : V → ℝ} (pos : 0 < mass M w) :
    ∑ i, project M w i = 1 := by
  rw [show (∑ i, project M w i) = ∑ i ∈ M, w i / mass M w by
    simp [project,Finset.sum_ite_mem],← Finset.sum_div]
  exact div_self pos.ne'

theorem project_mem {M s : Finset V} {w : V → ℝ} (hw : w ∈ face s) (pos : 0 < mass M w) :
    project M w ∈ face (s ∩ M) := by
  refine ⟨⟨fun i => ?_,sum_project M pos⟩,fun i hi => ?_⟩
  · by_cases hm : i ∈ M <;> simp [project,hm,div_nonneg (hw.1.1 i) pos.le]
  · by_cases hm : i ∈ M
    · have hs : i ∉ s := fun hs => hi (Finset.mem_inter.mpr ⟨hs,hm⟩)
      simp [project,hm,hw.2 i hs]
    · simp [project,hm]

omit [DecidableEq V] in
theorem face_mono {s t : Finset V} (st : s ⊆ t) : face s ⊆ face t :=
  fun _ h => ⟨h.1,fun i hi => h.2 i (fun h => hi (st h))⟩

theorem project_of_face {M : Finset V} {w : V → ℝ} (hw : w ∈ face M) : project M w = w := by
  have tot : mass M w = 1 := by
    rw [← mass_add_compl M hw.1]
    have zz : mass Mᶜ w = 0 := Finset.sum_eq_zero fun i hi => hw.2 i (Finset.mem_compl.mp hi)
    simp [zz]
  ext i
  by_cases hi : i ∈ M
  · simp [project,hi,tot]
  · simp [project,hi,hw.2 i hi]

theorem mass_of_face {M : Finset V} {w : V → ℝ} (hw : w ∈ face M) : mass M w = 1 := by
  have zz : mass Mᶜ w = 0 := Finset.sum_eq_zero fun i hi => hw.2 i (Finset.mem_compl.mp hi)
  simpa [zz] using mass_add_compl M hw.1

omit [Fintype V] in
theorem continuousOn_project (M : Finset V) : ContinuousOn (project M) {w | 0 < mass M w} := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i ∈ M
  · simpa [project,hi,Pi.div_def] using (continuous_apply i).continuousOn.div (continuous_mass M).continuousOn
      (fun _ hw => ne_of_gt hw)
  · simpa [project,hi] using (continuousOn_const (c := (0:ℝ)) (s := {w | 0 < mass M w}))

set_option linter.deprecated false in
omit [DecidableEq V] in
theorem convex_face (s : Finset V) : Convex ℝ (face s) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab,fun i hi => by
    simp [hx.2 i hi,hy.2 i hi]⟩

/-- The map at time t moves each point of the open star towards the
normalized marked weights within the very same closed simplex. -/
noncomputable def deform (M : Finset V) (t : ℝ) (w : V → ℝ) : V → ℝ :=
  (1-t) • w + t • project M w

theorem deform_mem {M s : Finset V} {w : V → ℝ} (hw : w ∈ face s) (pos : 0 < mass M w)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : deform M t w ∈ face s :=
  convex_face s hw (face_mono Finset.inter_subset_left (project_mem hw pos))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem mass_deform {M s : Finset V} {w : V → ℝ} (hw : w ∈ face s) (pos : 0 < mass M w) (t : ℝ) :
    mass M (deform M t w) = (1-t)*mass M w + t := by
  have res := mass_of_face (face_mono Finset.inter_subset_right (project_mem hw pos))
  change mass M ((1-t) • w + t • project M w) = _
  simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    show (∑ i ∈ M, project M w i) = 1 from res,mul_one]

/-- An upward closed set of strictly positive masses retracts onto its marked subcomplex. -/
theorem strong_retract_mass (C : Finset (Finset V)) (M : Finset V) (P : ℝ → Prop) (one : P 1)
    (positive : ∀ a, P a → 0 < a) (up : ∀ a b, P a → a ≤ b → P b) :
    let X := {w ∈ body C | P (mass M w)}
    let S := body C ∩ face M
    S ⊆ X ∧ ∃ H : unitInterval × X → X, Continuous H ∧ (∀ x, H (0,x) = x) ∧
      (∀ x, (H (1,x)).val ∈ S) ∧ ∀ t x, x.val ∈ S → H (t,x) = x := by
  classical
  intro X S
  refine ⟨fun w hw => ⟨hw.1,(mass_of_face hw.2).symm ▸ one⟩,?_⟩
  have stay (t : unitInterval) (x : X) : deform M t.val x.val ∈ X := by
    obtain ⟨s,hs,wx⟩ := mem_iUnion₂.mp x.property.1
    have pos := positive _ x.property.2
    refine ⟨mem_iUnion₂.mpr ⟨s,hs,deform_mem wx pos t.property⟩,?_⟩
    rw [mass_deform wx pos]
    have le := (mass_unit M wx.1).2
    apply up _ _ x.property.2
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr le)]
  let H (p : unitInterval × X) : X := ⟨deform M p.1.val p.2.val,stay ..⟩
  have wcont : Continuous (fun p : unitInterval × X => p.2.val) := continuous_subtype_val.comp continuous_snd
  have tcont : Continuous (fun p : unitInterval × X => p.1.val) := continuous_subtype_val.comp continuous_fst
  have wc := (continuousOn_project M).comp_continuous wcont (fun p => positive _ p.2.property.2)
  refine ⟨H,Continuous.subtype_mk (((continuous_const.sub tcont).smul wcont).add (tcont.smul wc)) _,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    simp [H,deform]
  · intro x
    obtain ⟨s,hs,wx⟩ := mem_iUnion₂.mp x.property.1
    have pw := project_mem wx (positive _ x.property.2)
    have hm := face_mono Finset.inter_subset_right pw
    change deform M 1 x.val ∈ body C ∩ face M
    have rest : project M x.val ∈ body C := mem_iUnion₂.mpr ⟨s,hs,face_mono Finset.inter_subset_left pw⟩
    simpa [deform] using And.intro rest hm
  · intro t x hx
    apply Subtype.ext
    change (1-t.val) • x.val + t.val • project M x.val = x.val
    rw [project_of_face hx.2,← add_smul,sub_add_cancel,one_smul]

/-- Every superlevel of positive marked mass is a strong deformation
retract onto its marked subcomplex. -/
theorem strong_retract (C : Finset (Finset V)) (M : Finset V) {r : ℝ} (pr : 0 < r) (lr : r ≤ 1) :
    let X := {w ∈ body C | r ≤ mass M w}
    let S := body C ∩ face M
    S ⊆ X ∧ ∃ H : unitInterval × X → X, Continuous H ∧ (∀ x, H (0,x) = x) ∧
      (∀ x, (H (1,x)).val ∈ S) ∧ ∀ t x, x.val ∈ S → H (t,x) = x :=
  strong_retract_mass C M (r ≤ ·) lr (fun _ hp => pr.trans_le hp) (fun _ _ => le_trans)

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Move a point along its join interval until its marked mass equals t. -/
noncomputable def shift (M : Finset V) (t : ℝ) (w : V → ℝ) : V → ℝ :=
  t • project M w + (1-t) • project Mᶜ w

theorem shift_apply (M : Finset V) {w : V → ℝ} (hw : w ∈ simplex V) (t : ℝ) (i : V) :
    shift M t w i = if i ∈ M then t*(w i/mass M w) else (1-t)*(w i/(1-mass M w)) := by
  have cm : mass Mᶜ w = 1 - mass M w := by linarith [mass_add_compl M hw]
  by_cases h : i ∈ M <;> simp [shift,project,h,cm]

theorem shift_mem {M s : Finset V} {w : V → ℝ} (hw : w ∈ face s)
    (m : mass M w ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : shift M t w ∈ face s := by
  have other : 0 < mass Mᶜ w := by linarith [mass_add_compl M hw.1,m.2]
  exact convex_face s (face_mono Finset.inter_subset_left (project_mem hw m.1))
    (face_mono Finset.inter_subset_left (project_mem hw other)) ht.1 (sub_nonneg.mpr ht.2)
    (add_sub_cancel _ _)

theorem mass_shift {M : Finset V} {w : V → ℝ} (hw : w ∈ simplex V) (pos : 0 < mass M w) (t : ℝ) :
    mass M (shift M t w) = t := by
  rw [show mass M (shift M t w) = ∑ i ∈ M, t*(w i/mass M w) from
    Finset.sum_congr rfl (fun i hi => by rw [shift_apply M hw,ite_eq_left hi]),
    ← Finset.mul_sum,← Finset.sum_div]
  change t * (mass M w / mass M w) = t
  rw [div_self pos.ne',mul_one]

theorem shift_same {M : Finset V} {w : V → ℝ} (hw : w ∈ simplex V) (m : mass M w ∈ Ioo (0:ℝ) 1) :
    shift M (mass M w) w = w := by
  ext i
  rw [shift_apply M hw]
  by_cases h : i ∈ M
  · rw [ite_eq_left h]; field_simp [m.1.ne']
  · rw [ite_eq_right h]; field_simp [(sub_pos.mpr m.2).ne']

theorem shift_shift {M s : Finset V} {w : V → ℝ} (hw : w ∈ face s) (m : mass M w ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    shift M u (shift M t w) = shift M u w := by
  have mem := shift_mem hw m (Ioo_subset_Icc_self ht)
  ext i
  rw [shift_apply M mem.1,mass_shift hw.1 m.1,shift_apply M hw.1,shift_apply M hw.1]
  by_cases h : i ∈ M
  · simp [h,ht.1.ne',mul_div_cancel_left₀]
  · simp [h,(sub_pos.mpr ht.2).ne',mul_div_cancel_left₀]

def band (C : Finset (Finset V)) (M : Finset V) : Set (V → ℝ) :=
  {w ∈ body C | mass M w ∈ Ioo (0:ℝ) 1}

def level (C : Finset (Finset V)) (M : Finset V) (c : ℝ) : Set (V → ℝ) :=
  {w ∈ body C | mass M w = c}

theorem continuous_shift {X : Type*} [TopologicalSpace X] (M : Finset V) (w : X → (V → ℝ)) (t : X → ℝ)
    (cw : Continuous w) (ct : Continuous t) (hw : ∀ x, w x ∈ simplex V)
    (pos : ∀ x, mass M (w x) ∈ Ioo (0:ℝ) 1) : Continuous (fun x => shift M (t x) (w x)) := by
  have first := (continuousOn_project M).comp_continuous cw (fun x => (pos x).1)
  have last := (continuousOn_project Mᶜ).comp_continuous cw (fun x =>
    show 0 < mass Mᶜ (w x) by linarith [mass_add_compl M (hw x),(pos x).2])
  exact (ct.smul first).add ((continuous_const.sub ct).smul last)

omit [DecidableEq V] in
theorem body_simplex {C : Finset (Finset V)} {w : V → ℝ} (hw : w ∈ body C) : w ∈ simplex V := by
  obtain ⟨_,_,h⟩ := mem_iUnion₂.mp hw
  exact h.1

theorem shift_level {C : Finset (Finset V)} {M : Finset V} {w : V → ℝ}
    (hw : w ∈ band C M) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : shift M t w ∈ level C M t := by
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp hw.1
  exact ⟨mem_iUnion₂.mpr ⟨s,hs,shift_mem ws hw.2 (Ioo_subset_Icc_self ht)⟩,mass_shift ws.1 hw.2.1 t⟩

omit [DecidableEq V] in
theorem level_band {C : Finset (Finset V)} {M : Finset V} {w : V → ℝ} {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) (hw : w ∈ level C M c) : w ∈ band C M := ⟨hw.1,hw.2.symm ▸ hc⟩

/-- The band between the two induced subcomplexes has exact product
coordinates, with marked mass as its interval coordinate. -/
noncomputable def product (C : Finset (Finset V)) (M : Finset V) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    band C M ≃ₜ level C M c × Ioo (0:ℝ) 1 where
  toFun w := (⟨shift M c w.val,shift_level w.property hc⟩,⟨mass M w.val,w.property.2⟩)
  invFun p := ⟨shift M p.2.val p.1.val,level_band p.2.property (shift_level (level_band hc p.1.property) p.2.property)⟩
  left_inv w := by
    apply Subtype.ext
    obtain ⟨s,_,ws⟩ := mem_iUnion₂.mp w.property.1
    exact (shift_shift ws w.property.2 hc _).trans (shift_same ws.1 w.property.2)
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      obtain ⟨s,_,ws⟩ := mem_iUnion₂.mp p.1.property.1
      have m := (level_band hc p.1.property).2
      exact (shift_shift ws m p.2.property _).trans
        (by simpa only [p.1.property.2] using shift_same ws.1 m)
    · apply Subtype.ext
      exact mass_shift (body_simplex p.1.property.1) (level_band hc p.1.property).2.1 _
  continuous_toFun := by
    exact (Continuous.subtype_mk (continuous_shift M _ _ continuous_subtype_val continuous_const
      (fun w => body_simplex w.property.1) (fun w => w.property.2)) _).prodMk
        (((continuous_mass M).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_shift M _ _ (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) (fun p => body_simplex p.1.property.1)
      (fun p => (level_band hc p.1.property).2)

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

private theorem interpolate_vertices {W : Type*} [AddCommGroup W] [Module ℝ W] (s : Finset R3)
    (hs : AffineIndependent ℝ ((↑) : s → R3)) (v : R3 → W) :
    ∃ A : R3 →ᵃ[ℝ] W, EqOn A v (s : Set R3) := by
  classical
  obtain ⟨u, hu, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis u ℝ R3 := ⟨Subtype.val, hind, by simpa using hspan⟩
  let : Fintype u := b.setFinite.fintype
  let A (i : u) := (AffineMap.lineMap (0 : W) (v (b i))).comp (b.coord i)
  refine ⟨∑ i, A i, fun x hx => ?_⟩
  let j : u := ⟨x, hu hx⟩
  let ev : (R3 →ᵃ[ℝ] W) →+ W := ⟨⟨(fun L => L (b j)), rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i, A i) = v (b j)
  rw [map_sum, Finset.sum_eq_single j]
  · simp [ev, A, b.coord_apply_eq]
  · intro i _ h
    simp [ev, A, b.coord_apply_ne h]
  · simp

variable {V : Type*} [Fintype V] [DecidableEq V]

def point (i j : V) : ℝ := if j = i then 1 else 0

theorem point_mem {s : Finset V} {i : V} (hi : i ∈ s) : point i ∈ face s := by
  refine ⟨⟨fun j => ?_,?_⟩,fun j hj => ?_⟩
  · by_cases e : j = i <;> simp [point,e]
  · simp [point]
  · have ne : j ≠ i := fun e => hj (e ▸ hi)
    simp [point,ne]

theorem sum_points {s : Finset V} {w : V → ℝ} (hw : w ∈ face s) :
    ∑ i ∈ s, w i • point i = w := by
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point,mul_ite,mul_one,mul_zero]
  by_cases hj : j ∈ s <;> simp [hj,eq_comm]
  exact hw.2 j hj

theorem hull_points (s : Finset V) : convexHull ℝ (point '' (s : Set V)) = face s := by
  have hx : point '' (s : Set V) ⊆ face s := by rintro _ ⟨i,hi,rfl⟩; exact point_mem hi
  apply le_antisymm (convexHull_min hx (convex_face s))
  intro w hw
  have mass := mass_of_face hw
  have pos : 0 < ∑ i ∈ s, w i := show 0 < MarkedWeights.mass s w by rw [mass]; exact zero_lt_one
  have e := s.centerMass_mem_convexHull (fun i _ => hw.1.1 i) pos
    (fun i hi => mem_image_of_mem point hi)
  rw [s.centerMass_eq_of_sum_1 _ mass,sum_points hw] at e
  exact e

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine realization of weights at specified vertex positions. -/
noncomputable def evaluate (p : V → E) : (V → ℝ) →ₗ[ℝ] E :=
  ∑ i, (LinearMap.proj i).smulRight (p i)

omit [DecidableEq V] in
theorem evaluate_apply (p : V → E) (w : V → ℝ) : evaluate p w = ∑ i, w i • p i := by
  simp [evaluate,LinearMap.sum_apply]

theorem evaluate_point (p : V → E) (i : V) : evaluate p (point i) = p i := by
  simp [evaluate_apply,point,ite_smul]

theorem image_face (p : V → E) (s : Finset V) :
    evaluate p '' face s = convexHull ℝ (p '' (s : Set V)) := by
  rw [← hull_points,(evaluate p).image_convexHull,image_image]
  simp [evaluate_point]

theorem affine_inverse_on_face {p : V → R3} {s : Finset V}
    (ind : AffineIndependent ℝ (fun i : s => p i.val)) :
    ∃ A : R3 →ᵃ[ℝ] (V → ℝ), ∀ w ∈ face s, A (evaluate p w) = w := by
  classical
  let q : Finset R3 := s.image p
  have bij : Bijective (fun i : s => (⟨p i.val,Finset.mem_image_of_mem _ i.property⟩ : q)) := by
    refine ⟨(fun i j eq => ind.injective (congrArg Subtype.val eq)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨i,hi⟩,rfl⟩
  let e := Equiv.ofBijective _ bij
  have iq : AffineIndependent ℝ ((↑) : q → R3) := (affineIndependent_equiv e).mp ind
  let g (x : R3) := if hx : x ∈ q then point (e.symm ⟨x,hx⟩).val else 0
  obtain ⟨A,ag⟩ := interpolate_vertices q iq g
  have atVert (i) (hi : i ∈ s) : A (p i) = point i := by
    rw [ag (Finset.mem_image_of_mem _ hi)]
    have hp : p i ∈ q := Finset.mem_image_of_mem _ hi
    simp only [g,dite_eq_left hp]
    change point (e.symm (e ⟨i,hi⟩)).val = point i
    rw [e.symm_apply_apply]
  refine ⟨A,?_⟩
  have onHull := AffineMap.eqOn_affineSpan (f := A.comp (evaluate p).toAffineMap)
    (g := AffineMap.id ℝ (V → ℝ)) (s := point '' (s : Set V)) (by
      rintro _ ⟨i,hi,rfl⟩
      simpa [evaluate_point] using atVert i hi)
  exact fun w hw => onHull (convexHull_subset_affineSpan _
    (show w ∈ convexHull ℝ (point '' (s : Set V)) by rwa [hull_points]))

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function
open scoped unitInterval

namespace Submission.Lib.LiftedPolyhedra

/-- A strong retraction exhibits the inclusion itself as a homotopy equivalence. -/
theorem homotopy_equiv_of_strong_retraction {Y : Type*} [TopologicalSpace Y] {S Z : Set Y} (sz : S ⊆ Z)
    (H : unitInterval × Z → Z) (ch : Continuous H) (start : ∀ z, H (0,z) = z)
    (last : ∀ z, (H (1,z)).val ∈ S) (fixed : ∀ t z, z.val ∈ S → H (t,z) = z) :
    ∃ e : ContinuousMap.HomotopyEquiv S Z, ∀ s, (e s).val = s.val := by
  let i : C(S,Z) := ⟨inclusion sz,continuous_inclusion sz⟩
  let r : C(Z,S) := ⟨fun z => ⟨(H (1,z)).val,last z⟩,
    (continuous_subtype_val.comp (ch.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have left : r.comp i = ContinuousMap.id S := by
    ext s
    exact congrArg (fun z : Z => z.val) (fixed 1 (i s) s.property)
  have right : (ContinuousMap.id Z).Homotopy (i.comp r) := ⟨⟨H,ch⟩,start,fun _ => rfl⟩
  exact ⟨⟨i,r,left ▸ ContinuousMap.Homotopic.refl _,⟨right.symm⟩⟩,fun _ => rfl⟩

/-- A cover of a space has a section if it has one over a subset into which
the entire space can be homotoped. -/
theorem covering_section_of_deformation {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (cov : IsCoveringMap p) {S : Set X} (u : S → E) (cu : Continuous u) (sec : ∀ z, p (u z) = z.val)
    (H : unitInterval × X → X) (ch : Continuous H) (start : ∀ x, H (0,x) = x)
    (last : ∀ x, H (1,x) ∈ S) : ∃ s : X → E, Continuous s ∧ ∀ x, p (s x) = x := by
  let r : C(X,S) := ⟨fun x => ⟨H (1,x),last x⟩,(ch.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let d : C(X,E) := ⟨u ∘ r,cu.comp r.continuous⟩
  let h : (ContinuousMap.id X).Homotopy ((⟨Subtype.val,continuous_subtype_val⟩ : C(S,X)).comp r) :=
    ⟨⟨H,ch⟩,start,fun _ => rfl⟩
  let G := h.symm.toContinuousMap
  have gd (x : X) : G (0,x) = p (d x) := (h.symm.map_zero_left x).trans (sec (r x)).symm
  let k := cov.liftHomotopy G d gd
  refine ⟨fun x => k (1,x),k.continuous.comp (continuous_const.prodMk continuous_id),fun x => ?_⟩
  exact (congr_fun (cov.liftHomotopy_lifts G d gd) (1,x)).trans (h.symm.map_one_left x)

end Submission.Lib.LiftedPolyhedra

open Set Function
open scoped Topology unitInterval

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {V Y : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Y]
variable {C : Finset (Finset V)} {D : Set Y}

/-- The marked weight on the patch, extended by zero. -/
noncomputable def ambientMass (e : body C ≃ₜ D) (M : Finset V) (y : Y) : ℝ := by
  classical
  exact if h : y ∈ D then mass M (e.symm ⟨y,h⟩).val else 0

omit [DecidableEq V] in
theorem ambientMass_apply (e : body C ≃ₜ D) (M : Finset V) (w : body C) :
    ambientMass e M (e w).val = mass M w.val := by
  classical
  simp [ambientMass,(e w).property]

omit [DecidableEq V] in
theorem belongs_of_positive (e : body C ≃ₜ D) (M : Finset V) {y : Y} (hy : 0 < ambientMass e M y) :
    y ∈ D := by
  classical
  by_contra h
  simp [ambientMass,h] at hy

omit [DecidableEq V] in
theorem compact_patch (e : body C ≃ₜ D) : IsCompact D := by
  classical
  let : CompactSpace (body C) := isCompact_iff_compactSpace.mp (compact_body _)
  exact isCompact_iff_compactSpace.mpr e.compactSpace

variable [T2Space Y]

theorem continuous_ambientMass (e : body C ≃ₜ D) (M : Finset V)
    (inside : ∀ w : body C, 0 < mass M w.val → (e w).val ∈ interior D) : Continuous (ambientMass e M) := by
  classical
  let f := ambientMass e M
  have onD : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_mass M).comp (continuous_subtype_val.comp e.symm.continuous)).congr
      (fun y => by simp [f,ambientMass,y.property])
  have zero {y} (hy : y ∉ interior D) : f y = 0 := by
    by_cases hd : y ∈ D
    · let w := e.symm ⟨y,hd⟩
      have yw : (e w).val = y := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← yw,show f (e w).val = mass M w.val from ambientMass_apply ..]
      exact le_antisymm (le_of_not_gt (fun h => hy (yw ▸ inside w h))) (mass_unit M (body_simplex w.property)).1
    · simp [f,ambientMass,hd]
  have off : ContinuousOn f (interior D)ᶜ := continuousOn_const.congr (fun y hy => zero hy)
  have all : D ∪ (interior D)ᶜ = univ := eq_univ_of_forall (fun y => by
    by_cases hy : y ∈ interior D
    · exact Or.inl (interior_subset hy)
    · exact Or.inr hy)
  exact continuousOn_univ.mp (all ▸ onD.union_of_isClosed off (compact_patch e).isClosed isOpen_interior.isClosed_compl)

/-- Restrict the realization to two corresponding subsets of its source and target. -/
noncomputable def slice (e : body C ≃ₜ D) {S : Set (V → ℝ)} {Z : Set Y}
    (src : S ⊆ body C) (tgt : Z ⊆ D)
    (matchSet : ∀ w : body C, w.val ∈ S ↔ (e w).val ∈ Z) : S ≃ₜ Z where
  toFun w := ⟨(e ⟨w.val,src w.property⟩).val,(matchSet ⟨w.val,src w.property⟩).mp w.property⟩
  invFun y := ⟨(e.symm ⟨y.val,tgt y.property⟩).val,(matchSet _).mpr (by simp)⟩
  left_inv w := Subtype.ext (congrArg (fun z : body C => z.val) (e.symm_apply_apply ⟨w.val,src w.property⟩))
  right_inv y := Subtype.ext (congrArg (fun z : D => z.val) (e.apply_symm_apply ⟨y.val,tgt y.property⟩))
  continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- Every point of an intermediate weight level can be approached from smaller weights. -/
theorem frontier_superlevel (e : body C ≃ₜ D) (M : Finset V) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (inside : ∀ w : body C, 0 < mass M w.val → (e w).val ∈ interior D) :
    frontier {y | c ≤ ambientMass e M y} = {y | ambientMass e M y = c} := by
  classical
  let f := ambientMass e M
  have cf := continuous_ambientMass e M inside
  apply Subset.antisymm
  · intro y hy
    exact (frontier_le_subset_eq continuous_const cf hy).symm
  intro y (hy : f y = c)
  obtain hd := belongs_of_positive e M (hy.symm ▸ hc.1)
  let w := e.symm ⟨y,hd⟩
  have yw : (e w).val = y := congrArg Subtype.val (e.apply_symm_apply _)
  have mw : mass M w.val = c := (ambientMass_apply e M w).symm.trans ((congrArg f yw).trans hy)
  have bw : w.val ∈ band C M := ⟨w.property,mw.symm ▸ hc⟩
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  let curve (t : unitInterval) : body C := ⟨shift M t.val w.val,mem_iUnion₂.mpr ⟨s,hs,shift_mem ws bw.2 t.property⟩⟩
  have cc : Continuous curve := (continuous_shift M _ _ continuous_const continuous_subtype_val
    (fun _ => ws.1) (fun _ => bw.2)).subtype_mk _
  let γ (t : ℝ) : Y := (e (curve (Set.projIcc 0 1 zero_le_one t))).val
  have cg : Continuous γ := continuous_subtype_val.comp (e.continuous.comp (cc.comp (continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one))))
  have atc : γ c = y := by
    change (e (curve _)).val = y
    rw [show curve (Set.projIcc 0 1 zero_le_one c) = w from Subtype.ext (by
      change shift M (Set.projIcc 0 1 zero_le_one c).val w.val = w.val
      rw [show (Set.projIcc 0 1 zero_le_one c).val = c from congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hc)),← mw]
      exact shift_same ws.1 bw.2),yw]
  have other : MapsTo γ (Ioo 0 c) {z | c ≤ f z}ᶜ := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,(ht.2.trans hc.2).le⟩
    have law : f (γ t) = t := (ambientMass_apply e M _).trans ((mass_shift ws.1 bw.2.1 _).trans
      (congrArg Subtype.val (projIcc_of_mem zero_le_one ht')))
    exact not_le.mpr (law ▸ ht.2)
  have cl : c ∈ closure (Ioo (0:ℝ) c) := by rw [closure_Ioo hc.1.ne]; exact ⟨hc.1.le,le_rfl⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure (show c ≤ f y from hy.ge),atc ▸ other.closure cg cl⟩

omit [T2Space Y] in
/-- Every intermediate open superlevel is homotopy equivalent to its marked
subset by the inclusion. -/
theorem open_superlevel_equiv (e : body C ≃ₜ D) (M : Finset V) (S : Set Y) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (inD : S ⊆ D) (marked : ∀ w : body C, w.val ∈ face M ↔ (e w).val ∈ S) :
    ∃ h : ContinuousMap.HomotopyEquiv S {y | r < ambientMass e M y}, ∀ s, (h s).val = s.val := by
  classical
  let f := ambientMass e M
  let N := {y | r < f y}
  let X := {w ∈ body C | r < mass M w}
  have nD : N ⊆ D := fun y hy => belongs_of_positive e M (hr.1.trans hy)
  have sN : S ⊆ N := by
    intro y hy
    obtain ⟨w,hw⟩ := e.surjective ⟨y,inD hy⟩
    have ey : (e w).val = y := congrArg Subtype.val hw
    change r < f y
    rw [← ey,show f (e w).val = mass M w.val from ambientMass_apply ..,mass_of_face ((marked w).mpr (ey.symm ▸ hy))]
    exact hr.2
  let h : X ≃ₜ N := slice e (fun _ h => h.1) nD (fun w => by
    change (w.val ∈ body C ∧ r < mass M w.val) ↔ r < ambientMass e M (e w).val
    simp [w.property,ambientMass_apply])
  have mh (w : X) : w.val ∈ face M ↔ (h w).val ∈ S := marked ⟨w.val,w.property.1⟩
  obtain ⟨_,H,ch,start,last,fixed⟩ := strong_retract_mass C M (r < ·) hr.2 (fun _ ht => hr.1.trans ht)
    (fun _ _ ht le => ht.trans_le le)
  apply homotopy_equiv_of_strong_retraction sN (fun p => h (H (p.1,h.symm p.2)))
    (h.continuous.comp (ch.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd))))
  · intro x; rw [start,h.apply_symm_apply]
  · exact fun x => (mh _).mp (last (h.symm x)).2
  · intro t x hx
    have mem := (mh (h.symm x)).mpr (by simpa using hx)
    rw [fixed t _ ⟨(h.symm x).property.1,mem⟩,h.apply_symm_apply]

/-- A compact neighborhood with a strong deformation retraction and a bicollar
of its entire frontier. The upper side of the collar lies in the neighborhood. -/
structure CollaredNeighborhood (S U : Set Y) where
  carrier : Set Y
  compact : IsCompact carrier
  contains : S ⊆ interior carrier
  within : carrier ⊆ U
  deform : unitInterval × carrier → carrier
  continuous_deform : Continuous deform
  at_zero : ∀ x, deform (0,x) = x
  at_one : ∀ x, (deform (1,x)).val ∈ S
  fixed : ∀ t x, x.val ∈ S → deform (t,x) = x
  collarDomain : Set Y
  collarOpen : IsOpen collarDomain
  collarWithin : collarDomain ⊆ U
  collar : frontier carrier × Ioo (0:ℝ) 1 ≃ₜ collarDomain
  collarAt : ∀ z, (collar (z,⟨1/2,by constructor <;> norm_num⟩)).val = z.val
  collarSide : ∀ z t, (collar (z,t)).val ∈ carrier ↔ 1/2 ≤ t.val
  interiorEquiv : ∃ e : ContinuousMap.HomotopyEquiv S (interior carrier), ∀ s, (e s).val = s.val

/-- Transport the two barycentric constructions to a compact realized patch.
The only ambient condition is that every simplex meeting the marked vertices
with positive weight lies in the interior of the patch and the given open set. -/
theorem collared_neighborhood_level (e : body C ≃ₜ D) (M : Finset V) (S U : Set Y)
    (inD : S ⊆ D) (marked : ∀ w : body C, w.val ∈ face M ↔ (e w).val ∈ S)
    (inside : ∀ w : body C, 0 < mass M w.val → (e w).val ∈ interior D ∩ U) :
    ∃ N : CollaredNeighborhood S U, N.carrier = {y | 1/2 ≤ ambientMass e M y} := by
  classical
  let c : ℝ := 1/2
  have pc : c ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [c]
  let f := ambientMass e M
  have cf := continuous_ambientMass e M (fun w hw => (inside w hw).1)
  let N := {y | c ≤ f y}
  let O := {y | f y ∈ Ioo (0:ℝ) 1}
  let X := {w ∈ body C | c ≤ mass M w}
  have law (w : body C) : f (e w).val = mass M w.val := ambientMass_apply ..
  have star {y} (hy : 0 < f y) : y ∈ interior D ∩ U := by
    obtain hd := belongs_of_positive e M hy
    obtain ⟨w,hw⟩ := e.surjective ⟨y,hd⟩
    have ey : (e w).val = y := congrArg Subtype.val hw
    exact ey ▸ inside w ((law w) ▸ (ey.symm ▸ hy))
  have nD : N ⊆ D := fun _ hy => interior_subset (star (pc.1.trans_le hy)).1
  have oD : O ⊆ D := fun _ hy => interior_subset (star hy.1).1
  have fr := frontier_superlevel e M pc (fun w hw => (inside w hw).1)
  change frontier N = {y | f y = c} at fr
  have frD : frontier N ⊆ D := fun y hy => oD (show f y ∈ Ioo 0 1 from (fr.subset hy : f y = c).symm ▸ pc)
  let en : X ≃ₜ N := slice e (fun _ h => h.1) nD (fun w => by
    change (w.val ∈ body C ∧ c ≤ mass M w.val) ↔ c ≤ f (e w).val
    simp [w.property,law])
  let eo : band C M ≃ₜ O := slice e (fun _ h => h.1) oD (fun w => by
    change (w.val ∈ body C ∧ mass M w.val ∈ Ioo 0 1) ↔ f (e w).val ∈ Ioo 0 1
    simp [w.property,law])
  let eb : level C M c ≃ₜ frontier N := slice e (fun _ h => h.1) frD (fun w => by
    rw [fr]
    change (w.val ∈ body C ∧ mass M w.val = c) ↔ f (e w).val = c
    simp [w.property,law])
  have zen (w : X) : w.val ∈ face M ↔ (en w).val ∈ S := marked ⟨w.val,w.property.1⟩
  obtain ⟨_,H,cont,at0,at1,fix⟩ := strong_retract C M pc.1 pc.2.le
  let h (p : unitInterval × N) := en (H (p.1,en.symm p.2))
  let b := ((eb.symm.prodCongr (Homeomorph.refl <| Ioo (0:ℝ) 1)).trans (product C M pc).symm).trans eo
  refine ⟨⟨N,(compact_patch e).of_isClosed_subset (isClosed_le continuous_const cf) nD,?_,
    fun _ hy => (star (pc.1.trans_le hy)).2,h,
    en.continuous.comp (cont.comp (continuous_fst.prodMk (en.symm.continuous.comp continuous_snd))),
    ?_,?_,?_,O,isOpen_Ioo.preimage cf,fun _ hy => (star hy.1).2,b,?_,?_,?_⟩,rfl⟩
  · intro y hy
    obtain ⟨w,hw⟩ := e.surjective ⟨y,inD hy⟩
    have ey : (e w).val = y := congrArg Subtype.val hw
    have my := mass_of_face ((marked w).mpr (ey.symm ▸ hy))
    apply (interior_mono (show {q | c < f q} ⊆ N from fun q (h : c < f q) => show c ≤ f q from h.le))
    rw [(isOpen_lt continuous_const cf).interior_eq]
    change c < f y
    rw [← ey,law,my]
    exact pc.2
  · intro x
    change en (H (0,en.symm x)) = x
    rw [at0,en.apply_symm_apply]
  · exact fun x => (zen _).mp (at1 (en.symm x)).2
  · intro t x hx
    have mem := (zen (en.symm x)).mpr (by simpa using hx)
    change en (H (t,en.symm x)) = x
    rw [fix _ _ ⟨(en.symm x).property.1,mem⟩,en.apply_symm_apply]
  · intro z
    let w := eb.symm z
    have eq : shift M c w.val = w.val := by
      simpa only [w.property.2] using shift_same (body_simplex w.property.1) (level_band pc w.property).2
    change (e ⟨shift M c w.val,_⟩).val = z.val
    calc
      _ = (e ⟨w.val,w.property.1⟩).val := congrArg (fun q : body C => (e q).val) (Subtype.ext eq)
      _ = z.val := congrArg (fun q : frontier N => q.val) (eb.apply_symm_apply z)
  · intro z t
    let w := eb.symm z
    have m := mass_shift (body_simplex w.property.1) (level_band pc w.property).2.1 t.val
    change c ≤ f (e ⟨shift M t.val w.val,_⟩).val ↔ c ≤ t.val
    rw [law,m]
  · have intEq : interior N = {z | c < f z} := by
      apply Subset.antisymm
      · intro z hz
        have hz' : c ≤ f z := interior_subset hz
        exact lt_of_le_of_ne hz' (fun eq => (fr.symm.subset (show f z = c from eq.symm)).2 hz)
      · exact interior_maximal (fun z (hz : c < f z) => show c ≤ f z from hz.le) (isOpen_lt continuous_const cf)
    rw [intEq]
    exact open_superlevel_equiv e M S pc inD marked

theorem collared_neighborhood (e : body C ≃ₜ D) (M : Finset V) (S U : Set Y)
    (inD : S ⊆ D) (marked : ∀ w : body C, w.val ∈ face M ↔ (e w).val ∈ S)
    (inside : ∀ w : body C, 0 < mass M w.val → (e w).val ∈ interior D ∩ U) :
    Nonempty (CollaredNeighborhood S U) :=
  let ⟨N,_⟩ := collared_neighborhood_level e M S U inD marked inside
  ⟨N⟩

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function
open scoped unitInterval

namespace Submission.Lib.LiftedPolyhedra

/-- The terminal covering condition on a neighborhood in the disk tower. -/
def DoubleCoverSections (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (W : Type) [TopologicalSpace W] (π : W → X), IsCoveringMap π →
    (∀ x, Nat.card (π ⁻¹' {x}) = 2) → ∃ s : X → W, Continuous s ∧ ∀ x, π (s x) = x

/-- Restrict a double cover of the compact region to its interior and extend
the resulting section along the deformation to its marked subset. -/
theorem MarkedWeights.CollaredNeighborhood.double_cover_sections {Y : Type} [TopologicalSpace Y] {S U : Set Y}
    (N : MarkedWeights.CollaredNeighborhood S U) (term : DoubleCoverSections (interior N.carrier)) :
    DoubleCoverSections N.carrier := by
  intro W _ π cov degree
  let B : Set N.carrier := Subtype.val ⁻¹' interior N.carrier
  let e : B ≃ₜ interior N.carrier := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun y => ⟨⟨y.val,interior_subset y.property⟩,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let f := e ∘ B.restrictPreimage π
  have cf : IsCoveringMap f := (cov.restrictPreimage B).homeomorph_comp e
  have count (x : interior N.carrier) : Nat.card (f ⁻¹' {x}) = 2 := by
    let y : N.carrier := ⟨x.val,interior_subset x.property⟩
    let eqv : (f ⁻¹' {x}) ≃ (π ⁻¹' {y}) := {
      toFun := fun z => ⟨z.val.val,Subtype.ext (congrArg (fun s : interior N.carrier => s.val) (show f z.val = x from z.property))⟩
      invFun := fun v => ⟨⟨v.val,show π v.val ∈ B from (v.property : π v.val = y).symm ▸ x.property⟩,
        Subtype.ext (congrArg (fun z : N.carrier => z.val) (show π v.val = y from v.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr eqv).trans (degree y)
  obtain ⟨s,cs,sec⟩ := term _ f cf count
  let u (z : B) := (s (e z)).val
  have us (z : B) : π (u z) = z.val := Subtype.ext (congrArg (fun x : interior N.carrier => x.val) (sec (e z)))
  exact covering_section_of_deformation cov u (continuous_subtype_val.comp (cs.comp e.continuous)) us
    N.deform N.continuous_deform N.at_zero (fun x => N.contains (N.at_one x))

end Submission.Lib.LiftedPolyhedra

open Set Function LeanEval.KnotTheory
open scoped Topology

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem opposite_vertices {C : Finset (Finset V)} {M : Finset V} {w : V → ℝ} (hw : w ∈ band C M) :
    ∃ a ∈ M, ∃ b ∉ M, 0 < w a ∧ 0 < w b := by
  have unit := body_simplex hw.1
  have pos {s : Finset V} (h : 0 < mass s w) : ∃ i ∈ s, 0 < w i := by
    by_contra! h'
    exact h.not_ge (Finset.sum_nonpos h')
  obtain ⟨a,ha,pa⟩ := pos hw.2.1
  obtain ⟨b,hb,pb⟩ := pos (show 0 < mass Mᶜ w by linarith [mass_add_compl M unit,hw.2.2])
  exact ⟨a,ha,b,Finset.mem_compl.mp hb,pa,pb⟩

/-- Transfer weight along an edge, keeping every other vertex weight fixed. -/
noncomputable def transfer (a b : V) (t : ℝ) (w : V → ℝ) : V → ℝ := w + t • (point a - point b)

omit [Fintype V] in
theorem transfer_apply (a b : V) (t : ℝ) (w : V → ℝ) (i : V) :
    transfer a b t w i = w i + t*((if i = a then 1 else 0)-(if i = b then 1 else 0)) := rfl

theorem transfer_face {s : Finset V} {w : V → ℝ} (hw : w ∈ face s) {a b : V} (ab : a ≠ b)
    (pa : 0 < w a) (pb : 0 < w b) (t : ℝ) (at' : 0 ≤ w a + t) (bt : 0 ≤ w b - t) :
    transfer a b t w ∈ face s := by
  have ha : a ∈ s := by_contra (fun h => pa.ne' (hw.2 a h))
  have hb : b ∈ s := by_contra (fun h => pb.ne' (hw.2 b h))
  refine ⟨⟨fun i => ?_,?_⟩,fun i hi => ?_⟩
  · by_cases ia : i = a
    · simpa [transfer_apply,ia,ab] using at'
    by_cases ib : i = b
    · simpa [transfer_apply,ib,ab.symm,sub_eq_add_neg] using bt
    · simpa [transfer_apply,ia,ib] using hw.1.1 i
  · simp only [transfer_apply,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp [hw.1.2]
  · have na : i ≠ a := fun h => hi (h ▸ ha)
    have nb : i ≠ b := fun h => hi (h ▸ hb)
    simp [transfer_apply,na,nb,hw.2 i hi]

omit [Fintype V] in
theorem mass_transfer {M : Finset V} {a b : V} (am : a ∈ M) (bm : b ∉ M) (t : ℝ) (w : V → ℝ) :
    mass M (transfer a b t w) = mass M w + t := by
  simp only [mass,transfer_apply,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp [am,bm]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem evaluate_transfer (p : V → E) (a b : V) (t : ℝ) (w : V → ℝ) :
    evaluate p (transfer a b t w) = evaluate p w + t • (p a - p b) := by
  simp [transfer,evaluate_point]

/-- The scalar increment is constant along the parallel edge lines. Adding
that increment in the edge direction therefore gives a shear with an explicit
inverse, even across all simplicial faces adjacent to the chosen edge. -/
noncomputable def shearHeight (M : Finset V) (p : V → R3) (L : R3 →L[ℝ] ℝ) (k : ℝ) (w : V → ℝ) :=
  mass M w - L (evaluate p w) + k

omit [DecidableEq V] in
theorem continuous_shearHeight (M : Finset V) (p : V → R3) (L : R3 →L[ℝ] ℝ) (k : ℝ) :
    Continuous (shearHeight M p L k) :=
  ((continuous_mass M).sub (L.continuous.comp (evaluate p).continuous_of_finiteDimensional)).add continuous_const

theorem shearHeight_transfer {M : Finset V} (p : V → R3) (L : R3 →L[ℝ] ℝ) (k : ℝ) {a b : V}
    (am : a ∈ M) (bm : b ∉ M) (dir : L (p a - p b) = 1) (t : ℝ) (w : V → ℝ) :
    shearHeight M p L k (transfer a b t w) = shearHeight M p L k w := by
  simp [shearHeight,mass_transfer am bm,evaluate_transfer,dir]

/-- The two positive weights permit the indicated displacement without
leaving the current simplex or its star. -/
def shearDomain (C : Finset (Finset V)) (a b : V) (h : (V → ℝ) → ℝ) : Set (body C) :=
  {w | 0 < w.val a ∧ 0 < w.val b ∧ 0 < w.val a + h w.val ∧ 0 < w.val b - h w.val}

omit [DecidableEq V] in
theorem isOpen_shearDomain (C : Finset (Finset V)) (a b : V) {h : (V → ℝ) → ℝ} (ch : Continuous h) :
    IsOpen (shearDomain C a b h) := by
  have cv (i : V) : Continuous (fun w : body C => w.val i) := (continuous_apply i).comp continuous_subtype_val
  have h' := ch.comp (@continuous_subtype_val _ _ (· ∈ body C))
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) (cv a)).inter ((isOpen_lt (continuous_const (y := (0:ℝ))) (cv b)).inter
    ((isOpen_lt (continuous_const (y := (0:ℝ))) ((cv a).add h')).inter (isOpen_lt (continuous_const (y := (0:ℝ))) ((cv b).sub h'))))

theorem transfer_domain {C : Finset (Finset V)} {a b : V} (ab : a ≠ b) {h : (V → ℝ) → ℝ}
    (law : ∀ t w, h (transfer a b t w) = h w) {w : body C} (hw : w ∈ shearDomain C a b h) :
    ∃ u : body C, u.val = transfer a b (h w.val) w.val ∧ u ∈ shearDomain C a b (-h) := by
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  obtain ⟨pa,pb,ap,bp⟩ := hw
  let u : body C := ⟨transfer a b (h w.val) w.val,mem_iUnion₂.mpr
    ⟨s,hs,transfer_face ws ab pa pb _ ap.le bp.le⟩⟩
  refine ⟨u,rfl,?_⟩
  have ha : u.val a = w.val a + h w.val := by simp [u,transfer_apply,ab]
  have hb : u.val b = w.val b - h w.val := by simp [u,transfer_apply,ab.symm,sub_eq_add_neg]
  change 0 < u.val a ∧ 0 < u.val b ∧ 0 < u.val a + -h u.val ∧ 0 < u.val b - -h u.val
  rw [ha,hb,show h u.val = h w.val from law ..]
  exact ⟨ap,bp,by linarith,by linarith⟩

/-- Paired local homeomorphisms for the positive and negative shear. -/
noncomputable def weightShear (C : Finset (Finset V)) {a b : V} (ab : a ≠ b)
    (h : (V → ℝ) → ℝ) (ch : Continuous h) (law : ∀ t w, h (transfer a b t w) = h w) :
    shearDomain C a b h ≃ₜ shearDomain C a b (-h) := by
  classical
  choose T eqT inT using fun x : shearDomain C a b h => transfer_domain ab law x.property
  have nl (t w) : (-h) (transfer a b t w) = (-h) w := congrArg Neg.neg (law t w)
  choose R eqR inR using fun y : shearDomain C a b (-h) => transfer_domain ab nl y.property
  let f (x : shearDomain C a b h) : shearDomain C a b (-h) := ⟨T x,inT x⟩
  let g (y : shearDomain C a b (-h)) : shearDomain C a b h := ⟨R y,by simpa using inR y⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext; apply Subtype.ext
    change (R (f x)).val = x.val.val
    rw [eqR,show (f x).val.val = _ from eqT x,Pi.neg_apply,law]
    simp [transfer,neg_smul]
  · intro y
    apply Subtype.ext; apply Subtype.ext
    change (T (g y)).val = y.val.val
    rw [eqT,show (g y).val.val = _ from eqR y,law,Pi.neg_apply]
    simp [transfer,neg_smul]
  · apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have c : Continuous (fun x : shearDomain C a b h => x.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact (c.add ((ch.comp c).smul continuous_const)).congr (fun x => (eqT x).symm)
  · apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have c : Continuous (fun y : shearDomain C a b (-h) => y.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact (c.add ((ch.neg.comp c).smul continuous_const)).congr (fun y => (eqR y).symm)

theorem weightShear_apply (C : Finset (Finset V)) {a b : V} (ab : a ≠ b)
    (h : (V → ℝ) → ℝ) (ch : Continuous h) (law : ∀ t w, h (transfer a b t w) = h w)
    (x : shearDomain C a b h) :
    ((weightShear C ab h ch law x).val).val = transfer a b (h x.val.val) x.val.val :=
  (Classical.choose_spec (transfer_domain ab law x.property)).1

/-- In the sheared coordinates, the marked weight is an ordinary linear
height of the realized point, up to the constant used to center the chart. -/
theorem linearizes (C : Finset (Finset V)) {M : Finset V} (p : V → R3) (L : R3 →L[ℝ] ℝ)
    (k : ℝ) {a b : V} (am : a ∈ M) (bm : b ∉ M) (dir : L (p a - p b) = 1) :
    let H := shearHeight M p L k
    ∃ e : shearDomain C a b H ≃ₜ shearDomain C a b (-H),
      ∀ w, L (evaluate p (e w).val.val) = mass M w.val.val + k := by
  intro H
  let ab : a ≠ b := fun eq => bm (eq ▸ am)
  have law := shearHeight_transfer p L k am bm dir
  let e := weightShear C ab H (continuous_shearHeight ..) law
  refine ⟨e,fun w => ?_⟩
  rw [show (e w).val.val = _ from weightShear_apply ..,evaluate_transfer,map_add,map_smul,dir]
  change L (evaluate p w.val.val) + (mass M w.val.val - L (evaluate p w.val.val) + k) * 1 = _
  ring

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function LeanEval.KnotTheory Topology

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {V Y : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Y] {C : Finset (Finset V)} {D : Set Y}

omit [DecidableEq V] in
private theorem open_piece (e : body C ≃ₜ D) {A : Set (body C)} (op : IsOpen A)
    (inside : ∀ w ∈ A, (e w).val ∈ interior D) :
    IsOpenEmbedding (fun w : A => (e w.val).val) := by
  have emb := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ A))))
  refine ⟨emb,?_⟩
  obtain ⟨U,ou,hu⟩ := isOpen_induced_iff.mp (e.isOpenMap _ op)
  have eq : range (fun w : A => (e w.val).val) = interior D ∩ U := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      have hy := hu.symm.subset (mem_image_of_mem e w.property)
      exact ⟨inside _ w.property,hy⟩
    · rintro ⟨yd,yu⟩
      obtain ⟨w,hw,he⟩ := hu.subset (show (⟨y,interior_subset yd⟩ : D) ∈ Subtype.val ⁻¹' U from yu)
      exact ⟨⟨w,hw⟩,congrArg Subtype.val he⟩
  rw [eq]
  exact isOpen_interior.inter ou

/-- Each intermediate marked level is locally a plane in ambient coordinates.
The point of the ambient patch may lie above any number of sheets of q. -/
theorem ambient_plane_chart (q : Y → R3) (hq : IsLocalHomeomorph q) (e : body C ≃ₜ D)
    (M : Finset V) (p : V → R3) (ep : ∀ w : body C, q (e w).val = evaluate p w.val)
    (ind : ∀ s ∈ C, InjOn p (s : Set V))
    (inside : ∀ w : body C, 0 < mass M w.val → (e w).val ∈ interior D)
    (y : Y) (mixed : ambientMass e M y ∈ Ioo (0:ℝ) 1) :
    ∃ (chart : OpenPartialHomeomorph Y R3) (L : R3 →L[ℝ] ℝ) (k : ℝ),
      L ≠ 0 ∧ y ∈ chart.source ∧ ∀ z ∈ chart.source, L (chart z) = ambientMass e M z + k := by
  classical
  let w := e.symm ⟨y,belongs_of_positive e M mixed.1⟩
  have yw : (e w).val = y := congrArg Subtype.val (e.apply_symm_apply _)
  have mw : mass M w.val ∈ Ioo (0:ℝ) 1 := by rwa [← ambientMass_apply e M w,yw]
  obtain ⟨a,am,b,bm,pa,pb⟩ := opposite_vertices (show w.val ∈ band C M from ⟨w.property,mw⟩)
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  have ab : a ≠ b := fun h => bm (h ▸ am)
  have dv : p a - p b ≠ 0 := sub_ne_zero.mpr (fun eq => ab (ind s hs
    (by_contra (fun no => pa.ne' (ws.2 a no))) (by_contra (fun no => pb.ne' (ws.2 b no))) eq))
  obtain ⟨l,_,hl⟩ := exists_dual_vector'' ℝ (p a - p b)
  let L := ‖p a - p b‖⁻¹ • l
  have dL : L (p a - p b) = 1 := by simp [L,hl,norm_ne_zero_iff.mpr dv]
  let k := L (evaluate p w.val) - mass M w.val
  let H := shearHeight M p L k
  have center : H w.val = 0 := by simp [H,shearHeight,k]
  have ch : Continuous H := continuous_shearHeight ..
  let A := shearDomain C a b H
  let B := shearDomain C a b (-H)
  have wa : w ∈ A := ⟨pa,pb,by simpa [center] using pa,by simpa [center] using pb⟩
  obtain ⟨h,law⟩ := linearizes C p L k am bm dL
  let f (x : A) := (e x.val).val
  let g (x : B) := (e x.val).val
  have inD (u : body C) (hu : 0 < u.val a) : (e u).val ∈ interior D := inside u (hu.trans_le
    (Finset.single_le_sum (fun i _ => (body_simplex u.property).1 i) am))
  have of' : IsOpenEmbedding f := open_piece e (isOpen_shearDomain C a b ch) (fun _ hu => inD _ hu.1)
  have og : IsOpenEmbedding g := open_piece e (isOpen_shearDomain C a b ch.neg) (fun _ hu => inD _ hu.1)
  let w' : A := ⟨w,wa⟩
  let : Nonempty A := ⟨w'⟩
  let f' := of'.toOpenPartialHomeomorph f
  have localG : IsLocalHomeomorph (q ∘ g ∘ h) := hq.comp (og.isLocalHomeomorph.comp h.isLocalHomeomorph)
  obtain ⟨u,wu,eq⟩ := localG w'
  let chart := f'.symm.trans u
  have fe (x : A) : f'.symm (f x) = x := of'.toOpenPartialHomeomorph_left_inv f
  refine ⟨chart,L,k,fun h => by simp [h] at dL,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    have yy : f w' = y := yw
    rw [← yy]
    refine ⟨?_,show f'.symm (f w') ∈ u.source from (fe w').symm ▸ wu⟩
    change f w' ∈ f'.target
    rw [show f'.target = range f from of'.toOpenPartialHomeomorph_target f]
    exact mem_range_self _
  · intro z hz
    have ht : z ∈ f'.target := hz.1
    let x := f'.symm z
    have eqx : f x = z := f'.right_inv ht
    change L (u x) = _
    rw [← eq,Function.comp_apply,Function.comp_apply]
    change L (q (e (h x).val).val) = _
    rw [ep,law]
    exact congrArg (· + k) ((ambientMass_apply e M x.val).symm.trans (congrArg (ambientMass e M) eqx))

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function
open scoped unitInterval

namespace Submission.Lib.LiftedPolyhedra.MarkedWeights

variable {V Y : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Y] {C : Finset (Finset V)}

/-- If the marked polyhedron lies inside the interior of a larger full
subcomplex, every simplex with a positive marked weight lies in that larger
subcomplex. This works intrinsically on each sheet of a realization. -/
theorem positive_star_inside {D : Set Y} (e : body C ≃ₜ D) (M B : Finset V) (S U : Set Y)
    (ms : ∀ w : body C, w.val ∈ face M ↔ (e w).val ∈ S)
    (bu : ∀ w : body C, w.val ∈ face B ↔ (e w).val ∈ U) (su : S ⊆ interior U)
    (w : body C) (pos : 0 < mass M w.val) : (e w).val ∈ U := by
  classical
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  obtain ⟨a,am,pa⟩ : ∃ a ∈ M, 0 < w.val a := by
    by_contra! no
    exact pos.not_ge (Finset.sum_nonpos no)
  have as : a ∈ s := by_contra (fun no => pa.ne' (ws.2 a no))
  let p (t : unitInterval) := (1-t.val) • point a + t.val • w.val
  have pcell (t : unitInterval) : p t ∈ face s := convex_face s (point_mem as) ws (sub_nonneg.mpr t.property.2)
    t.property.1 (sub_add_cancel ..)
  let g (t : unitInterval) : body C := ⟨p t,mem_iUnion₂.mpr ⟨s,hs,pcell t⟩⟩
  have cg : Continuous g := (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)).subtype_mk _
  let γ (t : ℝ) := (e (g (projIcc 0 1 zero_le_one t))).val
  have cγ : Continuous γ := continuous_subtype_val.comp (e.continuous.comp (cg.comp (continuous_projIcc ..)))
  have p0 : (g (projIcc 0 1 zero_le_one 0)).val = point a := by
    simp [g,p]
  have zero : γ 0 ∈ interior U := su ((ms _).mp (p0.symm ▸ point_mem am))
  have cl : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨t,tu,ht⟩ := mem_closure_iff.mp cl (γ ⁻¹' interior U) (isOpen_interior.preimage cγ) zero
  let u : unitInterval := ⟨t,Ioo_subset_Icc_self ht⟩
  have hu := (bu (g u)).mpr (show (e (g u)).val ∈ U from by
    have he : projIcc (0:ℝ) 1 zero_le_one t = u := projIcc_of_mem ..
    change (e (g (projIcc 0 1 zero_le_one t))).val ∈ interior U at tu
    exact interior_subset (he ▸ tu))
  apply (bu w).mp
  refine ⟨ws.1,fun i hi => ?_⟩
  have eq := hu.2 i hi
  change (1-t) * point a i + t * w.val i = 0 at eq
  have nonneg := (point_mem am).1.1 i
  have small := mul_nonneg (sub_nonneg.mpr ht.2.le) nonneg
  exact le_antisymm (le_of_not_gt (fun hp => by linarith [mul_pos ht.1 hp])) (ws.1.1 i)

end Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Lib.LiftedPolyhedra

/-- A finite family of sheets over simplices of a common geometric complex.
Sections only need continuity and the section identity on their own simplex. -/
structure LiftedCells {Y : Type*} [TopologicalSpace Y] (q : Y → R3)
    (T : SimplicialComplex ℝ R3) (ι : Type*) where
  simplex : ι → Finset R3
  cell : ∀ i, simplex i ∈ T.faces
  sheet : ι → R3 → Y
  continuous : ∀ i, ContinuousOn (sheet i) (convexHull ℝ (simplex i : Set R3))
  section_eq : ∀ i x, x ∈ convexHull ℝ (simplex i : Set R3) → q (sheet i x) = x

namespace LiftedCells

variable {Y ι : Type*} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3} (F : LiftedCells q T ι)

abbrev hull (i : ι) := convexHull ℝ (F.simplex i : Set R3)

def vertices : Set Y := ⋃ i, F.sheet i '' (F.simplex i : Set R3)

def space : Set Y := ⋃ i, F.sheet i '' F.hull i

theorem finite_vertices [Finite ι] : F.vertices.Finite := finite_iUnion (fun i => (F.simplex i).finite_toSet.image _)

theorem compact_space [Finite ι] : IsCompact F.space := isCompact_iUnion (fun i =>
  ((F.simplex i).finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn (F.continuous i))

noncomputable def lifts (i : ι) : Finset F.vertices := by
  classical
  let v (j : F.simplex i) : F.vertices := ⟨F.sheet i j.val,mem_iUnion.mpr ⟨i,mem_image_of_mem _ j.property⟩⟩
  exact (F.simplex i).attach.image v

theorem mem_lifts (i : ι) (v : F.vertices) : v ∈ F.lifts i ↔ ∃ x ∈ F.simplex i, F.sheet i x = v.val := by
  classical
  constructor
  · intro h
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp h
    exact ⟨x.val,x.property,congrArg Subtype.val e⟩
  · rintro ⟨x,hx,h⟩
    exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach ..,Subtype.ext h⟩

def pos (v : F.vertices) := q v.val

theorem lift_position {i : ι} {v : F.vertices} (hv : v ∈ F.lifts i) :
    F.pos v ∈ F.simplex i ∧ F.sheet i (F.pos v) = v.val := by
  obtain ⟨x,hx,he⟩ := (F.mem_lifts i v).mp hv
  have e : F.pos v = x := (congrArg q he).symm.trans (F.section_eq i x (subset_convexHull ℝ _ hx))
  exact ⟨e.symm ▸ hx,e.symm ▸ he⟩

theorem image_lifts (i : ι) : F.pos '' (F.lifts i : Set F.vertices) = (F.simplex i : Set R3) := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (F.lift_position hv).1
  · intro hx
    let v : F.vertices := ⟨F.sheet i x,mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩⟩
    exact ⟨v,(F.mem_lifts i _).mpr ⟨x,hx,rfl⟩,F.section_eq i x (subset_convexHull ℝ _ hx)⟩

theorem independent (i : ι) : AffineIndependent ℝ (fun v : F.lifts i => F.pos v.val) := by
  let f (v : F.lifts i) : F.simplex i := ⟨F.pos v.val,(F.lift_position v.property).1⟩
  have inj : Injective f := by
    intro x y he
    apply Subtype.ext; apply Subtype.ext
    exact (F.lift_position x.property).2.symm.trans ((congrArg (F.sheet i)
      (congrArg (fun j : F.simplex i => j.val) he)).trans (F.lift_position y.property).2)
  exact (T.indep (F.cell i)).comp_embedding ⟨f,inj⟩

variable [T2Space Y]

/-- Two lifts meeting at a point agree on the entire convex overlap. -/
theorem agree_on_overlap (hq : IsLocallyInjective q) {i j : ι} {x : R3}
    (hx : x ∈ F.hull i ∩ F.hull j) (same : F.sheet i x = F.sheet j x) :
    EqOn (F.sheet i) (F.sheet j) (F.hull i ∩ F.hull j) :=
  (T2Space.isSeparatedMap q).eqOn_of_comp_eqOn hq
    (((convex_convexHull ..).inter (convex_convexHull ..)).isPreconnected)
    ((F.continuous i).mono inter_subset_left) ((F.continuous j).mono inter_subset_right)
    (fun y hy => (F.section_eq i y hy.1).trans (F.section_eq j y hy.2).symm) hx same

/-- Intersecting sheet simplices have precisely their common lifted vertices
above the vertices of the projected common face. -/
theorem project_inter (hq : IsLocallyInjective q) {i j : ι} {x : R3}
    (hx : x ∈ F.hull i ∩ F.hull j) (same : F.sheet i x = F.sheet j x) :
    F.pos '' ((F.lifts i : Set F.vertices) ∩ F.lifts j) = (F.simplex i : Set R3) ∩ F.simplex j := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(F.lift_position hv.1).1,(F.lift_position hv.2).1⟩
  · rintro ⟨zi,zj⟩
    let v : F.vertices := ⟨F.sheet i z,mem_iUnion.mpr ⟨i,mem_image_of_mem _ zi⟩⟩
    have he := F.agree_on_overlap hq hx same (show z ∈ F.hull i ∩ F.hull j from
      ⟨subset_convexHull ℝ _ zi,subset_convexHull ℝ _ zj⟩)
    exact ⟨v,⟨(F.mem_lifts i _).mpr ⟨z,zi,rfl⟩,(F.mem_lifts j _).mpr ⟨z,zj,he.symm⟩⟩,
      F.section_eq i z (subset_convexHull ℝ _ zi)⟩

end LiftedCells
end Submission.Lib.LiftedPolyhedra

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Lib.LiftedPolyhedra.LiftedCells

open MarkedWeights

variable {Y ι : Type*} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3} (F : LiftedCells q T ι)
variable [Fintype F.vertices]

theorem image_weights (i : ι) : evaluate F.pos '' face (F.lifts i) = F.hull i := by
  classical
  rw [image_face,F.image_lifts]

/-- Pairs of a weight vector and the point it represents on one of the sheets. -/
def graph : Set ((F.vertices → ℝ) × Y) :=
  {z | ∃ i, z.1 ∈ face (F.lifts i) ∧ z.2 = F.sheet i (evaluate F.pos z.1)}

theorem compact_graph [Finite ι] : IsCompact F.graph := by
  classical
  let g (i : ι) (w : F.vertices → ℝ) := (w,F.sheet i (evaluate F.pos w))
  have eq : F.graph = ⋃ i, g i '' face (F.lifts i) := by
    ext z
    constructor
    · rintro ⟨i,hi,he⟩
      exact mem_iUnion.mpr ⟨i,z.1,hi,Prod.ext rfl he.symm⟩
    · intro hz
      obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
      exact ⟨i,hw,rfl⟩
  rw [eq]
  apply isCompact_iUnion
  intro i
  have sub : MapsTo (evaluate F.pos) (face (F.lifts i)) (F.hull i) :=
    mapsTo_iff_image_subset.mpr (F.image_weights i).subset
  exact (compact_face _).image_of_continuousOn (continuousOn_id.prodMk ((F.continuous i).comp
    (evaluate F.pos).continuous_of_finiteDimensional.continuousOn sub))

variable [T2Space Y]

theorem same_sheet_value (hq : IsLocallyInjective q) {w : F.vertices → ℝ} {i j : ι}
    (wi : w ∈ face (F.lifts i)) (wj : w ∈ face (F.lifts j)) :
    F.sheet i (evaluate F.pos w) = F.sheet j (evaluate F.pos w) := by
  classical
  have pos : ∃ v, w v ≠ 0 := by
    by_contra! h
    simpa [h] using wi.1.2
  obtain ⟨v,hv⟩ := pos
  have vi : v ∈ F.lifts i := by_contra (fun hn => hv (wi.2 v hn))
  have vj : v ∈ F.lifts j := by_contra (fun hn => hv (wj.2 v hn))
  have pi := F.lift_position vi
  have pj := F.lift_position vj
  exact F.agree_on_overlap hq ⟨subset_convexHull ℝ _ pi.1,subset_convexHull ℝ _ pj.1⟩
    (pi.2.trans pj.2.symm) ⟨F.image_weights i ▸ mem_image_of_mem _ wi,F.image_weights j ▸ mem_image_of_mem _ wj⟩

theorem weights_of_same_value (hq : IsLocallyInjective q) {v w : F.vertices → ℝ} {i j : ι}
    (vi : v ∈ face (F.lifts i)) (wj : w ∈ face (F.lifts j))
    (e : F.sheet i (evaluate F.pos v) = F.sheet j (evaluate F.pos w)) : v = w := by
  classical
  have xi := (F.image_weights i).subset (mem_image_of_mem _ vi)
  have yj := (F.image_weights j).subset (mem_image_of_mem _ wj)
  have eq := (F.section_eq i _ xi).symm.trans ((congrArg q e).trans (F.section_eq j _ yj))
  have both : evaluate F.pos v ∈ F.hull i ∩ F.hull j := ⟨xi,eq.symm ▸ yj⟩
  have shared := F.project_inter hq both (e.trans (congrArg (F.sheet j) eq.symm))
  have inface := T.inter_subset_convexHull (F.cell i) (F.cell j) both
  have im : evaluate F.pos v ∈ evaluate F.pos '' face (F.lifts i ∩ F.lifts j) := by
    simpa only [image_face,Finset.coe_inter,shared] using! inface
  obtain ⟨u,hu,uv⟩ := im
  obtain ⟨A,invA⟩ := affine_inverse_on_face (F.independent i)
  obtain ⟨B,invB⟩ := affine_inverse_on_face (F.independent j)
  calc
    v = A (evaluate F.pos v) := (invA v vi).symm
    _ = u := uv ▸ invA u (face_mono Finset.inter_subset_left hu)
    _ = B (evaluate F.pos w) := (uv.trans eq) ▸ (invB u (face_mono Finset.inter_subset_right hu)).symm
    _ = w := invB w wj

variable [Fintype ι]

noncomputable def faces : Finset (Finset F.vertices) := by classical exact Finset.univ.image F.lifts

omit [Fintype F.vertices] [T2Space Y] in
theorem in_faces {s : Finset F.vertices} : s ∈ F.faces ↔ ∃ i, F.lifts i = s := by classical simp [faces]

/-- Simultaneous geometric realization of finitely many possibly nontrivial
sheets of a mesh. Agreement is forced by local injectivity on intersections. -/
theorem realization (hq : IsLocallyInjective q) :
    ∃ e : body F.faces ≃ₜ F.space, (∀ w, q (e w).val = evaluate F.pos w.val) ∧
      ∀ i (w : body F.faces), w.val ∈ face (F.lifts i) → (e w).val = F.sheet i (evaluate F.pos w.val) := by
  classical
  let f (z : F.graph) : body F.faces := ⟨z.val.1,by
    obtain ⟨i,hi,_⟩ := z.property
    exact mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,hi⟩⟩
  let g (z : F.graph) : F.space := ⟨z.val.2,by
    obtain ⟨i,hi,he⟩ := z.property
    exact mem_iUnion.mpr ⟨i,_,(F.image_weights i).subset (mem_image_of_mem _ hi),he.symm⟩⟩
  have bijF : Bijective f := by
    constructor
    · intro z u eq
      have equal : z.val.1 = u.val.1 := congrArg Subtype.val eq
      obtain ⟨i,zi,iy⟩ := z.property
      obtain ⟨j,uj,jy⟩ := u.property
      exact Subtype.ext (Prod.ext equal (iy.trans ((F.same_sheet_value hq zi (equal.symm ▸ uj)).trans
        ((congrArg (fun w => F.sheet j (evaluate F.pos w)) equal).trans jy.symm))))
    · intro w
      obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
      obtain ⟨i,rfl⟩ := F.in_faces.mp hs
      exact ⟨⟨(w.val,F.sheet i (evaluate F.pos w.val)),i,ws,rfl⟩,rfl⟩
  have bijG : Bijective g := by
    constructor
    · intro z u eq
      have equal : z.val.2 = u.val.2 := congrArg Subtype.val eq
      obtain ⟨i,zi,iy⟩ := z.property
      obtain ⟨j,uj,jy⟩ := u.property
      exact Subtype.ext (Prod.ext (F.weights_of_same_value hq zi uj (iy.symm.trans (equal.trans jy))) equal)
    · intro y
      obtain ⟨i,x,hx,xy⟩ := mem_iUnion.mp y.property
      obtain ⟨w,hw,wx⟩ := (F.image_weights i).symm.subset hx
      exact ⟨⟨(w,y.val),i,hw,xy.symm.trans (congrArg (F.sheet i) wx.symm)⟩,rfl⟩
  let : CompactSpace F.graph := isCompact_iff_compactSpace.mp F.compact_graph
  let f' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bijF)
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  let g' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bijG)
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let e := f'.symm.trans g'
  have formula (i : ι) (w : body F.faces) (hw : w.val ∈ face (F.lifts i)) :
      (e w).val = F.sheet i (evaluate F.pos w.val) := by
    let z : F.graph := ⟨(w.val,F.sheet i (evaluate F.pos w.val)),i,hw,rfl⟩
    have h : f' z = w := rfl
    exact congrArg (fun z' : F.graph => (g' z').val) ((f'.symm_apply_eq.mpr h.symm))
  refine ⟨e,fun w => ?_,formula⟩
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  obtain ⟨i,rfl⟩ := F.in_faces.mp hs
  rw [formula i w ws]
  exact F.section_eq i _ ((F.image_weights i).subset (mem_image_of_mem _ ws))

end Submission.Lib.LiftedPolyhedra.LiftedCells

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions Submission.Lib.CubicalNeighborhood

namespace Submission.Lib.LiftedPolyhedra

/-- A section of a projection on a compact polyhedral subset of three-space. -/
structure PolyhedralSheet {Y : Type*} [TopologicalSpace Y] (q : Y → R3) where
  base : Set R3
  compact : IsCompact base
  cuts : HasCutPlanes base
  sectionMap : R3 → Y
  continuous : ContinuousOn sectionMap base
  project : ∀ x ∈ base, q (sectionMap x) = x

namespace PolyhedralSheet

variable {Y ι : Type*} [TopologicalSpace Y] {q : Y → R3}

def image (P : PolyhedralSheet q) := P.sectionMap '' P.base

theorem compact_image (P : PolyhedralSheet q) : IsCompact P.image :=
  P.compact.image_of_continuousOn P.continuous

/-- Every point in a space locally mapped homeomorphically into three-space
has a compact lifted polyhedral neighborhood inside any prescribed open set. -/
theorem patch_at (hq : IsLocalHomeomorph q) {U : Set Y} (ou : IsOpen U) {y : Y} (yu : y ∈ U) :
    ∃ P : PolyhedralSheet q, y ∈ interior P.image ∧ P.image ⊆ U := by
  classical
  obtain ⟨e,ey,he⟩ := hq y
  let O := e '' (e.source ∩ U)
  have op : IsOpen O := e.isOpen_image_of_subset_source (e.open_source.inter ou) inter_subset_left
  have yo : e y ∈ O := mem_image_of_mem _ ⟨ey,yu⟩
  obtain ⟨marks,r,_,yr,ro,comp,_,_⟩ := exists_boxRegion (isCompact_singleton (x := e y)) op (singleton_subset_iff.mpr yo)
  let R := boxRegion marks r
  have cut : HasCutPlanes R := by
    obtain ⟨planes,hp,_⟩ := boxRegion_cuts marks r
    exact ⟨planes,fun A contain x hx z hz => hp x hx z (fun L hL => hz L (contain hL))⟩
  have target : O ⊆ e.target := fun _ ⟨x,hx,ex⟩ => ex ▸ e.map_source hx.1
  let P : PolyhedralSheet q := ⟨R,comp,cut,e.symm,e.continuousOn_symm.mono (ro.trans target),
    fun x hx => he ▸ e.right_inv (target (ro hx))⟩
  refine ⟨P,?_,?_⟩
  · have op' := e.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans (ro.trans target))
    have near : y ∈ e.symm '' interior R := ⟨e y,yr (mem_singleton _),e.left_inv ey⟩
    exact interior_mono (image_mono interior_subset) (op'.interior_eq.symm ▸ near)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,eq⟩ := ro hx
    change e.symm x ∈ U
    rw [← eq,e.left_inv hz.1]
    exact hz.2

/-- A finite family of sheets whose union contains a compact set in its interior. -/
theorem patches_around (hq : IsLocalHomeomorph q) {S U : Set Y} (hc : IsCompact S)
    (ou : IsOpen U) (su : S ⊆ U) : ∃ (n : ℕ) (P : Fin n → PolyhedralSheet q),
      S ⊆ interior (⋃ i, (P i).image) ∧ (⋃ i, (P i).image) ⊆ U := by
  classical
  choose P hp sub using fun y : S => patch_at hq ou (su y.property)
  obtain ⟨Samples,cover⟩ := hc.elim_finite_subcover (fun y : S => interior (P y).image) (fun _ => isOpen_interior)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hp _⟩)
  let e := (Fintype.equivFin Samples).symm
  refine ⟨_,fun j => P (e j).val,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,yi⟩ := mem_iUnion₂.mp (cover hy)
    let j := e.symm ⟨i,hi⟩
    apply interior_mono (subset_iUnion (fun k => (P (e k).val).image) j)
    simpa [j] using yi
  · intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact sub _ hj

variable (P : ι → PolyhedralSheet q)

abbrev baseSpace := ⋃ i, (P i).base

/-- Each sheet contributes all the arrangement simplices carried by its base. -/
abbrev SimplexIndex (A : Arrangement) := Σ i : ι, (complex A (P i).base).faces

theorem hull_inside (A : Arrangement) (fit : ∀ i, IsUnionOfCells A (P i).base)
    (i : SimplexIndex P A) : convexHull ℝ (i.2.val : Set R3) ⊆ (P i.1).base := by
  obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face i.2.property
  exact sub.trans (fit i.1 x hx)

noncomputable def triangulate (A : Arrangement) (fit : ∀ i, IsUnionOfCells A (P i).base) : LiftedCells q (complex A (baseSpace P)) (SimplexIndex P A) where
  simplex i := i.2.val
  cell i := by
    obtain ⟨hn,ch,x,hx,xs⟩ := i.2.property
    exact ⟨hn,ch,x,mem_iUnion_of_mem i.1 hx,xs⟩
  sheet i := (P i.1).sectionMap
  continuous i := (P i.1).continuous.mono (hull_inside P A fit i)
  section_eq i x hx := (P i.1).project x (hull_inside P A fit i hx)

theorem triangulate_space (A : Arrangement) (fit : ∀ i, IsUnionOfCells A (P i).base) :
    (triangulate P A fit).space = ⋃ i, (P i).image := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,x,hx,xy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i.1,x,hull_inside P A fit i hx,xy⟩
  · intro hy
    obtain ⟨i,x,hx,xy⟩ := mem_iUnion.mp hy
    have h := (space_eq_of_cells (P i).compact.isBounded (fit i)).symm.subset hx
    obtain ⟨s,hs,xs⟩ := SimplicialComplex.mem_space_iff.mp h
    exact mem_iUnion.mpr ⟨⟨i,s,hs⟩,x,xs,xy⟩

end PolyhedralSheet
end Submission.Lib.LiftedPolyhedra

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Lib.LiftedPolyhedra.PolyhedralSheet

open MarkedWeights

variable {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3} (P : ι → PolyhedralSheet q)
variable (A : Arrangement) (fit : ∀ i, IsUnionOfCells A (P i).base)

/-- A subfamily of the original sheets is a full subcomplex of the lifted
arrangement. The highest marked vertex of a chain determines one sheet on
which all of its positive weights can be realized. -/
theorem marked_cell (hq : IsLocallyInjective q) (J : Set ι)
    [Fintype (triangulate P A fit).vertices] (i : SimplexIndex P A)
    (M : Finset (triangulate P A fit).vertices) (mk : ∀ v ∈ M, v.val ∈ ⋃ j ∈ J, (P j).image)
    {w : (triangulate P A fit).vertices → ℝ} (hw : w ∈ face ((triangulate P A fit).lifts i))
    (wm : w ∈ face M) : (P i.1).sectionMap (evaluate (triangulate P A fit).pos w) ∈ ⋃ j ∈ J, (P j).image := by
  classical
  let F := triangulate P A fit
  let B := F.lifts i ∩ M
  let t := B.image F.pos
  have hb : w ∈ face B := by
    refine ⟨hw.1,fun v hv => ?_⟩
    by_cases inside : v ∈ M
    · exact hw.2 v (fun vi => hv (Finset.mem_inter.mpr ⟨vi,inside⟩))
    · exact wm.2 v inside
  have xh := mem_image_of_mem (evaluate F.pos) hb
  rw [image_face,← Finset.coe_image] at xh
  change evaluate F.pos w ∈ convexHull ℝ (t : Set R3) at xh
  have sub : t ⊆ i.2.val := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact (F.lift_position (Finset.mem_inter.mp hv).1).1
  have ne : t.Nonempty := by
    by_contra! empty
    simp [empty] at xh
  obtain ⟨x,hx,top⟩ := exists_top (i.2.property.2.1.mono sub) ne
  obtain ⟨v,hv,px⟩ := Finset.mem_image.mp hx
  obtain ⟨j,jJ,z,zj,zv⟩ := mem_iUnion₂.mp (mk v (Finset.mem_inter.mp hv).2)
  have zx : z = x := ((P j).project z zj).symm.trans ((congrArg q zv).trans px)
  let H := convexHull ℝ (t : Set R3)
  have hj : H ⊆ (P j).base := (convexHull_min (fun u hu => top u hu) (Dc_convex (T := A) x)).trans (fit j x (zx ▸ zj))
  have hi : H ⊆ (P i.1).base := (convexHull_mono sub).trans (hull_inside P A fit i)
  have same : (P i.1).sectionMap x = (P j).sectionMap x := by
    have eq := (F.lift_position (Finset.mem_inter.mp hv).1).2
    change (P i.1).sectionMap (F.pos v) = v.val at eq
    exact ((congrArg (P i.1).sectionMap px).symm.trans eq).trans ((zx ▸ zv).symm)
  have agree : EqOn (P i.1).sectionMap (P j).sectionMap H := (T2Space.isSeparatedMap q).eqOn_of_comp_eqOn hq
    (convex_convexHull ..).isPreconnected ((P i.1).continuous.mono hi) ((P j).continuous.mono hj)
    (fun u hu => ((P i.1).project u (hi hu)).trans ((P j).project u (hj hu)).symm) (subset_convexHull ℝ _ hx) same
  exact mem_iUnion₂.mpr ⟨j,jJ,_,hj xh,(agree xh).symm⟩

/-- Recognition of all marked points, in both directions, including points
where distinct sheets have the same projection to three-space. -/
theorem induced_subfamily (hq : IsLocallyInjective q) (J : Set ι)
    [Fintype (triangulate P A fit).vertices] [Fintype (SimplexIndex P A)]
    (M : Finset (triangulate P A fit).vertices) (mk : ∀ v, v ∈ M ↔ v.val ∈ ⋃ j ∈ J, (P j).image)
    (e : body (triangulate P A fit).faces ≃ₜ (triangulate P A fit).space)
    (formula : ∀ i (w : body (triangulate P A fit).faces), w.val ∈ face ((triangulate P A fit).lifts i) →
      (e w).val = (P i.1).sectionMap (evaluate (triangulate P A fit).pos w.val))
    (w : body (triangulate P A fit).faces) : w.val ∈ face M ↔ (e w).val ∈ ⋃ j ∈ J, (P j).image := by
  classical
  let F := triangulate P A fit
  constructor
  · intro wm
    obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
    obtain ⟨i,rfl⟩ := F.in_faces.mp hs
    rw [formula i w ws]
    exact marked_cell P A fit hq J i M (fun v => (mk v).mp) ws wm
  · intro hy
    obtain ⟨j,jJ,x,hx,xy⟩ := mem_iUnion₂.mp hy
    obtain ⟨s,hs,xs⟩ := SimplicialComplex.mem_space_iff.mp ((space_eq_of_cells (P j).compact.isBounded (fit j)).symm.subset hx)
    let i : SimplexIndex P A := ⟨j,s,hs⟩
    have sub : F.lifts i ⊆ M := by
      intro v hv
      obtain ⟨z,zi,eq⟩ := (F.mem_lifts i v).mp hv
      exact (mk v).mpr (mem_iUnion₂.mpr ⟨j,jJ,z,hull_inside P A fit i (subset_convexHull ℝ _ zi),eq⟩)
    have im : x ∈ evaluate F.pos '' face (F.lifts i) := (F.image_weights i).symm.subset xs
    obtain ⟨u,hu,ux⟩ := im
    let u' : body F.faces := ⟨u,mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,hu⟩⟩
    have uw : u' = w := e.injective (Subtype.ext ((formula i u' hu).trans ((congrArg (P j).sectionMap ux).trans xy)))
    exact (congrArg Subtype.val uw) ▸ face_mono sub hu

end Submission.Lib.LiftedPolyhedra.PolyhedralSheet

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Lib.LiftedPolyhedra

open MarkedWeights

/-- Ambient coordinates in which a region and its full frontier are an
ordinary closed half-space and its bounding plane. -/
def HasHalfSpaceCharts {Y : Type*} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∀ y ∈ frontier S, ∃ (e : OpenPartialHomeomorph Y R3) (L : R3 →L[ℝ] ℝ) (c : ℝ),
    L ≠ 0 ∧ y ∈ e.source ∧ ∀ z ∈ e.source,
      (z ∈ S ↔ c ≤ L (e z)) ∧ (z ∈ frontier S ↔ L (e z) = c)

/-- An arbitrary finite union of polyhedral sheets in a three-dimensional
local homeomorphism has arbitrarily small compact neighborhoods with a strong
retraction, an ambient bicollar, and locally flat half-space charts. -/
theorem lifted_polyhedron_neighborhood {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {q : Y → R3} (hq : IsLocalHomeomorph q) (P : ι → PolyhedralSheet q)
    {U : Set Y} (ou : IsOpen U) (su : (⋃ i, (P i).image) ⊆ U) :
    ∃ N : CollaredNeighborhood (⋃ i, (P i).image) U, HasHalfSpaceCharts N.carrier := by
  classical
  let S := ⋃ i, (P i).image
  have cmp : IsCompact S := isCompact_iUnion (fun i => (P i).compact_image)
  obtain ⟨m,outer,so,ouU⟩ := PolyhedralSheet.patches_around hq cmp ou su
  let D := ⋃ i, (outer i).image
  obtain ⟨n,inner,si,inD⟩ := PolyhedralSheet.patches_around hq cmp isOpen_interior so
  let B := ⋃ i, (inner i).image
  let Idx := ι ⊕ Fin n ⊕ Fin m
  let R : Idx → PolyhedralSheet q := Sum.elim P (Sum.elim inner outer)
  let J : Set Idx := range Sum.inl
  let K : Set Idx := range (fun i : Fin n => Sum.inr (Sum.inl i))
  have sJ : (⋃ j ∈ J, (R j).image) = S := by simp [J,R,S]
  have bK : (⋃ j ∈ K, (R j).image) = B := by simp [K,R,B]
  have all : (⋃ i, (R i).image) = D := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      rcases i with i | i | i
      · exact interior_subset (so (mem_iUnion.mpr ⟨i,hi⟩))
      · exact interior_subset (inD (mem_iUnion.mpr ⟨i,hi⟩))
      · exact mem_iUnion.mpr ⟨i,hi⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨Sum.inr (Sum.inr i),hi⟩
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun i => (R i).base) (fun i => (R i).cuts)
  let A := ofForms G
  have fit := hG A (fun _ hx => mem_ofForms hx)
  let F := PolyhedralSheet.triangulate R A fit
  let : Fintype ι := Fintype.ofFinite _
  let familyFinite (i : Idx) : Fintype (complex A (R i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex R A) := inferInstanceAs (Fintype (Σ i : Idx, (complex A (R i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  have df : F.space = D := (PolyhedralSheet.triangulate_space R A fit).trans all
  obtain ⟨e,coords,form⟩ := F.realization hq.isLocallyInjective
  let M := Finset.univ.filter (fun v : F.vertices => v.val ∈ S)
  let W := Finset.univ.filter (fun v : F.vertices => v.val ∈ B)
  have mS (w : body F.faces) : w.val ∈ face M ↔ (e w).val ∈ S := by
    rw [← sJ]
    apply PolyhedralSheet.induced_subfamily R A fit hq.isLocallyInjective J M _ e form
    intro v
    simp [M,sJ]
  have wB (w : body F.faces) : w.val ∈ face W ↔ (e w).val ∈ B := by
    rw [← bK]
    apply PolyhedralSheet.induced_subfamily R A fit hq.isLocallyInjective K W _ e form
    intro v
    simp [W,bK]
  have star (w : body F.faces) (hw : 0 < mass M w.val) : (e w).val ∈ interior F.space ∩ U := by
    have iy := inD (positive_star_inside e M W S B mS wB si w hw)
    exact ⟨interior_mono df.symm.subset iy,ouU (interior_subset iy)⟩
  obtain ⟨N,lev⟩ := collared_neighborhood_level e M S U ((so.trans interior_subset).trans df.symm.subset) mS star
  have fr : frontier N.carrier = {y | ambientMass e M y = 1/2} := by
    rw [lev]
    exact frontier_superlevel e M (by constructor <;> norm_num) (fun w hw => (star w hw).1)
  refine ⟨N,fun y hy => ?_⟩
  have mid : ambientMass e M y ∈ Ioo (0:ℝ) 1 := by rw [show ambientMass e M y = 1/2 from fr.subset hy]; constructor <;> norm_num
  have ind (s) (hs : s ∈ F.faces) : InjOn F.pos (s : Set F.vertices) := by
    obtain ⟨i,rfl⟩ := F.in_faces.mp hs
    intro x hx u hu eq
    exact congrArg (fun k : F.lifts i => k.val) ((F.independent i).injective
      (a₁ := ⟨x,hx⟩) (a₂ := ⟨u,hu⟩) eq)
  obtain ⟨ch,L,k,nz,cy,linear⟩ := ambient_plane_chart q hq e M F.pos coords ind (fun w hw => (star w hw).1) y mid
  refine ⟨ch,L,1/2+k,nz,cy,fun z hz => ?_⟩
  rw [fr,lev,linear z hz]
  change (1/2 ≤ ambientMass e M z ↔ _) ∧ (ambientMass e M z = 1/2 ↔ _)
  exact ⟨(add_le_add_iff_right k).symm,(add_left_inj k).symm⟩

end Submission.Lib.LiftedPolyhedra

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions

namespace Submission.Lib.LiftedPolyhedra

open MarkedWeights

/-- Even a degenerate affine simplex downstairs lifts to one polyhedral
sheet. The lift is constant on each convex fiber of the affine map. -/
theorem polyhedral_sheet_of_affine_lift {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → R3} (hq : IsLocalHomeomorph q)
    (s : Finset E) (f : E → Y) (cf : ContinuousOn f (convexHull ℝ (s : Set E))) (A : E →ᵃ[ℝ] R3)
    (eq : EqOn (q ∘ f) A (convexHull ℝ (s : Set E))) :
    ∃ P : PolyhedralSheet q, P.image = f '' convexHull ℝ (s : Set E) := by
  classical
  let H := convexHull ℝ (s : Set E)
  let L := f '' H
  let B := convexHull ℝ ((s.image A : Finset R3) : Set R3)
  have base : q '' L = B := by
    change q '' (f '' H) = convexHull ℝ ((s.image A : Finset R3) : Set R3)
    rw [image_image]
    change (q ∘ f) '' (convexHull ℝ (s : Set E)) = _
    rw [eq.image_eq,A.image_convexHull,Finset.coe_image]
  have inj : InjOn q L := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hqxy
    let Z := H ∩ A ⁻¹' {A x}
    have zz : Convex ℝ Z := (convex_convexHull ..).inter ((convex_singleton (A x)).affine_preimage A)
    have zy : A y = A x := ((eq hy).symm.trans (hqxy.symm.trans (eq hx)))
    exact (T2Space.isSeparatedMap q).constOn_of_comp hq.isLocallyInjective zz.isPreconnected (cf.mono inter_subset_left)
      (fun a ha b hb => (eq ha.1).trans ((show A a = A x from ha.2).trans
        ((show A b = A x from hb.2).symm.trans (eq hb.1).symm))) (show x ∈ Z from ⟨hx,rfl⟩) ⟨hy,zy⟩
  let proj (x : L) : B := ⟨q x.val,base ▸ mem_image_of_mem _ x.property⟩
  have bij : Bijective proj := by
    refine ⟨fun x y xy => Subtype.ext (inj x.property y.property (congrArg Subtype.val xy)),fun z => ?_⟩
    obtain ⟨x,hx,xz⟩ := base.symm.subset z.property
    exact ⟨⟨x,hx⟩,Subtype.ext xz⟩
  have comp : IsCompact L := (s.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn cf
  let : CompactSpace L := isCompact_iff_compactSpace.mp comp
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective proj bij)
    ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
  let g (x : R3) := if hx : x ∈ B then (e.symm ⟨x,hx⟩).val else f 0
  have sect (x : B) : g x.val = (e.symm x).val := dite_eq_left x.property
  have cg : ContinuousOn g B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr (fun x => (sect x).symm)
  let P : PolyhedralSheet q := ⟨B,(s.image A).finite_toSet.isCompact_convexHull ℝ,cuts_convexHull _,g,cg,
    fun x hx => (congrArg q (sect ⟨x,hx⟩)).trans (congrArg (fun z : B => z.val) (e.apply_symm_apply ⟨x,hx⟩))⟩
  refine ⟨P,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change g x ∈ L
    rw [show g x = _ from sect ⟨x,hx⟩]
    exact (e.symm ⟨x,hx⟩).property
  · intro hy
    let y' : L := ⟨y,hy⟩
    exact ⟨(e y').val,(e y').property,(sect (e y')).trans (congrArg Subtype.val (e.symm_apply_apply y'))⟩

/-- A finite PL disk image at any level of a tower of local covers has a
compact collared manifold neighborhood retracting onto its exact image. -/
theorem neighborhood_of_lifted_faces {Y E ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → R3} (hq : IsLocalHomeomorph q)
    (s : ι → Finset E) (f : E → Y) (cf : ∀ i, ContinuousOn f (convexHull ℝ (s i : Set E)))
    (aff : ∀ i, ∃ A : E →ᵃ[ℝ] R3, EqOn (q ∘ f) A (convexHull ℝ (s i : Set E)))
    {U : Set Y} (ou : IsOpen U) (su : (⋃ i, f '' convexHull ℝ (s i : Set E)) ⊆ U) :
    ∃ N : CollaredNeighborhood (⋃ i, f '' convexHull ℝ (s i : Set E)) U, HasHalfSpaceCharts N.carrier := by
  choose A eq using aff
  choose P pe using fun i => polyhedral_sheet_of_affine_lift hq (s i) f (cf i) (A i) (eq i)
  have eqS := iUnion_congr pe
  exact eqS ▸ lifted_polyhedron_neighborhood hq P ou (eqS.subset.trans su)

/-- At the top of a finite covering tower, the open terminal condition on
neighborhoods homotopy equivalent to the disk image passes to a compact
collared manifold neighborhood. -/
theorem terminal_neighborhood_of_lifted_faces {Y : Type} {E ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → R3} (hq : IsLocalHomeomorph q)
    (s : ι → Finset E) (f : E → Y) (cf : ∀ i, ContinuousOn f (convexHull ℝ (s i : Set E)))
    (aff : ∀ i, ∃ A : E →ᵃ[ℝ] R3, EqOn (q ∘ f) A (convexHull ℝ (s i : Set E)))
    (U : Set Y) (ou : IsOpen U) :
    let S := ⋃ i, f '' convexHull ℝ (s i : Set E)
    S ⊆ U → (∀ O : Set Y, IsOpen O → S ⊆ O → O ⊆ U →
      (∃ e : ContinuousMap.HomotopyEquiv S O, ∀ x, (e x).val = x.val) → DoubleCoverSections O) →
    ∃ N : CollaredNeighborhood S U, HasHalfSpaceCharts N.carrier ∧ DoubleCoverSections N.carrier := by
  intro S su term
  obtain ⟨N,charts⟩ := neighborhood_of_lifted_faces hq s f cf aff ou su
  exact ⟨N,charts,N.double_cover_sections (term _ isOpen_interior N.contains (interior_subset.trans N.within) N.interiorEquiv)⟩

end Submission.Lib.LiftedPolyhedra
