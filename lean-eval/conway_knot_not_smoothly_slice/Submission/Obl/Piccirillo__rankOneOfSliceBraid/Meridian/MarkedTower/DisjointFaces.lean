-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/DisjointFaces.lean.
-- Adapted from o150/x0392 at 715ed45, DisjointFaces.lean.
import Mathlib
import ChallengeDeps

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

private theorem supported_weights {s F : Finset R3} (sub : s ⊆ F) {x : R3}
    (hx : x ∈ convexHull ℝ (s : Set R3)) :
    ∃ w : R3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧
      ∑ i ∈ F, w i = 1 ∧ ∑ i ∈ F, w i • i = x := by
  classical
  obtain ⟨a,nn,unit,bary⟩ := Finset.mem_convexHull'.mp hx
  let w i := if i ∈ s then a i else 0
  have zero (i) (hi : i ∉ s) : w i = 0 := ite_eq_right hi
  refine ⟨w,fun i => by by_cases h : i ∈ s <;> simp [w,h,nn i],zero,?_,?_⟩
  · rw [← Finset.sum_subset sub (fun i _ hi => zero i hi)]
    exact (Finset.sum_congr rfl fun i hi => ite_eq_left hi).trans unit
  · rw [← Finset.sum_subset sub (fun i _ hi => by rw [zero i hi,zero_smul])]
    exact (Finset.sum_congr rfl fun i hi => congrArg (fun c : ℝ => c • i) (ite_eq_left hi)).trans bary

private theorem map_sum {ι : Type*} (F : Finset ι) (w : ι → ℝ) (p : ι → R3)
    (unit : ∑ i ∈ F, w i = 1) (A : R3 →ᵃ[ℝ] R3) :
    A (∑ i ∈ F, w i • p i) = ∑ i ∈ F, w i • A (p i) := by
  have h := F.map_affineCombination p w unit A
  simpa only [F.affineCombination_eq_linear_combination _ _ unit,comp_apply] using h

private theorem map_center (F : Finset R3) (w : R3 → ℝ) {p : R3 → R3} (A : R3 →ᵃ[ℝ] R3)
    (nz : ∑ i ∈ F, w i ≠ 0) (eq : EqOn A p (F : Set R3)) :
    A (F.centerMass w id) = F.centerMass w p := by
  let k := (∑ i ∈ F, w i)⁻¹
  have unit : ∑ i ∈ F, k * w i = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ nz
  have h := map_sum F (fun i => k*w i) id unit A
  have he : ∑ i ∈ F, (k*w i) • A i = ∑ i ∈ F, (k*w i) • p i :=
    Finset.sum_congr rfl (fun i hi => congrArg (fun v : R3 => (k*w i) • v) (eq hi))
  simpa only [Finset.centerMass,Finset.smul_sum,smul_smul,id_eq,k] using h.trans he

private theorem signed_sum {ι M : Type*} [AddCommMonoid M] (F : Finset ι) (d : ι → ℝ)
    (a : ι → M) (zero : ∀ i, d i = 0 → a i = 0) :
    ∑ i ∈ F.filter (fun i => 0 < d i), a i + ∑ i ∈ F.filter (fun i => d i < 0), a i =
      ∑ i ∈ F, a i := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (d i) 0 with h | h | h
  · simp [h,h.not_gt]
  · simp [h,zero i h]
  · simp [h,h.not_gt]

/-- Cancel common barycentric coefficients in a coincidence of two affine faces. This
produces a coincidence with disjoint vertex supports in the very same two faces. -/
theorem disjoint_subfaces {s t : Finset R3} (p : R3 → R3) (A B : R3 →ᵃ[ℝ] R3)
    (sv : EqOn A p (s : Set R3)) (tv : EqOn B p (t : Set R3))
    {x y : R3} (hx : x ∈ convexHull ℝ (s : Set R3)) (hy : y ∈ convexHull ℝ (t : Set R3))
    (ne : x ≠ y) (eq : A x = B y) :
    ∃ (s' t' : Finset R3), s' ⊆ s ∧ t' ⊆ t ∧ Disjoint s' t' ∧
      ∃ z ∈ convexHull ℝ (s' : Set R3), ∃ w ∈ convexHull ℝ (t' : Set R3), A z = B w := by
  classical
  let F := s ∪ t
  obtain ⟨u,un,uz,um,ux⟩ := supported_weights (show s ⊆ F from Finset.subset_union_left) hx
  obtain ⟨v,vn,vz,vm,vy⟩ := supported_weights (show t ⊆ F from Finset.subset_union_right) hy
  let d (i : R3) := u i - v i
  let I := F.filter (fun i => 0 < d i)
  let J := F.filter (fun i => d i < 0)
  have Ipos (i) (hi : i ∈ I) := (Finset.mem_filter.mp hi).2
  have Jneg (i) (hi : i ∈ J) := (Finset.mem_filter.mp hi).2
  have hs : I ⊆ s := by
    intro i hi
    by_contra hn
    have hp : 0 < u i - v i := Ipos i hi
    linarith [uz i hn,vn i]
  have ht : J ⊆ t := by
    intro i hi
    by_contra hn
    have hp : u i - v i < 0 := Jneg i hi
    linarith [vz i hn,un i]
  have both : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj => (Ipos i hi).not_gt (Jneg i hj)
  have dm : ∑ i ∈ F, d i = 0 := by simp only [d,Finset.sum_sub_distrib,um,vm,sub_self]
  have nz : ∃ i ∈ F, d i ≠ 0 := by
    by_contra! h
    exact ne (ux.symm.trans ((Finset.sum_congr rfl fun i hi =>
      congrArg (fun a : ℝ => a • i) (sub_eq_zero.mp (h i hi))).trans vy))
  obtain ⟨i,hi,hp⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero d dm nz
  have pm : 0 < ∑ i ∈ I, d i := Finset.sum_pos' (fun j hj => (Ipos j hj).le)
    ⟨i,Finset.mem_filter.mpr ⟨hi,hp⟩,hp⟩
  have masses : ∑ i ∈ I, d i + ∑ i ∈ J, d i = 0 :=
    (signed_sum F d d fun _ h => h).trans dm
  have nm : ∑ i ∈ J, d i < 0 := by linarith
  have image (r : Finset R3) (L : R3 →ᵃ[ℝ] R3) (a : R3 → ℝ) (a0 : ∀ i ∉ r, a i = 0)
      (a1 : ∑ i ∈ F, a i = 1) (fr : EqOn L p (r : Set R3)) :
      ∑ i ∈ F, a i • p i = L (∑ i ∈ F, a i • i) := by
    rw [map_sum F a (fun i => i) a1 L]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hr : i ∈ r
    · exact congrArg (fun z : R3 => a i • z) (fr hr).symm
    · simp [a0 i hr]
  have diff : ∑ i ∈ F, d i • p i = 0 := by
    simp only [d,sub_smul,Finset.sum_sub_distrib,image s A u uz um sv,
      image t B v vz vm tv,ux,vy,eq,sub_self]
  have centers : I.centerMass d p = J.centerMass d p := Finset.centerMass_of_sum_add_sum_eq_zero masses
    ((signed_sum F d (fun i => d i • p i) (fun i he => by simp [he])).trans diff)
  exact ⟨I,J,hs,ht,both,I.centerMass d id,
    I.centerMass_mem_convexHull (fun i hi => (Ipos i hi).le) pm (fun _ hi => hi),
    J.centerMass d id,J.centerMass_mem_convexHull_of_nonpos (fun i hi => (Jneg i hi).le) nm (fun _ hi => hi),
    (map_center I d A pm.ne' (sv.mono hs)).trans (centers.trans (map_center J d B nm.ne (tv.mono ht)).symm)⟩

/-- A coincidence of two lifts of affine faces propagates across every physical overlap
of those two faces, by uniqueness of lifting along simultaneous straight segments. -/
theorem propagate_collision {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) {H J : Set R3} (ch : Convex ℝ H) (cj : Convex ℝ J)
    {f : R3 → Y} (cf : ContinuousOn f H) (df : ContinuousOn f J) (A B : R3 →ᵃ[ℝ] R3)
    (ah : EqOn (q ∘ f) A H) (bj : EqOn (q ∘ f) B J) {x y : R3}
    (hx : x ∈ H) (hy : y ∈ J) (eq : f x = f y) {z w : R3}
    (hz : z ∈ H) (hw : w ∈ J) (zw : A z = B w) : f z = f w := by
  let p (t : unitInterval) := AffineMap.lineMap x z (t:ℝ)
  let r (t : unitInterval) := AffineMap.lineMap y w (t:ℝ)
  have cp : Continuous p := (AffineMap.lineMap (k := ℝ) x z).continuous_of_finiteDimensional.comp continuous_subtype_val
  have cr : Continuous r := (AffineMap.lineMap (k := ℝ) y w).continuous_of_finiteDimensional.comp continuous_subtype_val
  have ph (t : unitInterval) : p t ∈ H := ch.lineMap_mem hx hz t.2
  have rh (t : unitInterval) : r t ∈ J := cj.lineMap_mem hy hw t.2
  have start : A x = B y := (ah hx).symm.trans ((congrArg q eq).trans (bj hy))
  have same : q ∘ (f ∘ p) = q ∘ (f ∘ r) := by
    funext t
    change (q ∘ f) (p t) = (q ∘ f) (r t)
    rw [ah (ph t),bj (rh t)]
    simp [p,r,AffineMap.apply_lineMap,start,zw]
  have all := (T2Space.isSeparatedMap q).eq_of_comp_eq hq (cf.comp_continuous cp ph)
    (df.comp_continuous cr rh) same 0 (by simpa [p,r] using eq)
  simpa [p,r] using congrFun all 1

/-- Two source faces collide when distinct parameter points have the same lifted value. -/
def collides {Y : Type*} (f : R3 → Y) (s t : Finset R3) : Prop :=
  ∃ x ∈ convexHull ℝ (s : Set R3), ∃ y ∈ convexHull ℝ (t : Set R3), x ≠ y ∧ f x = f y

/-- A collision can always be witnessed by disjoint subfaces of the original two
faces. This remains true when the coincident physical values have multiple lifts. -/
theorem collides_disjoint_subfaces {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) (K : SimplicialComplex ℝ R3) (f : R3 → Y) (cf : ContinuousOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ f) A (convexHull ℝ (s : Set R3)))
    {s t : Finset R3} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hit : collides f s t) :
    ∃ u ∈ K.faces, u ⊆ s ∧ ∃ v ∈ K.faces, v ⊆ t ∧ Disjoint u v ∧
      (f '' convexHull ℝ (u : Set R3) ∩ f '' convexHull ℝ (v : Set R3)).Nonempty := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := hit
  obtain ⟨A,ah⟩ := aff s hs
  obtain ⟨B,bj⟩ := aff t ht
  have ab := (ah hx).symm.trans ((congrArg q eq).trans (bj hy))
  obtain ⟨u,v,us,vt,uv,z,hz,w,hw,zw⟩ := disjoint_subfaces _ A B
    ((ah.mono (subset_convexHull ℝ _)).symm) ((bj.mono (subset_convexHull ℝ _)).symm) hx hy ne ab
  have mem {a : Finset R3} {p : R3} (h : p ∈ convexHull ℝ (a : Set R3)) : a.Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨p,h⟩)
  have same := propagate_collision hq (convex_convexHull ..) (convex_convexHull ..)
    (cf.mono (K.convexHull_subset_space hs)) (cf.mono (K.convexHull_subset_space ht)) A B ah bj hx hy eq
    (convexHull_mono (Finset.coe_subset.mpr us) hz) (convexHull_mono (Finset.coe_subset.mpr vt) hw) zw
  exact ⟨u,K.down_closed hs us (mem hz),us,v,K.down_closed ht vt (mem hw),vt,uv,
    f z,mem_image_of_mem _ hz,w,hw,same.symm⟩

/-- Injectivity of an affinely projected lift reduces to disjoint-face tests. -/
theorem injective_of_disjoint_faces {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) (K : SimplicialComplex ℝ R3) (f : R3 → Y) (cf : ContinuousOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ f) A (convexHull ℝ (s : Set R3)))
    (disj : ∀ s ∈ K.faces, ∀ t ∈ K.faces, Disjoint s t →
      Disjoint (f '' convexHull ℝ (s : Set R3)) (f '' convexHull ℝ (t : Set R3))) :
    InjOn f K.space := by
  intro x hx y hy eq
  by_contra ne
  obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp hx
  obtain ⟨t,ht,hy⟩ := K.mem_space_iff.mp hy
  obtain ⟨u,hu,_,v,hv,_,uv,meet⟩ := collides_disjoint_subfaces hq K f cf aff hs ht ⟨x,hx,y,hy,ne,eq⟩
  exact (Set.disjoint_iff_inter_eq_empty.mp (disj u hu v hv uv) ▸ meet).ne_empty rfl

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
