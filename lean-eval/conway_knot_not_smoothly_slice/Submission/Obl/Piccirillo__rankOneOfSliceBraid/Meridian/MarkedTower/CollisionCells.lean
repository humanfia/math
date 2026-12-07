-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CollisionCells.lean.
-- Adapted from o150/x0392 at 715ed45, CollisionCells.lean.
import Submission.Lib.PolyhedralRegions.Polytopes

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Pulling each cutting plane back gives cuts for an arbitrary affine preimage,
including singular affine maps and lower-dimensional polytopes. -/
theorem cuts_affine_preimage {S : Set R3} (hS : HasCutPlanes S) (L : R3 →ᵃ[ℝ] R3) :
    HasCutPlanes (L ⁻¹' S) := by
  classical
  obtain ⟨F,hF⟩ := hS
  let B := ofForms F
  let pull (φ : R3 →ᵃ[ℝ] ℝ) := φ.comp L
  refine ⟨B.forms.image pull,fun T h x hx y hy => hF B (fun _ h => mem_ofForms h) _ hx ?_⟩
  exact fun φ hφ pos => hy (pull φ) (h (Finset.mem_image_of_mem _ hφ)) pos

/-- A locally one-to-one affine map on a convex set is one-to-one on the whole set. -/
theorem injective_affine_on_convex {D : Set R3} (cv : Convex ℝ D) (L : R3 →ᵃ[ℝ] R3)
    (localInj : IsLocallyInjective (D.domRestrict L)) : InjOn L D := by
  intro x hx y hy eq
  let S : Set R3 := D ∩ L ⁻¹' {L x}
  have cs : Convex ℝ S := cv.inter ((convex_singleton _).affine_preimage L)
  let inc : S → D := fun z => ⟨z.1,z.2.1⟩
  have cont : Continuous inc := continuous_subtype_val.subtype_mk _
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp cs.isPreconnected
  have constant := (T2Space.isSeparatedMap (D.domRestrict L)).const_of_comp localInj cont
    (fun a b => (show L a.1 = L x from a.2.2).trans (show L b.1 = L x from b.2.2).symm)
    ⟨x,hx,rfl⟩ ⟨y,hy,eq.symm⟩
  exact congrArg Subtype.val constant

/-- Extend the inverse of an affine embedding of a closed geometric simplex to a single
affine formula on the ambient space. -/
theorem inverse_on_simplex (s : Finset R3) (ind : AffineIndependent ℝ ((↑) : s → R3))
    (A : R3 →ᵃ[ℝ] R3) (inj : InjOn A (convexHull ℝ (s : Set R3))) :
    ∃ B : R3 →ᵃ[ℝ] R3, ∀ x ∈ convexHull ℝ (s : Set R3), B (A x) = x := by
  classical
  have ia : AffineIndependent ℝ (A ∘ ((↑) : s → R3)) := by
    by_contra hn
    obtain ⟨I,z,hi,hj⟩ := Convex.radon_partition hn
    have image (J : Set s) : convexHull ℝ ((A ∘ ((↑) : s → R3)) '' J) =
        A '' convexHull ℝ (((↑) : s → R3) '' J) := by rw [Set.image_comp,A.image_convexHull]
    rw [image] at hi hj
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨y,hy,eq⟩ := hj
    have sub (J : Set s) : convexHull ℝ (((↑) : s → R3) '' J) ⊆ convexHull ℝ (s : Set R3) :=
      convexHull_mono (by rintro _ ⟨j,_,rfl⟩; exact j.2)
    obtain rfl := inj (sub _ hy) (sub _ hx) eq
    obtain ⟨j,hj,hnj⟩ := ind.exists_mem_inter_of_exists_mem_inter_affineSpan
      (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hy)
    exact hnj hj
  let e (x : s) : s.image A := ⟨A x, Finset.mem_image_of_mem _ x.2⟩
  have sur : Surjective e := by
    rintro ⟨_,hy⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨x,hx⟩,rfl⟩
  let eqv := Equiv.ofBijective e ⟨fun _ _ h => ia.injective (congrArg Subtype.val h),sur⟩
  have ind' : AffineIndependent ℝ ((↑) : s.image A → R3) := (affineIndependent_equiv eqv).mp ia
  obtain ⟨T,hT,it,sp⟩ := exists_subset_affineIndependent_affineSpan_eq_top ind'
  let b : AffineBasis T ℝ R3 := ⟨Subtype.val,it,by rwa [Subtype.range_coe]⟩
  let j (i : s) : T := ⟨A i, hT (e i).2⟩
  let part (i : s) := (AffineMap.lineMap (0 : R3) i.val).comp (b.coord (j i))
  let B := ∑ i, part i
  refine ⟨B,fun x hx => ?_⟩
  apply AffineMap.eqOn_affineSpan (f := B.comp A) (g := AffineMap.id ℝ R3)
    (s := (s : Set R3)) _ (convexHull_subset_affineSpan _ hx)
  intro v hv
  let k : s := ⟨v,hv⟩
  let ev : (R3 →ᵃ[ℝ] R3) →+ R3 := ⟨⟨fun M => M (A v),rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i, part i) = v
  rw [map_sum,Finset.sum_eq_single k]
  · change AffineMap.lineMap (0:R3) v (b.coord (j k) (b (j k))) = v
    simp [b.coord_apply_eq]
  · intro i _ hi
    have hji : j i ≠ j k := fun eq => hi (ia.injective (congrArg Subtype.val eq))
    change AffineMap.lineMap (0:R3) i.val (b.coord (j i) (b (j k))) = 0
    simp [b.coord_apply_ne hji]
  · simp

/-- Recover the source position from the physical position on an immersed simplex. -/
theorem inverse_of_immersed_face {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) {D : Set R3} {f : R3 → Y} (cf : ContinuousOn f D)
    (loc : IsLocallyInjective (D.domRestrict f)) {s : Finset R3} (hd : convexHull ℝ (s : Set R3) ⊆ D)
    (ind : AffineIndependent ℝ ((↑) : s → R3)) (L : R3 →ᵃ[ℝ] R3)
    (eqL : EqOn (q ∘ f) L (convexHull ℝ (s : Set R3))) :
    ∃ B : R3 →ᵃ[ℝ] R3, ∀ x ∈ convexHull ℝ (s : Set R3), B (L x) = x := by
  let H := convexHull ℝ (s : Set R3)
  have cfd := continuousOn_iff_continuous_domRestrict.mp cf
  have localPhysical : IsLocallyInjective (q ∘ D.domRestrict f) := by
    intro x
    obtain ⟨U,ou,hx,iu⟩ := loc x
    obtain ⟨V,ov,hy,iv⟩ := hq (f x)
    exact ⟨U ∩ D.domRestrict f ⁻¹' V,ou.inter (ov.preimage cfd),⟨hx,hy⟩,
      fun _ hp _ hr eq => iu hp.1 hr.1 (iv hp.2 hr.2 eq)⟩
  apply inverse_on_simplex s ind L (injective_affine_on_convex (convex_convexHull ..) L ?_)
  let inc (z : H) : D := ⟨z,hd z.2⟩
  have ci : Continuous inc := continuous_subtype_val.subtype_mk _
  have he : (q ∘ D.domRestrict f) ∘ inc = H.domRestrict L := funext (fun z => eqL z.2)
  rw [← he]
  exact localPhysical.comp_right ci (fun a b eq => Subtype.ext (congrArg (fun z : D => z.val) eq))

/-- A single pair of affine faces contributes either an entire convex overlap of the
physical faces or no double points. The projected faces need not be in general position. -/
theorem collision_cell {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) {D H J : Set R3} (hs : H ⊆ D) (js : J ⊆ D)
    (ch : Convex ℝ H) (cj : Convex ℝ J) {f : R3 → Y} (cf : ContinuousOn f D)
    (inj : IsLocallyInjective (D.domRestrict f)) (A B R : R3 →ᵃ[ℝ] R3)
    (ah : EqOn (q ∘ f) A H) (bj : EqOn (q ∘ f) B J)
    (inv : ∀ y ∈ J, R (B y) = y)
    {x y : R3} (hx : x ∈ H) (hy : y ∈ J) (ne : x ≠ y) (eq : f x = f y) :
    ∀ z ∈ H ∩ A ⁻¹' (B '' J), R (A z) ∈ J ∧ f z = f (R (A z)) ∧ z ≠ R (A z) := by
  let S := H ∩ A ⁻¹' (B '' J)
  let L := R.comp A
  have cv : Convex ℝ S := ch.inter ((cj.affine_image B).affine_preimage A)
  have mem (z : S) : L z ∈ J ∧ B (L z) = A z := by
    obtain ⟨w,hw,eqw⟩ := z.2.2
    have lz : L z = w := (congrArg R eqw.symm).trans (inv w hw)
    exact ⟨lz ▸ hw,lz ▸ eqw⟩
  have ab : A x = B y := (ah hx).symm.trans ((congrArg q eq).trans (bj hy))
  let x' : S := ⟨x,hx,y,hy,ab.symm⟩
  have ly : L x = y := (congrArg R ab).trans (inv y hy)
  let u (z : S) : D := ⟨z,hs z.2.1⟩
  let v (z : S) : D := ⟨L z,js (mem z).1⟩
  have cu : Continuous u := continuous_subtype_val.subtype_mk _
  have cL : Continuous L := L.continuous_of_finiteDimensional
  have cvv : Continuous v := (cL.comp continuous_subtype_val).subtype_mk _
  have cfd : Continuous (D.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp cf
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  have same : D.domRestrict f ∘ u = D.domRestrict f ∘ v := (T2Space.isSeparatedMap q).eq_of_comp_eq hq
    (cfd.comp cu) (cfd.comp cvv) (funext fun z => (ah z.2.1).trans
      ((mem z).2.symm.trans (bj (mem z).1).symm)) x' (eq.trans (congrArg f ly.symm))
  intro z hz
  let z' : S := ⟨z,hz⟩
  refine ⟨(mem z').1,congrFun same z',fun diag => ?_⟩
  have uv : u = v := (T2Space.isSeparatedMap (D.domRestrict f)).eq_of_comp_eq inj cu cvv same
    z' (Subtype.ext diag)
  exact ne ((congrArg Subtype.val (congrFun uv x')).trans ly)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
