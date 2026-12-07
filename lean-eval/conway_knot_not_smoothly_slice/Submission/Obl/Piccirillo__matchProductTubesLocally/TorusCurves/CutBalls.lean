-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CutBalls.lean.
import Mathlib

/-! Extension over the disks and balls of a cut-open torus cylinder. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Topology Function

/-- A homeomorphism of cut-open spaces descends if it respects the identifications
in both directions. Its value is prescribed on every quotient representative. -/
theorem descend_cut_homeomorph {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(A, X)) (q : C(B, Y)) (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (e : A ≃ₜ B) (hf : ∀ a b, p a = p b ↔ q (e a) = q (e b)) :
    ∃ g : X ≃ₜ Y, ∀ a, g (p a) = q (e a) := by
  have fwd : FactorsThrough (q.comp (e : C(A,B))) p := fun a b h => (hf a b).mp h
  have rev : FactorsThrough (p.comp (e.symm : C(B,A))) q := fun a b h =>
    (hf (e.symm a) (e.symm b)).mpr (by simpa only [e.apply_symm_apply] using h)
  let u := hp.lift _ fwd
  let v := hq.lift _ rev
  have hu (a : A) : u (p a) = q (e a) := DFunLike.congr_fun (hp.lift_comp _ fwd) a
  have hv (b : B) : v (q b) = p (e.symm b) := DFunLike.congr_fun (hq.lift_comp _ rev) b
  exact ⟨{ toFun := u, invFun := v,
           left_inv := fun x => by obtain ⟨a,rfl⟩ := hp.surjective x; rw [hu, hv, e.symm_apply_apply]
           right_inv := fun y => by obtain ⟨b,rfl⟩ := hq.surjective y; rw [hv, hu, e.apply_symm_apply]
           continuous_toFun := u.continuous, continuous_invFun := v.continuous }, hu⟩

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev CellSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
abbrev CellDisk (E : Type*) [NormedAddCommGroup E] := closedBall (0 : E) 1

private theorem norm_rad (t : unitInterval) (u : CellSphere E) : ‖(t : ℝ) • u.val‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, mem_sphere_zero_iff_norm.mp u.2, mul_one]

private def radial : C(unitInterval × CellSphere E, CellDisk E) :=
  ⟨fun p => ⟨(p.1 : ℝ) • p.2.val, mem_closedBall_zero_iff.mpr ((norm_rad ..).le.trans p.1.2.2)⟩,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private theorem radial_onto [Nonempty (CellSphere E)] : Surjective (radial (E := E)) := by
  rintro ⟨x,hx⟩
  by_cases hz : x = 0
  · subst x
    exact ⟨(0, Classical.arbitrary _), Subtype.ext (zero_smul ℝ _)⟩
  have hn := norm_pos_iff.mpr hz
  let u : CellSphere E := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩
  exact ⟨(⟨‖x‖,hn.le,mem_closedBall_zero_iff.mp hx⟩,u), Subtype.ext (smul_inv_smul₀ hn.ne' x)⟩

private theorem radial_fiber (a b : unitInterval × CellSphere E) :
    radial a = radial b ↔ a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  rcases a with ⟨t,u⟩
  rcases b with ⟨s,v⟩
  constructor
  · intro h
    have eq : (t : ℝ) • u.val = (s : ℝ) • v.val := congrArg Subtype.val h
    have ts : t = s := Subtype.ext (by simpa only [norm_rad] using congrArg norm eq)
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr (fun ht => ?_)⟩
    have ht' : (t : ℝ) ≠ 0 := fun hz => ht (Subtype.ext hz)
    exact Subtype.ext ((smul_right_injective E ht') eq)
  · change t = s ∧ (t = 0 ∨ u = v) → _
    rintro ⟨rfl,h|h⟩
    · subst t
      exact Subtype.ext (by simp [radial])
    · subst v
      rfl

/-- Extend a prescribed homeomorphism between two unit spheres radially over
their closed balls, also when the two norms or coordinate spaces differ. -/
theorem extend_wall_between {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace E] [ProperSpace F] [Nonempty (CellSphere E)] [Nonempty (CellSphere F)]
    (e : CellSphere E ≃ₜ CellSphere F) :
    ∃ h : CellDisk E ≃ₜ CellDisk F, ∀ u : CellSphere E,
      (h ⟨u.val, sphere_subset_closedBall u.2⟩).val = (e u).val := by
  let f := radial (E := E)
  let k := radial (E := F)
  have hq : IsQuotientMap f := .of_surjective_continuous radial_onto f.continuous
  have hk : IsQuotientMap k := .of_surjective_continuous radial_onto k.continuous
  let e' := (Homeomorph.refl unitInterval).prodCongr e
  have hf (a b : unitInterval × CellSphere E) : f a = f b ↔ k (e' a) = k (e' b) := by
    rw [show f = radial from rfl, show k = radial from rfl, radial_fiber, radial_fiber]
    simp [e']
  obtain ⟨g,hg⟩ := descend_cut_homeomorph f k hq hk e' hf
  refine ⟨g, fun u => ?_⟩
  have he := congrArg Subtype.val (hg (1,u))
  simpa [f,k,e',radial] using he

/-- Extend the attaching map on the rim of a disk or the wall of a cut ball. -/
theorem extend_wall [ProperSpace E] [Nonempty (CellSphere E)] (e : CellSphere E ≃ₜ CellSphere E) :
    ∃ h : CellDisk E ≃ₜ CellDisk E, ∀ u : CellSphere E,
      (h ⟨u.val, sphere_subset_closedBall u.2⟩).val = (e u).val :=
  extend_wall_between e

end Cone

/-- A finite collection of disk or ball charts with a specified boundary set.
Distinct chart interiors are disjoint. Together with the boundary set the
charts cover the ambient space. -/
structure BallCover (X ι E : Type*) [TopologicalSpace X] [NormedAddCommGroup E] where
  boundary : Set X
  compact_boundary : IsCompact boundary
  chart : ι → C(CellDisk E, X)
  inj : ∀ i, Injective (chart i)
  covers : ∀ x, x ∉ boundary → ∃ i z, chart i z = x
  on_boundary : ∀ i (z : CellDisk E), chart i z ∈ boundary ↔ ‖z.val‖ = 1
  overlap : ∀ {i j}, i ≠ j → ∀ z w, chart i z = chart j w → chart i z ∈ boundary

namespace BallCover

variable {X Y ι E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [ProperSpace E] [Finite ι]

private abbrev Pieces (D : BallCover X ι E) := ↥D.boundary ⊕ (Σ _ : ι, CellDisk E)

private def onPieces (D : BallCover X ι E) (f : C(D.boundary, Y)) (u : ι → C(CellDisk E,Y)) :
    C(Pieces D, Y) :=
  ⟨Sum.elim f (fun a => u a.1 a.2), continuous_sum_dom.mpr
    ⟨f.continuous, continuous_sigma (fun i => (u i).continuous)⟩⟩

/-- Glue a map of the boundary set to maps of the individual cells which agree
with it on their rims. -/
theorem paste [T2Space X] (D : BallCover X ι E) (f : C(D.boundary,Y))
    (u : ι → C(CellDisk E,Y))
    (agree : ∀ i z (h : D.chart i z ∈ D.boundary), u i z = f ⟨D.chart i z,h⟩) :
    ∃ g : C(X,Y), (∀ z : D.boundary, g z.val = f z) ∧ ∀ i z, g (D.chart i z) = u i z := by
  let : CompactSpace D.boundary := isCompact_iff_compactSpace.mp D.compact_boundary
  let p := D.onPieces (ContinuousMap.subtypeVal _) D.chart
  let v := D.onPieces f u
  have hs : Surjective p := by
    intro x
    by_cases h : x ∈ D.boundary
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · obtain ⟨i,z,rfl⟩ := D.covers x h
      exact ⟨.inr ⟨i,z⟩,rfl⟩
  have hp : IsQuotientMap p := .of_surjective_continuous hs p.continuous
  have compat : FactorsThrough v p := by
    rintro (x|⟨i,z⟩) (y|⟨j,w⟩) h
    · exact congrArg f (Subtype.ext h)
    · change x.val = D.chart j w at h
      exact (congrArg f (Subtype.ext h)).trans (agree j w (h ▸ x.2)).symm
    · change D.chart i z = y.val at h
      exact (agree i z (h.symm ▸ y.2)).trans (congrArg f (Subtype.ext h))
    · change D.chart i z = D.chart j w at h
      by_cases he : i = j
      · subst j
        exact congrArg (u i) (D.inj i h)
      · have hi := D.overlap he z w h
        exact (agree i z hi).trans ((congrArg f (Subtype.ext h)).trans (agree j w (h ▸ hi)).symm)
  let g := hp.lift v compat
  have hg (z : Pieces D) : g (p z) = v z := DFunLike.congr_fun (hp.lift_comp v compat) z
  exact ⟨g, fun z => hg (.inl z), fun i z => hg (.inr ⟨i,z⟩)⟩

/-- The rim of a chart, viewed in the common boundary set. -/
def rimMap (D : BallCover X ι E) (i : ι) : C(CellSphere E,D.boundary) where
  toFun u := ⟨D.chart i ⟨u, sphere_subset_closedBall u.2⟩,
    (D.on_boundary ..).mpr (mem_sphere_zero_iff_norm.mp u.2)⟩
  continuous_toFun := ((D.chart i).continuous.comp (continuous_inclusion sphere_subset_closedBall)).subtype_mk _

def rim (D : BallCover X ι E) (i : ι) : Set D.boundary := range (D.rimMap i)

private def rimParam [T2Space X] (D : BallCover X ι E) (i : ι) : CellSphere E ≃ₜ D.rim i :=
  ((D.rimMap i).continuous.isClosedEmbedding (fun _ _ h =>
    Subtype.ext (congrArg (fun z : CellDisk E => z.val) (D.inj i (congrArg Subtype.val h))))).isEmbedding.toHomeomorph

/-- A boundary homeomorphism matching the rims extends over all complementary
balls simultaneously. The result takes each labelled ball onto its mate. -/
theorem extend [NormedSpace ℝ E] [Nonempty (CellSphere E)] [CompactSpace X] [T2Space X] [T2Space Y]
    (D : BallCover X ι E) (F : BallCover Y ι E) (f : D.boundary ≃ₜ F.boundary)
    (hf : ∀ i x, x ∈ D.rim i ↔ f x ∈ F.rim i) :
    ∃ g : X ≃ₜ Y, (∀ x : D.boundary, g x.val = (f x).val) ∧
      ∀ i, g '' range (D.chart i) = range (F.chart i) := by
  let e (i : ι) := ((D.rimParam i).trans (f.subtype (hf i))).trans (F.rimParam i).symm
  have erim (i : ι) (x : CellSphere E) : F.rimMap i (e i x) = f (D.rimMap i x) := by
    exact congrArg Subtype.val ((F.rimParam i).apply_symm_apply
      ((f.subtype (hf i)) (D.rimParam i x)))
  choose v hv using fun i => extend_wall (e i)
  let embed (x : CellSphere E) : CellDisk E := ⟨x,sphere_subset_closedBall x.2⟩
  have vrim (i : ι) (x : CellSphere E) : v i (embed x) = embed (e i x) := Subtype.ext (hv i x)
  have vnorm (i : ι) (x : CellDisk E) : ‖x.val‖ = 1 ↔ ‖(v i x).val‖ = 1 := by
    constructor
    · intro h
      let u : CellSphere E := ⟨x.val, mem_sphere_zero_iff_norm.mpr h⟩
      rw [show x = embed u from rfl, vrim]
      exact mem_sphere_zero_iff_norm.mp ((e i) u).2
    · intro h
      let w : CellSphere E := ⟨(v i x).val, mem_sphere_zero_iff_norm.mpr h⟩
      have eq : v i (embed ((e i).symm w)) = v i x := by rw [vrim, (e i).apply_symm_apply]
      rw [← (v i).injective eq]
      exact mem_sphere_zero_iff_norm.mp ((e i).symm w).2
  let fval : C(D.boundary,Y) := (ContinuousMap.subtypeVal _).comp (f : C(D.boundary,F.boundary))
  let u (i : ι) := (F.chart i).comp (v i : C(CellDisk E,CellDisk E))
  obtain ⟨g,gs,gc⟩ := D.paste fval u (by
    intro i z hz
    let a : CellSphere E := ⟨z.val, mem_sphere_zero_iff_norm.mpr ((D.on_boundary i z).mp hz)⟩
    change F.chart i (v i (embed a)) = (f (D.rimMap i a)).val
    rw [vrim]
    exact congrArg Subtype.val (erim i a))
  have gs' (x : D.boundary) : g x.val = (f x).val := gs x
  have gc' (i : ι) (z : CellDisk E) : g (D.chart i z) = F.chart i (v i z) := gc i z
  have sides (x : X) : x ∈ D.boundary ↔ g x ∈ F.boundary := by
    by_cases hx : x ∈ D.boundary
    · rw [gs' ⟨x,hx⟩]
      exact iff_of_true hx (f ⟨x,hx⟩).2
    · obtain ⟨i,z,rfl⟩ := D.covers x hx
      rw [gc', D.on_boundary, F.on_boundary]
      exact vnorm i z
  have hinj : Injective g := by
    intro x y h
    by_cases hx : x ∈ D.boundary
    · have hy := (sides y).mpr (h ▸ (sides x).mp hx)
      rw [gs' ⟨x,hx⟩, gs' ⟨y,hy⟩] at h
      exact congrArg Subtype.val (f.injective (Subtype.ext h))
    · have hfx : g x ∉ F.boundary := mt (sides x).mpr hx
      have hy : y ∉ D.boundary := mt (sides y).mp (h ▸ hfx)
      obtain ⟨i,z,rfl⟩ := D.covers x hx
      obtain ⟨j,w,rfl⟩ := D.covers y hy
      rw [gc',gc'] at h
      rw [gc'] at hfx
      by_cases hij : i = j
      · subst j
        exact congrArg (D.chart i) ((v i).injective (F.inj i h))
      · exact (hfx (F.overlap hij _ _ h)).elim
  have hsur : Surjective g := by
    intro y
    by_cases hy : y ∈ F.boundary
    · exact ⟨(f.symm ⟨y,hy⟩).val, (gs' _).trans (congrArg Subtype.val (f.apply_symm_apply _))⟩
    · obtain ⟨i,z,rfl⟩ := F.covers y hy
      exact ⟨D.chart i ((v i).symm z), (gc' ..).trans (congrArg (F.chart i) ((v i).apply_symm_apply _))⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj,hsur⟩) g.continuous
  refine ⟨H, gs', fun i => ?_⟩
  change g '' range (D.chart i) = range (F.chart i)
  rw [← range_comp]
  exact (congrArg range (funext (gc' i))).trans ((v i).surjective.range_comp (F.chart i))

/-- A face of a complementary ball consists of a patch of the original
boundary and a specified selection of the cut disks. -/
def patchedFace (D : BallCover X ι E) (patch : Set D.boundary) (disks : Set ι) : Set X :=
  Subtype.val '' patch ∪ ⋃ j ∈ disks, range (D.chart j)

omit [ProperSpace E] [Finite ι] in
private theorem map_patchedFace {K : BallCover X ι E} {L : BallCover Y ι E}
    (f : K.boundary ≃ₜ L.boundary) (g : X ≃ₜ Y)
    (hs : ∀ x : K.boundary, g x.val = (f x).val)
    (hc : ∀ j, g '' range (K.chart j) = range (L.chart j)) (patch : Set K.boundary) (ids : Set ι) :
    g '' K.patchedFace patch ids = L.patchedFace (f '' patch) ids := by
  simp only [patchedFace, image_union, image_iUnion, hc]
  congr 1
  rw [image_image, image_image]
  exact image_congr (fun x _ => hs x)

end BallCover

/-- A finite collection of properly cut disks splits a ball into balls. Given
ball parametrizations on both sides of a proposed matching, it suffices to
match the disk rims and the boundary patches incident to each complementary
ball. The ambient homeomorphism has exactly the prescribed boundary values. -/
theorem match_cut_disk_systems {X Y ι κ E F : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nonempty (CellSphere E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [Nonempty (CellSphere F)]
    [Finite ι] [Finite κ]
    (A : BallCover X ι E) (B : BallCover Y ι E)
    (D : BallCover A.boundary κ F) (K : BallCover B.boundary κ F)
    (f : D.boundary ≃ₜ K.boundary)
    (rims : ∀ j x, x ∈ D.rim j ↔ f x ∈ K.rim j)
    (patch : ι → Set D.boundary) (incident : ι → Set κ)
    (ha : ∀ i, A.rim i = D.patchedFace (patch i) (incident i))
    (hb : ∀ i, B.rim i = K.patchedFace (f '' patch i) (incident i)) :
    ∃ g : X ≃ₜ Y, (∀ x : D.boundary, g x.val.val = (f x).val.val) ∧
      (∀ j, g '' (Subtype.val '' range (D.chart j)) = Subtype.val '' range (K.chart j)) ∧
      ∀ i, g '' range (A.chart i) = range (B.chart i) := by
  let : CompactSpace A.boundary := isCompact_iff_compactSpace.mp A.compact_boundary
  obtain ⟨h,hs,hd⟩ := D.extend K f rims
  have hfaces (i : ι) : h '' A.rim i = B.rim i := by
    rw [ha, hb, BallCover.map_patchedFace f h hs hd]
  obtain ⟨g,gs,gb⟩ := A.extend B h (fun i x => by
    rw [← hfaces, h.injective.mem_set_image])
  refine ⟨g, fun x => (gs x.val).trans (congrArg Subtype.val (hs x)), fun j => ?_, gb⟩
  rw [← hd j, image_image, image_image]
  exact image_congr (fun x _ => gs x)

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
