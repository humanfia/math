-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CutCylinder.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CutBalls
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Cylinder
import Submission.Lib.SolidTorusSlopes

/-! Glue the two pairs of cut meridian faces to recover the torus cylinder. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Topology Function Submission.Lib.SquareTubeGeometry

abbrev CutCube := unitInterval × (unitInterval × unitInterval)

def wrapAngle : C(unitInterval,Square) :=
  ⟨fun s => Submission.Lib.SolidTorusSlopes.squareParam ((s.val : ℝ) : AddCircle (1:ℝ)),
    Submission.Lib.SolidTorusSlopes.squareParam.continuous.comp
      (continuous_quotient_mk'.comp continuous_subtype_val)⟩

theorem wrapAngle_surjective : Surjective wrapAngle := by
  intro a
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (Submission.Lib.SolidTorusSlopes.squareParam.symm a)
  exact ⟨⟨s,hs.1,hs.2.le⟩,(congrArg _ he).trans (Submission.Lib.SolidTorusSlopes.squareParam.apply_symm_apply a)⟩

private theorem wrapAngle_unique (s t : unitInterval) (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (h : wrapAngle s = wrapAngle t) : s = t := by
  have hs₀ : (0:ℝ) < s := lt_of_le_of_ne s.2.1 (fun e => h₀ (Subtype.ext e.symm))
  have hs₁ : (s:ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun e => h₁ (Subtype.ext e))
  have he := Submission.Lib.SolidTorusSlopes.squareParam.injective h
  apply Subtype.ext
  rcases lt_or_eq_of_le t.2.2 with ht | ht
  · exact AddCircle.injOn_coe_Ico 1 0 ⟨s.2.1,by simpa using hs₁⟩ ⟨t.2.1,by simpa using ht⟩ he
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1:ℝ)) (a := 0)
      ⟨hs₀,by simpa using s.2.2⟩ ⟨by rw [ht]; norm_num,by simpa using t.2.2⟩).mp he

/-- One trip around the angular circle of a meridian face. -/
def squareLoop : Path (wrapAngle 0) (wrapAngle 0) where
  toContinuousMap := wrapAngle
  source' := rfl
  target' := by simp [wrapAngle]

theorem squareLoop_fiber (s t : unitInterval) (h : squareLoop s = squareLoop t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  by_cases e : s = t
  · exact Or.inl e
  have hs : s = 0 ∨ s = 1 := or_iff_not_imp_left.mpr fun hs =>
    by_contra fun hs' => e (wrapAngle_unique s t hs hs' h)
  have ht : t = 0 ∨ t = 1 := or_iff_not_imp_left.mpr fun ht =>
    by_contra fun ht' => e (wrapAngle_unique t s ht ht' h.symm).symm
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact Or.inl (hs.trans ht.symm)
  · exact Or.inr (Or.inl ⟨hs,ht⟩)
  · exact Or.inr (Or.inr ⟨hs,ht⟩)
  · exact Or.inl (hs.trans ht.symm)

/-- The height coordinate and the two angle quotients of the cut-open cube. -/
def closeCube : C(CutCube,Cylinder) :=
  ⟨fun x => (x.1, wrapAngle x.2.1, wrapAngle x.2.2),
    continuous_fst.prodMk (((wrapAngle.continuous.comp continuous_fst).comp continuous_snd).prodMk
      ((wrapAngle.continuous.comp continuous_snd).comp continuous_snd))⟩

theorem closeCube_quotient : IsQuotientMap closeCube := by
  refine .of_surjective_continuous ?_ closeCube.continuous
  rintro ⟨t,a,b⟩
  obtain ⟨s,rfl⟩ := wrapAngle_surjective a
  obtain ⟨u,rfl⟩ := wrapAngle_surjective b
  exact ⟨(t,s,u),rfl⟩

/-- The four vertical faces along which identifications are made. -/
def meridianFaces : Set CutCube := {x | x.2.1 = 0 ∨ x.2.1 = 1 ∨ x.2.2 = 0 ∨ x.2.2 = 1}

theorem closeCube_fiber (x y : CutCube) (h : closeCube x = closeCube y) :
    x = y ∨ x ∈ meridianFaces ∧ y ∈ meridianFaces := by
  have uniq (a b : CutCube) (eq : closeCube a = closeCube b) (ha : a ∉ meridianFaces) : a = b := by
    simp only [meridianFaces, mem_ofPred_eq, not_or] at ha
    exact Prod.ext (congrArg (fun z : Cylinder => z.1) eq) (Prod.ext
      (wrapAngle_unique _ _ ha.1 ha.2.1 (congrArg (fun z : Cylinder => z.2.1) eq))
      (wrapAngle_unique _ _ ha.2.2.1 ha.2.2.2 (congrArg (fun z : Cylinder => z.2.2) eq)))
  by_cases e : x = y
  · exact .inl e
  · exact .inr ⟨by_contra fun hx => e (uniq x y h hx),by_contra fun hy => e (uniq y x h.symm hy).symm⟩

def cubeLevel (t : unitInterval) : Set CutCube := {x | x.1 = t}

def cubeWall : Set CutCube := cubeLevel 0 ∪ cubeLevel 1 ∪ meridianFaces

theorem closeCube_level (t : unitInterval) : closeCube '' cubeLevel t = face t := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,Prod.ext (show t = y.1 from hy.symm) rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨y,hy⟩ := closeCube_quotient.surjective (t,a)
    exact ⟨y,congrArg Prod.fst hy,hy⟩

/-- A homeomorphism fixed on the four meridian faces descends with the
specified values on every quotient representative. -/
theorem descend_cube_pointwise (H : CutCube ≃ₜ CutCube) (fix : EqOn H id meridianFaces) :
    ∃ g : Cylinder ≃ₜ Cylinder, ∀ x, g (closeCube x) = closeCube (H x) := by
  have one (h : CutCube ≃ₜ CutCube) (hh : EqOn h id meridianFaces) (x y : CutCube)
      (e : closeCube x = closeCube y) : closeCube (h x) = closeCube (h y) := by
    rcases closeCube_fiber x y e with rfl | ⟨hx,hy⟩
    · rfl
    · exact (congrArg closeCube (hh hx)).trans (e.trans (congrArg closeCube (hh hy)).symm)
  have back : EqOn H.symm id meridianFaces := fun x hx => H.symm_apply_eq.mpr (fix hx).symm
  exact descend_cut_homeomorph closeCube closeCube closeCube_quotient closeCube_quotient H
    (fun x y => ⟨one H fix x y,fun h => by simpa using one H.symm back _ _ h⟩)

theorem descend_cube_fixed (H : CutCube ≃ₜ CutCube) (fix : EqOn H id meridianFaces) :
    ∃ g : Cylinder ≃ₜ Cylinder, ∀ A : Set CutCube, g '' (closeCube '' A) = closeCube '' (H '' A) := by
  obtain ⟨g, hg⟩ := descend_cube_pointwise H fix
  exact ⟨g,fun A => by rw [image_image,image_image]; exact image_congr (fun z _ => hg z)⟩

/-- The marked levels and a chosen middle set descend along the angular cuts. -/
theorem level_of_cut_comparison {c : unitInterval} {S : Set Cylinder}
    (H : CutCube ≃ₜ CutCube) (fix : EqOn H id meridianFaces)
    (bottom : H '' cubeLevel 0 = cubeLevel 0) (top : H '' cubeLevel 1 = cubeLevel 1)
    (middle : closeCube '' (H '' cubeLevel c) = S) :
    ∃ g : Cylinder ≃ₜ Cylinder, g '' face 0 = face 0 ∧ g '' face 1 = face 1 ∧ g '' face c = S := by
  obtain ⟨g,hg⟩ := descend_cube_fixed H fix
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [← closeCube_level, hg, bottom]
  · rw [← closeCube_level, hg, top]
  · rw [← closeCube_level, hg, middle]

/-- Compare marked cutting disks in the actual torus cylinder.  The two
systems supply the rims and incidence patches in the cut-open ball.  The
boundary comparison fixes representatives on the six outer faces. -/
theorem compare_cut_cylinder_disks {ι κ E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nonempty (CellSphere E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [Nonempty (CellSphere F)]
    [Finite ι] [Finite κ]
    (A B : BallCover CutCube ι E) (D : BallCover A.boundary κ F) (K : BallCover B.boundary κ F)
    (f : D.boundary ≃ₜ K.boundary)
    (rims : ∀ j x, x ∈ D.rim j ↔ f x ∈ K.rim j)
    (patch : ι → Set D.boundary) (incident : ι → Set κ)
    (ha : ∀ i, A.rim i = D.patchedFace (patch i) (incident i))
    (hb : ∀ i, B.rim i = K.patchedFace (f '' patch i) (incident i))
    (wall : ∀ x ∈ cubeWall, ∃ w : D.boundary, w.val.val = x ∧ (f w).val.val = x) :
    ∃ g : Cylinder ≃ₜ Cylinder, EqOn g id (face 0 ∪ face 1) ∧
      ∀ j, g '' (closeCube '' (Subtype.val '' range (D.chart j))) =
        closeCube '' (Subtype.val '' range (K.chart j)) := by
  obtain ⟨H,hfix,hdisks,_⟩ := match_cut_disk_systems A B D K f rims patch incident ha hb
  have fixed : EqOn H id cubeWall := by
    intro x hx
    obtain ⟨w,rfl,hw⟩ := wall x hx
    exact (hfix w).trans hw
  obtain ⟨g,hg⟩ := descend_cube_pointwise H (fixed.mono subset_union_right)
  refine ⟨g, ?_, fun j => ?_⟩
  · intro y hy
    rw [← closeCube_level 0, ← closeCube_level 1, ← image_union] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact (hg x).trans (congrArg closeCube (fixed (Or.inl hx)))
  · rw [← hdisks j]
    simp only [image_image]
    exact image_congr (fun x _ => hg x.val)

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
