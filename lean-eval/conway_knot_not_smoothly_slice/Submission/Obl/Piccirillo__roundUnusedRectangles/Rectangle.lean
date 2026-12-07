-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/Rectangle.lean.
import Submission.Lib.RibbonBoundary
import Submission.Obl.Piccirillo__roundUnusedRectangles.Parameters

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Function Set
open Lib.RibbonBoundary Lib.RibbonSurface Lib.PolygonMotion

noncomputable def place (x m : ℝ) (p : Plane) := mkR3 x (50*(1+p.1)) (m/2*(p.2-1))
noncomputable def planeCoords (m : ℝ) (v : R3) : Plane := (v 1/50-1, 1+2*v 2/m)

theorem coords_place (x : ℝ) {m : ℝ} (hm : m ≠ 0) (p : Plane) :
    planeCoords m (place x m p) = p := by
  ext
  · change 50*(1+p.1)/50-1 = p.1
    ring
  · change 1+2*(m/2*(p.2-1))/m = p.2
    field_simp
    ring

theorem place_coords {m : ℝ} (hm : m ≠ 0) (v : R3) :
    place (v 0) m (planeCoords m v) = v := by
  ext i
  fin_cases i
  · rfl
  · change 50*(1+(v 1/50-1)) = v 1
    ring
  · change m/2*((1+2*v 2/m)-1) = v 2
    field_simp
    ring

theorem place_injective (x : ℝ) {m : ℝ} (hm : m ≠ 0) : Injective (place x m) :=
  (show LeftInverse (planeCoords m) (place x m) from coords_place x hm).injective

theorem place_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℝ) {x : X → ℝ} {p : X → Plane} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) : ContDiff ℝ (⊤ : ℕ∞) (fun a => place (x a) m (p a)) := by
  refine (contDiff_piLp _).mpr (fun i => ?_)
  fin_cases i
  · exact hx
  · change ContDiff ℝ _ (fun a => 50*(1+(p a).1))
    fun_prop
  · change ContDiff ℝ _ (fun a => m/2*((p a).2-1))
    fun_prop

theorem coords_contDiff (m : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (planeCoords m) := by
  unfold planeCoords
  fun_prop

theorem rectangle_length (p m : ℕ) : (rectangleVertices p m).length = m+3 := by
  simp [rectangleVertices]

noncomputable def rectangle (p m : ℕ) : PLKnot :=
  ⟨rectangleVertices p m,by rw [rectangle_length]; omega⟩

private theorem rect_vert (p m k : ℕ) :
    vertex (rectangle p m) (k : ℤ) = (rectangleVertices p m)[k % (m+3)]?.getD 0 := by
  simp only [vertex, rectangle, rectangle_length, ← Int.natCast_mod, Int.toNat_natCast,
    List.getD_eq_getElem?_getD]

private theorem front (p m k : ℕ) (hk : k ≤ m) :
    vertex (rectangle p m) (k : ℤ) = mkR3 p 0 (-(k:ℝ)) := by
  rw [rect_vert, Nat.mod_eq_of_lt (by omega)]
  simp [rectangleVertices, List.getElem?_append_left, Nat.lt_succ_of_le hk]

private theorem bottom (p m : ℕ) :
    vertex (rectangle p m) ((m:ℤ)+1) = mkR3 p 100 (-(m:ℝ)) := by
  rw [← Nat.cast_add_one, rect_vert, Nat.mod_eq_of_lt (by omega)]
  simp [rectangleVertices]

private theorem back (p m : ℕ) :
    vertex (rectangle p m) ((m:ℤ)+2) = mkR3 p 100 0 := by
  rw [show (m:ℤ)+2 = ((m+2 : ℕ):ℤ) by norm_cast, rect_vert, Nat.mod_eq_of_lt (by omega)]
  simp [rectangleVertices]

private theorem last (p m : ℕ) :
    vertex (rectangle p m) ((m:ℤ)+3) = mkR3 p 0 0 := by
  rw [show (m:ℤ)+3 = ((m+3 : ℕ):ℤ) by norm_cast, rect_vert, Nat.mod_self]
  simp [rectangleVertices]

private noncomputable def side (i : Fin 4) (u : ℝ) : Plane :=
  ![(-1,1-2*u), (2*u-1,-1), (1,2*u-1), (1-2*u,1)] i

private noncomputable def sideTime (m : ℕ) (i : Fin 4) (u : ℝ) : ℝ :=
  ![(m:ℝ)*u, (m:ℝ)+u, (m:ℝ)+1+u, (m:ℝ)+2+u] i

private theorem at_side (p m : ℕ) (hm : 0 < m) (i : Fin 4) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    plCurve (rectangleVertices p m) (sideTime m i u) = place p m (side i u) := by
  let P := rectangle p m
  change plCurve P.vertices _ = _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  fin_cases i
  · let t := (m:ℝ)*u
    have hne : 0 ≤ t := mul_nonneg hm'.le hu.1
    have hlt : t < m := (mul_lt_mul_of_pos_left hu.2 hm').trans_eq (mul_one _)
    let k := ⌊t⌋₊
    have hk : k < m := (Nat.floor_lt hne).mpr hlt
    change plCurve P.vertices t = _
    rw [pl_edge P k t ⟨by exact_mod_cast Nat.floor_le hne,by push_cast; exact (Nat.lt_floor_add_one t).le⟩,
      edgeVelocity, ← Nat.cast_add_one, front p m (k+1) hk, front p m k hk.le]
    ext j
    fin_cases j <;> norm_num [side,place,mkR3,t,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
    ring
  · change plCurve P.vertices (m+u) = _
    rw [pl_edge P m _ (by push_cast; constructor <;> linarith [hu.1,hu.2]),edgeVelocity,bottom,front _ _ _ le_rfl]
    ext j
    fin_cases j <;> norm_num [side,place,mkR3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
    ring
  · change plCurve P.vertices ((m:ℝ)+1+u) = _
    rw [pl_edge P ((m:ℤ)+1) _ (by push_cast; constructor <;> linarith [hu.1,hu.2]),edgeVelocity,
      show (m:ℤ)+1+1 = m+2 by ring,back,bottom]
    ext j
    fin_cases j <;> norm_num [side,place,mkR3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
    ring
  · change plCurve P.vertices ((m:ℝ)+2+u) = _
    rw [pl_edge P ((m:ℤ)+2) _ (by push_cast; constructor <;> linarith [hu.1,hu.2]),edgeVelocity,
      show (m:ℤ)+2+1 = m+3 by ring,last,back]
    ext j
    fin_cases j <;> norm_num [side,place,mkR3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
    ring

private theorem time_cases {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Ico (0:ℝ) (m+3)) :
    ∃ (i : Fin 4) (u : ℝ), u ∈ Ico (0:ℝ) 1 ∧ s = sideTime m i u := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  by_cases h₀ : s < m
  · exact ⟨0,s/m,⟨div_nonneg hs.1 hm'.le,(div_lt_one hm').mpr h₀⟩,
      by change s = m*(s/m); field_simp⟩
  by_cases h₁ : s < m+1
  · exact ⟨1,s-m,⟨by linarith,by linarith⟩,by change s = m+(s-m); ring⟩
  by_cases h₂ : s < m+2
  · exact ⟨2,s-(m+1),⟨by linarith,by linarith⟩,by change s = m+1+(s-(m+1)); ring⟩
  exact ⟨3,s-(m+2),⟨by linarith,by linarith [hs.2]⟩,by change s = m+2+(s-(m+2)); ring⟩

private theorem side_injective (i j : Fin 4) {u v : ℝ} (hu : u ∈ Ico (0:ℝ) 1)
    (hv : v ∈ Ico (0:ℝ) 1) (h : side i u = side j v) : i = j ∧ u = v := by
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  fin_cases i <;> fin_cases j <;> simp [side,Prod.mk.injEq] at h ⊢ <;> grind

theorem rectangle_simple (p m : ℕ) (hm : 0 < m) : (rectangle p m).IsSimple := by
  intro s t hs ht e
  simp only [rectangle,rectangle_length,Nat.cast_add,Nat.cast_ofNat] at hs ht
  obtain ⟨i,u,hu,rfl⟩ := time_cases hm hs
  obtain ⟨j,v,hv,rfl⟩ := time_cases hm ht
  change plCurve (rectangleVertices p m) _ = plCurve (rectangleVertices p m) _ at e
  rw [at_side p m hm i hu,at_side p m hm j hv] at e
  obtain ⟨rfl,rfl⟩ := side_injective i j hu hv (place_injective _ (by positivity) e)
  rfl


private theorem norm_side (i : Fin 4) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : ‖side i u‖ = 1 := by
  have h : |2*u-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h' : |1-2*u| ≤ 1 := by rwa [abs_sub_comm]
  fin_cases i <;> simp [side,Prod.norm_def,Real.norm_eq_abs,max_eq_left h,max_eq_right h,
    max_eq_left h',max_eq_right h']

private theorem square_cases (p : Plane) (hp : ‖p‖ = 1) :
    ∃ (i : Fin 4) (u : ℝ), u ∈ Ico (0:ℝ) 1 ∧ p = side i u := by
  obtain ⟨x,y⟩ := p
  change max |x| |y| = 1 at hp
  have hx := abs_le.mp ((le_max_left ..).trans_eq hp)
  have hy := abs_le.mp ((le_max_right ..).trans_eq hp)
  have hedge : x = -1 ∨ x = 1 ∨ y = -1 ∨ y = 1 := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h] at hp
      rcases le_total 0 y with h' | h' <;> [rw [abs_of_nonneg h'] at hp; rw [abs_of_nonpos h'] at hp] <;> grind
    · rw [max_eq_left h] at hp
      rcases le_total 0 x with h' | h' <;> [rw [abs_of_nonneg h'] at hp; rw [abs_of_nonpos h'] at hp] <;> grind
  by_cases h₀ : x = -1 ∧ -1 < y
  · refine ⟨0,(1-y)/2,⟨by linarith [hy.2],by linarith [h₀.2]⟩,?_⟩
    exact Prod.ext h₀.1 (by change y = _; dsimp [side]; ring)
  by_cases h₁ : y = -1 ∧ x < 1
  · refine ⟨1,(x+1)/2,⟨by linarith [hx.1],by linarith [h₁.2]⟩,?_⟩
    exact Prod.ext (by dsimp [side]; ring) h₁.1
  by_cases h₂ : x = 1 ∧ y < 1
  · refine ⟨2,(y+1)/2,⟨by linarith [hy.1],by linarith [h₂.2]⟩,?_⟩
    exact Prod.ext h₂.1 (by dsimp [side]; ring)
  have h₃ : y = 1 ∧ -1 < x := by grind
  refine ⟨3,(1-x)/2,⟨by linarith [hx.2],by linarith [h₃.2]⟩,?_⟩
  exact Prod.ext (by dsimp [side]; ring) h₃.1

theorem rectangle_image (p m : ℕ) (hm : 0 < m) :
    (rectangle p m).image = place p m '' {v : Plane | ‖v‖ = 1} := by
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    simp only [rectangle, rectangle_length, Nat.cast_add, Nat.cast_ofNat] at hs
    obtain ⟨i,u,hu,rfl⟩ := time_cases hm hs
    exact ⟨side i u,norm_side i hu,(at_side p m hm i hu).symm⟩
  · rw [Lib.PolygonPresentations.image_eq_range_curve]
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨i,u,hu,rfl⟩ := square_cases v hv
    exact ⟨sideTime m i u,at_side p m hm i hu⟩

end Submission.Obl.Piccirillo__roundUnusedRectangles
