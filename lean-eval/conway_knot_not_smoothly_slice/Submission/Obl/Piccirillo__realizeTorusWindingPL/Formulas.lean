import Submission.Obl.Piccirillo__realizeTorusWindingPL.Twist
import Submission.Lib.PolyhedralPairs

/-! In one longitudinal period, use the radius and the perimeter parameter
multiplied by the radius. Both are linear in the coordinates of each
transverse sector. In these coordinates the twist adds k min(s,r). -/

noncomputable section
namespace Submission.Obl.Piccirillo__realizeTorusWindingPL

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolygonProductTube Submission.Lib.PolyhedralTorus
open Submission.Lib.SolidTorusSlopes
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel

def unwrapped (s : ℝ) (v : Plane) : R3 := xyz (4*s) (v.1/width) (v.2/width)

/-- The second coordinate prior to the quarter turn, at unwrapped angle t. -/
def along (i : Fin 4) (r t : ℝ) : ℝ := (1+2*(i:ℝ))*r - 8*(r*t)

theorem polar_sector {t : ℝ} (i : Fin 4) (ht : 4*t-i ∈ Icc (0 : ℝ) 1) (r : unitInterval) :
    (polarPoint r (t:Angle)).val = side i (r:ℝ) (along i r t) := by
  change (r:ℝ) • (perimeter (t:Angle)).val = _
  rw [perimeter_quarter i ht]
  fin_cases i <;> apply Prod.ext <;> simp [side,along] <;> ring

private abbrev Form := R3 →ᵃ[ℝ] ℝ

private def coord (i : Fin 3) : Form := (EuclideanSpace.proj i).toLinearMap.toAffineMap

private def assemble (f g h : Form) : R3 →ᵃ[ℝ] R3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toAffineMap.comp (AffineMap.pi ![f,g,h])

private theorem assemble_apply (f g h : Form) (x : R3) : assemble f g h x = xyz (f x) (g x) (h x) := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

private def evaluate (F : Form × Form) (x : R3) : Plane := (F.1 x,F.2 x)

private theorem evaluate_side (i : Fin 4) (f g : Form) (x : R3) :
    evaluate (side i f g) x = side i (f x) (g x) := by
  fin_cases i <;> rfl

private theorem undo_side (i : Fin 4) (r y : ℝ) :
    side (-i) (side i r y).1 (side i r y).2 = (r,y) := by
  fin_cases i <;> norm_num [side, Fin.neg_def]

private def readSide (i : Fin 4) : Form × Form :=
  side (-i) (width • coord 1) (width • coord 2)

private theorem readSide_apply {s r t : ℝ} {v : Plane} {i : Fin 4}
    (hi : v = side i r (along i r t)) :
    evaluate (readSide i) (unwrapped s v) = (r,along i r t) := by
  rw [readSide,evaluate_side]
  change side (-i) (width*(v.1/width)) (width*(v.2/width)) = _
  have cancel (u : ℝ) : width*(u/width) = u := by dsimp [width]; ring
  rw [cancel,cancel,hi,undo_side]

private def weightedAngle (i : Fin 4) : Form :=
  (1/8:ℝ) • ((1+2*(i:ℝ)) • (readSide i).1 - (readSide i).2)

private theorem weightedAngle_apply {s r t : ℝ} {v : Plane} {i : Fin 4}
    (hi : v = side i r (along i r t)) :
    weightedAngle i (unwrapped s v) = r*t := by
  let x := unwrapped s v
  have H := readSide_apply (s := s) hi
  have hR : (readSide i).1 x = r := congrArg Prod.fst H
  have hY : (readSide i).2 x = along i r t := congrArg Prod.snd H
  change 1/8 * ((1+2*(i:ℝ)) * (readSide i).1 x - (readSide i).2 x) = _
  rw [hR,hY]; unfold along; ring

private def offset (i : Fin 4) (early : Bool) : Form :=
  if early then (1/4:ℝ) • coord 0 else (readSide i).1

private def outputSide (D K : ℝ) (n : ℤ) (i j : Fin 4) (early : Bool) : Form × Form :=
  let R := (readSide i).1
  let M := K • offset i early + D • weightedAngle i - (n:ℝ) • R
  side j R ((1+2*(j:ℝ)) • R - (8:ℝ) • M)

private theorem outputSide_apply {D K s r t t' : ℝ} {n : ℤ} {i j : Fin 4} {early : Bool}
    {v : Plane} (hi : v = side i r (along i r t))
    (hmin : (if early then s else r) = min s r)
    (hshift : r*t' = K*min s r + D*(r*t) - (n:ℝ)*r) :
    evaluate (outputSide D K n i j early) (unwrapped s v) = side j r (along j r t') := by
  let x := unwrapped s v
  have hR : (readSide i).1 x = r := congrArg Prod.fst (readSide_apply hi)
  have hT : weightedAngle i x = r*t := weightedAngle_apply hi
  have hOff : offset i early x = min s r := by
    rw [← hmin]
    cases early
    · exact hR
    · change 1/4 * (4*s) = s
      ring
  rw [outputSide,evaluate_side]
  change side j ((readSide i).1 x) ((1+2*(j:ℝ)) * (readSide i).1 x -
    8 * (K*offset i early x+D*weightedAngle i x-(n:ℝ)*(readSide i).1 x)) = _
  rw [hR,hOff,hT,← hshift]; rfl

private def stepForm (E D K : ℝ) (l n : ℤ) (i j : Fin 4) (early : Bool) : R3 →ᵃ[ℝ] R3 :=
  let out := outputSide D K n i j early
  assemble (E • coord 0 - AffineMap.const ℝ R3 (4*(l:ℝ)))
    ((width⁻¹:ℝ) • out.1) ((width⁻¹:ℝ) • out.2)

private theorem stepForm_apply {E D K s s' r t t' : ℝ} {l n : ℤ}
    {i j : Fin 4} {early : Bool} {v v' : Plane}
    (hi : v = side i r (along i r t)) (hj : v' = side j r (along j r t'))
    (hmin : (if early then s else r) = min s r)
    (hl : s' = E*s - l) (hm : r*t' = K*min s r + D*(r*t) - (n:ℝ)*r) :
    stepForm E D K l n i j early (unwrapped s v) = unwrapped s' v' := by
  let F := outputSide D K n i j early
  let x := unwrapped s v
  have H : evaluate F x = v' := (outputSide_apply hi hmin hm).trans hj.symm
  have h₁ : F.1 x = v'.1 := congrArg Prod.fst H
  have h₂ : F.2 x = v'.2 := congrArg Prod.snd H
  rw [stepForm,assemble_apply]
  change xyz (E*(4*s)-4*(l:ℝ)) (width⁻¹ * F.1 x) (width⁻¹ * F.2 x) = _
  rw [h₁,h₂,unwrapped,hl]
  congr 1 <;> ring


private def stripNumbers (b : ℝ) := Finset.Icc ⌊-b⌋ ⌊b⌋

private theorem floor_in_strips {x b : ℝ} (h : |x| ≤ b) : ⌊x⌋ ∈ stripNumbers b :=
  Finset.mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp h).1,Int.floor_mono (abs_le.mp h).2⟩

private theorem scaled_bound (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : |c*s| ≤ |c| := by
  rw [abs_mul,abs_of_nonneg hs.1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 (abs_nonneg c)

private theorem real_unitAngle (u : ℤˣ) (s : ℝ) :
    unitAngle u (s:Angle) = ((((u:ℤ):ℝ)*s : ℝ) : Angle) := by
  change (u:ℤ) • (s:Angle) = _
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul]

private theorem scaled_fraction {s : ℝ} (hs : 0 ≤ s) (r : unitInterval) :
    (r:ℝ) * min (s/r) 1 = min s r := by
  by_cases h : (r:ℝ) = 0
  · simp [h,min_eq_right hs]
  · rw [mul_min_of_nonneg _ _ r.2.1, mul_one, mul_comm (r:ℝ) (s/r), div_mul_cancel₀ _ h]

/-- Each output in the fundamental longitudinal slab is obtained from an
input representative by one of finitely many affine maps in the slab. -/
theorem twist_formulas (e d : ℤˣ) (k : ℤ) :
    ∃ G : Finset (R3 →ᵃ[ℝ] R3), ∀ s ∈ Ico (0:ℝ) 1, ∀ v : Disk,
      ∃ s' ∈ Ico (0:ℝ) 1, ∃ w : Disk, twist e d k ((s:Angle),v) = ((s':Angle),w) ∧
        ∃ g ∈ G, g (unwrapped s v.val) = unwrapped s' w.val := by
  classical
  let E : ℝ := (e:ℤ)
  let D : ℝ := (d:ℤ)
  let K : ℝ := k
  let L := stripNumbers |E|
  let N := stripNumbers (|K|+|D|)
  let build (p : ↥L × ↥N × Fin 4 × Fin 4 × Bool) :=
    stepForm E D K p.1.val p.2.1.val p.2.2.1 p.2.2.2.1 p.2.2.2.2
  refine ⟨Finset.univ.image build, fun s hs v => ?_⟩
  obtain ⟨r,t,ht,rfl⟩ : ∃ (r : unitInterval) (t : ℝ), t ∈ Ico (0:ℝ) 1 ∧ polarPoint r (t:Angle) = v := by
    obtain ⟨a,ha⟩ := polar_covers v
    obtain ⟨t,ht,rfl⟩ := angle_rep a
    exact ⟨diskRadius v,t,ht,ha⟩
  let b := min (s/(r:ℝ)) 1
  let raw := K*b + D*t
  let s' := Int.fract (E*s)
  let t' := Int.fract raw
  have hs' : s' ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have ht' : t' ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hlong : (s' : Angle) = unitAngle e (s:Angle) := by
    rw [real_unitAngle,AddCircle.coe_fract]
  have hmer : (t' : Angle) = k • phase (s:Angle) r + unitAngle d (t:Angle) := by
    rw [real_unitAngle,phase_rep (Ico_subset_Icc_self hs),← AddCircle.coe_zsmul,zsmul_eq_mul,
      AddCircle.coe_fract]
    rfl
  refine ⟨s',hs',polarPoint r (t':Angle),?_,?_⟩
  · change twistMap e d k _ = _
    rw [twist_polar,hlong,hmer]
  obtain ⟨i,hi⟩ := quarter ht
  obtain ⟨j,hj⟩ := quarter ht'
  have hl : ⌊E*s⌋ ∈ L := floor_in_strips (scaled_bound E (Ico_subset_Icc_self hs))
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨le_min (div_nonneg hs.1 r.2.1) zero_le_one,min_le_right ..⟩
  have hn : ⌊raw⌋ ∈ N := floor_in_strips ((abs_add_le ..).trans
    (add_le_add (scaled_bound K hb) (scaled_bound D (Ico_subset_Icc_self ht))))
  let early := decide (s ≤ (r:ℝ))
  have hmin : (if early then s else (r:ℝ)) = min s r := by
    by_cases h : s ≤ (r:ℝ) <;> simp [early,h,min_def]
  let p : ↥L × ↥N × Fin 4 × Fin 4 × Bool := (⟨⌊E*s⌋,hl⟩,⟨⌊raw⌋,hn⟩,i,j,early)
  refine ⟨build p,Finset.mem_image_of_mem _ (Finset.mem_univ p),?_⟩
  apply stepForm_apply (polar_sector i hi r) (polar_sector j hj r) hmin rfl
  have hrb : (r:ℝ)*b = min s r := scaled_fraction hs.1 r
  change (r:ℝ)*(raw-(⌊raw⌋:ℝ)) = _
  rw [← hrb]
  dsimp only [raw,p]
  ring

def filling (e d : ℤˣ) (k : ℤ) : tube ≃ₜ tube := (model.symm.trans (twist e d k)).trans model

theorem filling_apply (e d : ℤˣ) (k : ℤ) (p : ProductTube) :
    filling e d k (model p) = model (twist e d k p) := by simp [filling]

theorem filling_core (e d : ℤˣ) (k : ℤ) : Submission.Lib.PolyhedralPairs.Carries (filling e d k) core core := by
  intro x
  obtain ⟨p,rfl⟩ := model.surjective x
  rw [filling_apply]
  change depth (modelPoint p) = 0 ↔ depth (modelPoint (twist e d k p)) = 0
  rw [depth_eq,depth_eq,transverse_modelPoint,transverse_modelPoint]
  exact iff_of_eq (congrArg (fun r : unitInterval => (r:ℝ) = 0) (twist_radius e d k p).symm)

theorem filling_affine (e d : ℤˣ) (k : ℤ) : HasAffineFormulas (filling e d k) tube := by
  classical
  obtain ⟨F,hF⟩ := model_formulas
  obtain ⟨G,hG⟩ := twist_formulas e d k
  let combine (p : (R3 ≃ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3) × (R3 ≃ᵃ[ℝ] R3)) :=
    p.2.2.toAffineMap.comp (p.2.1.comp p.1.symm.toAffineMap)
  refine ⟨(F ×ˢ G ×ˢ F).image combine,fun x _ => ?_⟩
  obtain ⟨⟨a,v⟩,rfl⟩ := model.surjective x
  obtain ⟨s,hs,rfl⟩ := angle_rep a
  obtain ⟨s',hs',w,hw,g,hg,hgx⟩ := hG s hs v
  obtain ⟨u,hu,hux⟩ := hF s hs v
  obtain ⟨u',hu',hux'⟩ := hF s' hs' w
  refine ⟨combine (u,g,u'),Finset.mem_image_of_mem _ (Finset.mem_product.mpr
    ⟨hu,Finset.mem_product.mpr ⟨hg,hu'⟩⟩),?_⟩
  rw [filling_apply,hw,← hux,← hux']
  change u' (unwrapped s' w.val) = u' (g (u.symm (u (unwrapped s v.val))))
  rw [u.symm_apply_apply,hgx]

end Submission.Obl.Piccirillo__realizeTorusWindingPL
