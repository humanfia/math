-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/Halves.lean.
-- Adapted from o108/x0243, Halves.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.Domain
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.ComponentCount

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Function Set Topology LeanEval.KnotTheory Submission.Lib.RibbonSurface

noncomputable section

def half (d : ℕ) (s : ℝ) : Set (domain d) := {p | 0 ≤ s * p.val.2}

def halves (d : ℕ) : ClosedPair (domain d) where
  A := half d 1
  B := half d (-1)
  closedA := isClosed_le continuous_const (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  closedB := isClosed_le continuous_const (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  cover := eq_univ_of_forall fun p => by
    change 0 ≤ 1*p.val.2 ∨ 0 ≤ (-1)*p.val.2
    rcases le_total 0 p.val.2 with h | h
    · left; linarith
    · right; linarith

theorem mem_halves_overlap {d : ℕ} {p : domain d} : p ∈ (halves d).overlap ↔ p.val.2 = 0 := by
  change 0 ≤ 1*p.val.2 ∧ 0 ≤ (-1)*p.val.2 ↔ _
  constructor
  · rintro ⟨a,b⟩; linarith
  · intro h; simp [h]

private abbrev Diameter := Icc (-1 : ℝ) 1

private def topY (x : ℝ) := Real.sqrt (1-x^2)

private theorem topY_sq {x : ℝ} (h : x ∈ Diameter) : topY x ^ 2 = 1-x^2 := by
  apply Real.sq_sqrt
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+x by linarith only [h.1])]

private def projectX {d : ℕ} {s : ℝ} : C(half d s, Diameter) where
  toFun p := ⟨p.val.val.1, by
    have h : p.val.val.1^2 + p.val.val.2^2 ≤ 1 := p.val.property.1
    constructor <;> nlinarith only [h,sq_nonneg p.val.val.2]⟩
  continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

private def arc (d : ℕ) (s : ℝ) (hs : s^2=1) : C(Diameter, half d s) where
  toFun x := ⟨⟨(x.val,s*topY x.val), circle_in_domain d (by
    change x.val^2+(s*topY x.val)^2=1
    rw [mul_pow,hs,one_mul,topY_sq x.property]; ring)⟩,by
      change 0 ≤ s*(s*topY x.val)
      rw [← mul_assoc,← sq, hs, one_mul]
      exact Real.sqrt_nonneg _⟩
  continuous_toFun := by dsimp [topY]; fun_prop

/-- On either side of the horizontal diameter, push each point vertically
onto the outer semicircle. The vertical paths avoid the deleted hole disks. -/
theorem half_contractible (d : ℕ) (s : ℝ) (hs : s^2=1) : ContractibleSpace (half d s) := by
  let π := projectX (d := d) (s := s)
  let f := arc d s hs
  let height (p : unitInterval × half d s) :=
    (1-(p.1 : ℝ)) * (s*p.2.val.val.2) + (p.1 : ℝ) * topY p.2.val.val.1
  have mem (p : unitInterval × half d s) :
      (p.2.val.val.1, s*height p) ∈ domain d ∧ 0 ≤ s*(s*height p) := by
    let x := p.2.val.val.1
    let y := p.2.val.val.2
    let b := topY x
    have disk : x^2+y^2≤1 := p.2.val.property.1
    have y₀ : 0 ≤ s*y := p.2.property
    have b₀ : 0 ≤ b := Real.sqrt_nonneg _
    have bs : b^2 = 1-x^2 := topY_sq (π p.2).property
    have ys : (s*y)^2 = y^2 := by rw [mul_pow,hs,one_mul]
    have le : s*y ≤ b := (sq_le_sq₀ y₀ b₀).mp (by linarith)
    have a := sub_nonneg.mpr p.1.property.2
    have ht := p.1.property.1
    have lo : s*y ≤ height p := by
      change _ ≤ (1-_)*(s*y)+_*b
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr le)]
    have hi : height p ≤ b := by
      change (1-_)*(s*y)+_*b ≤ _
      nlinarith only [mul_nonneg a (sub_nonneg.mpr le)]
    have hsquare : (s*height p)^2 = (height p)^2 := by rw [mul_pow,hs,one_mul]
    constructor
    · apply vertical_mem p.2.val.property
      · rw [hsquare, ← ys]
        exact (sq_le_sq₀ y₀ (y₀.trans lo)).mpr lo
      · rw [hsquare]
        linarith only [(sq_le_sq₀ (y₀.trans lo) b₀).mpr hi,bs]
    · rw [← mul_assoc, ← sq,hs,one_mul]
      exact y₀.trans lo
  let H : (ContinuousMap.id (half d s)).Homotopy (f.comp π) := {
    toFun := fun p => ⟨⟨(p.2.val.val.1,s*height p),(mem p).1⟩,(mem p).2⟩
    continuous_toFun := by dsimp [height,topY]; fun_prop
    map_zero_left := by
      intro p
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      change s*((1-(0:ℝ))*(s*p.val.val.2)+0*_) = p.val.val.2
      simp only [sub_zero,one_mul,zero_mul,add_zero,← mul_assoc,← sq, hs]
    map_one_left := by
      intro p
      apply Subtype.ext; apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      change s*((1-(1:ℝ))*_+1*_) = _
      simp [f,π,arc,projectX] }
  let _ : ContractibleSpace Diameter := (convex_Icc ..).contractibleSpace ⟨0,by norm_num [Diameter]⟩
  obtain ⟨x,h⟩ := ((id_nullhomotopic Diameter).comp_right f).comp_left π
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x, (show (ContinuousMap.id _).Homotopic (f.comp π)
    from ⟨H⟩).trans h⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
