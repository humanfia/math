-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskJointSound.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWeights

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskJointSound.lean. -/

/-! Soundness of the colored crossing-entry check. The extracted coefficient
is expressed as the ordinary output character matrix, a joint colored block,
and the inverse input character matrix. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
namespace DiskValue

noncomputable def Coefficients.value (z : Coefficients) : ℂ :=
  z.unit + z.white * (2*scale false) + z.black * (2*scale true) +
    z.both * (2*scale false) * (2*scale true)

theorem Coefficients.add_value (a b : Coefficients) : (a.add b).value = a.value + b.value := by
  simp only [value,add,Int.cast_add]
  ring

theorem Coefficients.total_value (xs : List Coefficients) :
    (total xs).value = (xs.map value).sum := by
  induction xs with
  | nil => simp [total,value]
  | cons x xs ih => rw [total,List.foldr_cons,add_value,← total,ih,List.map_cons,List.sum_cons]

private theorem bounded_reduce (w : Weight) : w.reduce.white < 2 ∧ w.reduce.black < 2 := by
  unfold Weight.reduce
  split <;> simp [Weight.zero]
  omega

theorem Weight.coefficients_value (w : Weight) : w.coefficients.value = w.value := by
  have hb := bounded_reduce w
  rw [← w.reduce_value]
  have ha : w.reduce.white = 0 ∨ w.reduce.white = 1 := by omega
  have hc : w.reduce.black = 0 ∨ w.reduce.black = 1 := by omega
  rcases ha with h|h <;> rcases hc with k|k <;> simp [coefficients,Coefficients.value,value,h,k]

theorem Weight.scaleBy_value (w : Weight) (z : ℤ) : (w.scaleBy z).value = z*w.value := by
  simp [scaleBy,value,mul_assoc]

theorem tensorFactor_value (dual c x : Bool) : (tensorFactor dual c x).value =
    2 * (if dual then dualCoeff c x else eigenCoeff c x) := by
  have hf := scale_sq false
  have ht := scale_sq true
  norm_num at hf ht
  cases dual <;> cases c <;> cases x <;> simp [tensorFactor,Weight.value,eigenCoeff,dualCoeff]
  all_goals
    field_simp [scale_ne_zero]
    ring_nf
    norm_num [hf,ht]

private theorem fold_value (xs : List Weight) :
    (xs.foldr Weight.mul Weight.unit).value = (xs.map Weight.value).prod := by
  induction xs with
  | nil => exact Weight.value_unit
  | cons x xs ih => rw [List.foldr_cons,Weight.value_mul,ih,List.map_cons,List.prod_cons]

def labels (n w : ℕ) : Color n := fun i => w.testBit i.val

theorem range_map {R : Type*} (n : ℕ) (f : ℕ → R) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

theorem tensorWeight_value (d : Bool) (n c x : ℕ) : (tensorWeight d n c x).value =
    (2:ℂ)^n * (if d then dualTensorCoeff (labels n c) (labels n x)
      else tensorCoeff (labels n c) (labels n x)) := by
  rw [tensorWeight,fold_value,List.map_map]
  simp only [Function.comp_apply,range_map,List.prod_ofFn,tensorFactor_value]
  cases d <;> simp [tensorCoeff,dualTensorCoeff,labels,Finset.prod_mul_distrib]

end DiskValue
namespace Joint
open DiskValue

noncomputable def block (l : Layout) (a b r s f : ℕ) (A B : Side)
    (φ : Color l.outerPorts.length) (u v : ℕ) : ℂ :=
  let col := A.color φ u
  if (List.range l.size).all (fun i => col i == B.color φ v i) then
    value (n := l.oldSize) (fun i => col i.val) a b f *
      value (n := l.size-l.oldSize) (fun i => col (l.oldSize+i.val)) r s 0
  else 0

noncomputable def fourierTerm (l : Layout) (a b r s f x y : ℕ) (A B : Side)
    (φ : Color l.outerPorts.length) (u v : ℕ) : ℂ :=
  tensorCoeff (labels B.count v) (labels B.count y) * block l a b r s f A B φ u v *
    dualTensorCoeff (labels A.count u) (labels A.count x)

theorem summand_value (l : Layout) (a b r s f x y : ℕ) (A B : Side)
    (φ : Color l.outerPorts.length) (u v : ℕ) :
    (summand l a b r s f x y A B φ u v).value =
      (2:ℂ)^(A.count+B.count) * fourierTerm l a b r s f x y A B φ u v := by
  unfold summand fourierTerm block
  dsimp only
  by_cases h : (List.range l.size).all (fun i => A.color φ u i == B.color φ v i) = true <;>
    simp [h,Weight.value_mul,tensorWeight_value,value,Weight.value_zero,pow_add]
  ring

noncomputable def output (A B : Side) {n : ℕ} (φ : Color n) (x : ℕ)
    (terms : List (ℕ × ℕ × ℤ)) : ℂ :=
  let row := terms.filterMap (fun (i,d,z) => if i = x then some (d,z) else none)
  (row.map (fun p => (p.2 : ℂ) * value φ A.matching B.matching p.1)).sum

theorem output_value (A B : Side) {n : ℕ} (φ : Color n) (x : ℕ) (terms : List (ℕ × ℕ × ℤ)) :
    (outputWeight φ A B x terms).value = (2:ℂ)^(A.count+B.count) * output A B φ x terms := by
  simp [outputWeight_eq,Weight.scaleBy_value,Signature.combine_value,signature_at,output,value]

/-- The mixed-basis entry is the discrete Fourier conversion of the
same joint coloring read on both sides of the crossing extension. -/
theorem colorCheck_sound (l : Layout) (a b r s f x y : ℕ) (A B : Side)
    (terms : List (ℕ × ℕ × ℤ)) (φ : Color l.outerPorts.length)
    (ok : colorCheck l a b r s f x y A B terms φ = true) :
    output A B φ x terms = ∑ u : Fin (2^A.count), ∑ v : Fin (2^B.count),
      fourierTerm l a b r s f x y A B φ u.val v.val := by
  have eq := congrArg Coefficients.value (of_decide_eq_true ok)
  simp only [Weight.coefficients_value,output_value,Coefficients.total_value,List.flatMap_def] at eq
  apply mul_left_cancel₀ (pow_ne_zero (A.count+B.count) (by norm_num : (2:ℂ) ≠ 0))
  rw [eq]
  simp [Function.comp_def,Weight.coefficients_value,summand_value,range_map,List.sum_ofFn,
    Finset.mul_sum]

theorem liftCheck_sound (l : Layout) (a b r s f y : ℕ) (A B : Side)
    (terms : List (ℕ × ℕ × ℤ)) (ok : liftCheck l a b r s f y A B terms = true)
    (φ : Color l.outerPorts.length) (ha : fits A.matching φ = true) (hb : fits B.matching φ = true)
    (x : ℕ) (hx : x < 2^A.count) :
    output A B φ x terms = ∑ u : Fin (2^A.count), ∑ v : Fin (2^B.count),
      fourierTerm l a b r s f x y A B φ u.val v.val := by
  obtain ⟨cv,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨z,hz,rfl⟩ := Cover.complete cv φ ha hb
  exact colorCheck_sound _ _ _ _ _ _ _ _ _ _ _ _
    (List.all_eq_true.mp (List.all_eq_true.mp all x (List.mem_range.mpr hx)) z (List.mem_range.mpr hz))

end Joint
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
