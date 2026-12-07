import Submission.Lib.KirbyRealization.RationalEdges

namespace Submission.Lib.KirbyIsotopy

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands

noncomputable section

/-- If a real edge meets a rational polytope away from a finite set of rational points,
the edge meets the polytope over the rationals away from the same points. -/
theorem rational_intersection {a b : Point} {A : Set Point} {S : Finset Point} {x : R3}
    (he : x ∈ segment ℝ (realPoint a) (realPoint b)) (hA : x ∈ convexHull ℝ (realPoint '' A))
    (hS : ∀ z ∈ S, x ≠ realPoint z) :
    ∃ y ∈ segment ℚ a b, y ∈ convexHull ℚ A ∧ ∀ z ∈ S, y ≠ z := by
  classical
  obtain ⟨u,v,hu,hv,huv,hedge⟩ := he
  obtain ⟨ι,_,w,p,hpos,hsum,hp,hpoly⟩ := mem_convexHull_iff_exists_fintype.mp hA
  choose q hq heq using hp
  let Z := S.biUnion fun a => Finset.univ.image fun i => ((a i : ℚ) : ℝ)
  let X := Finset.univ.image fun i => x i
  let U := insert 0 (insert u (insert v (Finset.univ.image w ∪ X ∪ Z)))
  have hmem₀ : 0 ∈ U := Finset.mem_insert_self ..
  obtain ⟨f,hf,hm⟩ := Lib.KirbyRealization.rationalFunctional_on U
  have hn {r : ℝ} (hr : r ∈ U) (hr0 : 0 ≤ r) : 0 ≤ f r := by
    simpa only [map_zero] using hm.monotoneOn hmem₀ hr hr0
  have hmul (t : ℝ) (c : ℚ) : f (t * c) = f t * c := by
    simpa only [Rat.smul_def, smul_eq_mul, mul_comm, Rat.cast_id] using f.map_smul c t
  have hrat (c : ℚ) : f (c : ℝ) = c := by simpa only [one_mul,hf] using hmul 1 c
  let y : Point := fun k => f (x k)
  refine ⟨y, ⟨f u, f v, hn (by simp [U]) hu, hn (by simp [U]) hv, by rw [← map_add,huv,hf], ?_⟩,
    ?_, ?_⟩
  · ext k
    have eq := congrArg (EuclideanSpace.proj k) hedge
    simp only [map_add,map_smul,smul_eq_mul] at eq
    change u * (a k : ℝ) + v * (b k : ℝ) = x k at eq
    change f u * a k + f v * b k = f (x k)
    rw [← eq, map_add, hmul, hmul]
  · refine mem_convexHull_of_exists_fintype (fun i => f (w i)) q ?_ ?_ hq ?_
    · intro i
      exact hn (by simp [U]) (hpos i)
    · rw [← map_sum,hsum,hf]
    · ext k
      have eq := congrArg (EuclideanSpace.proj k) hpoly
      simp only [map_sum,map_smul,← heq,smul_eq_mul] at eq
      change ∑ i, w i * (q i k : ℝ) = x k at eq
      change (∑ i, f (w i) • q i) k = f (x k)
      simp [← eq, Finset.sum_apply, hmul]
  · intro z hz ey
    apply hS z hz
    ext k
    apply hm.injOn
    · have hx : x k ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ k)
      simpa only [Finset.mem_coe] using (show x k ∈ U by simp [U,hx])
    · change ((z k : ℚ) : ℝ) ∈ U
      have hZ : ((z k : ℚ) : ℝ) ∈ Z :=
        Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      simp [U, hZ]
    · change y k = f ((z k : ℚ) : ℝ)
      rw [hrat,ey]

/-- Two rational component directions of an affinely independent triangle have
a nonvanishing two-coordinate minor. -/
private theorem exists_minor {a b c : Point} (h : AffineIndependent ℚ ![a,b,c]) :
    ∃ i j, (b i - a i)*(c j - a j) - (c i-a i)*(b j-a j) ≠ 0 := by
  have hab : a ≠ b := by
    intro he
    exact (by decide : (0 : Fin 3) ≠ 1) (h.injective (show ![a,b,c] (0:Fin 3) = ![a,b,c] 1 from he))
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ a i := by
    by_contra! h
    exact hab.symm (funext h)
  by_contra! hall
  let k := (c i - a i)/(b i-a i)
  have eq : (k-1) • a + (-k) • b + (1 : ℚ) • c = 0 := by
    ext j
    change (k-1)*a j + -k*b j + 1*c j = 0
    dsimp [k]
    field_simp [sub_ne_zero.mpr hi]
    linarith only [hall i j]
  have hlin := affineIndependent_iff.mp h Finset.univ ![k-1, -k, 1]
    (by simp [Fin.sum_univ_three]; ring) (by rw [Fin.sum_univ_three]; exact eq)
    (2 : Fin 3) (Finset.mem_univ _)
  norm_num at hlin

/-- Extract real continuous linear coordinates from the rational independence test. -/
theorem triangle_coordinates {a b c : Point} (h : AffineIndependent ℚ ![a,b,c]) :
    ∃ K H : R3 →L[ℝ] ℝ, K (realPoint b-realPoint a) = 1 ∧
      H (realPoint b-realPoint a) = 0 ∧ H (realPoint c-realPoint a) = 1 := by
  obtain ⟨i,j,hd⟩ := exists_minor h
  let v := realPoint b - realPoint a
  let w := realPoint c - realPoint a
  let D := v i * w j - w i * v j
  have hn : D ≠ 0 := by
    change ((b i : ℝ) - a i)*((c j : ℝ) - a j) - ((c i : ℝ)-a i)*((b j : ℝ)-a j) ≠ 0
    exact_mod_cast hd
  let B : R3 →L[ℝ] ℝ := (w j) • EuclideanSpace.proj i - (w i) • EuclideanSpace.proj j
  let C : R3 →L[ℝ] ℝ := (v i) • EuclideanSpace.proj j - (v j) • EuclideanSpace.proj i
  refine ⟨D⁻¹ • B, D⁻¹ • C, ?_, ?_, ?_⟩
  · change D⁻¹ * (w j * v i - w i * v j) = 1
    rw [mul_comm (w j), inv_mul_cancel₀ hn]
  · change D⁻¹ * (v i * v j - v j * v i) = 0
    ring
  · change D⁻¹ * (v i * w j - v j * w i) = 1
    rw [mul_comm (v j), inv_mul_cancel₀ hn]

end
end Submission.Lib.KirbyIsotopy
