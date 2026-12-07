-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/StarRegularity.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/StarRegularity.lean.
-- From this LOT tree, o011/x0019, StarRegularity.lean at e0207a2 (x0085).
import Submission.Lib.RelativeGraphBraiding.GenericShadow

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Function Set AffineSubspace
open Submission.Lib.KnotTrace (Plane)
open Submission.Lib.RelativeGraphBraiding.GenericShadow
noncomputable section

/-- Integer homogeneous coordinates of the axis, center, two incoming tips
and two outgoing tips in the page-preserving projective saddle chart. -/
def marks : Fin 6 → ℤ × ℤ × ℤ :=
  ![(0,0,1),(2,0,1),(7,-1,3),(9,-1,5),(56,4,27),(88,4,45)]

private def cross (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

private def det (a b c : ℤ × ℤ × ℤ) : ℤ :=
  (cross a b).1*c.1+(cross a b).2.1*c.2.1+(cross a b).2.2*c.2.2

private def affine (a : ℤ × ℤ × ℤ) : Plane := ((a.1:ℝ)/a.2.2,(a.2.1:ℝ)/a.2.2)

def vertex (i : Fin 6) : Plane := affine (marks i)

private def eval (L : ℤ × ℤ × ℤ) (p : Plane) : ℝ :=
  L.1*p.1+L.2.1*p.2+L.2.2

private theorem eval_vertex (a b c : ℤ × ℤ × ℤ) (hc : c.2.2 ≠ 0) :
    eval (cross a b) (affine c) = (det a b c : ℝ)/c.2.2 := by
  unfold eval affine det
  push_cast
  field_simp [show (c.2.2:ℝ) ≠ 0 by exact_mod_cast hc]

private theorem on_line {a b : ℤ × ℤ × ℤ} (ha : a.2.2 ≠ 0) (hb : b.2.2 ≠ 0)
    {p : Plane} (hp : p ∈ line[ℝ,affine a,affine b]) : eval (cross a b) p = 0 := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  have left : det a b a = 0 := by unfold det cross; ring
  have right : det a b b = 0 := by unfold det cross; ring
  have v₀ := eval_vertex a b a ha
  have v₁ := eval_vertex a b b hb
  simp only [left,right,Int.cast_zero,zero_div] at v₀ v₁
  unfold eval at *
  rw [AffineMap.lineMap_apply_module]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (1-t)*v₀+t*v₁

private theorem det_at_common {L M N : ℤ × ℤ × ℤ} {p : Plane}
    (hL : eval L p = 0) (hM : eval M p = 0) (hN : eval N p = 0) : det L M N = 0 := by
  suffices h : (det L M N : ℝ) = 0 by exact_mod_cast h
  unfold eval at *
  unfold det cross
  push_cast
  linear_combination (M.1*N.2.1-M.2.1*N.1:ℝ)*hL +
    (N.1*L.2.1-N.2.1*L.1:ℝ)*hM + (L.1*M.2.1-L.2.1*M.1:ℝ)*hN

private theorem weight_ne : ∀ i : Fin 6, (marks i).2.2 ≠ 0 := by decide

theorem vertex_values : vertex =
    ![(0,0),(2,0),(7/3,-1/3),(9/5,-1/5),(56/27,4/27),(88/45,4/45)] := by
  funext i; fin_cases i <;> norm_num [vertex,affine,marks,Matrix.cons_val]

private theorem distinct_x : ∀ i j : Fin 6,
    (marks i).1*(marks j).2.2 = (marks j).1*(marks i).2.2 → i = j := by decide

theorem vertex_injective : Injective vertex := by
  intro i j h
  have eq := congrArg Prod.fst h
  change (marks i).1 / ((marks i).2.2 : ℝ) = (marks j).1 / ((marks j).2.2 : ℝ) at eq
  have crossEq := (div_eq_div_iff (by exact_mod_cast weight_ne i) (by exact_mod_cast weight_ne j)).mp eq
  exact distinct_x i j (by exact_mod_cast crossEq)

private theorem triples : ∀ i j : Fin 6, i ≠ j → ∀ k : Fin 6, k ≠ i → k ≠ j →
    det (marks i) (marks j) (marks k) ≠ 0 := by decide

set_option maxHeartbeats 2400000 in
private theorem matchings :
    ∀ a b : Fin 6, a ≠ b → ∀ c d : Fin 6, c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    ∀ e f : Fin 6, e ≠ f → e ≠ a → e ≠ b → e ≠ c → e ≠ d →
      f ≠ a → f ≠ b → f ≠ c → f ≠ d →
      det (cross (marks a) (marks b)) (cross (marks c) (marks d)) (cross (marks e) (marks f)) ≠ 0 := by
  decide +kernel

private theorem endpoints {p : Plane} (hp : p ∉ range vertex) {L : Flat}
    (hL : L ∈ secants (range vertex)) (h : p ∈ L) :
    ∃ i j : Fin 6, i ≠ j ∧ line[ℝ,vertex i,vertex j] = L := by
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := mem_secants.mp hL
  refine ⟨i,j,?_,rfl⟩
  rintro rfl
  have eq : p = vertex i := by simpa [affineSpan_singleton] using h
  exact hp ⟨i,eq.symm⟩

/-- The protected tips satisfy both genericity conditions of relative graph
braiding, even with the origin included among the projected marks. -/
theorem regular_marks : Regular (range vertex) := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne _ ⟨k,rfl⟩ h
    by_cases e : k = i
    · exact Or.inl (congrArg vertex e)
    by_cases f : k = j
    · exact Or.inr (congrArg vertex f)
    have z := on_line (weight_ne i) (weight_ne j) h
    rw [show vertex k = affine (marks k) from rfl,eval_vertex _ _ _ (weight_ne k)] at z
    have zero := (div_eq_zero_iff.mp z).resolve_right (by exact_mod_cast weight_ne k)
    exact (triples i j (fun eq => ne (congrArg vertex eq)) k e f (by exact_mod_cast zero)).elim
  · intro p hp L hL M hM N hN pL pM pN
    by_cases lm : L = M
    · exact Or.inl lm
    by_cases mn : M = N
    · exact Or.inr (Or.inl mn)
    by_cases ln : L = N
    · exact Or.inr (Or.inr ln)
    obtain ⟨a,b,ab,eL⟩ := endpoints hp hL pL
    obtain ⟨c,d,cd,eM⟩ := endpoints hp hM pM
    obtain ⟨e,f,ef,eN⟩ := endpoints hp hN pN
    have different {A B : Flat} (ha : A ∈ secants (range vertex)) (hb : B ∈ secants (range vertex))
        (ne : A ≠ B) (pa : p ∈ A) (pb : p ∈ B) {i j : Fin 6}
        (ea : vertex i ∈ A) (eb : vertex j ∈ B) : j ≠ i := by
      rintro rfl
      have eq := secants_inter_single ha hb ne (show p ∈ (A : Set Plane) ∩ B from ⟨pa,pb⟩)
        (show vertex j ∈ (A : Set Plane) ∩ B from ⟨ea,eb⟩)
      exact hp ⟨j,eq.symm⟩
    have al : vertex a ∈ L := eL ▸ left_mem_affineSpan_pair ..
    have bl : vertex b ∈ L := eL ▸ right_mem_affineSpan_pair ..
    have cm : vertex c ∈ M := eM ▸ left_mem_affineSpan_pair ..
    have dm : vertex d ∈ M := eM ▸ right_mem_affineSpan_pair ..
    have en : vertex e ∈ N := eN ▸ left_mem_affineSpan_pair ..
    have fn : vertex f ∈ N := eN ▸ right_mem_affineSpan_pair ..
    apply False.elim
    apply matchings a b ab c d cd
      (different hL hM lm pL pM al cm) (different hL hM lm pL pM bl cm)
      (different hL hM lm pL pM al dm) (different hL hM lm pL pM bl dm)
      e f ef (different hL hN ln pL pN al en) (different hL hN ln pL pN bl en)
      (different hM hN mn pM pN cm en) (different hM hN mn pM pN dm en)
      (different hL hN ln pL pN al fn) (different hL hN ln pL pN bl fn)
      (different hM hN mn pM pN cm fn) (different hM hN mn pM pN dm fn)
    exact det_at_common (on_line (weight_ne a) (weight_ne b) (eL.symm ▸ pL))
      (on_line (weight_ne c) (weight_ne d) (eM.symm ▸ pM))
      (on_line (weight_ne e) (weight_ne f) (eN.symm ▸ pN))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
