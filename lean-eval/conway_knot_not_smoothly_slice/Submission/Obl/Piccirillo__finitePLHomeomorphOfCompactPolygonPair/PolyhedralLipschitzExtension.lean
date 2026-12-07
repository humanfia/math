import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolytopeProjection
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FormulaAlgebra

open LeanEval.KnotTheory Set Function
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Extend scalar piecewise affine data on a finite union of polytopes. The
Lipschitz constant is independent of the shapes and number of polytopes. -/
theorem extend_polyhedral_scalar {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Finset R3)
    (hV : ∀ i, (V i).Nonempty) {S : Set R3} (hS : S = ⋃ i, convexHull ℝ (V i : Set R3))
    (f : R3 → ℝ) {k : ℝ≥0} (hk : LipschitzOnWith k f S) (hf : AffineFormulasOn f S) :
    ∃ g : R3 → ℝ, LipschitzWith (7*k) g ∧ EqOn g f S ∧ AffineFormulasOn g univ := by
  classical
  obtain ⟨N,n0,norm_le,lipN,formN⟩ := exists_polyhedral_norm
  choose p F lipP inP fixP selP using fun i => polytope_projection (V i) (hV i)
  have inS (i : ι) (x : R3) : p i x ∈ S := hS ▸ mem_iUnion.mpr ⟨i,inP i x⟩
  let b (i : ι) (x : R3) := N (x-p i x)
  let u (i : ι) (x : R3) := f (p i x) + (k:ℝ) * b i x
  have lipB (i : ι) : LipschitzWith 6 (b i) := by
    convert lipN.comp ((LipschitzWith.id (α := R3)).sub (lipP i)) using 1 <;> first | rfl | norm_num
  have lipU (i : ι) : LipschitzWith (7*k) (u i) := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    have h := hk.dist_le_mul _ (inS i x) _ (inS i y)
    have h' := (lipP i).dist_le_mul x y
    simp only [NNReal.coe_one,one_mul] at h'
    have hab := (lipB i).dist_le_mul x y
    simp only [Real.dist_eq] at h hab
    dsimp [u]
    push_cast at hab ⊢
    have ha := (le_abs_self _).trans h
    have hb := (le_abs_self _).trans hab
    have ha' := ha.trans (mul_le_mul_of_nonneg_left h' k.2)
    calc
      f (p i x) + (k:ℝ)*b i x ≤ (f (p i y) + (k:ℝ)*dist x y) + (k:ℝ)*(b i y+6*dist x y) :=
        add_le_add (by linarith only [ha']) (mul_le_mul_of_nonneg_left (by linarith only [hb]) k.2)
      _ = _ := by ring
  have forms (i : ι) : AffineFormulasOn (u i) univ := by
    have P : AffineFormulasOn (p i) univ := ⟨F i,fun x _ => selP i x⟩
    have B : AffineFormulasOn (b i) univ := formN.comp
      ((AffineFormulasOn.single (AffineMap.id ℝ R3) univ).sub P) (mapsTo_univ _ _)
    exact (hf.comp P (fun x _ => inS i x)).add (B.smul (k:ℝ))
  let g (x : R3) := Finset.univ.inf' Finset.univ_nonempty (fun i => u i x)
  refine ⟨g,?_,?_,?_⟩
  · apply LipschitzWith.of_le_add_mul
    intro x y
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) (fun i => u i y)
    have hx : g x ≤ u i x := Finset.inf'_le _ (Finset.mem_univ i)
    have hh := (lipU i).dist_le_mul x y
    change g x ≤ (Finset.univ.inf' _ (fun i => u i y)) + _
    rw [hi]
    linarith [((le_abs_self _).trans (show |u i x-u i y| ≤ _ from hh))]
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS ▸ hx)
    apply le_antisymm
    · have hpx : p i x = x := fixP i hi
      calc
        g x ≤ u i x := Finset.inf'_le _ (Finset.mem_univ i)
        _ = f x := by simp [u,b,hpx,n0]
    · apply Finset.le_inf'
      intro i _
      have h := hk.dist_le_mul _ hx _ (inS i x)
      have hb := norm_le (x-p i x)
      dsimp [u,b]
      rw [Real.dist_eq,dist_eq_norm] at h
      have hle : f x - f (p i x) ≤ (k:ℝ) * N (x-p i x) :=
        (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hb k.2))
      linarith only [hle]
  · choose A hA using forms
    refine ⟨Finset.univ.biUnion A,fun x _ => ?_⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) (fun i => u i x)
    obtain ⟨a,ha,he⟩ := hA i x (mem_univ _)
    exact ⟨a,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩,hi.trans he⟩

/-- Coordinatewise extension gives a uniform Euclidean bound for vector data. -/
theorem extend_polyhedral_vector {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Finset R3)
    (hV : ∀ i, (V i).Nonempty) {S : Set R3} (hS : S = ⋃ i, convexHull ℝ (V i : Set R3))
    (f : R3 → R3) {k : ℝ≥0} (hk : LipschitzOnWith k f S) (hf : AffineFormulasOn f S) :
    ∃ g : R3 → R3, LipschitzWith (21*k) g ∧ EqOn g f S ∧ AffineFormulasOn g univ := by
  let L (i : Fin 3) := (EuclideanSpace.proj i (𝕜 := ℝ)).toLinearMap.toAffineMap
  have coord (i : Fin 3) : LipschitzOnWith k (fun x => f x i) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (PiLp.norm_apply_le (f x-f y) i).trans (hk.dist_le_mul _ hx _ hy)
  choose u hu huS huF using fun i => extend_polyhedral_scalar V hV hS _ (coord i)
    ((AffineFormulasOn.single (L i) univ).comp hf (mapsTo_univ _ _))
  let g (x : R3) : R3 := WithLp.toLp 2 (fun i => u i x)
  refine ⟨g,?_,fun x hx => PiLp.ext (fun i => huS i hx),AffineFormulasOn.vector huF⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (g x) (g y) ≤ ∑ i : Fin 3, |u i x-u i y| := norm_le_sum_coordinates (g x-g y)
    _ ≤ ∑ _ : Fin 3, (7*k:ℝ≥0)*dist x y := Finset.sum_le_sum fun i _ => (hu i).dist_le_mul x y
    _ = _ := by simp; ring

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
