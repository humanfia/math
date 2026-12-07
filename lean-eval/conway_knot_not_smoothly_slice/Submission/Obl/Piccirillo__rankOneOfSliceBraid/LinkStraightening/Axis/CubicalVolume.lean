-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CubicalVolume.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume

open Set Finset

abbrev E := Fin 3 → ℝ
abbrev Grid := ℕ → ℕ → ℕ → E
abbrev Cube := Fin 2 → Fin 2 → Fin 2 → E

/-- The oriented determinant in the three coordinate directions. -/
def det (p q r : E) : ℝ :=
  p 0 * (q 1*r 2 - q 2*r 1) - p 1 * (q 0*r 2 - q 2*r 0) + p 2 * (q 0*r 1 - q 1*r 0)

def tet (p q r s : E) := det (q-p) (r-p) (s-p)

private theorem tet_faces (p q r s : E) : tet p q r s =
    det q r s - det p r s + det p q s - det p q r := by
  simp only [tet,det,Pi.sub_apply]
  ring

/-- Six times the signed volume of the six ordered tetrahedra in a cube. -/
def cell (v : Cube) : ℝ :=
  tet (v 0 0 0) (v 1 0 0) (v 1 1 0) (v 1 1 1) - tet (v 0 0 0) (v 1 0 0) (v 1 0 1) (v 1 1 1) -
  tet (v 0 0 0) (v 0 1 0) (v 1 1 0) (v 1 1 1) + tet (v 0 0 0) (v 0 1 0) (v 0 1 1) (v 1 1 1) +
  tet (v 0 0 0) (v 0 0 1) (v 1 0 1) (v 1 1 1) - tet (v 0 0 0) (v 0 0 1) (v 0 1 1) (v 1 1 1)

def patch (F : Grid) (i j k : ℕ) : Cube := fun x y z => F (i+x.val) (j+y.val) (k+z.val)

private def face (p q r s : E) := det p q s - det p r s
private def fx (F : Grid) (i j k : ℕ) := face (F i j k) (F i (j+1) k) (F i j (k+1)) (F i (j+1) (k+1))
private def fy (F : Grid) (i j k : ℕ) := face (F i j k) (F i j (k+1)) (F (i+1) j k) (F (i+1) j (k+1))
private def fz (F : Grid) (i j k : ℕ) := face (F i j k) (F (i+1) j k) (F i (j+1) k) (F (i+1) (j+1) k)

private theorem cell_faces (F : Grid) (i j k : ℕ) : cell (patch F i j k) =
    fx F (i+1) j k - fx F i j k + (fy F i (j+1) k - fy F i j k) + (fz F i j (k+1) - fz F i j k) := by
  simp only [cell,patch,tet_faces,fx,fy,fz,face,Fin.val_zero,Fin.val_one,Nat.add_zero]
  abel

def total (N : ℕ) (F : Grid) := ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, cell (patch F i j k)

private theorem telescope (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; abel

private theorem flux (N : ℕ) (F : Grid) : total N F =
    (∑ j ∈ range N, ∑ k ∈ range N, (fx F N j k - fx F 0 j k)) +
    (∑ i ∈ range N, ∑ k ∈ range N, (fy F i N k - fy F i 0 k)) +
    (∑ i ∈ range N, ∑ j ∈ range N, (fz F i j N - fz F i j 0)) := by
  simp only [total,cell_faces,sum_add_distrib]
  congr 2
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => telescope (fun i => fx F i j k) N)
  · apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => telescope (fun j => fy F i j k) N)
  · funext i
    exact sum_congr rfl (fun j _ => telescope (fz F i j) N)

/-- Internal face determinants cancel. Only the vertex data on the six
outer faces enter the sum of the signed volumes. -/
theorem total_eq_of_boundary {N : ℕ} {F G : Grid}
    (hx : ∀ i, i = 0 ∨ i = N → ∀ j k, F i j k = G i j k)
    (hy : ∀ j, j = 0 ∨ j = N → ∀ i k, F i j k = G i j k)
    (hz : ∀ k, k = 0 ∨ k = N → ∀ i j, F i j k = G i j k) : total N F = total N G := by
  rw [flux,flux]
  simp only [fx,fy,fz,hx N (Or.inr rfl),hx 0 (Or.inl rfl),hy N (Or.inr rfl),hy 0 (Or.inl rfl),
    hz N (Or.inr rfl),hz 0 (Or.inl rfl)]

private theorem tet_flat {a b c d : E} (j : Fin 3) {t : ℝ}
    (ha : a j=t) (hb : b j=t) (hc : c j=t) (hd : d j=t) : tet a b c d = 0 := by
  fin_cases j <;> simp_all [tet,det]

theorem cell_flat {v : Cube} (j : Fin 3) {c : ℝ} (h : ∀ a b d, v a b d j = c) : cell v = 0 := by
  simp only [cell,tet_flat j (h ..) (h ..) (h ..) (h ..),sub_self,zero_add]

def reflect (p : E) : E := ![-p 0,p 1,p 2]

private theorem tet_reflect (a b c d : E) : tet (reflect a) (reflect b) (reflect c) (reflect d) = -tet a b c d := by
  simp [tet,det,reflect]
  ring

theorem cell_reflect (v : Cube) : cell (fun a b c => reflect (v a b c)) = -cell v := by
  simp only [cell,tet_reflect]
  abel

theorem cell_box (a b c : Fin 2 → ℝ) : cell (fun x y z => ![a x,b y,c z]) =
    6 * (a 1-a 0) * (b 1-b 0) * (c 1-c 0) := by
  simp [cell,tet,det]
  ring

theorem total_box (N : ℕ) (f : ℕ → ℝ) :
    total N (fun i j k => ![f i,f j,f k]) = 6 * (f N-f 0)^3 := by
  have localBox (i j k : ℕ) : cell (patch (fun a b c => ![f a,f b,f c]) i j k) =
      6*(f (i+1)-f i)*(f (j+1)-f j)*(f (k+1)-f k) := cell_box ..
  let d (i : ℕ) := f (i+1) - f i
  let T := f N - f 0
  have scale (c : ℝ) : (∑ j ∈ range N, c*d j) = c*T := by rw [← mul_sum,telescope]
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range N, (6*d i*d j)*T := by
      simp only [total,localBox]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => scale _))
    _ = ∑ i ∈ range N, (6*d i*T)*T := by
      apply sum_congr rfl
      intro i _
      rw [← sum_mul,scale]
    _ = 6*T^3 := by rw [← sum_mul,← sum_mul,scale]; ring

theorem total_eq_neg_of_cells {N : ℕ} {F G : Grid}
    (h : ∀ i < N, ∀ j < N, ∀ k < N,
      cell (patch F i j k) = -cell (patch G i j k)) : total N F = -total N G := by
  simp only [total,← sum_neg_distrib]
  exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj =>
    sum_congr rfl (fun k hk => h i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk))))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume
