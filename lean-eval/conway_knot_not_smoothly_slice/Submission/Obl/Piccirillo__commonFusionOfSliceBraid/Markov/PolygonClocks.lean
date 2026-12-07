import Submission.Lib.PolygonMotion
import Submission.Lib.OrientedPolygonMoves
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open LeanEval.KnotTheory Set Function AffineMap
open Lib.PolygonMotion Lib.OrientedPolygonMoves
noncomputable section

/-- A periodic curve uses affine time on each interval of a uniform mesh. -/
def OnMesh (f : ℝ → R3) (n : ℕ) : Prop :=
  ∀ i : ℤ, ∀ u ∈ Icc (0:ℝ) 1, f ((i+u)/n) =
    lineMap (f (i/n)) (f ((i+1)/n)) u

theorem loop_mesh (P : PLKnot) : OnMesh (loop P) P.vertices.length := by
  have n := Piccirillo__inscribedPolygonRoundings.vertex_count_pos P
  intro i u hu
  simp only [loop,div_mul_cancel₀ _ n.ne']
  have atInt (j : ℤ) : plCurve P.vertices j = vertex P j := by simp [pl_floor]
  rw [atInt i,show (i:ℝ)+1 = ((i+1:ℤ):ℝ) by push_cast; rfl,atInt (i+1),pl_edge P i _ ⟨by linarith [hu.1],by linarith [hu.2]⟩]
  simp [edgeVelocity,lineMap_apply_module']
  abel

private theorem affine_refine (x y : R3) (r u m : ℝ) :
    lineMap x y ((r+u)/m) =
      lineMap (lineMap x y (r/m)) (lineMap x y ((r+1)/m)) u := by
  simp only [lineMap_apply_module,div_eq_mul_inv]
  module

/-- Subdividing every cell equally preserves the original clock, including
at the cyclic seam and at negative times. -/
theorem OnMesh.refine {f : ℝ → R3} {n : ℕ} (h : OnMesh f n) {m : ℕ} (hm : 0 < m) :
    OnMesh f (n*m) := by
  intro i u hu
  let j := i / (m : ℤ)
  let r : ℝ := ((i % (m:ℤ) : ℤ) : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have hr : 0 ≤ r := by dsimp [r]; exact_mod_cast Int.emod_nonneg i hmZ.ne'
  have hr1 : r+1 ≤ m := by
    dsimp [r]
    have q := Int.emod_lt_of_pos i hmZ
    exact_mod_cast (show i%(m:ℤ) + 1 ≤ m by omega)
  have decomp : (i:ℝ) = r+j*m := by
    dsimp [j,r]
    exact_mod_cast (Int.emod_add_ediv_mul i (m:ℤ)).symm
  have cell (v : ℝ) (hv : v ∈ Icc 0 1) :
      f ((i+v)/(n*m:ℕ)) = lineMap (f (j/n)) (f ((j+1)/n)) ((r+v)/m) := by
    have c := h j ((r+v)/m) ⟨div_nonneg (add_nonneg hr hv.1) hmR.le,(div_le_one hmR).mpr (by linarith [hv.2])⟩
    convert c using 2
    rw [Nat.cast_mul,decomp]
    field_simp [hmR.ne']
    ring
  have zero := cell 0 (by simp)
  simp only [add_zero] at zero
  rw [cell u hu,zero,cell 1 (by simp)]
  exact affine_refine _ _ _ _ _

theorem OnMesh.mix {f g : ℝ → R3} {n : ℕ} (hf : OnMesh f n) (hg : OnMesh g n) (v : ℝ) :
    OnMesh (fun s => lineMap (f s) (g s) v) n := by
  intro i u hu
  dsimp only
  rw [hf i u hu,hg i u hu]
  simp only [lineMap_apply_module]
  module

def sample (f : ℝ → R3) (n : ℕ) (hn : 3 ≤ n) : PLKnot :=
  ⟨List.ofFn (fun i : Fin n => f ((i.val:ℝ)/n)),by simpa using hn⟩

theorem sample_length (f : ℝ → R3) (n : ℕ) (hn : 3 ≤ n) : (sample f n hn).vertices.length = n := by
  simp [sample]

theorem sample_vertex {f : ℝ → R3} (per : Periodic f 1) {n : ℕ} (hn : 3 ≤ n) (i : ℤ) :
    vertex (sample f n hn) i = f (i/n) := by
  have nz : (0:ℤ) < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let r := i % (n:ℤ)
  have r0 : 0 ≤ r := Int.emod_nonneg _ nz.ne'
  have rn : r < n := Int.emod_lt_of_pos _ nz
  simp only [vertex,sample,List.length_ofFn]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; change r.toNat < n; omega),List.getElem_ofFn]
  change f ((r.toNat:ℝ)/n) = _
  have cast : (r.toNat:ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg r0
  have time : (r:ℝ)/n = (i:ℝ)/n - (i/(n:ℤ)) • (1:ℝ) := by
    rw [zsmul_eq_mul,mul_one]
    have eq : (i:ℝ) = r + (i/(n:ℤ):ℤ) * n := by exact_mod_cast (Int.emod_add_ediv_mul i (n:ℤ)).symm
    field_simp [nr.ne']
    linarith
  rw [cast,time]
  exact per.sub_zsmul_eq _

theorem loop_sample {f : ℝ → R3} (per : Periodic f 1) {n : ℕ} (hn : 3 ≤ n) (mesh : OnMesh f n) :
    loop (sample f n hn) = f := by
  funext t
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let s := t*n
  have w := mesh ⌊s⌋ (Int.fract s) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  rw [Int.floor_add_fract,show s/n=t from mul_div_cancel_right₀ t nr.ne'] at w
  simp only [loop,sample_length,pl_floor,edgeVelocity,sample_vertex per hn,Int.cast_add,Int.cast_one,lineMap_apply_module'] at *
  rw [w]
  exact add_comm _ _

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
