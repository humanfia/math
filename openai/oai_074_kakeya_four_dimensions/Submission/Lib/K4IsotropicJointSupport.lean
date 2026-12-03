import Submission.Lib.K4AffineCubeSupport.Graph

set_option autoImplicit false

namespace Submission.Lib.K4IsotropicJointSupport

open Set Matrix
open Submission.Lib.K4AffineCubeSupport
open Submission.Lib.K4AffineMeshCaps
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells

noncomputable section

/-- Isotropic support at an intermediate mesh controls arbitrarily finer
base meshes and coarser hidden meshes. The accepted affine-cube cover is
applied to the actual occupied isotropic cells, with exact determinant
mesh^3. No extra inverse hidden-width factor is paid. -/
theorem isotropic_support_to_joint_support
    {X : Type*} (Z : X → Fin 3 → ℝ) (signal : X → ℝ) (A : Set X)
    (S : Finset (Fin 4 → ℤ)) {mesh base hidden : ℝ}
    (hmesh : 0 < mesh) (hbase : 0 < base) (hbaseMesh : base ≤ mesh) (hmeshHidden : mesh ≤ hidden)
    (hcover : ∀ x∈A, jointCode mesh mesh (Z x) (signal x)∈S) :
    ∃ F : Finset (Fin 4 → ℤ),
      (F.card : ℝ)*base^3 ≤ 108*(S.card : ℝ)*mesh^3 ∧
      ∀ x∈A, jointCode base hidden (Z x) (signal x)∈F := by
  classical
  let I := ↥S
  let C : I → Set X := fun q => A ∩ {x | jointCode mesh mesh (Z x) (signal x)=q.1}
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun _ => mesh)
  let b : I → Fin 3 → ℝ := fun q j => mesh*(q.1 j.castSucc:ℝ)
  have hdet : M.det=mesh^3 := by simp [M,Matrix.det_diagonal]
  have hM : M.det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ hmesh.ne'
  have hinv : M⁻¹=Matrix.diagonal (fun _ => mesh⁻¹) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    by_cases hij : i=j
    · simp [M,Matrix.one_apply,hij,hmesh.ne']
    · simp [M,hij]
  have hunit (q : I) (x : X) (hx : x∈C q) (j : Fin 3) :
      0 ≤ Z x j/mesh-(q.1 j.castSucc:ℝ) ∧ Z x j/mesh-(q.1 j.castSucc:ℝ) ≤ 1 := by
    have hc : ⌊Z x j/mesh⌋=q.1 j.castSucc := by
      simpa only [jointCode,Fin.snoc_castSucc,baseCode] using congrFun hx.2 j.castSucc
    have hlo := Int.floor_le (Z x j/mesh)
    have hhi := Int.lt_floor_add_one (Z x j/mesh)
    rw [hc] at hlo hhi
    constructor <;> linarith
  have hpoint (q : I) (x : X) (hx : x∈C q) : Z x∈affineCube M (b q) := by
    let z : Fin 3 → ℝ := fun j => Z x j/mesh-(q.1 j.castSucc:ℝ)
    refine ⟨z,⟨fun j => (hunit q x hx j).1,fun j => (hunit q x hx j).2⟩,?_⟩
    ext j
    simp only [affineBase,M,Matrix.mulVec_diagonal,Pi.add_apply,b,z]
    field_simp
    ring
  have hrows (q : I) (i : Fin 3) : (∑ j : Fin 3, |M⁻¹ i j| * base) ≤ 1 := by
    have hh : mesh⁻¹*base ≤ 1 := by
      exact (by simpa only [div_eq_mul_inv,mul_comm] using (div_le_one hmesh).mpr hbaseMesh)
    simpa [hinv,Matrix.diagonal_apply,apply_ite,ite_mul,Finset.sum_ite_eq,
      Finset.sum_ite_eq',abs_of_pos (inv_pos.mpr hmesh)] using hh
  have hosc (q : I) (x : X) (hx : x∈C q) (y : X) (hy : y∈C q)
      (_ : baseCode base (Z x)=baseCode base (Z y)) : |signal x-signal y| ≤ 1*hidden := by
    have hcx : ⌊signal x/mesh⌋=q.1 (Fin.last 3) := by
      simpa only [jointCode,Fin.snoc_last] using congrFun hx.2 (Fin.last 3)
    have hcy : ⌊signal y/mesh⌋=q.1 (Fin.last 3) := by
      simpa only [jointCode,Fin.snoc_last] using congrFun hy.2 (Fin.last 3)
    have hxlo := Int.floor_le (signal x/mesh)
    have hxhi := Int.lt_floor_add_one (signal x/mesh)
    have hylo := Int.floor_le (signal y/mesh)
    have hyhi := Int.lt_floor_add_one (signal y/mesh)
    rw [hcx] at hxlo hxhi
    rw [hcy] at hylo hyhi
    have hdiff : |signal x/mesh-signal y/mesh| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [←sub_div,abs_div,abs_of_pos hmesh] at hdiff
    have hh : |signal x-signal y| ≤ mesh := (div_le_one hmesh).mp hdiff
    simpa only [one_mul] using hh.trans hmeshHidden
  obtain ⟨F,hF,hFcover⟩ := affine_joint_family_cover Z signal C (fun _ => M) b
    (fun _ => hM) hbase (hmesh.trans_le hmeshHidden) (by norm_num : (0:ℝ) ≤ 1)
    hrows hpoint hosc
  refine ⟨F,?_,?_⟩
  · have hsum : (∑ _q : I, |M.det|)=(S.card : ℝ)*mesh^3 := by
      simp [hdet,abs_of_pos hmesh,I]
    rw [hsum] at hF
    norm_num at hF
    nlinarith only [hF]
  · intro x hx
    exact hFcover ⟨jointCode mesh mesh (Z x) (signal x),hcover x hx⟩ x ⟨hx,rfl⟩

end

end Submission.Lib.K4IsotropicJointSupport
