import Mathlib
import Submission.SOLifting
import Submission.PiLow
import Submission.RotationGroupPi1

/-!
# Stabilization: `π₁(SO(m)) ≅ ℤ/2` for all `m ≥ 3`, with a computable evaluation map

Using the parametrized path lifting of `Submission.SOLifting` for the fibration
`proj : SO(m+1) → Sᵐ` we prove that the inclusion `SO(m) ↪ SO(m+1)` induces a
surjection on `π₁` for `m ≥ 2` (compression, via `π₁(Sᵐ) = 0`) and an injection for
`m ≥ 3` (disk compression, via `π₂(Sᵐ) = 0`), hence starting from
`π₁(SO(3)) ≅ ℤ/2` (`Submission.pi1SO3MulEquiv`) an isomorphism
`π₁(SO(m)) ≅ ℤ/2` for every `m ≥ 3`.

The consumable packaging is the basepoint-free `ℤ/2`-valued invariant
`Submission.loopClassZ2` of free loops in `SO(m)`, with: free-homotopy invariance,
additivity under pointwise multiplication (Eckmann–Hilton), invariance under the
stabilization `SO(m) ↪ SO(m+1)`, reversal invariance, value `1` on the standard
generator `rotationLoop`, and the `SO(2)`-block winding-number evaluation
`loopClassZ2_so2_winding`.
-/

noncomputable section

open Matrix Topology.Homotopy
open scoped unitInterval

namespace Submission

variable {m : ℕ}

/-! ## The inclusion `SO(m) →* SO(m+1)` -/

/-- The top-left-block inclusion of matrices (fixing the last basis vector). -/
def incMatrix (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (Matrix.fromBlocks B 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem finSumFinEquiv_symm_castSucc (i : Fin m) :
    finSumFinEquiv.symm (Fin.castSucc i) = Sum.inl i := by
  rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]
  rfl

theorem finSumFinEquiv_symm_last :
    finSumFinEquiv.symm (Fin.last m) = Sum.inr (0 : Fin 1) := by
  rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
  ext
  simp [Fin.natAdd]

theorem incMatrix_apply_castSucc_castSucc (B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    incMatrix B (Fin.castSucc i) (Fin.castSucc j) = B i j := by
  unfold incMatrix
  rw [Matrix.submatrix_apply, finSumFinEquiv_symm_castSucc, finSumFinEquiv_symm_castSucc]
  exact Matrix.fromBlocks_apply₁₁ B 0 0 1 i j

theorem incMatrix_apply_castSucc_last (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    incMatrix B (Fin.castSucc i) (Fin.last m) = 0 := by
  unfold incMatrix
  rw [Matrix.submatrix_apply, finSumFinEquiv_symm_castSucc, finSumFinEquiv_symm_last]
  simp

theorem incMatrix_apply_last_castSucc (B : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    incMatrix B (Fin.last m) (Fin.castSucc j) = 0 := by
  unfold incMatrix
  rw [Matrix.submatrix_apply, finSumFinEquiv_symm_last, finSumFinEquiv_symm_castSucc]
  simp

theorem incMatrix_apply_last_last (B : Matrix (Fin m) (Fin m) ℝ) :
    incMatrix B (Fin.last m) (Fin.last m) = 1 := by
  unfold incMatrix
  rw [Matrix.submatrix_apply, finSumFinEquiv_symm_last]
  simp

theorem incMatrix_mul (B C : Matrix (Fin m) (Fin m) ℝ) :
    incMatrix B * incMatrix C = incMatrix (B * C) := by
  unfold incMatrix
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  congr 1
  simp

theorem incMatrix_one : incMatrix (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  unfold incMatrix
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem incMatrix_transpose (B : Matrix (Fin m) (Fin m) ℝ) :
    (incMatrix B)ᵀ = incMatrix Bᵀ := by
  unfold incMatrix
  rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
  congr 1
  simp

theorem incMatrix_det (B : Matrix (Fin m) (Fin m) ℝ) : (incMatrix B).det = B.det := by
  unfold incMatrix
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem incMatrix_injective : Function.Injective (incMatrix (m := m)) := by
  intro B C h
  ext i j
  have h2 : incMatrix B (Fin.castSucc i) (Fin.castSucc j)
      = incMatrix C (Fin.castSucc i) (Fin.castSucc j) := by rw [h]
  rwa [incMatrix_apply_castSucc_castSucc, incMatrix_apply_castSucc_castSucc] at h2

theorem incMatrix_mem_specialOrthogonalGroup {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ) :
    incMatrix B ∈ Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ := by
  obtain ⟨hBO, hBdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hB
  have hBO' := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hBO
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff, incMatrix_transpose, incMatrix_mul, hBO', incMatrix_one]
  · rw [incMatrix_det, hBdet]

/-- The inclusion homomorphism `SO(m) →* SO(m+1)` (top-left block, fixing `e_{m+1}`). -/
def incHom (m : ℕ) : SOGroup m →* SOGroup (m + 1) where
  toFun B := ⟨incMatrix B.1, incMatrix_mem_specialOrthogonalGroup B.2⟩
  map_one' := Subtype.ext incMatrix_one
  map_mul' B C := Subtype.ext (incMatrix_mul B.1 C.1).symm

@[simp]
theorem incHom_coe (B : SOGroup m) :
    ((incHom m B : SOGroup (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      = incMatrix B.1 := rfl

theorem continuous_incHom (m : ℕ) : Continuous (incHom m) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_submatrix _ _)

theorem incHom_injective (m : ℕ) : Function.Injective (incHom m) := by
  intro B C h
  exact Subtype.ext (incMatrix_injective (congrArg Subtype.val h))

/-- The inclusion fixes the basepoint of the sphere. -/
theorem proj_incHom (B : SOGroup m) : proj (incHom m B) = basePoint := by
  apply Subtype.ext
  show WithLp.toLp 2 (projVec (incHom m B)) = WithLp.toLp 2 (projVec 1)
  congr 1
  funext i
  show incMatrix B.1 i (Fin.last m) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)
  induction i using Fin.lastCases with
  | last => rw [incMatrix_apply_last_last, Matrix.one_apply_eq]
  | cast i =>
    rw [incMatrix_apply_castSucc_last, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]

/-! ## The stabilizer of the basepoint is the image of `incHom` -/

section Stabilizer

variable {A : SOGroup (m + 1)}

theorem column_of_proj_eq (hA : proj A = basePoint) (i : Fin (m + 1)) :
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)
      = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m) := by
  have h : projVec A = projVec (1 : SOGroup (m + 1)) := by
    have h2 := congrArg (fun z : UnitSphere (EuclideanSpace ℝ (Fin (m + 1))) =>
      WithLp.ofLp (z : EuclideanSpace ℝ (Fin (m + 1)))) hA
    exact h2
  exact congr_fun h i

theorem row_of_proj_eq (hA : proj A = basePoint) (j : Fin (m + 1)) :
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) j
      = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) j := by
  have hO : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      * (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp
      ((Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1)
  have hOT : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ
      * (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := mul_eq_one_comm.mp hO
  have h : ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ
        * (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) j (Fin.last m)
      = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m) := by rw [hOT]
  rw [Matrix.mul_apply] at h
  have hsum : ∑ i, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ j i
        * (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)
      = (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) j := by
    have hc : ∀ i ∈ Finset.univ, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ j i
        * (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)
        = if i = Fin.last m
          then (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ j i else 0 := by
      intro i _
      rw [column_of_proj_eq hA i]
      by_cases hi : i = Fin.last m
      · subst hi; rw [Matrix.one_apply_eq, mul_one, if_pos rfl]
      · rw [Matrix.one_apply_ne hi, mul_zero, if_neg hi]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' Finset.univ (Fin.last m)]
    simp [Matrix.transpose_apply]
  rw [hsum] at h
  rw [h]
  by_cases hj : j = Fin.last m
  · subst hj; rfl
  · rw [Matrix.one_apply_ne hj, Matrix.one_apply_ne (Ne.symm hj)]

theorem incMatrix_block (hA : proj A = basePoint) :
    incMatrix ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix
      Fin.castSucc Fin.castSucc) = (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [incMatrix_apply_last_last]
      have h := row_of_proj_eq hA (Fin.last m)
      rw [h, Matrix.one_apply_eq]
    | cast j =>
      rw [incMatrix_apply_last_castSucc]
      have h := row_of_proj_eq hA (Fin.castSucc j)
      rw [h, Matrix.one_apply_ne (Ne.symm (Fin.castSucc_lt_last j).ne)]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [incMatrix_apply_castSucc_last]
      have h := column_of_proj_eq hA (Fin.castSucc i)
      rw [h, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
    | cast j =>
      rw [incMatrix_apply_castSucc_castSucc, Matrix.submatrix_apply]

theorem block_mem (hA : proj A = basePoint) :
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc
      ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ := by
  set B := (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc
  have hB : incMatrix B = (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := incMatrix_block hA
  have hAO : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      * (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp
      ((Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1)
  have hAdet : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    apply incMatrix_injective
    rw [← incMatrix_mul, ← incMatrix_transpose, hB, incMatrix_one, hAO]
  · have h := incMatrix_det B
    rw [hB, hAdet] at h
    exact h.symm

/-- Continuous extraction of the `SO(m)`-block from a family in the stabilizer. -/
def blockMap {X : Type*} (F : X → SOGroup (m + 1)) (hF : ∀ x, proj (F x) = basePoint)
    (x : X) : SOGroup m :=
  ⟨(F x : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc,
    block_mem (hF x)⟩

theorem continuous_blockMap {X : Type*} [TopologicalSpace X] {F : X → SOGroup (m + 1)}
    (hFc : Continuous F) (hF : ∀ x, proj (F x) = basePoint) :
    Continuous (blockMap F hF) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp hFc).matrix_submatrix _ _

theorem incHom_blockMap {X : Type*} {F : X → SOGroup (m + 1)}
    (hF : ∀ x, proj (F x) = basePoint) (x : X) :
    incHom m (blockMap F hF x) = F x :=
  Subtype.ext (incMatrix_block (hF x))

theorem exists_incHom_eq_of_proj (hA : proj A = basePoint) :
    ∃ B : SOGroup m, incHom m B = A :=
  ⟨blockMap (fun _ : Unit => A) (fun _ => hA) (), incHom_blockMap (fun _ => hA) ()⟩

end Stabilizer

/-! ## `SO(m)` is path-connected -/

theorem soGroup_zero_eq_one (A : SOGroup 0) : A = 1 := by
  apply Subtype.ext
  show (A : Matrix (Fin 0) (Fin 0) ℝ) = (1 : Matrix (Fin 0) (Fin 0) ℝ)
  ext i j
  exact i.elim0

theorem soGroup_one_eq_one (A : SOGroup 1) : A = 1 := by
  apply Subtype.ext
  show (A : Matrix (Fin 1) (Fin 1) ℝ) = (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hdet : (A : Matrix (Fin 1) (Fin 1) ℝ).det = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2
  rw [Matrix.det_fin_one] at hdet
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hdet, Matrix.one_apply_eq]

theorem joined_one_SO : ∀ (m : ℕ) (A : SOGroup m), Joined 1 A
  | 0, A => by rw [soGroup_zero_eq_one A]
  | 1, A => by rw [soGroup_one_eq_one A]
  | (m + 2), A => by
    -- path-connect the sphere `S^{m+1}`
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < m + 2)
    haveI hpc : PathConnectedSpace (UnitSphere (EuclideanSpace ℝ (Fin (m + 2)))) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
    set sp : Path (proj A) (basePoint (n := m + 1)) := PathConnectedSpace.somePath _ _
    -- lift the sphere path through `proj`, starting at `A`
    obtain ⟨L, hLc, hLproj, hL0, -⟩ := exists_pathFamilyLift (P := I)
      (f := fun q : I × I => sp q.2) (sp.continuous.comp continuous_snd)
      (A₀ := fun _ => A) continuous_const (fun _ => sp.source.symm)
    have hend : proj (L (0, 1)) = basePoint := by
      rw [hLproj (0, 1)]
      exact sp.target
    obtain ⟨C, hC⟩ := exists_incHom_eq_of_proj hend
    -- `A` is joined to `incHom C`
    have hAL : Joined A (incHom (m + 1) C) := by
      rw [hC]
      exact ⟨{ toFun := fun u => L (0, u)
               continuous_toFun := hLc.comp (continuous_const.prodMk continuous_id)
               source' := hL0 0
               target' := rfl }⟩
    -- `1` is joined to `incHom C` by the induction hypothesis
    have hIH : Joined (1 : SOGroup (m + 1)) C := joined_one_SO (m + 1) C
    have h1C : Joined (1 : SOGroup (m + 2)) (incHom (m + 1) C) := by
      obtain ⟨p⟩ := hIH
      have hj : Joined (incHom (m + 1) 1) (incHom (m + 1) C) :=
        ⟨p.map (continuous_incHom (m + 1))⟩
      rwa [map_one] at hj
    exact h1C.trans hAL.symm

instance instPathConnectedSO (m : ℕ) : PathConnectedSpace (SOGroup m) where
  nonempty := ⟨1⟩
  joined x y := (joined_one_SO m x).symm.trans (joined_one_SO m y)

/-- Pointwise conjugation of a based loop by a fixed group element is homotopic
(rel endpoints) to the loop itself, via a path from `1` to the conjugator. -/
theorem conjPath_homotopic (g : SOGroup m) (α : Path (1 : SOGroup m) 1) :
    Path.Homotopic
      { toFun := fun t => g * α t * g⁻¹
        continuous_toFun := ((continuous_const.mul α.continuous).mul continuous_const : )
        source' := by rw [α.source, mul_one, mul_inv_cancel]
        target' := by rw [α.target, mul_one, mul_inv_cancel] }
      α := by
  set c : Path (1 : SOGroup m) g := PathConnectedSpace.somePath 1 g
  refine ⟨{ toFun := fun q => (c q.1)⁻¹ * (g * α q.2 * g⁻¹) * c q.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    simp only [c.source]
    show (1 : SOGroup m)⁻¹ * (g * α t * g⁻¹) * 1 = _
    rw [inv_one, one_mul, mul_one]
    rfl
  · intro t
    simp only [c.target]
    show g⁻¹ * (g * α t * g⁻¹) * g = α t
    group
  · intro s x hx
    have hαx : α x = 1 := by
      rcases hx with rfl | hx
      · exact α.source
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact α.target
    show (c s)⁻¹ * (g * α x * g⁻¹) * c s = g * α x * g⁻¹
    rw [hαx, mul_one, mul_inv_cancel, mul_one, inv_mul_cancel]

/-! ## Compression: loops of `SO(m+1)` compress into `SO(m)` for `m ≥ 2` -/

/-- The projected sphere loop of a based loop in `SO(m+1)`. -/
def projLoop (γ : Path (1 : SOGroup (m + 1)) 1) : Path (basePoint (n := m)) basePoint where
  toFun t := proj (γ t)
  continuous_toFun := continuous_proj.comp γ.continuous
  source' := by rw [γ.source, proj_one]
  target' := by rw [γ.target, proj_one]

/-- **Compression lemma.**  For `m ≥ 2`, every based loop of `SO(m+1)` is homotopic rel
endpoints to a loop coming from `SO(m)` (via `π₁(Sᵐ) = 0` and path-family lifting). -/
theorem exists_inc_loop_homotopic (hm : 2 ≤ m) (γ : Path (1 : SOGroup (m + 1)) 1) :
    ∃ δ : Path (1 : SOGroup m) 1,
      γ.Homotopic ((δ.map (continuous_incHom m)).cast (map_one (incHom m)).symm
        (map_one (incHom m)).symm) := by
  haveI : SimplyConnectedSpace (UnitSphere (EuclideanSpace ℝ (Fin (m + 1)))) :=
    sphere_simplyConnected m hm
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (projLoop γ) (Path.refl basePoint)
  obtain ⟨L, hLc, hLproj, hL0, hLconst⟩ := exists_pathFamilyLift (P := I)
    (f := fun q : I × I => H (q.2, q.1))
    (H.continuous.comp (continuous_snd.prodMk continuous_fst))
    (A₀ := fun t => γ t) γ.continuous
    (fun t => (H.apply_zero t).symm)
  -- constant tracks over the loop endpoints
  have hbdry : ∀ t : I, t = 0 ∨ t = 1 → ∀ u : I, L (t, u) = γ t := by
    intro t ht u
    apply hLconst
    intro v
    have hmem : t ∈ ({0, 1} : Set I) := by
      rcases ht with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    show H (v, t) = H (0, t)
    rw [H.eq_fst v hmem, H.eq_fst 0 hmem]
  -- the final slice lies in the stabilizer of the basepoint
  have hstab : ∀ t : I, proj (L (t, 1)) = basePoint := by
    intro t
    rw [hLproj (t, 1)]
    exact H.apply_one t
  set K : I → SOGroup m := blockMap (fun t => L (t, 1)) hstab with hKdef
  have hK : ∀ t, incHom m (K t) = L (t, 1) := incHom_blockMap hstab
  have hK0 : K 0 = 1 := by
    apply incHom_injective m
    rw [hK 0, map_one, hbdry 0 (Or.inl rfl) 1]
    exact γ.source
  have hK1 : K 1 = 1 := by
    apply incHom_injective m
    rw [hK 1, map_one, hbdry 1 (Or.inr rfl) 1]
    exact γ.target
  refine ⟨{ toFun := K
            continuous_toFun :=
              continuous_blockMap (hLc.comp (continuous_id.prodMk continuous_const)) hstab
            source' := hK0
            target' := hK1 }, ?_⟩
  exact ⟨{ toFun := fun q => L (q.2, q.1)
           continuous_toFun := hLc.comp (continuous_snd.prodMk continuous_fst)
           map_zero_left := fun t => hL0 t
           map_one_left := fun t => (hK t).symm
           prop' := fun u t ht => by
             have ht' : t = 0 ∨ t = 1 := by simpa using ht
             exact hbdry t ht' u }⟩

/-! ## The induced map on fundamental groups -/

/-- The map `π₁(SO(m)) →* π₁(SO(m+1))` induced by the inclusion. -/
abbrev incPi1 (m : ℕ) : FundamentalGroup (SOGroup m) 1 →* FundamentalGroup (SOGroup (m + 1)) 1 :=
  FundamentalGroup.mapOfEq ⟨incHom m, continuous_incHom m⟩ (map_one (incHom m))

theorem incPi1_fromPath (γ : Path (1 : SOGroup m) 1) :
    incPi1 m
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk <|
          (γ.map (continuous_incHom m)).cast (map_one (incHom m)).symm
            (map_one (incHom m)).symm) := by
  unfold incPi1
  exact
    FundamentalGroup.mapOfEq_apply
      (⟨incHom m, continuous_incHom m⟩ : C(SOGroup m, SOGroup (m + 1)))
      (map_one (incHom m)) _

theorem incPi1_surjective (hm : 2 ≤ m) : Function.Surjective (incPi1 m) := by
  intro x
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath x)
  change Path.Homotopic.Quotient.mk γ = FundamentalGroup.toPath x at hγ
  obtain ⟨δ, hδ⟩ := exists_inc_loop_homotopic hm γ
  refine
    ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
  rw [incPi1_fromPath]
  have h1 :
      Path.Homotopic.Quotient.mk
          ((δ.map (continuous_incHom m)).cast (map_one (incHom m)).symm
            (map_one (incHom m)).symm) =
        Path.Homotopic.Quotient.mk γ :=
    Quotient.sound hδ.symm
  show FundamentalGroup.fromPath _ = x
  calc
    FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk <|
            (δ.map (continuous_incHom m)).cast (map_one (incHom m)).symm
              (map_one (incHom m)).symm) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
      congrArg _ h1
    _ = FundamentalGroup.fromPath (FundamentalGroup.toPath x) := congrArg _ hγ
    _ = x := rfl

/-! ## Injectivity via disk compression (`π₂(Sᵐ) = 0`, `m ≥ 3`) -/

/-- The pair-to-cube parametrization of the square. -/
def pairToCube (x : I × I) : Fin 2 → I := fun i => if i = 0 then x.1 else x.2

@[simp] theorem pairToCube_zero (x : I × I) : pairToCube x 0 = x.1 := if_pos rfl

@[simp] theorem pairToCube_one (x : I × I) : pairToCube x 1 = x.2 :=
  if_neg (by decide)

theorem continuous_pairToCube : Continuous pairToCube := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simpa [pairToCube, h] using continuous_fst
  · simpa [pairToCube, h] using continuous_snd

theorem incPi1_injective (hm : 3 ≤ m) : Function.Injective (incPi1 m) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath x)
  change Path.Homotopic.Quotient.mk γ = FundamentalGroup.toPath x at hγ
  -- it suffices to nullhomotope γ
  suffices h : γ.Homotopic (Path.refl 1) by
    have h2 :
        Path.Homotopic.Quotient.mk γ =
          Path.Homotopic.Quotient.mk (Path.refl 1) :=
      Quotient.sound h
    calc x = FundamentalGroup.fromPath (FundamentalGroup.toPath x) := rfl
      _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
        (congrArg _ hγ).symm
      _ = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (Path.refl 1)) := congrArg _ h2
      _ = 1 := rfl
  -- extract the nullhomotopy of `inc ∘ γ`
  have hx' : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk <|
        (γ.map (continuous_incHom m)).cast (map_one (incHom m)).symm
          (map_one (incHom m)).symm) = 1 := by
    rw [← incPi1_fromPath]
    have hfx :
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = x :=
      congrArg _ hγ
    rw [hfx]
    exact hx
  have h1 :
      Path.Homotopic.Quotient.mk
          ((γ.map (continuous_incHom m)).cast (map_one (incHom m)).symm
            (map_one (incHom m)).symm) =
        Path.Homotopic.Quotient.mk (Path.refl 1) := congrArg FundamentalGroup.toPath hx'
  obtain ⟨G⟩ := Quotient.exact h1
  -- values of the nullhomotopy
  have hG0 : ∀ t, G (0, t) = incHom m (γ t) := fun t => G.apply_zero t
  have hG1 : ∀ t, G (1, t) = 1 := fun t => G.apply_one t
  have hGb : ∀ (u t : I), t = 0 ∨ t = 1 → G (u, t) = 1 := by
    intro u t ht
    have hmem : t ∈ ({0, 1} : Set I) := by
      rcases ht with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    have h2 := G.eq_fst u hmem
    rcases ht with rfl | rfl
    · rw [h2]
      show incHom m (γ 0) = 1
      rw [γ.source, map_one]
    · rw [h2]
      show incHom m (γ 1) = 1
      rw [γ.target, map_one]
  -- the projected square is a `π₂`-cycle
  have hφb : ∀ (u t : I), u = 0 ∨ u = 1 ∨ t = 0 ∨ t = 1 →
      proj (G (u, t)) = basePoint := by
    intro u t ht
    rcases ht with rfl | rfl | ht | ht
    · rw [hG0]
      exact proj_incHom (γ t)
    · rw [hG1]
      exact proj_one
    · rw [hGb u t (Or.inl ht)]
      exact proj_one
    · rw [hGb u t (Or.inr ht)]
      exact proj_one
  set q2 : Ω^ (Fin 2) (UnitSphere (EuclideanSpace ℝ (Fin (m + 1)))) basePoint :=
    ⟨⟨fun y => proj (G (y 0, y 1)),
      continuous_proj.comp (G.continuous.comp
        ((continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))))⟩,
      by
        rintro y ⟨i, hi⟩
        show proj (G (y 0, y 1)) = basePoint
        apply hφb
        fin_cases i
        · rcases hi with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hi with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))⟩
    with hq2def
  have hsub : Subsingleton
      (HomotopyGroup.Pi 2 (UnitSphere (EuclideanSpace ℝ (Fin (m + 1)))) basePoint) :=
    homotopyGroup_sphere_subsingleton 2 m (by omega) basePoint
  have hq2 : (⟦q2⟧ : HomotopyGroup (Fin 2)
      (UnitSphere (EuclideanSpace ℝ (Fin (m + 1)))) basePoint) = ⟦GenLoop.const⟧ :=
    hsub.elim _ _
  obtain ⟨HR⟩ := Quotient.exact hq2
  -- lift the disk compression, with the square as parameter space
  obtain ⟨L2, hL2c, hL2proj, hL20, hL2const⟩ := exists_pathFamilyLift (P := I × I)
    (f := fun w : (I × I) × I => HR (w.2, pairToCube w.1))
    (HR.continuous.comp (continuous_snd.prodMk (continuous_pairToCube.comp continuous_fst)))
    (A₀ := fun p => G p) G.continuous
    (fun p => by
      rw [HR.apply_zero]
      show proj (G p) = proj (G (pairToCube p 0, pairToCube p 1))
      rw [pairToCube_zero, pairToCube_one])
  -- boundary tracks of the lifted disk are constant
  have hbdry2 : ∀ p : I × I, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 →
      ∀ v : I, L2 (p, v) = G p := by
    intro p hp v
    apply hL2const
    intro w
    have hmem : pairToCube p ∈ Cube.boundary (Fin 2) := by
      rcases hp with h | h | h | h
      · exact ⟨0, Or.inl (by rwa [pairToCube_zero])⟩
      · exact ⟨0, Or.inr (by rwa [pairToCube_zero])⟩
      · exact ⟨1, Or.inl (by rwa [pairToCube_one])⟩
      · exact ⟨1, Or.inr (by rwa [pairToCube_one])⟩
    show HR (w, pairToCube p) = HR (0, pairToCube p)
    rw [HR.eq_fst w hmem, HR.eq_fst 0 hmem]
  -- the final slice lands in the stabilizer
  have hstab2 : ∀ p : I × I, proj (L2 (p, 1)) = basePoint := by
    intro p
    rw [hL2proj (p, 1)]
    show HR (1, pairToCube p) = basePoint
    rw [HR.apply_one]
    rfl
  set κ : I × I → SOGroup m := blockMap (fun p => L2 (p, 1)) hstab2 with hκdef
  have hκ : ∀ p, incHom m (κ p) = L2 (p, 1) := incHom_blockMap hstab2
  have hκc : Continuous κ :=
    continuous_blockMap (hL2c.comp (continuous_id.prodMk continuous_const)) hstab2
  -- boundary values of the compressed square
  have hκ0 : ∀ t, κ (0, t) = γ t := by
    intro t
    apply incHom_injective m
    rw [hκ (0, t), hbdry2 (0, t) (Or.inl rfl) 1, hG0]
  have hκ1 : ∀ t, κ (1, t) = 1 := by
    intro t
    apply incHom_injective m
    rw [hκ (1, t), map_one, hbdry2 (1, t) (Or.inr (Or.inl rfl)) 1, hG1]
  have hκb : ∀ (u t : I), t = 0 ∨ t = 1 → κ (u, t) = 1 := by
    intro u t ht
    apply incHom_injective m
    rw [hκ (u, t), map_one,
      hbdry2 (u, t) (Or.inr (Or.inr (ht.imp (fun h => h) (fun h => h)))) 1, hGb u t ht]
  exact ⟨{ toFun := fun q => κ (q.1, q.2)
           continuous_toFun := hκc.comp (continuous_fst.prodMk continuous_snd)
           map_zero_left := fun t => hκ0 t
           map_one_left := fun t => hκ1 t
           prop' := fun u t ht => by
             have ht' : t = 0 ∨ t = 1 := by simpa using ht
             show κ (u, t) = γ t
             rw [hκb u t ht']
             rcases ht' with rfl | rfl
             · exact γ.source.symm
             · exact γ.target.symm }⟩

/-! ## The isomorphism chain: `π₁(SO(m)) ≅ ℤ/2` for `m ≥ 3` -/

/-- The stabilization isomorphism on fundamental groups, for `m ≥ 3`. -/
def incPi1Equiv (m : ℕ) (hm : 3 ≤ m) :
    FundamentalGroup (SOGroup m) 1 ≃* FundamentalGroup (SOGroup (m + 1)) 1 :=
  MulEquiv.ofBijective (incPi1 m)
    ⟨incPi1_injective hm, incPi1_surjective (by omega)⟩

/-- The `ℤ/2`-isomorphism for `π₁(SO(k+3))`, by induction from `π₁(SO(3))`. -/
def wIso : ∀ k : ℕ, FundamentalGroup (SOGroup (k + 3)) 1 ≃* Multiplicative (ZMod 2)
  | 0 => pi1SO3MulEquiv
  | (k + 1) => (incPi1Equiv (k + 3) (by omega)).symm.trans (wIso k)

/-- **`π₁(SO(m)) ≅ ℤ/2` for every `m ≥ 3`.** -/
theorem pi1_SOm (m : ℕ) (hm : 3 ≤ m) :
    Nonempty (FundamentalGroup (Matrix.specialOrthogonalGroup (Fin m) ℝ) 1 ≃*
      Multiplicative (ZMod 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact ⟨wIso k⟩

/-- The evaluation homomorphism `w : π₁(SO(m)) →* ℤ/2` for every `m` (trivial for
`m < 3`, the canonical isomorphism for `m ≥ 3`). -/
def wHom : ∀ m : ℕ, FundamentalGroup (SOGroup m) 1 →* Multiplicative (ZMod 2)
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | (k + 3) => (wIso k).toMonoidHom

theorem wHom_bijective {m : ℕ} (hm : 3 ≤ m) : Function.Bijective (wHom m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact (wIso k).bijective

/-- Stability: `w` is compatible with the stabilization `SO(m) ↪ SO(m+1)`. -/
theorem wHom_incPi1 {m : ℕ} (hm : 3 ≤ m) (x : FundamentalGroup (SOGroup m) 1) :
    wHom (m + 1) (incPi1 m x) = wHom m x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  show wIso (k + 1) (incPi1 (k + 3) x) = wIso k x
  show ((incPi1Equiv (k + 3) (by omega)).symm.trans (wIso k)) (incPi1 (k + 3) x) = wIso k x
  rw [MulEquiv.trans_apply]
  congr 1
  exact (incPi1Equiv (k + 3) (by omega)).symm_apply_apply x

/-! ## The generator: the `SO(2)`-block rotation loop -/

theorem one_mem_specialOrthogonalGroup (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_one, mul_one]
  · exact Matrix.det_one

/-- The rotation by angle `θ` in the `(e₀, e₁)`-plane of `ℝᵐ` (the identity for `m < 2`),
defined recursively through `incMatrix` so that stabilization is definitional. -/
def rotBlock : ∀ m : ℕ, ℝ → Matrix (Fin m) (Fin m) ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, θ => !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  | (k + 3), θ => incMatrix (rotBlock (k + 2) θ)

theorem rotBlock_succ : ∀ m : ℕ, 2 ≤ m → ∀ θ, rotBlock (m + 1) θ = incMatrix (rotBlock m θ)
  | 0, h, _ => absurd h (by omega)
  | 1, h, _ => absurd h (by omega)
  | 2, _, _ => rfl
  | (_ + 3), _, _ => rfl

theorem rotBlock_zero : ∀ m : ℕ, rotBlock m 0 = 1
  | 0 => rfl
  | 1 => rfl
  | 2 => by
    show !![Real.cos 0, -Real.sin 0; Real.sin 0, Real.cos 0] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | (k + 3) => by
    show incMatrix (rotBlock (k + 2) 0) = 1
    rw [rotBlock_zero (k + 2), incMatrix_one]

theorem rotBlock_two_pi : ∀ m : ℕ, rotBlock m (2 * Real.pi) = 1
  | 0 => rfl
  | 1 => rfl
  | 2 => by
    show !![Real.cos (2 * Real.pi), -Real.sin (2 * Real.pi);
      Real.sin (2 * Real.pi), Real.cos (2 * Real.pi)] = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Real.cos_two_pi, Real.sin_two_pi]
  | (k + 3) => by
    show incMatrix (rotBlock (k + 2) (2 * Real.pi)) = 1
    rw [rotBlock_two_pi (k + 2), incMatrix_one]

theorem rotBlock_add : ∀ (m : ℕ) (α β : ℝ),
    rotBlock m (α + β) = rotBlock m α * rotBlock m β
  | 0, _, _ => by
    show (1 : Matrix (Fin 0) (Fin 0) ℝ) = 1 * 1
    rw [one_mul]
  | 1, _, _ => by
    show (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 * 1
    rw [one_mul]
  | 2, α, β => by
    show !![Real.cos (α + β), -Real.sin (α + β); Real.sin (α + β), Real.cos (α + β)]
      = !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α]
        * !![Real.cos β, -Real.sin β; Real.sin β, Real.cos β]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  | (k + 3), α, β => by
    show incMatrix (rotBlock (k + 2) (α + β))
      = incMatrix (rotBlock (k + 2) α) * incMatrix (rotBlock (k + 2) β)
    rw [rotBlock_add (k + 2) α β, ← incMatrix_mul]

theorem rotBlock_neg_two_pi (m : ℕ) : rotBlock m (-(2 * Real.pi)) = 1 := by
  have h := rotBlock_add m (-(2 * Real.pi)) (2 * Real.pi)
  rw [neg_add_cancel, rotBlock_zero, rotBlock_two_pi, mul_one] at h
  exact h.symm

theorem rotBlock_int_two_pi (m : ℕ) (k : ℤ) : rotBlock m (2 * Real.pi * k) = 1 := by
  induction k using Int.induction_on with
  | zero => rw [show ((0 : ℤ) : ℝ) = 0 by norm_num, mul_zero, rotBlock_zero]
  | succ n ih =>
    rw [show (2 : ℝ) * Real.pi * ((n : ℤ) + 1 : ℤ) = 2 * Real.pi * (n : ℤ) + 2 * Real.pi
      by push_cast; ring]
    rw [rotBlock_add, ih, rotBlock_two_pi, mul_one]
  | pred n ih =>
    rw [show (2 : ℝ) * Real.pi * (-(n : ℤ) - 1 : ℤ)
        = 2 * Real.pi * (-(n : ℤ) : ℤ) + -(2 * Real.pi) by push_cast; ring]
    rw [rotBlock_add, ih, rotBlock_neg_two_pi, mul_one]

theorem rotBlock_mem : ∀ (m : ℕ) (θ : ℝ),
    rotBlock m θ ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ
  | 0, _ => one_mem_specialOrthogonalGroup 0
  | 1, _ => one_mem_specialOrthogonalGroup 1
  | 2, θ => by
    have hunfold : rotBlock 2 θ
        = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl
    rw [Matrix.mem_specialOrthogonalGroup_iff, hunfold]
    constructor
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
        nlinarith [Real.sin_sq_add_cos_sq θ]
    · rw [Matrix.det_fin_two_of]
      nlinarith [Real.sin_sq_add_cos_sq θ]
  | (k + 3), θ => incMatrix_mem_specialOrthogonalGroup (rotBlock_mem (k + 2) θ)

theorem continuous_rotBlock : ∀ m : ℕ, Continuous (rotBlock m)
  | 0 => continuous_const
  | 1 => continuous_const
  | 2 => by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    · exact Real.continuous_cos
    · exact Real.continuous_sin.neg
    · exact Real.continuous_sin
    · exact Real.continuous_cos
  | (k + 3) => by
    show Continuous fun θ => incMatrix (rotBlock (k + 2) θ)
    exact ((continuous_rotBlock (k + 2)).matrix_fromBlocks continuous_const
      continuous_const continuous_const).matrix_submatrix _ _

/-- The standard generator of `π₁(SO(m))`: the full `2π`-rotation loop in the
`(e₀, e₁)`-plane. -/
def rotationLoop (m : ℕ) : Path (1 : SOGroup m) 1 where
  toFun t := ⟨rotBlock m (2 * Real.pi * t), rotBlock_mem m _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_rotBlock m).comp (continuous_const.mul continuous_subtype_val)
  source' := by
    apply Subtype.ext
    show rotBlock m (2 * Real.pi * ((0 : I) : ℝ)) = 1
    rw [Set.Icc.coe_zero, mul_zero, rotBlock_zero]
  target' := by
    apply Subtype.ext
    show rotBlock m (2 * Real.pi * ((1 : I) : ℝ)) = 1
    rw [Set.Icc.coe_one, mul_one, rotBlock_two_pi]

theorem rotBlock_three (θ : ℝ) : rotBlock 3 θ = rzMatrix θ := by
  show incMatrix (rotBlock 2 θ) = rzMatrix θ
  have h2 : rotBlock 2 θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [incMatrix, h2, Matrix.submatrix_apply, rzMatrix,
      show (finSumFinEquiv (m := 2) (n := 1)).symm (0 : Fin 3) = Sum.inl 0 from by decide,
      show (finSumFinEquiv (m := 2) (n := 1)).symm (1 : Fin 3) = Sum.inl 1 from by decide,
      show (finSumFinEquiv (m := 2) (n := 1)).symm (2 : Fin 3) = Sum.inr 0 from by decide]

theorem rotationLoop_three : rotationLoop 3 = rzPath := by
  apply Path.ext
  funext t
  apply Subtype.ext
  show rotBlock 3 (2 * Real.pi * t) = rzMatrix (2 * Real.pi * t)
  exact rotBlock_three _

theorem incHom_rotationLoop {m : ℕ} (hm : 2 ≤ m) (t : I) :
    incHom m (rotationLoop m t) = rotationLoop (m + 1) t :=
  Subtype.ext (by
    show incMatrix (rotBlock m (2 * Real.pi * t)) = rotBlock (m + 1) (2 * Real.pi * t)
    rw [rotBlock_succ m hm])

/-- The value of the evaluation homomorphism on the generator is `1 ∈ ℤ/2`. -/
theorem wHom_rotationLoop {m : ℕ} (hm : 3 ≤ m) :
    wHom m
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (rotationLoop m))) =
      Multiplicative.ofAdd 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    show
      pi1SO3MulEquiv
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (rotationLoop 3))) =
        Multiplicative.ofAdd 1
    rw [rotationLoop_three]
    have hne :
        pi1SO3MulEquiv
            (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk rzPath)) ≠ 1 := by
      intro h
      apply rzPath_nontrivial
      exact pi1SO3MulEquiv.injective (by rw [map_one]; exact h)
    have htwo : ∀ y : Multiplicative (ZMod 2), y ≠ 1 → y = Multiplicative.ofAdd 1 := by
      decide
    exact htwo _ hne
  | succ m hm ih =>
    have hpaths : rotationLoop (m + 1)
        = ((rotationLoop m).map (continuous_incHom m)).cast (map_one (incHom m)).symm
          (map_one (incHom m)).symm := by
      apply Path.ext
      funext t
      exact (incHom_rotationLoop (by omega) t).symm
    rw [hpaths, ← incPi1_fromPath, wHom_incPi1 hm, ih]

/-! ## Pointwise multiplication of based loops (Eckmann–Hilton) -/

/-- Pointwise product of two based loops in `SO(m)`. -/
def pathMul (α β : Path (1 : SOGroup m) 1) : Path (1 : SOGroup m) 1 where
  toFun t := α t * β t
  continuous_toFun := α.continuous.mul β.continuous
  source' := by rw [α.source, β.source, one_mul]
  target' := by rw [α.target, β.target, one_mul]

/-- Pointwise conjugation of a based loop by a fixed element. -/
def conjLoop (g : SOGroup m) (α : Path (1 : SOGroup m) 1) : Path (1 : SOGroup m) 1 where
  toFun t := g * α t * g⁻¹
  continuous_toFun := (continuous_const.mul α.continuous).mul continuous_const
  source' := by rw [α.source, mul_one, mul_inv_cancel]
  target' := by rw [α.target, mul_one, mul_inv_cancel]

theorem conjLoop_homotopic (g : SOGroup m) (α : Path (1 : SOGroup m) 1) :
    (conjLoop g α).Homotopic α :=
  conjPath_homotopic g α

/-- Paths into a product are homotopic if their components are. -/
theorem homotopic_of_component_homotopies {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ a₁ : A} {b₀ b₁ : B}
    {p q : Path ((a₀, b₀) : A × B) (a₁, b₁)}
    (h1 : (p.map continuous_fst).Homotopic (q.map continuous_fst))
    (h2 : (p.map continuous_snd).Homotopic (q.map continuous_snd)) :
    p.Homotopic q := by
  obtain ⟨H1⟩ := h1
  obtain ⟨H2⟩ := h2
  exact ⟨{ toFun := fun z => (H1 z, H2 z)
           continuous_toFun := H1.continuous.prodMk H2.continuous
           map_zero_left := fun t => by
             show (H1 (0, t), H2 (0, t)) = p t
             rw [H1.apply_zero, H2.apply_zero]
             rfl
           map_one_left := fun t => by
             show (H1 (1, t), H2 (1, t)) = q t
             rw [H1.apply_one, H2.apply_one]
             rfl
           prop' := fun u t ht => by
             show (H1 (u, t), H2 (u, t)) = p t
             rw [H1.eq_fst u ht, H2.eq_fst u ht]
             rfl }⟩

/-- **Eckmann–Hilton**: the pointwise product of based loops is homotopic rel endpoints
to their concatenation. -/
theorem pathMul_homotopic_trans (α β : Path (1 : SOGroup m) 1) :
    (pathMul α β).Homotopic (β.trans α) := by
  set μc : C(SOGroup m × SOGroup m, SOGroup m) :=
    ⟨fun z => z.1 * z.2, continuous_mul⟩ with hμc
  set pp : Path ((1, 1) : SOGroup m × SOGroup m) (1, 1) := α.prod β with hpp
  set pl : Path ((1, 1) : SOGroup m × SOGroup m) (1, 1) := α.prod (Path.refl 1) with hpl
  set pr : Path ((1, 1) : SOGroup m × SOGroup m) (1, 1) := (Path.refl 1).prod β with hpr
  have hfst : (pp.map continuous_fst).Homotopic ((pr.trans pl).map continuous_fst) := by
    have e1 : pp.map continuous_fst = α := by
      apply Path.ext; funext t; rfl
    have e2a : pr.map continuous_fst = Path.refl (1 : SOGroup m) := by
      apply Path.ext; funext t; rfl
    have e2b : pl.map continuous_fst = α := by
      apply Path.ext; funext t; rfl
    rw [e1, Path.map_trans, e2a, e2b]
    exact (Path.Homotopic.refl_trans α).symm
  have hsnd : (pp.map continuous_snd).Homotopic ((pr.trans pl).map continuous_snd) := by
    have e1 : pp.map continuous_snd = β := by
      apply Path.ext; funext t; rfl
    have e2a : pr.map continuous_snd = β := by
      apply Path.ext; funext t; rfl
    have e2b : pl.map continuous_snd = Path.refl (1 : SOGroup m) := by
      apply Path.ext; funext t; rfl
    rw [e1, Path.map_trans, e2a, e2b]
    exact (Path.Homotopic.trans_refl β).symm
  have hpair : pp.Homotopic (pr.trans pl) := homotopic_of_component_homotopies hfst hsnd
  have hmul := hpair.map μc
  have h11 : (1 : SOGroup m) = μc (1, 1) := (one_mul 1).symm
  have hcast := Path.Homotopic.pathCast hmul h11 h11
  have e3 : (pp.map μc.continuous).cast h11 h11 = pathMul α β := by
    apply Path.ext; funext t; rfl
  have e4 : ((pr.trans pl).map μc.continuous).cast h11 h11 = β.trans α := by
    apply Path.ext
    funext t
    show ((pr.trans pl).map μc.continuous) t = (β.trans α) t
    rw [Path.map_trans, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact one_mul _
    · exact mul_one _
  rw [e3, e4] at hcast
  exact hcast

/-! ## The basepoint-free `ℤ/2` invariant of loops -/

/-- Basepoint correction of a free loop, by right translation to `1`. -/
def freeToBased (γ : C(I, SOGroup m)) (hγ : γ 0 = γ 1) : Path (1 : SOGroup m) 1 where
  toFun t := γ t * (γ 0)⁻¹
  continuous_toFun := γ.continuous.mul continuous_const
  source' := mul_inv_cancel (γ 0)
  target' := by rw [← hγ]; exact mul_inv_cancel (γ 0)

/-- The `ℤ/2` class of a based loop in `SO(m)` (junk `0` for `m < 3`). -/
def basedClassZ2 (α : Path (1 : SOGroup m) 1) : ZMod 2 :=
  Multiplicative.toAdd <|
    wHom m
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))

/-- **The basepoint-free `ℤ/2` invariant of free loops in `SO(m)`** (junk `0` for
`m < 3`). -/
def loopClassZ2 (γ : C(I, SOGroup m)) (hγ : γ 0 = γ 1) : ZMod 2 :=
  basedClassZ2 (freeToBased γ hγ)

theorem loopClassZ2_congr_fun {γ δ : C(I, SOGroup m)} (hγ : γ 0 = γ 1) (hδ : δ 0 = δ 1)
    (h : γ = δ) : loopClassZ2 γ hγ = loopClassZ2 δ hδ := by
  subst h
  rfl

theorem basedClassZ2_homotopic {α β : Path (1 : SOGroup m) 1} (h : α.Homotopic β) :
    basedClassZ2 α = basedClassZ2 β :=
  congrArg (fun z => Multiplicative.toAdd (wHom m (FundamentalGroup.fromPath z)))
    (Quotient.sound h)

theorem basedClassZ2_mul (α β : Path (1 : SOGroup m) 1) :
    basedClassZ2 (pathMul α β) = basedClassZ2 α + basedClassZ2 β := by
  unfold basedClassZ2
  have h1 :
      Path.Homotopic.Quotient.mk (pathMul α β) =
        Path.Homotopic.Quotient.mk (β.trans α) :=
    Quotient.sound (pathMul_homotopic_trans α β)
  have h2 :
      FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (pathMul α β)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) := by
    change
      FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (pathMul α β)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (β.trans α))
    exact congrArg _ h1
  rw [h2, map_mul]
  rfl

theorem basedClassZ2_refl : basedClassZ2 (Path.refl (1 : SOGroup m)) = 0 := by
  unfold basedClassZ2
  have h : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Path.refl (1 : SOGroup m))) = 1 := rfl
  rw [h, map_one]
  rfl

theorem basedClassZ2_symm (α : Path (1 : SOGroup m) 1) :
    basedClassZ2 α.symm = basedClassZ2 α := by
  unfold basedClassZ2
  have h :
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α.symm) =
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk α))⁻¹ := rfl
  rw [h, map_inv]
  have htwo : ∀ y : Multiplicative (ZMod 2),
      Multiplicative.toAdd y⁻¹ = Multiplicative.toAdd y := by decide
  exact htwo _

/-- Free-homotopy invariance of `loopClassZ2`: a homotopy through (free) loops
preserves the class. -/
theorem loopClassZ2_congr {γ δ : C(I, SOGroup m)} (hγ : γ 0 = γ 1) (hδ : δ 0 = δ 1)
    (H : ContinuousMap.Homotopy γ δ) (hH : ∀ s, H (s, 0) = H (s, 1)) :
    loopClassZ2 γ hγ = loopClassZ2 δ hδ := by
  apply basedClassZ2_homotopic
  refine ⟨{ toFun := fun q => H q * (H (q.1, 0))⁻¹
            continuous_toFun := H.continuous.mul
              ((H.continuous.comp (continuous_fst.prodMk continuous_const)).inv)
            map_zero_left := fun t => by
              show H (0, t) * (H (0, 0))⁻¹ = γ t * (γ 0)⁻¹
              rw [H.apply_zero, H.apply_zero]
            map_one_left := fun t => by
              show H (1, t) * (H (1, 0))⁻¹ = δ t * (δ 0)⁻¹
              rw [H.apply_one, H.apply_one]
            prop' := fun s x hx => by
              have hx' : x = 0 ∨ x = 1 := by simpa using hx
              show H (s, x) * (H (s, 0))⁻¹ = freeToBased γ hγ x
              rcases hx' with rfl | rfl
              · rw [mul_inv_cancel]
                exact (mul_inv_cancel (γ 0)).symm
              · rw [← hH s, mul_inv_cancel]
                show (1 : SOGroup m) = γ 1 * (γ 0)⁻¹
                rw [← hγ, mul_inv_cancel] }⟩

@[simp]
theorem loopClassZ2_const (g : SOGroup m) :
    loopClassZ2 (ContinuousMap.const I g) rfl = 0 := by
  unfold loopClassZ2
  have h : freeToBased (ContinuousMap.const I g) rfl = Path.refl 1 := by
    apply Path.ext
    funext t
    exact mul_inv_cancel g
  rw [h, basedClassZ2_refl]

/-- Additivity of `loopClassZ2` under pointwise multiplication of free loops. -/
theorem loopClassZ2_mul (γ δ : C(I, SOGroup m)) (hγ : γ 0 = γ 1) (hδ : δ 0 = δ 1)
    (hprod : (γ * δ) 0 = (γ * δ) 1) :
    loopClassZ2 (γ * δ) hprod = loopClassZ2 γ hγ + loopClassZ2 δ hδ := by
  unfold loopClassZ2
  have hdecomp : freeToBased (γ * δ) hprod
      = pathMul (freeToBased γ hγ) (conjLoop (γ 0) (freeToBased δ hδ)) := by
    apply Path.ext
    funext t
    show γ t * δ t * (γ 0 * δ 0)⁻¹
      = (γ t * (γ 0)⁻¹) * (γ 0 * (δ t * (δ 0)⁻¹) * (γ 0)⁻¹)
    rw [_root_.mul_inv_rev]
    group
  rw [hdecomp, basedClassZ2_mul]
  congr 1
  exact basedClassZ2_homotopic (conjLoop_homotopic (γ 0) (freeToBased δ hδ))

/-! ### Stabilization and reversal -/

/-- The stabilized loop `inc ∘ γ` in `SO(m+1)`. -/
def incLoop (γ : C(I, SOGroup m)) : C(I, SOGroup (m + 1)) :=
  ⟨fun t => incHom m (γ t), (continuous_incHom m).comp γ.continuous⟩

theorem incLoop_closed {γ : C(I, SOGroup m)} (hγ : γ 0 = γ 1) :
    incLoop γ 0 = incLoop γ 1 := by
  show incHom m (γ 0) = incHom m (γ 1)
  rw [hγ]

/-- Stability: the `ℤ/2` class is preserved by the inclusion `SO(m) ↪ SO(m+1)`. -/
theorem loopClassZ2_stable (hm : 3 ≤ m) (γ : C(I, SOGroup m)) (hγ : γ 0 = γ 1) :
    loopClassZ2 (incLoop γ) (incLoop_closed hγ) = loopClassZ2 γ hγ := by
  unfold loopClassZ2 basedClassZ2
  have hpath : freeToBased (incLoop γ) (incLoop_closed hγ)
      = ((freeToBased γ hγ).map (continuous_incHom m)).cast (map_one (incHom m)).symm
        (map_one (incHom m)).symm := by
    apply Path.ext
    funext t
    show incHom m (γ t) * (incHom m (γ 0))⁻¹ = incHom m (γ t * (γ 0)⁻¹)
    rw [map_mul, map_inv]
  rw [hpath, ← incPi1_fromPath, wHom_incPi1 hm]

/-- The time-reversed loop. -/
def reverseLoop (γ : C(I, SOGroup m)) : C(I, SOGroup m) :=
  γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

theorem reverseLoop_closed {γ : C(I, SOGroup m)} (hγ : γ 0 = γ 1) :
    reverseLoop γ 0 = reverseLoop γ 1 := by
  show γ (unitInterval.symm 0) = γ (unitInterval.symm 1)
  rw [unitInterval.symm_zero, unitInterval.symm_one, hγ]

/-- Reversal invariance (the invariant is `ℤ/2`-valued). -/
theorem loopClassZ2_reverse (γ : C(I, SOGroup m)) (hγ : γ 0 = γ 1) :
    loopClassZ2 (reverseLoop γ) (reverseLoop_closed hγ) = loopClassZ2 γ hγ := by
  unfold loopClassZ2
  have h : freeToBased (reverseLoop γ) (reverseLoop_closed hγ) = (freeToBased γ hγ).symm := by
    apply Path.ext
    funext t
    show γ (unitInterval.symm t) * (γ (unitInterval.symm 0))⁻¹
      = γ (unitInterval.symm t) * (γ 0)⁻¹
    rw [unitInterval.symm_zero, ← hγ]
  rw [h, basedClassZ2_symm]

/-! ### The generator has class `1` -/

theorem based_loop_closed (α : Path (1 : SOGroup m) 1) :
    α.toContinuousMap 0 = α.toContinuousMap 1 := by
  show α 0 = α 1
  rw [α.source, α.target]

theorem loopClassZ2_toContinuousMap (α : Path (1 : SOGroup m) 1) :
    loopClassZ2 α.toContinuousMap (based_loop_closed α) = basedClassZ2 α := by
  unfold loopClassZ2
  congr 1
  apply Path.ext
  funext t
  show α t * (α 0)⁻¹ = α t
  rw [α.source, inv_one, mul_one]

theorem basedClassZ2_rotationLoop (hm : 3 ≤ m) : basedClassZ2 (rotationLoop m) = 1 := by
  unfold basedClassZ2
  rw [wHom_rotationLoop hm]
  rfl

/-- The standard generator has class `1 ∈ ℤ/2`. -/
theorem loopClassZ2_rotationLoop (hm : 3 ≤ m) :
    loopClassZ2 (rotationLoop m).toContinuousMap (based_loop_closed _) = 1 := by
  rw [loopClassZ2_toContinuousMap, basedClassZ2_rotationLoop hm]

/-! ### `SO(2)`-block winding-number evaluation -/

/-- The `SO(2)`-block loop with continuous angle function `θ`. -/
def so2Loop (m : ℕ) (θ : C(I, ℝ)) : C(I, SOGroup m) where
  toFun t := ⟨rotBlock m (θ t), rotBlock_mem m (θ t)⟩
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_rotBlock m).comp θ.continuous) _

theorem so2Loop_closed (m : ℕ) (θ : C(I, ℝ)) (k : ℤ)
    (hk : θ 1 = θ 0 + 2 * Real.pi * k) : so2Loop m θ 0 = so2Loop m θ 1 := by
  apply Subtype.ext
  show rotBlock m (θ 0) = rotBlock m (θ 1)
  rw [hk, rotBlock_add, rotBlock_int_two_pi, mul_one]

theorem so2Loop_mul (θ₁ θ₂ : C(I, ℝ)) :
    so2Loop m (θ₁ + θ₂) = so2Loop m θ₁ * so2Loop m θ₂ := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  show rotBlock m ((θ₁ + θ₂) t) = rotBlock m (θ₁ t) * rotBlock m (θ₂ t)
  rw [ContinuousMap.add_apply, rotBlock_add]

/-- The linear angle function `t ↦ 2πk·t`. -/
def linearAngle (k : ℤ) : C(I, ℝ) where
  toFun t := 2 * Real.pi * (k : ℝ) * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val

theorem linearAngle_closed (k : ℤ) :
    linearAngle k 1 = linearAngle k 0 + 2 * Real.pi * k := by
  show 2 * Real.pi * (k : ℝ) * ((1 : I) : ℝ)
    = 2 * Real.pi * (k : ℝ) * ((0 : I) : ℝ) + 2 * Real.pi * k
  rw [Set.Icc.coe_one, Set.Icc.coe_zero]
  ring

theorem so2Loop_linearAngle_closed (k : ℤ) :
    so2Loop m (linearAngle k) 0 = so2Loop m (linearAngle k) 1 :=
  so2Loop_closed m _ k (linearAngle_closed k)

theorem so2Loop_linearAngle_one :
    so2Loop m (linearAngle 1) = (rotationLoop m).toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  show rotBlock m (2 * Real.pi * ((1 : ℤ) : ℝ) * (t : ℝ)) = rotBlock m (2 * Real.pi * (t : ℝ))
  norm_num

theorem loopClassZ2_so2_linear_zero
    (hcl : so2Loop m (linearAngle 0) 0 = so2Loop m (linearAngle 0) 1) :
    loopClassZ2 (so2Loop m (linearAngle 0)) hcl = 0 := by
  have h0 : so2Loop m (linearAngle 0) = ContinuousMap.const I (1 : SOGroup m) := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    show rotBlock m (2 * Real.pi * ((0 : ℤ) : ℝ) * (t : ℝ))
      = ((1 : SOGroup m) : Matrix (Fin m) (Fin m) ℝ)
    rw [show (2 : ℝ) * Real.pi * ((0 : ℤ) : ℝ) * (t : ℝ) = 0 by norm_num, rotBlock_zero]
    rfl
  calc loopClassZ2 (so2Loop m (linearAngle 0)) hcl
      = loopClassZ2 (ContinuousMap.const I (1 : SOGroup m)) rfl :=
        loopClassZ2_congr_fun hcl rfl h0
    _ = 0 := loopClassZ2_const 1

theorem loopClassZ2_so2_linear_one (hm : 3 ≤ m)
    (hcl : so2Loop m (linearAngle 1) 0 = so2Loop m (linearAngle 1) 1) :
    loopClassZ2 (so2Loop m (linearAngle 1)) hcl = 1 :=
  calc loopClassZ2 (so2Loop m (linearAngle 1)) hcl
      = loopClassZ2 (rotationLoop m).toContinuousMap (based_loop_closed _) :=
        loopClassZ2_congr_fun hcl (based_loop_closed _) so2Loop_linearAngle_one
    _ = 1 := loopClassZ2_rotationLoop hm

theorem loopClassZ2_so2_linear_neg_one (hm : 3 ≤ m)
    (hcl : so2Loop m (linearAngle (-1)) 0 = so2Loop m (linearAngle (-1)) 1) :
    loopClassZ2 (so2Loop m (linearAngle (-1))) hcl = 1 := by
  have hadd : linearAngle (-1 : ℤ) + linearAngle 1 = linearAngle 0 := by
    ext t
    show 2 * Real.pi * ((-1 : ℤ) : ℝ) * (t : ℝ) + 2 * Real.pi * ((1 : ℤ) : ℝ) * (t : ℝ)
      = 2 * Real.pi * ((0 : ℤ) : ℝ) * (t : ℝ)
    push_cast
    ring
  have h0eq : so2Loop m (linearAngle (-1)) * so2Loop m (linearAngle 1)
      = so2Loop m (linearAngle 0) := by
    rw [← so2Loop_mul, hadd]
  have hcl1 : so2Loop m (linearAngle 1) 0 = so2Loop m (linearAngle 1) 1 :=
    so2Loop_linearAngle_closed 1
  have hprodcl : (so2Loop m (linearAngle (-1)) * so2Loop m (linearAngle 1)) 0
      = (so2Loop m (linearAngle (-1)) * so2Loop m (linearAngle 1)) 1 := by
    rw [h0eq]
    exact so2Loop_linearAngle_closed 0
  have hsum := loopClassZ2_mul _ _ hcl hcl1 hprodcl
  have hzero : loopClassZ2 (so2Loop m (linearAngle (-1)) * so2Loop m (linearAngle 1))
      hprodcl = 0 := by
    calc loopClassZ2 _ hprodcl
        = loopClassZ2 (so2Loop m (linearAngle 0)) (so2Loop_linearAngle_closed 0) :=
          loopClassZ2_congr_fun hprodcl (so2Loop_linearAngle_closed 0) h0eq
      _ = 0 := loopClassZ2_so2_linear_zero _
  rw [hsum, loopClassZ2_so2_linear_one hm hcl1] at hzero
  have hsolve : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide
  exact hsolve _ hzero

/-- The class of the linear `SO(2)`-block loop of winding number `k` is `k mod 2`. -/
theorem loopClassZ2_so2_linear (hm : 3 ≤ m) (k : ℤ)
    (hcl : so2Loop m (linearAngle k) 0 = so2Loop m (linearAngle k) 1) :
    loopClassZ2 (so2Loop m (linearAngle k)) hcl = (k : ZMod 2) := by
  revert hcl
  induction k using Int.induction_on with
  | zero =>
    intro hcl
    rw [loopClassZ2_so2_linear_zero hcl]
    norm_num
  | succ n ih =>
    intro hcl
    have hsplit : linearAngle ((n : ℤ) + 1) = linearAngle n + linearAngle 1 := by
      ext t
      show 2 * Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) * (t : ℝ)
        = 2 * Real.pi * ((n : ℤ) : ℝ) * (t : ℝ) + 2 * Real.pi * ((1 : ℤ) : ℝ) * (t : ℝ)
      push_cast
      ring
    have hprodeq : so2Loop m (linearAngle ((n : ℤ) + 1))
        = so2Loop m (linearAngle n) * so2Loop m (linearAngle 1) := by
      rw [hsplit, so2Loop_mul]
    have hcln : so2Loop m (linearAngle (n : ℤ)) 0 = so2Loop m (linearAngle n) 1 :=
      so2Loop_linearAngle_closed n
    have hcl1 : so2Loop m (linearAngle (1 : ℤ)) 0 = so2Loop m (linearAngle 1) 1 :=
      so2Loop_linearAngle_closed 1
    have hprodcl : (so2Loop m (linearAngle n) * so2Loop m (linearAngle 1)) 0
        = (so2Loop m (linearAngle n) * so2Loop m (linearAngle 1)) 1 := by
      rw [← hprodeq]
      exact so2Loop_linearAngle_closed _
    calc loopClassZ2 (so2Loop m (linearAngle ((n : ℤ) + 1))) hcl
        = loopClassZ2 (so2Loop m (linearAngle n) * so2Loop m (linearAngle 1)) hprodcl :=
          loopClassZ2_congr_fun hcl hprodcl hprodeq
      _ = loopClassZ2 (so2Loop m (linearAngle n)) hcln
          + loopClassZ2 (so2Loop m (linearAngle 1)) hcl1 :=
          loopClassZ2_mul _ _ hcln hcl1 hprodcl
      _ = ((n : ℤ) : ZMod 2) + 1 := by
          rw [ih hcln, loopClassZ2_so2_linear_one hm hcl1]
      _ = (((n : ℤ) + 1 : ℤ) : ZMod 2) := by push_cast; ring
  | pred n ih =>
    intro hcl
    have hsplit : linearAngle (-(n : ℤ) - 1) = linearAngle (-(n : ℤ)) + linearAngle (-1) := by
      ext t
      show 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ) * (t : ℝ)
        = 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) * (t : ℝ)
          + 2 * Real.pi * ((-1 : ℤ) : ℝ) * (t : ℝ)
      push_cast
      ring
    have hprodeq : so2Loop m (linearAngle (-(n : ℤ) - 1))
        = so2Loop m (linearAngle (-(n : ℤ))) * so2Loop m (linearAngle (-1)) := by
      rw [hsplit, so2Loop_mul]
    have hcln : so2Loop m (linearAngle (-(n : ℤ))) 0
        = so2Loop m (linearAngle (-(n : ℤ))) 1 := so2Loop_linearAngle_closed _
    have hclm1 : so2Loop m (linearAngle (-1 : ℤ)) 0 = so2Loop m (linearAngle (-1)) 1 :=
      so2Loop_linearAngle_closed _
    have hprodcl : (so2Loop m (linearAngle (-(n : ℤ))) * so2Loop m (linearAngle (-1))) 0
        = (so2Loop m (linearAngle (-(n : ℤ))) * so2Loop m (linearAngle (-1))) 1 := by
      rw [← hprodeq]
      exact so2Loop_linearAngle_closed _
    calc loopClassZ2 (so2Loop m (linearAngle (-(n : ℤ) - 1))) hcl
        = loopClassZ2 (so2Loop m (linearAngle (-(n : ℤ)))
            * so2Loop m (linearAngle (-1))) hprodcl :=
          loopClassZ2_congr_fun hcl hprodcl hprodeq
      _ = loopClassZ2 (so2Loop m (linearAngle (-(n : ℤ)))) hcln
          + loopClassZ2 (so2Loop m (linearAngle (-1))) hclm1 :=
          loopClassZ2_mul _ _ hcln hclm1 hprodcl
      _ = ((-(n : ℤ) : ℤ) : ZMod 2) + 1 := by
          rw [ih hcln, loopClassZ2_so2_linear_neg_one hm hclm1]
      _ = ((-(n : ℤ) - 1 : ℤ) : ZMod 2) := by
          push_cast
          have hswap : ∀ a : ZMod 2, a + 1 = a - 1 := by decide
          exact hswap _

/-- **`SO(2)`-block winding evaluation**: a loop rotating in the `(e₀, e₁)`-block with
continuous angle `θ`, `θ(1) − θ(0) = 2πk`, has class `k mod 2`. -/
theorem loopClassZ2_so2_winding (hm : 3 ≤ m) (θ : C(I, ℝ)) (k : ℤ)
    (hk : θ 1 = θ 0 + 2 * Real.pi * k)
    (hcl : so2Loop m θ 0 = so2Loop m θ 1) :
    loopClassZ2 (so2Loop m θ) hcl = (k : ZMod 2) := by
  have hhom : loopClassZ2 (so2Loop m θ) hcl
      = loopClassZ2 (so2Loop m (linearAngle k)) (so2Loop_linearAngle_closed k) := by
    refine loopClassZ2_congr hcl (so2Loop_linearAngle_closed k)
      ({ toFun := fun q =>
          ⟨rotBlock m ((1 - (q.1 : ℝ)) * θ q.2
            + (q.1 : ℝ) * (2 * Real.pi * (k : ℝ) * (q.2 : ℝ))), rotBlock_mem m _⟩
         continuous_toFun := by
           apply Continuous.subtype_mk
           apply (continuous_rotBlock m).comp
           have h1 : Continuous fun q : I × I => (q.1 : ℝ) :=
             continuous_subtype_val.comp continuous_fst
           have h2 : Continuous fun q : I × I => θ q.2 :=
             θ.continuous.comp continuous_snd
           have h3 : Continuous fun q : I × I => (q.2 : ℝ) :=
             continuous_subtype_val.comp continuous_snd
           exact ((continuous_const.sub h1).mul h2).add
             (h1.mul (continuous_const.mul h3))
         map_zero_left := fun t => by
           apply Subtype.ext
           show rotBlock m ((1 - ((0 : I) : ℝ)) * θ t
             + ((0 : I) : ℝ) * (2 * Real.pi * (k : ℝ) * (t : ℝ))) = rotBlock m (θ t)
           norm_num
         map_one_left := fun t => by
           apply Subtype.ext
           show rotBlock m ((1 - ((1 : I) : ℝ)) * θ t
             + ((1 : I) : ℝ) * (2 * Real.pi * (k : ℝ) * (t : ℝ)))
             = rotBlock m (2 * Real.pi * (k : ℝ) * (t : ℝ))
           norm_num }) ?_
    intro s
    apply Subtype.ext
    show rotBlock m ((1 - (s : ℝ)) * θ 0 + (s : ℝ) * (2 * Real.pi * (k : ℝ) * ((0 : I) : ℝ)))
      = rotBlock m ((1 - (s : ℝ)) * θ 1 + (s : ℝ) * (2 * Real.pi * (k : ℝ) * ((1 : I) : ℝ)))
    have heq : (1 - (s : ℝ)) * θ 1 + (s : ℝ) * (2 * Real.pi * (k : ℝ) * ((1 : I) : ℝ))
        = ((1 - (s : ℝ)) * θ 0 + (s : ℝ) * (2 * Real.pi * (k : ℝ) * ((0 : I) : ℝ)))
          + 2 * Real.pi * k := by
      rw [hk, Set.Icc.coe_one, Set.Icc.coe_zero]
      ring
    rw [heq]
    conv_rhs => rw [rotBlock_add]
    rw [rotBlock_int_two_pi, mul_one]
  rw [hhom]
  exact loopClassZ2_so2_linear hm k (so2Loop_linearAngle_closed k)

end Submission
