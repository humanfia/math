import Submission.P2M.Context_ef88fce7e2584dd9aa86c22d55cad309
import Submission.Theorems.Thm_Topology_JordanBrouwer_SpernerParity_det_augmentedMatrix
import Submission.Theorems.Thm_Topology_JordanBrouwer_SpernerParity_sum_incidenceWeight_eq_sum_fixed
import Submission.Theorems.Thm_Topology_JordanBrouwer_SpernerParity_sum_fixed_eq_sum_distinguished
                                                                            
                                                                                         
                                                                                       

namespace Topology.JordanBrouwer

namespace GridVertex

@[ext]
private theorem ext {d N : ℕ} {v w : GridVertex d N}
    (h : ∀ i, v.coord i = w.coord i) : v = w := by
  cases v
  cases w
  simp only at h
  simp [funext h]

end GridVertex

namespace KuhnSimplex

@[simp]
private theorem vertex_coord {d N : ℕ} (s : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    (s.vertex k).coord i =
      if (s.perm.symm i).val < k.val then
        ⟨(s.base i).val + 1, by omega⟩
      else
        ⟨(s.base i).val, by omega⟩ := by
  simp [vertex]

end KuhnSimplex

namespace CubeLabel

@[simp]
private theorem castSucc_none {d : ℕ} : castSucc (d := d) none = none :=
  rfl

@[simp]
private theorem castSucc_some {d : ℕ} (i : Fin d) :
    castSucc (some i) = some i.castSucc :=
  rfl

end CubeLabel

private theorem exists_fullyLabeled_zero {N : ℕ} (label : GridVertex 0 N → CubeLabel 0) :
    ∃ s : KuhnSimplex 0 N, FullyLabeled label s := by
  let s : KuhnSimplex 0 N :=
    { base := Fin.elim0
      perm := Equiv.refl _ }
  refine ⟨s, ?_⟩
  intro l
  cases l with
  | none =>
      have hlabel : label (s.vertex 0) = none := by
        cases h : label (s.vertex 0) with
        | none => rfl
        | some i => exact Fin.elim0 i
      exact ⟨0, hlabel⟩
  | some i => exact Fin.elim0 i

namespace SpernerParity

private theorem kuhnSimplex_ext {d N : ℕ} {s t : KuhnSimplex d N}
    (hbase : s.base = t.base) (hperm : s.perm = t.perm) : s = t := by
  cases s
  cases t
  cases hbase
  cases hperm
  rfl

@[simp]
private theorem labelIndex_none {d : ℕ} : labelIndex (d := d) none = Fin.last d :=
  finSuccEquivLast_symm_none

@[simp]
private theorem labelIndex_some {d : ℕ} (i : Fin d) :
    labelIndex (some i) = i.castSucc :=
  finSuccEquivLast_symm_some i

private theorem sum_basisMatrix_column {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) (k : Fin (d + 1)) :
    ∑ r, basisMatrix label s r k = 1 := by
  simp [basisMatrix]

private theorem det_augmentedMatrixAt_eq_det_basisMatrix {d N : ℕ}
    (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N)
    (pivot : Fin (d + 1)) :
    (augmentedMatrixAt label s pivot).det = (basisMatrix label s).det := by
  have hrow : (fun _ : Fin (d + 1) => (1 : ZMod 2)) =
      ∑ r, (1 : ZMod 2) • basisMatrix label s r := by
    funext k
    simp only [one_smul]
    exact (sum_basisMatrix_column label s k).symm.trans
      (Finset.sum_apply k Finset.univ
        (fun r : Fin (d + 1) => fun j : Fin (d + 1) => basisMatrix label s r j)).symm
  rw [augmentedMatrixAt, hrow, Matrix.det_updateRow_sum]
  simp

private theorem det_augmentedMatrix_eq_det_basisMatrix {d N : ℕ}
    (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N) :
    (augmentedMatrix label s).det = (basisMatrix label s).det := by
  exact det_augmentedMatrixAt_eq_det_basisMatrix label s (Fin.last d)

private theorem det_augmentedMatrixAt_eq_sum_facetWeightAt {d N : ℕ}
    (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N)
    (pivot : Fin (d + 1)) :
    (augmentedMatrixAt label s pivot).det = ∑ k, facetWeightAt label s pivot k := by
  rw [Matrix.det_succ_row _ pivot]
  apply Finset.sum_congr rfl
  intro k _
  simp [facetWeightAt, augmentedMatrixAt]

private def castSuccSubtypeEquiv (n : ℕ) :
    Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} where
  toFun i := ⟨i.castSucc, Fin.ne_of_lt (Fin.castSucc_lt_last i)⟩
  invFun i := i.1.castPred i.2
  left_inv i := by simp
  right_inv i := by
    apply Subtype.ext
    simp

private def extendLastPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  p.extendDomain (castSuccSubtypeEquiv n)

@[simp]
private theorem extendLastPerm_castSucc {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLastPerm p i.castSucc = (p i).castSucc := by
  exact Equiv.Perm.extendDomain_apply_image p (castSuccSubtypeEquiv n) i

@[simp]
private theorem extendLastPerm_last {n : ℕ} (p : Equiv.Perm (Fin n)) :
    extendLastPerm p (Fin.last n) = Fin.last n := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simp

private def restrictLastPerm {n : ℕ} (p : Equiv.Perm (Fin (n + 1)))
    (hfix : p (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) :=
  (castSuccSubtypeEquiv n).permCongr.symm <|
    p.subtypePerm fun i => by
      constructor
      · intro hpi hi
        subst i
        exact hpi hfix
      · intro hi hpi
        apply hi
        apply p.injective
        rw [hpi, hfix]

private theorem extend_restrictLastPerm {n : ℕ} (p : Equiv.Perm (Fin (n + 1)))
    (hfix : p (Fin.last n) = Fin.last n) :
    extendLastPerm (restrictLastPerm p hfix) = p := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [hfix]
  | cast i =>
      rw [extendLastPerm_castSucc]
      have hpi : p i.castSucc ≠ Fin.last n := by
        intro hpi
        have hi : i.castSucc = Fin.last n := p.injective (hpi.trans hfix.symm)
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last i)) hi
      rfl

private theorem restrict_extendLastPerm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    restrictLastPerm (extendLastPerm p) (extendLastPerm_last p) = p := by
  ext i
  change ((extendLastPerm p) i.castSucc).val = (p i).val
  rw [extendLastPerm_castSucc]
  rfl

@[simp]
private theorem extendLastPerm_symm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (extendLastPerm p).symm = extendLastPerm p.symm := by
  simp [extendLastPerm]

private def embedLowerVertex {n N : ℕ} (v : GridVertex n N) : GridVertex (n + 1) N where
  coord := Fin.lastCases 0 v.coord

@[simp]
private theorem embedLowerVertex_castSucc {n N : ℕ} (v : GridVertex n N) (i : Fin n) :
    (embedLowerVertex v).coord i.castSucc = v.coord i := by
  simp [embedLowerVertex]

@[simp]
private theorem embedLowerVertex_last {n N : ℕ} (v : GridVertex n N) :
    (embedLowerVertex v).coord (Fin.last n) = 0 := by
  simp [embedLowerVertex]

private def embedLowerSimplex {n N : ℕ} (hN : 0 < N) (s : KuhnSimplex n N) :
    KuhnSimplex (n + 1) N where
  base := Fin.lastCases ⟨0, hN⟩ s.base
  perm := extendLastPerm s.perm

@[simp]
private theorem embedLowerSimplex_base_castSucc {n N : ℕ} (hN : 0 < N)
    (s : KuhnSimplex n N) (i : Fin n) :
    (embedLowerSimplex hN s).base i.castSucc = s.base i := by
  simp [embedLowerSimplex]

@[simp]
private theorem embedLowerSimplex_base_last {n N : ℕ} (hN : 0 < N) (s : KuhnSimplex n N) :
    ((embedLowerSimplex hN s).base (Fin.last n)).val = 0 := by
  simp [embedLowerSimplex]

private theorem embedLowerSimplex_vertex {n N : ℕ} (hN : 0 < N) (s : KuhnSimplex n N)
    (k : Fin (n + 1)) :
    (embedLowerSimplex hN s).vertex k.castSucc = embedLowerVertex (s.vertex k) := by
  ext i
  cases i using Fin.lastCases with
  | last =>
      simp [KuhnSimplex.vertex, embedLowerSimplex, embedLowerVertex]
      exact Fin.le_last k
  | cast i =>
      simp [KuhnSimplex.vertex, embedLowerSimplex, embedLowerVertex]

private def restrictLowerSimplex {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (hfix : s.perm (Fin.last n) = Fin.last n) : KuhnSimplex n N where
  base i := s.base i.castSucc
  perm := restrictLastPerm s.perm hfix

private theorem restrict_embedLowerSimplex {n N : ℕ} (hN : 0 < N) (s : KuhnSimplex n N) :
    restrictLowerSimplex (embedLowerSimplex hN s) (extendLastPerm_last s.perm) = s := by
  apply kuhnSimplex_ext
  · funext i
    simp [restrictLowerSimplex]
  · exact restrict_extendLastPerm s.perm

private theorem embed_restrictLowerSimplex {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (hN : 0 < N) (hfix : s.perm (Fin.last n) = Fin.last n)
    (hbase : (s.base (Fin.last n)).val = 0) :
    embedLowerSimplex hN (restrictLowerSimplex s hfix) = s := by
  apply kuhnSimplex_ext
  · funext i
    cases i using Fin.lastCases with
    | last =>
        apply Fin.ext
        simpa [embedLowerSimplex] using hbase.symm
    | cast i => simp [embedLowerSimplex, restrictLowerSimplex]
  · exact extend_restrictLastPerm s.perm hfix

private def embedLowerIncidence {n N : ℕ} (hN : 0 < N) (s : KuhnSimplex n N) :
    FacetIncidence n N :=
  ⟨embedLowerSimplex hN s, Fin.last (n + 1)⟩

private theorem embedLowerIncidence_distinguished {n N : ℕ} (hN : 0 < N)
    (s : KuhnSimplex n N) :
    distinguishedIncidence (embedLowerIncidence hN s) := by
  simp [distinguishedIncidence, embedLowerIncidence, embedLowerSimplex]

private def lowerIncidenceEquiv (n N : ℕ) (hN : 0 < N) :
    KuhnSimplex n N ≃ {a : FacetIncidence n N // distinguishedIncidence a} where
  toFun s := ⟨embedLowerIncidence hN s, embedLowerIncidence_distinguished hN s⟩
  invFun a := restrictLowerSimplex a.1.simplex (by
    have ha := a.2
    change a.1.face = Fin.last (n + 1) ∧
      a.1.simplex.perm (Fin.last n) = Fin.last n ∧
        (a.1.simplex.base (Fin.last n)).val = 0 at ha
    exact ha.2.1)
  left_inv s := restrict_embedLowerSimplex hN s
  right_inv a := by
    apply Subtype.ext
    rcases a with ⟨⟨s, k⟩, hdist⟩
    change k = Fin.last (n + 1) ∧ s.perm (Fin.last n) = Fin.last n ∧
      (s.base (Fin.last n)).val = 0 at hdist
    rcases hdist with ⟨rfl, hfix, hbase⟩
    change (⟨embedLowerSimplex hN (restrictLowerSimplex s _), Fin.last (n + 1)⟩ :
      FacetIncidence n N) = ⟨s, Fin.last (n + 1)⟩
    apply congrArg (fun t : KuhnSimplex (n + 1) N =>
      (⟨t, Fin.last (n + 1)⟩ : FacetIncidence n N))
    exact embed_restrictLowerSimplex s hN hfix hbase

private theorem exists_castSucc_label_embedLowerVertex {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (v : GridVertex n N) :
    ∃ l : CubeLabel n, CubeLabel.castSucc l = label (embedLowerVertex v) := by
  cases hlabel : label (embedLowerVertex v) with
  | none => exact ⟨none, by simp⟩
  | some i =>
      cases i using Fin.lastCases with
      | last =>
          have hpos := hadm.2 (embedLowerVertex v) (Fin.last n) hlabel
          simp at hpos
      | cast i => exact ⟨some i, by simp⟩

private noncomputable def restrictLowerLabel {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (v : GridVertex n N) : CubeLabel n :=
  Classical.choose (exists_castSucc_label_embedLowerVertex label hadm v)

private theorem restrictLowerLabel_spec {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (v : GridVertex n N) :
    CubeLabel.castSucc (restrictLowerLabel label hadm v) =
      label (embedLowerVertex v) :=
  Classical.choose_spec (exists_castSucc_label_embedLowerVertex label hadm v)

private theorem restrictLowerLabel_admissible {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) :
    SpernerAdmissible (restrictLowerLabel label hadm) := by
  constructor
  · intro v hv i
    have hfull : label (embedLowerVertex v) = none := by
      rw [← restrictLowerLabel_spec label hadm v]
      simp [hv]
    simpa using hadm.1 (embedLowerVertex v) hfull i.castSucc
  · intro v i hv
    have hfull : label (embedLowerVertex v) = some i.castSucc := by
      rw [← restrictLowerLabel_spec label hadm v]
      simp [hv]
    simpa using hadm.2 (embedLowerVertex v) i.castSucc hfull

private theorem labelIndex_castSucc {n : ℕ} (l : CubeLabel n) :
    labelIndex (CubeLabel.castSucc l) =
      (inductionPivot n).succAbove (labelIndex l) := by
  cases l with
  | none => simp [inductionPivot]
  | some i => simp [inductionPivot]

private theorem facetWeight_embedLowerSimplex {n N : ℕ} (hN : 0 < N)
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (s : KuhnSimplex n N) :
    facetWeightAt label (embedLowerSimplex hN s) (inductionPivot n)
        (Fin.last (n + 1)) =
      (basisMatrix (restrictLowerLabel label hadm) s).det := by
  apply congrArg Matrix.det
  ext r k
  simp [augmentedMatrixAt, basisMatrix,
    embedLowerSimplex_vertex, ← restrictLowerLabel_spec label hadm,
    labelIndex_castSucc]

private theorem incidenceWeight_embedLowerIncidence {n N : ℕ} (hN : 0 < N)
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (s : KuhnSimplex n N) :
    incidenceWeight label (inductionPivot n) (embedLowerIncidence hN s) =
      (augmentedMatrix (restrictLowerLabel label hadm) s).det := by
  rw [incidenceWeight, embedLowerIncidence, facetWeight_embedLowerSimplex]
  exact (det_augmentedMatrix_eq_det_basisMatrix _ _).symm

private def facetIncidenceEquiv (n N : ℕ) :
    KuhnSimplex (n + 1) N × Fin (n + 2) ≃ FacetIncidence n N where
  toFun a := ⟨a.1, a.2⟩
  invFun a := (a.simplex, a.face)
  left_inv _ := rfl
  right_inv _ := rfl

end SpernerParity

end Topology.JordanBrouwer

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity

theorem _root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution {d N : ℕ} (hN : 0 < N)
    (label : GridVertex d N → CubeLabel d) (hadm : SpernerAdmissible label) :
    ∑ s : KuhnSimplex d N, (augmentedMatrix label s).det = 1 := by
  induction d with
  | zero =>
      let s0 : KuhnSimplex 0 N :=
        { base := Fin.elim0
          perm := Equiv.refl _ }
      letI : Unique (KuhnSimplex 0 N) :=
        { default := s0
          uniq := by
            intro s
            apply kuhnSimplex_ext
            · funext i
              exact Fin.elim0 i
            · ext i
              exact Fin.elim0 i }
      rw [Fintype.sum_unique, det_augmentedMatrix]
      have hfull : FullyLabeled label (default : KuhnSimplex 0 N) := by
        obtain ⟨s, hs⟩ := exists_fullyLabeled_zero label
        simpa only [Subsingleton.elim s default] using hs
      simp [hfull]
  | succ n ih =>
      let lowerLabel := restrictLowerLabel label hadm
      have hlower : SpernerAdmissible lowerLabel :=
        restrictLowerLabel_admissible label hadm
      calc
        ∑ s : KuhnSimplex (n + 1) N, (augmentedMatrix label s).det =
            ∑ s : KuhnSimplex (n + 1) N,
              ∑ k, facetWeightAt label s (inductionPivot n) k := by
                apply Fintype.sum_congr
                intro s
                rw [det_augmentedMatrix_eq_det_basisMatrix,
                  ← det_augmentedMatrixAt_eq_det_basisMatrix label s (inductionPivot n),
                  det_augmentedMatrixAt_eq_sum_facetWeightAt]
        _ = ∑ a : FacetIncidence n N,
              incidenceWeight label (inductionPivot n) a := by
                rw [← (facetIncidenceEquiv n N).sum_comp]
                rw [Fintype.sum_prod_type]
                rfl
        _ = ∑ a ∈ Finset.univ.filter
              (fun a : FacetIncidence n N => incidencePartner a = a),
              incidenceWeight label (inductionPivot n) a :=
                sum_incidenceWeight_eq_sum_fixed label (inductionPivot n)
        _ = ∑ a ∈ Finset.univ.filter
              (fun a : FacetIncidence n N => distinguishedIncidence a),
              incidenceWeight label (inductionPivot n) a :=
                sum_fixed_eq_sum_distinguished label hadm
        _ = ∑ a : {a : FacetIncidence n N // distinguishedIncidence a},
              incidenceWeight label (inductionPivot n) a := by
                apply Finset.sum_subtype
                simp
        _ = ∑ s : KuhnSimplex n N,
              incidenceWeight label (inductionPivot n) (embedLowerIncidence hN s) := by
                symm
                exact (lowerIncidenceEquiv n N hN).sum_comp
                  (fun a => incidenceWeight label (inductionPivot n) a.1)
        _ = ∑ s : KuhnSimplex n N, (augmentedMatrix lowerLabel s).det := by
                apply Fintype.sum_congr
                intro s
                exact incidenceWeight_embedLowerIncidence hN label hadm s
        _ = 1 := ih lowerLabel hlower

