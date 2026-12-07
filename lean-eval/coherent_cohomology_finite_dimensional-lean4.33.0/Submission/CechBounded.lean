import Submission.Cech

open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace

namespace Submission.Cech

universe u

noncomputable section

lemma finSnocDropLast_eq {m n : ℕ} (y : Fin (n + 1) → Fin (m + 1))
    (hold : ∀ a : Fin n, Fin.init y a ≠ Fin.last m)
    (hlast : y (Fin.last n) = Fin.last m) :
    y = Fin.snoc (α := fun _ : Fin (n + 1) => Fin (m + 1))
      (Fin.castSucc ∘ Submission.Cech.finDropLast
        (Fin.init y) hold) (Fin.last m) := by
  funext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simpa using hlast
  · simp only [Fin.init_def, Fin.snoc_castSucc, Function.comp_apply,
      Submission.Cech.finDropLast]
    exact (Fin.castSucc_castPred _ _).symm

noncomputable def finLastExtensionComponents
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p) :
    (y : Fin (p + 2) → Fin (m + 1)) →
      P.obj (op (Submission.Cech.cechIntersection U y)) := fun y =>
  dite ((∀ a : Fin (p + 1), Fin.init y a ≠ Fin.last m) ∧
      y (Fin.last (p + 1)) = Fin.last m)
    (fun h => by
      let x := Submission.Cech.finDropLast
        (Fin.init y) h.1
      have hx := finSnocDropLast_eq y h.1 h.2
      have hopen :
          Submission.Cech.cechIntersection
              (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) x =
            Submission.Cech.cechIntersection U y := by
        rw [hx]
        exact Submission.Cech.cechIntersection_snoc_last U x
      exact (-1 : ℤ) ^ (p + 2) •
        P.map (eqToHom hopen.symm).op
          (Submission.Cech.cechCochainEquiv
            (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P p c x))
    (fun _ => 0)

noncomputable def finLastExtension
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p) :
    (Submission.Cech.complex U P).X (p + 1) :=
  (Submission.Cech.cechCochainEquiv U P (p + 1)).symm
    (finLastExtensionComponents U P c)

set_option maxHeartbeats 800000 in
@[simp]
lemma finLastExtension_components_snoc
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p)
    (x : Fin (p + 1) → Fin m) :
    Submission.Cech.cechCochainEquiv U P (p + 1)
        (finLastExtension U P c)
        (Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
          (Fin.castSucc ∘ x) (Fin.last m)) =
      (-1 : ℤ) ^ (p + 2) •
        P.map (eqToHom
          (Submission.Cech.cechIntersection_snoc_last U x).symm).op
          (Submission.Cech.cechCochainEquiv
            (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P p c x) := by
  rw [finLastExtension, Equiv.apply_symm_apply]
  have hold : ∀ a : Fin (p + 1),
      (Fin.castSucc ∘ x) a ≠ Fin.last m := by
    intro a hlast
    exact Fin.ne_last_of_lt (Fin.castSucc_lt_last (x a)) hlast
  have h :
      (∀ a : Fin (p + 1),
        Fin.init (Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
          (Fin.castSucc ∘ x) (Fin.last m)) a ≠ Fin.last m) ∧
      Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
        (Fin.castSucc ∘ x) (Fin.last m) (Fin.last (p + 1)) = Fin.last m := by
    constructor
    · simpa only [Fin.init_snoc] using hold
    · simp
  rw [finLastExtensionComponents, dif_pos h]
  dsimp only
  let x' := Submission.Cech.finDropLast
    (Fin.init (Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
      (Fin.castSucc ∘ x) (Fin.last m))) h.1
  have hx' : x' = x := by
    funext a
    simp [x', Submission.Cech.finDropLast]
  let W := fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)
  have hsnoc := finSnocDropLast_eq
    (Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
      (Fin.castSucc ∘ x) (Fin.last m)) h.1 h.2
  have hopen' : Submission.Cech.cechIntersection W x' =
      Submission.Cech.cechIntersection U
        (Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
          (Fin.castSucc ∘ x) (Fin.last m)) := by
    rw [hsnoc]
    exact Submission.Cech.cechIntersection_snoc_last U x'
  change (-1 : ℤ) ^ (p + 2) • P.map (eqToHom hopen'.symm).op
      (Submission.Cech.cechCochainEquiv W P p c x') = _
  have hc := Submission.Cech.cechCochainEquiv_congr W P c hx'
  rw [← hc]
  congr 1
  rw [← CategoryTheory.comp_apply, ← P.map_comp]
  congr 1

@[simp]
lemma finLastExtension_components_old
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p)
    (x : Fin (p + 2) → Fin m) :
    Submission.Cech.cechCochainEquiv U P (p + 1)
        (finLastExtension U P c) (Fin.castSucc ∘ x) = 0 := by
  rw [finLastExtension, Equiv.apply_symm_apply]
  rw [finLastExtensionComponents, dif_neg]
  rintro ⟨hold, hlast⟩
  exact Fin.ne_last_of_lt
    (Fin.castSucc_lt_last (x (Fin.last (p + 1)))) hlast

lemma finLastExtension_components_of_forall_ne
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p)
    (y : Fin (p + 2) → Fin (m + 1))
    (hy : ∀ a, y a ≠ Fin.last m) :
    Submission.Cech.cechCochainEquiv U P (p + 1)
        (finLastExtension U P c) y = 0 := by
  rw [finLastExtension, Equiv.apply_symm_apply]
  rw [finLastExtensionComponents, dif_neg]
  rintro ⟨_, hlast⟩
  exact hy (Fin.last (p + 1)) hlast

lemma finLastExtension_d_components_old
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p)
    (x : Fin (p + 3) → Fin m) :
    Submission.Cech.cechCochainEquiv U P (p + 2)
        ((Submission.Cech.complex U P).d (p + 1) (p + 2)
          (finLastExtension U P c)) (Fin.castSucc ∘ x) = 0 := by
  rw [Submission.Cech.complex_d_components]
  apply Finset.sum_eq_zero
  intro i hi
  rw [finLastExtension_components_of_forall_ne, map_zero, smul_zero]
  intro a ha
  exact Fin.ne_last_of_lt
    (Fin.castSucc_lt_last (x ((SimplexCategory.δ i).toOrderHom a))) ha

set_option maxHeartbeats 2400000 in
lemma finLastCochain_d_finLastExtension
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (Submission.Cech.complex
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X p) :
    Submission.Cech.finLastCochain U P (p + 1)
        ((Submission.Cech.complex U P).d (p + 1) (p + 2)
          (finLastExtension U P c)) =
      (Submission.Cech.complex
        (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).d p (p + 1) c := by
  let W := fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)
  apply (Submission.Cech.cechCochainEquiv W P (p + 1)).injective
  funext y
  rw [Submission.Cech.finLastCochain_components]
  rw [Submission.Cech.complex_d_components,
    Submission.Cech.complex_d_components]
  rw [map_sum, Fin.sum_univ_castSucc]
  have hlast :
      (-1 : ℤ) ^ ((Fin.last (p + 2) : Fin (p + 3)) : ℕ) •
        P.map (Submission.Cech.cechFaceHom U
          (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m))
            (Fin.last (p + 2))).op
          (Submission.Cech.cechCochainEquiv U P (p + 1)
            (finLastExtension U P c)
            (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
              (SimplexCategory.δ (Fin.last (p + 2))).toOrderHom)) = 0 := by
    rw [finLastExtension_components_of_forall_ne, map_zero, smul_zero]
    intro a ha
    have hface := congrFun
      (Submission.Cech.finSnoc_face_last
        (Fin.castSucc ∘ y) (Fin.last m)) a
    rw [hface] at ha
    exact Fin.ne_last_of_lt
      (Fin.castSucc_lt_last (y a)) ha
  rw [hlast, map_zero, add_zero]
  have hterm (i : Fin (p + 2)) :
      P.map (eqToHom (Submission.Cech.cechIntersection_snoc_last U y)).op
          (P.map (Submission.Cech.cechFaceHom U
            (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i.castSucc).op
            (Submission.Cech.cechCochainEquiv U P (p + 1)
              (finLastExtension U P c)
              (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
                (SimplexCategory.δ i.castSucc).toOrderHom))) =
        (-1 : ℤ) ^ (p + 2) •
          P.map (Submission.Cech.cechFaceHom W y i).op
            (Submission.Cech.cechCochainEquiv W P p c
              (y ∘ (SimplexCategory.δ i).toOrderHom)) := by
    have hassoc :
        (Fin.castSucc ∘ y) ∘ (SimplexCategory.δ i).toOrderHom =
          Fin.castSucc ∘ (y ∘ (SimplexCategory.δ i).toOrderHom) := rfl
    let hface := (Submission.Cech.finSnoc_face_castSucc
      (Fin.castSucc ∘ y) (Fin.last m) i).trans
        (congrArg (fun f : Fin (p + 1) → Fin (m + 1) =>
          Fin.snoc (α := fun _ : Fin (p + 2) => Fin (m + 1))
            f (Fin.last m)) hassoc)
    have hcongr := Submission.Cech.cechCochainEquiv_congr U P
      (finLastExtension U P c) hface
    rw [← map_zsmul]
    have hext := finLastExtension_components_snoc U P c
      (y ∘ (SimplexCategory.δ i).toOrderHom)
    have hext' :
        P.map (eqToHom (Submission.Cech.cechIntersection_snoc_last U
          (y ∘ (SimplexCategory.δ i).toOrderHom))).op
            (Submission.Cech.cechCochainEquiv U P (p + 1)
              (finLastExtension U P c)
              (Fin.snoc
                (Fin.castSucc ∘ (y ∘ (SimplexCategory.δ i).toOrderHom))
                (Fin.last m))) =
          (-1 : ℤ) ^ (p + 2) •
            Submission.Cech.cechCochainEquiv W P p c
              (y ∘ (SimplexCategory.δ i).toOrderHom) := by
      dsimp only [W]
      rw [hext, map_zsmul]
      congr 1
      rw [← CategoryTheory.comp_apply, ← P.map_comp]
      change P.map (𝟙 _) _ = _
      simp
    rw [← hext']
    rw [← hcongr]
    let transport :=
      (eqToHom (congrArg (Submission.Cech.cechIntersection U) hface).symm).op
    let eqFace := (eqToHom (Submission.Cech.cechIntersection_snoc_last U
      (y ∘ (SimplexCategory.δ i).toOrderHom))).op
    let faceW := (Submission.Cech.cechFaceHom W y i).op
    let faceU := (Submission.Cech.cechFaceHom U
      (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i.castSucc).op
    let eqY := (eqToHom
      (Submission.Cech.cechIntersection_snoc_last U y)).op
    have hmaps : P.map transport ≫ P.map eqFace ≫ P.map faceW =
        P.map faceU ≫ P.map eqY := by
      rw [← P.map_comp, ← P.map_comp, ← P.map_comp]
      congr 1
    exact (ConcreteCategory.congr_hom hmaps
      (Submission.Cech.cechCochainEquiv U P (p + 1)
        (finLastExtension U P c)
        (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
          (SimplexCategory.δ i.castSucc).toOrderHom))).symm
  rw [Finset.smul_sum]
  simp only [map_zsmul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hterm]
  simp only [smul_smul]
  congr 1
  have hsq : ((-1 : ℤ) ^ (p + 2)) * ((-1 : ℤ) ^ (p + 2)) = 1 := by
    rw [← pow_add]
    simp
  calc
    (-1 : ℤ) ^ (p + 2) *
        ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (p + 2)) =
      (((-1 : ℤ) ^ (p + 2)) * ((-1 : ℤ) ^ (p + 2))) *
        (-1 : ℤ) ^ (i : ℕ) := by ring
    _ = (-1 : ℤ) ^ (i : ℕ) := by rw [hsq, one_mul]

lemma finLastCochain_sub
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z w : (Submission.Cech.complex U P).X (q + 1)) :
    Submission.Cech.finLastCochain U P q (z - w) =
      Submission.Cech.finLastCochain U P q z -
        Submission.Cech.finLastCochain U P q w := by
  let W := fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)
  apply (Submission.Cech.cechCochainEquiv W P q).injective
  rw [Submission.Cech.cechCochainEquiv_sub]
  funext x
  change Submission.Cech.cechCochainEquiv W P q
      (Submission.Cech.finLastCochain U P q (z - w)) x =
    Submission.Cech.cechCochainEquiv W P q
        (Submission.Cech.finLastCochain U P q z) x -
      Submission.Cech.cechCochainEquiv W P q
        (Submission.Cech.finLastCochain U P q w) x
  dsimp only [W]
  rw [Submission.Cech.finLastCochain_components,
    Submission.Cech.finLastCochain_components,
    Submission.Cech.finLastCochain_components,
    Submission.Cech.cechCochainEquiv_sub, Pi.sub_apply, map_sub, smul_sub]

set_option maxHeartbeats 6000000 in
theorem complex_exactAt_succ_fin_of_le
    {T : Type u} [TopologicalSpace T] (m : ℕ)
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (q : ℕ) (hdegree : m ≤ q + 1) :
    (Submission.Cech.complex U P).ExactAt (q + 1) := by
  induction m generalizing q with
  | zero => exact Submission.Cech.complex_exactAt_succ_fin_zero U P q
  | succ m ih =>
      rw [Submission.Cech.cochain_exactAt_succ_iff]
      intro z hz
      let oldU : Fin m → Opens T := fun i => U i.castSucc
      let zOld := Submission.Cech.finRestrictOld U P (q + 1) z
      have hzOld : (Submission.Cech.complex oldU P).d (q + 1) (q + 2) zOld = 0 := by
        apply (Submission.Cech.cechCochainEquiv oldU P (q + 2)).injective
        funext x
        rw [Submission.Cech.finRestrictOld_d_components]
        simp only [hz, Submission.Cech.cechCochainEquiv_zero]
        simp
        rfl
      obtain ⟨aOld, haOld⟩ :=
        (Submission.Cech.cochain_exactAt_succ_iff
          (Submission.Cech.complex oldU P) q).mp
            (ih oldU q (by omega)) zOld hzOld
      let aExt := Submission.Cech.finExtendByZero U P q aOld
      let residual := z - (Submission.Cech.complex U P).d q (q + 1) aExt
      have hResidualCycle :
          (Submission.Cech.complex U P).d (q + 1) (q + 2) residual = 0 := by
        dsimp only [residual]
        rw [map_sub, hz]
        change 0 - (((Submission.Cech.complex U P).d q (q + 1) ≫
          (Submission.Cech.complex U P).d (q + 1) (q + 2)) aExt) = 0
        rw [HomologicalComplex.d_comp_d]
        simp
      have hResidualOld (x : Fin (q + 2) → Fin m) :
          Submission.Cech.cechCochainEquiv U P (q + 1) residual
            (Fin.castSucc ∘ x) = 0 := by
        dsimp only [residual, aExt]
        rw [Submission.Cech.cechCochainEquiv_sub]
        change Submission.Cech.cechCochainEquiv U P (q + 1) z
            (Fin.castSucc ∘ x) -
          Submission.Cech.cechCochainEquiv U P (q + 1)
            ((Submission.Cech.complex U P).d q (q + 1)
              (Submission.Cech.finExtendByZero U P q aOld))
            (Fin.castSucc ∘ x) = 0
        rw [Submission.Cech.finExtendByZero_d_components_castSucc,
          haOld, Submission.Cech.finRestrictOld_components, sub_self]
      let s := Submission.Cech.finLastCochain U P q residual
      have hs :
          (Submission.Cech.complex
            (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).d
            q (q + 1) s = 0 := by
        exact Submission.Cech.finLastCochain_cycle U P residual
          hResidualCycle hResidualOld
      cases q with
      | zero =>
          have hm : m = 0 := by omega
          subst m
          have hsZero : s = 0 := by
            apply (Submission.Cech.cechCochainEquiv
              (Submission.Cech.interLastCover U) P 0).injective
            funext x
            exact Fin.elim0 (x 0)
          let bOld : (Submission.Cech.complex oldU P).X 0 := 0
          have hbOldCycle :
              (Submission.Cech.complex oldU P).d 0 1 bOld = 0 := by
            simp [bOld]
          have hbOld : Submission.Cech.finCoverRestrict oldU
              (Submission.Cech.interLastCover U)
              (Submission.Cech.interCover_le_old U) P 0 bOld = s := by
            rw [hsZero]
            apply (Submission.Cech.cechCochainEquiv
              (Submission.Cech.interLastCover U) P 0).injective
            funext x
            exact Fin.elim0 (x 0)
          let correction := Submission.Cech.finCorrection U P residual bOld
          have hCorrection :
              (Submission.Cech.complex U P).d 0 1 correction = residual := by
            exact Submission.Cech.finCorrection_d_eq U P residual
              hResidualCycle hResidualOld bOld hbOldCycle hbOld
          refine ⟨aExt + correction, ?_⟩
          rw [map_add, hCorrection]
          dsimp only [residual]
          abel
      | succ p =>
          obtain ⟨c, hc⟩ :=
            (Submission.Cech.cochain_exactAt_succ_iff
              (Submission.Cech.complex
                (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P) p).mp
                (ih (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m))
                  p (by omega)) s hs
          let cExt := finLastExtension U P c
          let adjusted := residual -
            (Submission.Cech.complex U P).d (p + 1) (p + 2) cExt
          have hAdjustedCycle :
              (Submission.Cech.complex U P).d (p + 2) (p + 3) adjusted = 0 := by
            dsimp only [adjusted]
            rw [map_sub, hResidualCycle]
            change 0 - (((Submission.Cech.complex U P).d (p + 1) (p + 2) ≫
              (Submission.Cech.complex U P).d (p + 2) (p + 3)) cExt) = 0
            rw [HomologicalComplex.d_comp_d]
            simp
          have hAdjustedOld (x : Fin (p + 3) → Fin m) :
              Submission.Cech.cechCochainEquiv U P (p + 2) adjusted
                (Fin.castSucc ∘ x) = 0 := by
            dsimp only [adjusted]
            rw [Submission.Cech.cechCochainEquiv_sub]
            change Submission.Cech.cechCochainEquiv U P (p + 2) residual
                (Fin.castSucc ∘ x) -
              Submission.Cech.cechCochainEquiv U P (p + 2)
                ((Submission.Cech.complex U P).d (p + 1) (p + 2) cExt)
                (Fin.castSucc ∘ x) = 0
            rw [hResidualOld, finLastExtension_d_components_old, sub_self]
          have hAdjustedLast :
              Submission.Cech.finLastCochain U P (p + 1) adjusted = 0 := by
            dsimp only [adjusted]
            rw [finLastCochain_sub,
              finLastCochain_d_finLastExtension, hc, sub_self]
          let bOld : (Submission.Cech.complex oldU P).X (p + 1) := 0
          have hbOldCycle :
              (Submission.Cech.complex oldU P).d (p + 1) (p + 2) bOld = 0 := by
            simp [bOld]
          have hbOld : Submission.Cech.finCoverRestrict oldU
              (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m))
              (fun _ => inf_le_left) P (p + 1) bOld =
                Submission.Cech.finLastCochain U P (p + 1) adjusted := by
            rw [hAdjustedLast]
            apply (Submission.Cech.cechCochainEquiv
              (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m))
              P (p + 1)).injective
            funext x
            rw [Submission.Cech.finCoverRestrict_components]
            simp [bOld]
          let correction := Submission.Cech.finCorrection U P adjusted bOld
          have hCorrection :
              (Submission.Cech.complex U P).d (p + 1) (p + 2) correction =
                adjusted := by
            exact Submission.Cech.finCorrection_d_eq U P adjusted
              hAdjustedCycle hAdjustedOld bOld hbOldCycle hbOld
          refine ⟨aExt + cExt + correction, ?_⟩
          rw [map_add, map_add, hCorrection]
          dsimp only [adjusted, residual]
          abel

theorem isZero_homology_succ_of_le
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (q : ℕ) (hdegree : m ≤ q + 1) :
    IsZero ((complex U P).homology (q + 1)) :=
  (complex_exactAt_succ_fin_of_le m U P q hdegree).isZero_homology

end

end Submission.Cech
