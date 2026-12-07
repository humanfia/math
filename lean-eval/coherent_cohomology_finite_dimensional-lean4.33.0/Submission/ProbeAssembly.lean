import Submission.Cech

open CategoryTheory CategoryTheory.Limits

set_option linter.unusedSimpArgs false

namespace Submission.Cech.ProbeAssembly

universe u

noncomputable section

abbrev Bicomplex :=
  HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ)

abbrev totalFiber (n : ℕ) :=
  (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
    (ComplexShape.up ℕ)) ⁻¹' {n}

noncomputable instance (n : ℕ) : Finite (totalFiber n) := by
  let toFin : totalFiber n → Fin (n + 1) := fun i =>
    ⟨i.1.1, by
      have hi : i.1.1 + i.1.2 = n := i.2
      omega⟩
  exact Finite.of_injective toFin (by
    rintro ⟨⟨p, q⟩, hpq⟩ ⟨⟨p', q'⟩, hpq'⟩ he
    change p + q = n at hpq
    change p' + q' = n at hpq'
    simp only [toFin, Fin.mk.injEq] at he
    subst p'
    have : q = q' := by omega
    subst q'
    rfl)

noncomputable def totalProductIso (K : Bicomplex.{u}) (n : ℕ) :
    (K.total (ComplexShape.up ℕ)).X n ≅
      ∏ᶜ K.toGradedObject.mapObjFun
        (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ)) n :=
  (biproductIso _).symm

set_option backward.isDefEq.respectTransparency false in
noncomputable def totalπ (K : Bicomplex.{u}) (p q n : ℕ) (hpq : p + q = n) :
    (K.total (ComplexShape.up ℕ)).X n ⟶ (K.X p).X q :=
  (totalProductIso K n).hom ≫
    Pi.π (K.toGradedObject.mapObjFun
      (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ)) n) ⟨(p, q), hpq⟩

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ιTotal_totalπ_self (K : Bicomplex.{u}) (p q n : ℕ) (hpq : p + q = n) :
    K.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ totalπ K p q n hpq =
      𝟙 (K.toGradedObject ⟨p, q⟩) := by
  dsimp [HomologicalComplex₂.ιTotal, GradedObject.ιMapObj,
    totalπ, totalProductIso, biproductIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [colimit.comp_coconePointUniqueUpToIso_inv_assoc]
  rw [limit.conePointUniqueUpToIso_inv_comp]
  exact biproduct.ι_π_self _ (⟨(p, q), hpq⟩ : totalFiber n)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ιTotal_totalπ_ne (K : Bicomplex.{u})
    (p q p' q' n : ℕ) (hpq : p + q = n) (hpq' : p' + q' = n)
    (h : p ≠ p' ∨ q ≠ q') :
    K.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ totalπ K p' q' n hpq' = 0 := by
  dsimp [HomologicalComplex₂.ιTotal, GradedObject.ιMapObj,
    totalπ, totalProductIso, biproductIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [colimit.comp_coconePointUniqueUpToIso_inv_assoc]
  rw [limit.conePointUniqueUpToIso_inv_comp]
  change biproduct.ι _ (⟨(p, q), hpq⟩ : totalFiber n) ≫
      biproduct.π _ (⟨(p', q'), hpq'⟩ : totalFiber n) = 0
  rw [biproduct.ι_π_ne]
  rintro he
  have hp : p = p' := congrArg (fun x => x.1.1) he
  have hq : q = q' := congrArg (fun x => x.1.2) he
  rcases h with h | h
  · exact h hp
  · exact h hq

set_option backward.isDefEq.respectTransparency false in
lemma totalπ_jointly_monic (K : Bicomplex.{u}) (n : ℕ)
    {A : AddCommGrpCat.{u}} (f g : A ⟶ (K.total (ComplexShape.up ℕ)).X n)
    (h : ∀ (p q : ℕ) (hpq : p + q = n),
      f ≫ totalπ K p q n hpq = g ≫ totalπ K p q n hpq) : f = g := by
  apply (cancel_mono (totalProductIso K n).hom).1
  apply Pi.hom_ext _ _ fun i => ?_
  obtain ⟨⟨p, q⟩, hpq⟩ := i
  simpa only [Category.assoc, totalπ] using h p q hpq

set_option backward.isDefEq.respectTransparency false in
lemma ιTotal_d (K : Bicomplex.{u}) (p q n : ℕ) (hpq : p + q = n) :
    K.ιTotal (ComplexShape.up ℕ) p q n hpq ≫
        (K.total (ComplexShape.up ℕ)).d n (n + 1) =
      K.d₁ (ComplexShape.up ℕ) p q (n + 1) +
        K.d₂ (ComplexShape.up ℕ) p q (n + 1) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]

set_option backward.isDefEq.respectTransparency false in
lemma d_totalπ_zero (K : Bicomplex.{u}) (n : ℕ) :
    (K.total (ComplexShape.up ℕ)).d n (n + 1) ≫
        totalπ K 0 (n + 1) (n + 1) (by omega) =
      totalπ K 0 n n (by omega) ≫ (K.X 0).d n (n + 1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  rw [← Category.assoc, ιTotal_d, Preadditive.add_comp]
  rw [HomologicalComplex₂.d₁_eq K (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
    q (n + 1) (by change (p + 1) + q = n + 1; omega)]
  rw [HomologicalComplex₂.d₂_eq K (ComplexShape.up ℕ) p
    (show (ComplexShape.up ℕ).Rel q (q + 1) by simp)
    (n + 1) (by change p + (q + 1) = n + 1; omega)]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega))]
  simp only [comp_zero, smul_zero, zero_add]
  by_cases hp : p = 0
  · subst p
    have hq : q = n := by omega
    subst q
    rw [ιTotal_totalπ_self]
    rw [← Category.assoc, ιTotal_totalπ_self]
    dsimp [HomologicalComplex₂.toGradedObject]
    simp
  · rw [ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl hp)]
    rw [← Category.assoc,
      ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl hp)]
    simp

set_option backward.isDefEq.respectTransparency false in
lemma d_totalπ_succ (K : Bicomplex.{u}) (k q n : ℕ) (h : (k + 1) + q = n) :
    (K.total (ComplexShape.up ℕ)).d n (n + 1) ≫
        totalπ K (k + 1) (q + 1) (n + 1) (by omega) =
      totalπ K (k + 1) q n h ≫
          ((ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
            (ComplexShape.up ℕ) (k + 1, q) • (K.X (k + 1)).d q (q + 1)) +
        totalπ K k (q + 1) n (by omega) ≫
          ((ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ)
            (ComplexShape.up ℕ) (k, q + 1) • (K.d k (k + 1)).f (q + 1)) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p r hpr
  change p + r = n at hpr
  rw [← Category.assoc, ιTotal_d, Preadditive.add_comp]
  rw [HomologicalComplex₂.d₁_eq K (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
    r (n + 1) (by change (p + 1) + r = n + 1; omega)]
  rw [HomologicalComplex₂.d₂_eq K (ComplexShape.up ℕ) p
    (show (ComplexShape.up ℕ).Rel r (r + 1) by simp)
    (n + 1) (by change p + (r + 1) = n + 1; omega)]
  simp only [Linear.units_smul_comp, Category.assoc, Preadditive.comp_add]
  by_cases hp : p = k + 1
  · subst p
    have hr : r = q := by omega
    subst r
    rw [ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega)),
      ιTotal_totalπ_self]
    rw [← Category.assoc, ιTotal_totalπ_self]
    rw [← Category.assoc,
      ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega))]
    dsimp [HomologicalComplex₂.toGradedObject]
    simp
  · by_cases hp' : p = k
    · subst p
      have hr : r = q + 1 := by omega
      subst r
      rw [ιTotal_totalπ_self,
        ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega))]
      rw [← Category.assoc,
        ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega))]
      rw [← Category.assoc, ιTotal_totalπ_self]
      dsimp [HomologicalComplex₂.toGradedObject]
      simp
    · rw [ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega)),
        ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl (by omega))]
      rw [← Category.assoc,
        ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl hp)]
      rw [← Category.assoc,
        ιTotal_totalπ_ne _ _ _ _ _ _ _ _ (Or.inl hp')]
      simp

lemma totalπ_ιTotal_apply_self (K : Bicomplex.{u}) (p q n : ℕ)
    (hpq : p + q = n) (x : (K.X p).X q) :
    totalπ K p q n hpq
        (K.ιTotal (ComplexShape.up ℕ) p q n hpq x) = x := by
  have hx := ConcreteCategory.congr_hom
    (ιTotal_totalπ_self K p q n hpq) x
  dsimp [HomologicalComplex₂.toGradedObject] at hx
  exact hx

lemma totalπ_ιTotal_apply_ne (K : Bicomplex.{u})
    (p q p' q' n : ℕ) (hpq : p + q = n) (hpq' : p' + q' = n)
    (h : p ≠ p' ∨ q ≠ q') (x : (K.X p).X q) :
    totalπ K p' q' n hpq'
        (K.ιTotal (ComplexShape.up ℕ) p q n hpq x) = 0 := by
  have hx := ConcreteCategory.congr_hom
    (ιTotal_totalπ_ne K p q p' q' n hpq hpq' h) x
  change totalπ K p' q' n hpq'
      (K.ιTotal (ComplexShape.up ℕ) p q n hpq x) = 0 at hx
  exact hx

lemma d_apply_totalπ_zero (K : Bicomplex.{u}) (n : ℕ)
    (z : (K.total (ComplexShape.up ℕ)).X n) :
    totalπ K 0 (n + 1) (n + 1) (by omega)
        ((K.total (ComplexShape.up ℕ)).d n (n + 1) z) =
      (K.X 0).d n (n + 1) (totalπ K 0 n n (by omega) z) := by
  simpa only [← ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (d_totalπ_zero K n) z

lemma d_apply_totalπ_succ (K : Bicomplex.{u}) (k q n : ℕ)
    (h : (k + 1) + q = n) (z : (K.total (ComplexShape.up ℕ)).X n) :
    totalπ K (k + 1) (q + 1) (n + 1) (by omega)
        ((K.total (ComplexShape.up ℕ)).d n (n + 1) z) =
      (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (k + 1, q) •
        (K.X (k + 1)).d q (q + 1) (totalπ K (k + 1) q n h z) +
      (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (k, q + 1) •
        (K.d k (k + 1)).f (q + 1)
          (totalπ K k (q + 1) n (by omega) z) := by
  have hz := ConcreteCategory.congr_hom (d_totalπ_succ K k q n h) z
  rw [AddCommGrpCat.hom_add_apply] at hz
  change totalπ K (k + 1) (q + 1) (n + 1) (by omega)
      ((K.total (ComplexShape.up ℕ)).d n (n + 1) z) =
    (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (k + 1, q) •
      (K.X (k + 1)).d q (q + 1) (totalπ K (k + 1) q n h z) +
    (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (k, q + 1) •
      (K.d k (k + 1)).f (q + 1)
        (totalπ K k (q + 1) n (by omega) z) at hz
  exact hz

noncomputable def elementValue (A : AddCommGrpCat.{u})
    (f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A) : A :=
  AddCommGrpCat.coyonedaObjIsoForget.hom.app A f

@[simp]
lemma elementValue_zero (A : AddCommGrpCat.{u}) : elementValue A 0 = 0 := by
  rfl

noncomputable def elementHom (A : AddCommGrpCat.{u}) (x : A) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A :=
  AddCommGrpCat.coyonedaObjIsoForget.inv.app A x

@[simp]
lemma elementHom_value (A : AddCommGrpCat.{u}) (x : A) :
    elementValue A (elementHom A x) = x := by
  simp [elementValue, elementHom]

@[simp]
lemma elementHom_elementValue (A : AddCommGrpCat.{u})
    (f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A) :
    elementHom A (elementValue A f) = f := by
  simp [elementValue, elementHom]

lemma elementHom_comp_value (A B : AddCommGrpCat.{u}) (x : A) (f : A ⟶ B) :
    elementValue B (elementHom A x ≫ f) = f x := by
  have h := ConcreteCategory.congr_hom
    (AddCommGrpCat.coyonedaObjIsoForget.hom.naturality f) (elementHom A x)
  simpa [elementValue, elementHom] using h

set_option backward.isDefEq.respectTransparency false in
lemma eq_zero_of_totalπ_eq_zero (K : Bicomplex.{u}) (n : ℕ)
    (z : (K.total (ComplexShape.up ℕ)).X n)
    (h : ∀ (p q : ℕ) (hpq : p + q = n), totalπ K p q n hpq z = 0) : z = 0 := by
  have hz : elementHom ((K.total (ComplexShape.up ℕ)).X n) z = 0 := by
    apply totalπ_jointly_monic K n
    intro p q hpq
    apply ((isIso_iff_bijective
      (AddCommGrpCat.coyonedaObjIsoForget.hom.app ((K.X p).X q))).1
        (by infer_instance)).1
    simp only [zero_comp]
    change elementValue ((K.X p).X q)
        (elementHom ((K.total (ComplexShape.up ℕ)).X n) z ≫ totalπ K p q n hpq) =
      elementValue ((K.X p).X q) 0
    rw [elementHom_comp_value, h, elementValue_zero]
  have hz' := congrArg (elementValue ((K.total (ComplexShape.up ℕ)).X n)) hz
  simpa only [elementHom_value, elementValue_zero] using hz'

set_option backward.isDefEq.respectTransparency false in
lemma eq_zero_of_exactAt_zero (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (hK : K.ExactAt 0) (z : K.X 0) (hz : K.d 0 1 z = 0) : z = 0 := by
  rw [K.exactAt_iff' 0 0 1 (by simp) (by simp), ShortComplex.ab_exact_iff] at hK
  obtain ⟨b, hb⟩ := hK z hz
  change K.d 0 0 b = z at hb
  rw [K.shape 0 0 (by simp)] at hb
  simpa using hb.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem total_exactAt_succ_of_columns_acyclic (K : Bicomplex.{u})
    (hK : ∀ p, (K.X p).Acyclic) (n : ℕ) :
    (K.total (ComplexShape.up ℕ)).ExactAt (n + 1) := by
  rw [cochain_exactAt_succ_iff]
  intro z hz
  have eliminate : ∀ p (hp : p ≤ n + 1),
      ∃ b : (K.total (ComplexShape.up ℕ)).X n,
        ∀ i s (his : i + s = n + 1) (hi : i < p),
          totalπ K i s (n + 1) his
            (z - (K.total (ComplexShape.up ℕ)).d n (n + 1) b) = 0 := by
    intro p
    induction p with
    | zero =>
        intro _
        refine ⟨0, ?_⟩
        intro i s his hi
        omega
    | succ p ih =>
        intro hpN
        have hpN' : p < n + 1 := by omega
        obtain ⟨b, hb⟩ := ih (by omega)
        let r := z - (K.total (ComplexShape.up ℕ)).d n (n + 1) b
        have hdd : (K.total (ComplexShape.up ℕ)).d (n + 1) (n + 2)
            ((K.total (ComplexShape.up ℕ)).d n (n + 1) b) = 0 := by
          have h := ConcreteCategory.congr_hom
            ((K.total (ComplexShape.up ℕ)).d_comp_d n (n + 1) (n + 2)) b
          exact h
        have hr : (K.total (ComplexShape.up ℕ)).d (n + 1) (n + 2) r = 0 := by
          dsimp [r]
          rw [map_sub, hz, hdd, sub_zero]
        let q := n + 1 - p
        have hq : q ≠ 0 := by dsimp [q]; omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hq
        have hpqt : p + (t + 1) = n + 1 := by dsimp [q] at ht; omega
        let x := totalπ K p (t + 1) (n + 1) hpqt r
        have hx : (K.X p).d (t + 1) (t + 2) x = 0 := by
          cases p with
          | zero =>
            have ht' : t = n := by omega
            subst t
            have h := d_apply_totalπ_zero K (n + 1) r
            rw [hr] at h
            simpa only [map_zero] using h.symm
          | succ k =>
            have h := d_apply_totalπ_succ K k (t + 1) (n + 1) (by omega) r
            rw [hr, hb k (t + 2) (by omega) (by omega)] at h
            have hs :
                (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
                    (ComplexShape.up ℕ) (k + 1, t + 1) •
                  (K.X (k + 1)).d (t + 1) (t + 2) x = 0 := by
              simpa only [map_zero, smul_zero, add_zero] using h.symm
            apply smul_left_cancel
              ((ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
                (ComplexShape.up ℕ) (k + 1, t + 1))
            simpa only [smul_zero] using hs
        obtain ⟨y, hy⟩ :=
          (cochain_exactAt_succ_iff (K.X p) t).1 (hK p (t + 1))
            x hx
        let u := (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (p, t)
        have hpt : p + t = n := by omega
        let c : (K.total (ComplexShape.up ℕ)).X n :=
          K.ιTotal (ComplexShape.up ℕ) p t n hpt (u⁻¹ • y)
        have hcCoord : ∀ j s (hjs : j + s = n), j < p →
            totalπ K j s n hjs c = 0 := by
          intro j s hjs hjp
          dsimp [c]
          apply totalπ_ιTotal_apply_ne
          exact Or.inl (by omega)
        have hboundaryBelow : ∀ i s (his : i + s = n + 1) (hi : i < p),
            totalπ K i s (n + 1) his
              ((K.total (ComplexShape.up ℕ)).d n (n + 1) c) = 0 := by
          intro i s his hi
          cases s with
          | zero => omega
          | succ v =>
            cases i with
            | zero =>
              have hv : v = n := by omega
              subst v
              have h := d_apply_totalπ_zero K n c
              rw [hcCoord 0 n (by omega) (by omega)] at h
              simpa only [map_zero] using h
            | succ j =>
              have h := d_apply_totalπ_succ K j v n (by omega) c
              rw [hcCoord (j + 1) v (by omega) (by omega),
                hcCoord j (v + 1) (by omega) (by omega)] at h
              simpa only [map_zero, smul_zero, add_zero] using h
        have hboundaryCurrent :
            totalπ K p (t + 1) (n + 1) (by omega)
              ((K.total (ComplexShape.up ℕ)).d n (n + 1) c) =
                x := by
          cases p with
          | zero =>
            have ht : t = n := by omega
            subst t
            have h := d_apply_totalπ_zero K n c
            rw [totalπ_ιTotal_apply_self] at h
            dsimp [u] at h
            simpa [map_zsmul, hy] using h
          | succ k =>
            have h := d_apply_totalπ_succ K k t n (by omega) c
            rw [totalπ_ιTotal_apply_self,
              totalπ_ιTotal_apply_ne _ _ _ _ _ _ _ _ (Or.inl (by omega))] at h
            dsimp [u] at h
            simpa [map_zsmul, hy, smul_smul] using h
        refine ⟨b + c, ?_⟩
        intro i s his hi
        by_cases hip : i < p
        · have hbi := hb i s his hip
          have hci := hboundaryBelow i s his hip
          simpa only [map_sub, map_add, hci, add_zero] using hbi
        · have hip' : i = p := by omega
          subst i
          have hs : s = t + 1 := by omega
          subst s
          dsimp [r, x] at hboundaryCurrent ⊢
          have hboundaryCurrent' :
              totalπ K p (t + 1) (n + 1) his
                  ((K.total (ComplexShape.up ℕ)).d n (n + 1) c) =
                totalπ K p (t + 1) (n + 1) his
                  (z - (K.total (ComplexShape.up ℕ)).d n (n + 1) b) := by
            simpa only using hboundaryCurrent
          simp only [map_sub, map_add] at hboundaryCurrent' ⊢
          rw [hboundaryCurrent']
          abel
  obtain ⟨b, hb⟩ := eliminate (n + 1) le_rfl
  let r := z - (K.total (ComplexShape.up ℕ)).d n (n + 1) b
  have hdd : (K.total (ComplexShape.up ℕ)).d (n + 1) (n + 2)
      ((K.total (ComplexShape.up ℕ)).d n (n + 1) b) = 0 := by
    exact ConcreteCategory.congr_hom
      ((K.total (ComplexShape.up ℕ)).d_comp_d n (n + 1) (n + 2)) b
  have hr : (K.total (ComplexShape.up ℕ)).d (n + 1) (n + 2) r = 0 := by
    dsimp [r]
    rw [map_sub, hz, hdd, sub_zero]
  have hlastCycle : (K.X (n + 1)).d 0 1
      (totalπ K (n + 1) 0 (n + 1) (by omega) r) = 0 := by
    have h := d_apply_totalπ_succ K n 0 (n + 1) (by omega) r
    have hbn : totalπ K n 1 (n + 1) (by omega) r = 0 := by
      exact hb n 1 (by omega) (by omega)
    rw [hr, hbn] at h
    have hs :
        (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
            (ComplexShape.up ℕ) (n + 1, 0) •
          (K.X (n + 1)).d 0 1
            (totalπ K (n + 1) 0 (n + 1) (by omega) r) = 0 := by
      simpa only [Nat.zero_add, Nat.add_zero, map_zero, smul_zero, add_zero] using h.symm
    apply smul_left_cancel
      ((ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (n + 1, 0))
    simpa only [smul_zero] using hs
  have hlast : totalπ K (n + 1) 0 (n + 1) (by omega) r = 0 :=
    eq_zero_of_exactAt_zero (K.X (n + 1)) (hK (n + 1) 0) _ hlastCycle
  have hrzero : r = 0 := by
    apply eq_zero_of_totalπ_eq_zero K (n + 1) r
    intro p q hpq
    by_cases hp : p < n + 1
    · exact hb p q hpq hp
    · have hp' : p = n + 1 := by omega
      subst p
      have hq : q = 0 := by omega
      subst q
      exact hlast
  refine ⟨b, ?_⟩
  dsimp [r] at hrzero
  exact (sub_eq_zero.mp hrzero).symm

set_option backward.isDefEq.respectTransparency false in
theorem total_exactAt_zero_of_columns_acyclic (K : Bicomplex.{u})
    (hK : ∀ p, (K.X p).Acyclic) :
    (K.total (ComplexShape.up ℕ)).ExactAt 0 := by
  rw [(K.total (ComplexShape.up ℕ)).exactAt_iff' 0 0 1 (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro z hz
  have hzCoordCycle : (K.X 0).d 0 1 (totalπ K 0 0 0 (by omega) z) = 0 := by
    change (K.total (ComplexShape.up ℕ)).d 0 1 z = 0 at hz
    have h := d_apply_totalπ_zero K 0 z
    rw [hz] at h
    simpa only [map_zero] using h.symm
  have hzCoord : totalπ K 0 0 0 (by omega) z = 0 :=
    eq_zero_of_exactAt_zero (K.X 0) (hK 0 0) _ hzCoordCycle
  have hzero : z = 0 := by
    apply eq_zero_of_totalπ_eq_zero K 0 z
    intro p q hpq
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact hzCoord
  refine ⟨0, ?_⟩
  change (K.total (ComplexShape.up ℕ)).d 0 0 0 = z
  rw [map_zero, hzero]

theorem total_acyclic_of_columns_acyclic (K : Bicomplex.{u})
    (hK : ∀ p, (K.X p).Acyclic) :
    (K.total (ComplexShape.up ℕ)).Acyclic := by
  rw [HomologicalComplex.acyclic_iff]
  intro i
  cases i with
  | zero => exact total_exactAt_zero_of_columns_acyclic K hK
  | succ n => exact total_exactAt_succ_of_columns_acyclic K hK n

set_option backward.isDefEq.respectTransparency false in
noncomputable def cycleElement (S : ShortComplex AddCommGrpCat.{u})
    (z : S.X₂) (hz : S.g z = 0) [S.HasLeftHomology] : S.cycles := by
  let k := elementHom S.X₂ z
  have hk : k ≫ S.g = 0 := by
    apply ((isIso_iff_bijective
      (AddCommGrpCat.coyonedaObjIsoForget.hom.app S.X₃)).1 (by infer_instance)).1
    change elementValue S.X₃ (k ≫ S.g) = elementValue S.X₃ 0
    dsimp only [k]
    rw [elementHom_comp_value]
    simpa only [elementValue_zero] using hz
  exact elementValue S.cycles (S.liftCycles k hk)

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma cycleElement_iCycles (S : ShortComplex AddCommGrpCat.{u})
    (z : S.X₂) (hz : S.g z = 0) [S.HasLeftHomology] :
    S.iCycles (cycleElement S z hz) = z := by
  dsimp [cycleElement]
  rw [← elementHom_comp_value]
  rw [elementHom_elementValue]
  rw [S.liftCycles_i]
  exact elementHom_value _ _

set_option backward.isDefEq.respectTransparency false in
lemma exists_boundary_of_cycle_class_eq_zero
    (S : ShortComplex AddCommGrpCat.{u}) [S.HasHomology]
    (z : S.cycles) (hz : S.homologyπ z = 0) :
    ∃ x : S.X₁, S.f x = S.iCycles z := by
  let Q := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
  have hQ : Q.Exact := Q.exact_of_g_is_cokernel S.homologyIsCokernel
  rw [ShortComplex.ab_exact_iff] at hQ
  obtain ⟨x, hx⟩ := hQ z hz
  refine ⟨x, ?_⟩
  change S.toCycles x = z at hx
  have hi := congrArg (fun y => S.iCycles y) hx
  simpa only [← ConcreteCategory.comp_apply, S.toCycles_i] using hi

lemma homologyπ_surjective (S : ShortComplex AddCommGrpCat.{u}) [S.HasHomology] :
    Function.Surjective (S.homologyπ : S.cycles → S.homology) :=
  (AddCommGrpCat.epi_iff_surjective
    (S.homologyπ : S.cycles ⟶ S.homology)).1 (by infer_instance)

set_option backward.isDefEq.respectTransparency false in
lemma exists_cycle_preimage_of_quasiIso
    {S₁ S₂ : ShortComplex AddCommGrpCat.{u}} [S₁.HasHomology] [S₂.HasHomology]
    (φ : S₁ ⟶ S₂) [ShortComplex.QuasiIso φ]
    (z₂ : S₂.X₂) (hz₂ : S₂.g z₂ = 0) :
    ∃ z₁ : S₁.X₂, S₁.g z₁ = 0 ∧
      ∃ b₂ : S₂.X₁, φ.τ₂ z₁ - z₂ = S₂.f b₂ := by
  let c₂ := cycleElement S₂ z₂ hz₂
  let h₁ : S₁.homology :=
    inv (ShortComplex.homologyMap φ) (S₂.homologyπ c₂)
  obtain ⟨c₁, hc₁⟩ := homologyπ_surjective S₁ h₁
  have hnat := ConcreteCategory.congr_hom
    (ShortComplex.homologyπ_naturality φ) c₁
  change ShortComplex.homologyMap φ (S₁.homologyπ c₁) =
    S₂.homologyπ (ShortComplex.cyclesMap φ c₁) at hnat
  have himage : ShortComplex.homologyMap φ (S₁.homologyπ c₁) =
      S₂.homologyπ c₂ := by
    rw [hc₁]
    exact Iso.inv_hom_id_apply (asIso (ShortComplex.homologyMap φ)) _
  have hclass : S₂.homologyπ (ShortComplex.cyclesMap φ c₁ - c₂) = 0 := by
    rw [map_sub, ← hnat, himage, sub_self]
  obtain ⟨b₂, hb₂⟩ := exists_boundary_of_cycle_class_eq_zero S₂
    (ShortComplex.cyclesMap φ c₁ - c₂) hclass
  let z₁ := S₁.iCycles c₁
  have hz₁ : S₁.g z₁ = 0 := by
    have h := ConcreteCategory.congr_hom S₁.iCycles_g c₁
    change S₁.g (S₁.iCycles c₁) = 0 at h
    exact h
  refine ⟨z₁, hz₁, b₂, ?_⟩
  have hmap := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c₁
  change S₂.iCycles (ShortComplex.cyclesMap φ c₁) = φ.τ₂ (S₁.iCycles c₁) at hmap
  calc
    φ.τ₂ z₁ - z₂ =
        S₂.iCycles (ShortComplex.cyclesMap φ c₁) - S₂.iCycles c₂ := by
          rw [hmap, cycleElement_iCycles]
    _ = S₂.iCycles (ShortComplex.cyclesMap φ c₁ - c₂) := by rw [map_sub]
    _ = S₂.f b₂ := hb₂.symm

set_option backward.isDefEq.respectTransparency false in
lemma exists_boundary_of_quasiIso
    {S₁ S₂ : ShortComplex AddCommGrpCat.{u}} [S₁.HasHomology] [S₂.HasHomology]
    (φ : S₁ ⟶ S₂) [ShortComplex.QuasiIso φ]
    (z₁ : S₁.X₂) (hz₁ : S₁.g z₁ = 0)
    (b₂ : S₂.X₁) (hb₂ : φ.τ₂ z₁ = S₂.f b₂) :
    ∃ b₁ : S₁.X₁, S₁.f b₁ = z₁ := by
  let c₁ := cycleElement S₁ z₁ hz₁
  have hcycles : ShortComplex.cyclesMap φ c₁ = S₂.toCycles b₂ := by
    apply (AddCommGrpCat.mono_iff_injective S₂.iCycles).1 inferInstance
    have hmap := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c₁
    have hboundary := ConcreteCategory.congr_hom S₂.toCycles_i b₂
    change S₂.iCycles (ShortComplex.cyclesMap φ c₁) = φ.τ₂ (S₁.iCycles c₁) at hmap
    change S₂.iCycles (S₂.toCycles b₂) = S₂.f b₂ at hboundary
    rw [hmap, cycleElement_iCycles, hb₂, hboundary]
  have hmapzero : ShortComplex.homologyMap φ (S₁.homologyπ c₁) = 0 := by
    have hnat := ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality φ) c₁
    change ShortComplex.homologyMap φ (S₁.homologyπ c₁) =
      S₂.homologyπ (ShortComplex.cyclesMap φ c₁) at hnat
    rw [hnat, hcycles]
    have hzero := ConcreteCategory.congr_hom S₂.toCycles_comp_homologyπ b₂
    change S₂.homologyπ (S₂.toCycles b₂) = 0 at hzero
    exact hzero
  have hclass : S₁.homologyπ c₁ = 0 := by
    apply (AddCommGrpCat.mono_iff_injective
      (ShortComplex.homologyMap φ)).1 inferInstance
    simpa only [map_zero] using hmapzero
  obtain ⟨b₁, hb₁⟩ := exists_boundary_of_cycle_class_eq_zero S₁ c₁ hclass
  refine ⟨b₁, ?_⟩
  dsimp only [c₁] at hb₁
  rw [cycleElement_iCycles] at hb₁
  exact hb₁

open HomologicalComplex

set_option backward.isDefEq.respectTransparency false in
noncomputable def fiberAug {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) : K.X 0 ⟶ homotopyCofiber.X f 0 :=
  K.d 0 1 ≫ homotopyCofiber.inlX f 1 0 (by simp) +
    (-f.f 0) ≫ homotopyCofiber.inrX f 0

@[reassoc]
lemma fiberAug_fstX {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) :
    fiberAug f ≫ homotopyCofiber.fstX f 0 1 (by simp) = K.d 0 1 := by
  dsimp only [fiberAug]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc]
  simp

@[reassoc]
lemma fiberAug_sndX {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) :
    fiberAug f ≫ homotopyCofiber.sndX f 0 = -f.f 0 := by
  dsimp only [fiberAug]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc]
  simp

lemma fiberAug_d {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) :
    fiberAug f ≫ (homotopyCofiber f).d 0 1 = 0 := by
  change fiberAug f ≫ homotopyCofiber.d f 0 1 = 0
  apply homotopyCofiber.ext_to_X f 1 2 (by simp)
  · simp only [zero_comp]
    rw [Category.assoc, homotopyCofiber.d_fstX f 0 1 2 (by simp) (by simp)]
    simp only [← Category.assoc, Preadditive.comp_neg, fiberAug_fstX,
      K.d_comp_d, neg_zero]
  · simp only [zero_comp]
    rw [Category.assoc, homotopyCofiber.d_sndX f 0 1 (by simp)]
    rw [Preadditive.comp_add, fiberAug_fstX_assoc, fiberAug_sndX_assoc]
    rw [Preadditive.neg_comp, ← f.comm 0 1]
    simp

noncomputable def fullFiber {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) : CochainComplex AddCommGrpCat.{u} ℕ :=
  CochainComplex.augment (homotopyCofiber f) (fiberAug f) (fiberAug_d f)

lemma homotopyCofiber_element_ext {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel i j)
    (x y : (homotopyCofiber f).X i)
    (hfst : homotopyCofiber.fstX f i j hij x =
      homotopyCofiber.fstX f i j hij y)
    (hsnd : homotopyCofiber.sndX f i x = homotopyCofiber.sndX f i y) : x = y := by
  have hfstHom : elementHom ((homotopyCofiber f).X i) x ≫
        homotopyCofiber.fstX f i j hij =
      elementHom ((homotopyCofiber f).X i) y ≫
        homotopyCofiber.fstX f i j hij := by
    apply ((isIso_iff_bijective
      (AddCommGrpCat.coyonedaObjIsoForget.hom.app (K.X j))).1 (by infer_instance)).1
    change elementValue (K.X j)
        (elementHom ((homotopyCofiber f).X i) x ≫ homotopyCofiber.fstX f i j hij) =
      elementValue (K.X j)
        (elementHom ((homotopyCofiber f).X i) y ≫ homotopyCofiber.fstX f i j hij)
    rw [elementHom_comp_value, elementHom_comp_value]
    convert hfst using 1 <;> rfl
  have hsndHom : elementHom ((homotopyCofiber f).X i) x ≫
        homotopyCofiber.sndX f i =
      elementHom ((homotopyCofiber f).X i) y ≫
        homotopyCofiber.sndX f i := by
    apply ((isIso_iff_bijective
      (AddCommGrpCat.coyonedaObjIsoForget.hom.app (L.X i))).1 (by infer_instance)).1
    change elementValue (L.X i)
        (elementHom ((homotopyCofiber f).X i) x ≫ homotopyCofiber.sndX f i) =
      elementValue (L.X i)
        (elementHom ((homotopyCofiber f).X i) y ≫ homotopyCofiber.sndX f i)
    rw [elementHom_comp_value, elementHom_comp_value]
    convert hsnd using 1 <;> rfl
  have hhom : elementHom ((homotopyCofiber f).X i) x =
      elementHom ((homotopyCofiber f).X i) y :=
    homotopyCofiber.ext_to_X f i j hij hfstHom hsndHom
  have hvalue := congrArg (elementValue ((homotopyCofiber f).X i)) hhom
  simpa only [elementHom_value] using hvalue

set_option maxHeartbeats 800000 in
theorem fullFiber_exactAt_succ_of_quasiIso
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    [QuasiIso f] (n : ℕ) : (fullFiber f).ExactAt (n + 1) := by
  rw [cochain_exactAt_succ_iff]
  intro w hw
  change (homotopyCofiber f).X n at w
  change (homotopyCofiber f).d n (n + 1) w = 0 at hw
  let a := homotopyCofiber.fstX f n (n + 1) (by simp) w
  let b := homotopyCofiber.sndX f n w
  have ha : K.d (n + 1) (n + 2) a = 0 := by
    have h := ConcreteCategory.congr_hom
      (homotopyCofiber.d_fstX f n (n + 1) (n + 2) (by simp) (by simp)) w
    change homotopyCofiber.fstX f (n + 1) (n + 2) (by simp)
        ((homotopyCofiber f).d n (n + 1) w) =
      -K.d (n + 1) (n + 2) a at h
    rw [hw] at h
    have hzero : homotopyCofiber.fstX f (n + 1) (n + 2) (by simp) 0 = 0 := by
      exact map_zero _
    have hneg : -K.d (n + 1) (n + 2) a = 0 := h.symm.trans hzero
    exact neg_eq_zero.mp hneg
  have hab : f.f (n + 1) a + L.d n (n + 1) b = 0 := by
    have h := ConcreteCategory.congr_hom
      (homotopyCofiber.d_sndX f n (n + 1) (by simp)) w
    change homotopyCofiber.sndX f (n + 1)
        ((homotopyCofiber f).d n (n + 1) w) =
      f.f (n + 1) a + L.d n (n + 1) b at h
    rw [hw] at h
    have hzero : homotopyCofiber.sndX f (n + 1) 0 = 0 := by
      exact map_zero _
    exact h.symm.trans hzero
  let φnext := (shortComplexFunctor' AddCommGrpCat.{u} (ComplexShape.up ℕ)
    n (n + 1) (n + 2)).map f
  haveI : ShortComplex.QuasiIso φnext := by
    apply (quasiIsoAt_iff' f n (n + 1) (n + 2) (by simp) (by simp)).1
    exact (quasiIso_iff f).1 (by infer_instance) (n + 1)
  have hfa : f.f (n + 1) a = L.d n (n + 1) (-b) := by
    simpa only [map_neg, neg_smul, one_smul] using
      (eq_neg_of_add_eq_zero_left hab)
  obtain ⟨c, hc⟩ := exists_boundary_of_quasiIso φnext a ha (-b) hfa
  change K.d n (n + 1) c = a at hc
  let c' : K.X n := c
  have hc' : K.d n (n + 1) c' = a := hc
  have hbc : L.d n (n + 1) (b + f.f n c') = 0 := by
    have hcomm := ConcreteCategory.congr_hom (f.comm n (n + 1)) c'
    change L.d n (n + 1) (f.f n c') = f.f (n + 1) (K.d n (n + 1) c') at hcomm
    rw [map_add, hcomm, hc']
    simpa only [add_comm] using hab
  let prev := (ComplexShape.up ℕ).prev n
  let φcurrent := (shortComplexFunctor' AddCommGrpCat.{u} (ComplexShape.up ℕ)
    prev n (n + 1)).map f
  haveI : ShortComplex.QuasiIso φcurrent := by
    apply (quasiIsoAt_iff' f prev n (n + 1) rfl (by simp)).1
    exact (quasiIso_iff f).1 (by infer_instance) n
  obtain ⟨x, hx, y, hy⟩ :=
    exists_cycle_preimage_of_quasiIso φcurrent (b + f.f n c') hbc
  change K.d n (n + 1) x = 0 at hx
  change f.f n x - (b + f.f n c') = L.d prev n y at hy
  let x' : K.X n := x
  have hx' : K.d n (n + 1) x' = 0 := hx
  let y' : L.X prev := y
  have hy' : f.f n x' - (b + f.f n c') = L.d prev n y' := hy
  cases n with
  | zero =>
      have hd : L.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := by
        apply L.shape
        simp
      rw [hd] at hy'
      have hzeroMap : (0 : L.X ((ComplexShape.up ℕ).prev 0) ⟶ L.X 0) y' = 0 := rfl
      have hyzero : f.f 0 x' - (b + f.f 0 c') = 0 := hy'.trans hzeroMap
      refine ⟨c' - x', ?_⟩
      change fiberAug f (c' - x') = w
      apply homotopyCofiber_element_ext f 0 1 (by simp)
      · rw [← ConcreteCategory.comp_apply, fiberAug_fstX]
        dsimp only [a]
        rw [map_sub, hc', hx', sub_zero]
      · rw [← ConcreteCategory.comp_apply, fiberAug_sndX]
        dsimp only [b]
        rw [map_sub]
        change -(f.f 0 c') - -(f.f 0 x') = b
        rw [sub_eq_zero] at hyzero
        rw [hyzero]
        abel
  | succ k =>
      have hp : (ComplexShape.up ℕ).prev (k + 1) = k := by simp
      let yk : L.X k := (L.XIsoOfEq hp).hom y'
      have hyk : f.f (k + 1) x' - (b + f.f (k + 1) c') =
          L.d k (k + 1) yk := by
        have hd := ConcreteCategory.congr_hom
          (L.XIsoOfEq_hom_comp_d hp (k + 1)) y'
        change L.d k (k + 1) yk =
          L.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1) y' at hd
        exact hy'.trans hd.symm
      let hkrel : (ComplexShape.up ℕ).Rel k (k + 1) := by simp
      let v : (homotopyCofiber f).X k :=
        (x' - c') |> fun z =>
          homotopyCofiber.inlX f (k + 1) k hkrel z +
            homotopyCofiber.inrX f k (-yk)
      refine ⟨v, ?_⟩
      change (homotopyCofiber f).d k (k + 1) v = w
      apply homotopyCofiber_element_ext f (k + 1) (k + 2) (by simp)
      · have hvfst : homotopyCofiber.fstX f k (k + 1) hkrel v = x' - c' := by
          dsimp only [v]
          rw [map_add, map_sub, map_neg]
          have hix := ConcreteCategory.congr_hom
            (homotopyCofiber.inlX_fstX f (k + 1) k hkrel) x'
          have hic := ConcreteCategory.congr_hom
            (homotopyCofiber.inlX_fstX f (k + 1) k hkrel) c'
          have hir := ConcreteCategory.congr_hom
            (homotopyCofiber.inrX_fstX f k (k + 1) hkrel) yk
          change homotopyCofiber.fstX f k (k + 1) hkrel
              (homotopyCofiber.inlX f (k + 1) k hkrel x') = x' at hix
          change homotopyCofiber.fstX f k (k + 1) hkrel
              (homotopyCofiber.inlX f (k + 1) k hkrel c') = c' at hic
          change homotopyCofiber.fstX f k (k + 1) hkrel
              (homotopyCofiber.inrX f k yk) = 0 at hir
          rw [map_sub, map_neg]
          rw [hix, hic, hir]
          simp
        have hd := ConcreteCategory.congr_hom
          (homotopyCofiber.d_fstX f k (k + 1) (k + 2) (by simp) (by simp)) v
        change homotopyCofiber.fstX f (k + 1) (k + 2) (by simp)
            ((homotopyCofiber f).d k (k + 1) v) =
          -K.d (k + 1) (k + 2)
            (homotopyCofiber.fstX f k (k + 1) hkrel v) at hd
        rw [hd, hvfst, map_sub, hx', hc']
        dsimp only [a]
        simp
      · have hvfst : homotopyCofiber.fstX f k (k + 1) hkrel v = x' - c' := by
          dsimp only [v]
          rw [map_add, map_sub, map_neg]
          have hix := ConcreteCategory.congr_hom
            (homotopyCofiber.inlX_fstX f (k + 1) k hkrel) x'
          have hic := ConcreteCategory.congr_hom
            (homotopyCofiber.inlX_fstX f (k + 1) k hkrel) c'
          have hir := ConcreteCategory.congr_hom
            (homotopyCofiber.inrX_fstX f k (k + 1) hkrel) yk
          change homotopyCofiber.fstX f k (k + 1) hkrel
              (homotopyCofiber.inlX f (k + 1) k hkrel x') = x' at hix
          change homotopyCofiber.fstX f k (k + 1) hkrel
              (homotopyCofiber.inlX f (k + 1) k hkrel c') = c' at hic
          change homotopyCofiber.fstX f k (k + 1) hkrel
              (homotopyCofiber.inrX f k yk) = 0 at hir
          rw [map_sub, map_neg]
          rw [hix, hic, hir]
          simp
        have hvsnd : homotopyCofiber.sndX f k v = -yk := by
          dsimp only [v]
          rw [map_add, map_sub, map_neg]
          have hix := ConcreteCategory.congr_hom
            (homotopyCofiber.inlX_sndX f (k + 1) k hkrel) x'
          have hic := ConcreteCategory.congr_hom
            (homotopyCofiber.inlX_sndX f (k + 1) k hkrel) c'
          have hir := ConcreteCategory.congr_hom
            (homotopyCofiber.inrX_sndX f k) yk
          change homotopyCofiber.sndX f k
              (homotopyCofiber.inlX f (k + 1) k hkrel x') = 0 at hix
          change homotopyCofiber.sndX f k
              (homotopyCofiber.inlX f (k + 1) k hkrel c') = 0 at hic
          change homotopyCofiber.sndX f k
              (homotopyCofiber.inrX f k yk) = yk at hir
          rw [map_sub, map_neg]
          rw [hix, hic, hir]
          simp
        have hd := ConcreteCategory.congr_hom
          (homotopyCofiber.d_sndX f k (k + 1) (by simp)) v
        change homotopyCofiber.sndX f (k + 1)
            ((homotopyCofiber f).d k (k + 1) v) =
          f.f (k + 1) (homotopyCofiber.fstX f k (k + 1) hkrel v) +
            L.d k (k + 1) (homotopyCofiber.sndX f k v) at hd
        rw [hd, hvfst, hvsnd, map_sub, map_neg]
        dsimp only [b]
        have hrewrite : f.f (k + 1) x' =
            b + f.f (k + 1) c' + L.d k (k + 1) yk := by
          rw [sub_eq_iff_eq_add] at hyk
          simpa only [add_comm, add_left_comm, add_assoc] using hyk
        rw [hrewrite]
        abel

set_option backward.isDefEq.respectTransparency false in
theorem fullFiber_exactAt_zero_of_quasiIso
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    [QuasiIso f] : (fullFiber f).ExactAt 0 := by
  rw [(fullFiber f).exactAt_iff' 0 0 1 (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro z hz
  change fiberAug f z = 0 at hz
  have hzK : K.d 0 1 z = 0 := by
    have h := ConcreteCategory.congr_hom (fiberAug_fstX f) z
    change homotopyCofiber.fstX f 0 1 (by simp) (fiberAug f z) = K.d 0 1 z at h
    rw [hz] at h
    have hzero : homotopyCofiber.fstX f 0 1 (by simp) 0 = 0 := map_zero _
    exact h.symm.trans hzero
  have hzf : f.f 0 z = 0 := by
    have h := ConcreteCategory.congr_hom (fiberAug_sndX f) z
    change homotopyCofiber.sndX f 0 (fiberAug f z) = -(f.f 0 z) at h
    rw [hz] at h
    have hzero : homotopyCofiber.sndX f 0 0 = 0 := map_zero _
    have hneg : -(f.f 0 z) = 0 := h.symm.trans hzero
    exact neg_eq_zero.mp hneg
  let φzero := (shortComplexFunctor' AddCommGrpCat.{u} (ComplexShape.up ℕ)
    0 0 1).map f
  haveI : ShortComplex.QuasiIso φzero := by
    apply (CochainComplex.quasiIsoAt₀_iff f).1
    exact (quasiIso_iff f).1 (by infer_instance) 0
  obtain ⟨b, hb⟩ := exists_boundary_of_quasiIso φzero z hzK
    (0 : (L.sc' 0 0 1).X₁) (by
      change f.f 0 z = L.d 0 0 0
      rw [hzf, map_zero])
  change K.d 0 0 b = z at hb
  rw [K.shape 0 0 (by simp)] at hb
  have hz0 : z = 0 := hb.symm.trans (by rfl)
  refine ⟨0, ?_⟩
  change (fullFiber f).d 0 0 0 = z
  rw [map_zero, hz0]

theorem fullFiber_acyclic_of_quasiIso
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    [QuasiIso f] : (fullFiber f).Acyclic := by
  rw [HomologicalComplex.acyclic_iff]
  intro n
  cases n with
  | zero => exact fullFiber_exactAt_zero_of_quasiIso f
  | succ n => exact fullFiber_exactAt_succ_of_quasiIso f n

noncomputable def coneMapX {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (n : ℕ) :
    homotopyCofiber.X f n ⟶ homotopyCofiber.X g n :=
  homotopyCofiber.fstX f n (n + 1) (by simp) ≫ a.f (n + 1) ≫
      homotopyCofiber.inlX g (n + 1) n (by simp) +
    homotopyCofiber.sndX f n ≫ b.f n ≫ homotopyCofiber.inrX g n

@[reassoc]
lemma coneMapX_fstX {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (n : ℕ) :
    coneMapX f g a b n ≫ homotopyCofiber.fstX g n (n + 1) (by simp) =
      homotopyCofiber.fstX f n (n + 1) (by simp) ≫ a.f (n + 1) := by
  dsimp only [coneMapX]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc,
    homotopyCofiber.inlX_fstX, Category.assoc, Category.assoc,
    homotopyCofiber.inrX_fstX]
  simp

@[reassoc]
lemma coneMapX_sndX {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (n : ℕ) :
    coneMapX f g a b n ≫ homotopyCofiber.sndX g n =
      homotopyCofiber.sndX f n ≫ b.f n := by
  dsimp only [coneMapX]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc,
    homotopyCofiber.inlX_sndX, Category.assoc, Category.assoc,
    homotopyCofiber.inrX_sndX]
  simp

noncomputable def coneMap {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (h : f ≫ b = a ≫ g) : homotopyCofiber f ⟶ homotopyCofiber g where
  f n := coneMapX f g a b n
  comm' n m hnm := by
    have hm : m = n + 1 := by simpa using hnm.symm
    subst m
    change coneMapX f g a b n ≫ homotopyCofiber.d g n (n + 1) =
      homotopyCofiber.d f n (n + 1) ≫ coneMapX f g a b (n + 1)
    apply homotopyCofiber.ext_to_X g (n + 1) (n + 1 + 1) (by simp)
    · calc
        (coneMapX f g a b n ≫ homotopyCofiber.d g n (n + 1)) ≫
              homotopyCofiber.fstX g (n + 1) (n + 1 + 1) (by simp) =
            coneMapX f g a b n ≫
              (homotopyCofiber.d g n (n + 1) ≫
                homotopyCofiber.fstX g (n + 1) (n + 1 + 1) (by simp)) :=
          Category.assoc _ _ _
        _ = coneMapX f g a b n ≫
              (-homotopyCofiber.fstX g n (n + 1) (by simp) ≫
                K'.d (n + 1) (n + 1 + 1)) := by
          rw [homotopyCofiber.d_fstX g n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        _ = -(homotopyCofiber.fstX f n (n + 1) (by simp) ≫ a.f (n + 1)) ≫
              K'.d (n + 1) (n + 1 + 1) := by
          simp only [← Category.assoc, Preadditive.comp_neg, coneMapX_fstX]
        _ = (-homotopyCofiber.fstX f n (n + 1) (by simp) ≫
              K.d (n + 1) (n + 1 + 1)) ≫ a.f (n + 1 + 1) := by
          simp only [Preadditive.neg_comp, Category.assoc, a.comm]
        _ = (homotopyCofiber.d f n (n + 1) ≫
              homotopyCofiber.fstX f (n + 1) (n + 1 + 1) (by simp)) ≫
              a.f (n + 1 + 1) := by
          rw [homotopyCofiber.d_fstX f n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        _ = homotopyCofiber.d f n (n + 1) ≫
              (homotopyCofiber.fstX f (n + 1) (n + 1 + 1) (by simp) ≫
                a.f (n + 1 + 1)) := Category.assoc _ _ _
        _ = homotopyCofiber.d f n (n + 1) ≫
              (coneMapX f g a b (n + 1) ≫
                homotopyCofiber.fstX g (n + 1) (n + 1 + 1) (by simp)) := by
          rw [coneMapX_fstX]
        _ = (homotopyCofiber.d f n (n + 1) ≫ coneMapX f g a b (n + 1)) ≫
              homotopyCofiber.fstX g (n + 1) (n + 1 + 1) (by simp) :=
          (Category.assoc _ _ _).symm
    ·
      have hn := congrArg (fun q => q.f (n + 1)) h
      change f.f (n + 1) ≫ b.f (n + 1) = a.f (n + 1) ≫ g.f (n + 1) at hn
      calc
        (coneMapX f g a b n ≫ homotopyCofiber.d g n (n + 1)) ≫
              homotopyCofiber.sndX g (n + 1) =
            coneMapX f g a b n ≫
              (homotopyCofiber.d g n (n + 1) ≫
                homotopyCofiber.sndX g (n + 1)) := Category.assoc _ _ _
        _ = coneMapX f g a b n ≫
              (homotopyCofiber.fstX g n (n + 1) (by simp) ≫ g.f (n + 1) +
                homotopyCofiber.sndX g n ≫ L'.d n (n + 1)) := by
          rw [homotopyCofiber.d_sndX g n (n + 1) (by simp)]
        _ = (homotopyCofiber.fstX f n (n + 1) (by simp) ≫ a.f (n + 1)) ≫
                g.f (n + 1) +
              (homotopyCofiber.sndX f n ≫ b.f n) ≫ L'.d n (n + 1) := by
          rw [Preadditive.comp_add, coneMapX_fstX_assoc, coneMapX_sndX_assoc]
          simp only [Category.assoc]
        _ = (homotopyCofiber.fstX f n (n + 1) (by simp) ≫ f.f (n + 1) +
              homotopyCofiber.sndX f n ≫ L.d n (n + 1)) ≫ b.f (n + 1) := by
          simp only [Preadditive.add_comp, Category.assoc, hn, b.comm]
        _ = (homotopyCofiber.d f n (n + 1) ≫
              homotopyCofiber.sndX f (n + 1)) ≫ b.f (n + 1) := by
          rw [homotopyCofiber.d_sndX f n (n + 1) (by simp)]
        _ = homotopyCofiber.d f n (n + 1) ≫
              (homotopyCofiber.sndX f (n + 1) ≫ b.f (n + 1)) :=
          Category.assoc _ _ _
        _ = homotopyCofiber.d f n (n + 1) ≫
              (coneMapX f g a b (n + 1) ≫ homotopyCofiber.sndX g (n + 1)) := by
          rw [coneMapX_sndX]
        _ = (homotopyCofiber.d f n (n + 1) ≫ coneMapX f g a b (n + 1)) ≫
              homotopyCofiber.sndX g (n + 1) := (Category.assoc _ _ _).symm

lemma fullFiberAug_naturality
    {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (h : f ≫ b = a ≫ g) :
    a.f 0 ≫ fiberAug g = fiberAug f ≫ coneMapX f g a b 0 := by
  apply homotopyCofiber.ext_to_X g 0 1 (by simp)
  · calc
      (a.f 0 ≫ fiberAug g) ≫ homotopyCofiber.fstX g 0 1 (by simp) =
          a.f 0 ≫ (fiberAug g ≫ homotopyCofiber.fstX g 0 1 (by simp)) :=
        Category.assoc _ _ _
      _ = a.f 0 ≫ K'.d 0 1 := by rw [fiberAug_fstX]
      _ = K.d 0 1 ≫ a.f 1 := a.comm 0 1
      _ = (fiberAug f ≫ homotopyCofiber.fstX f 0 1 (by simp)) ≫ a.f 1 := by
        rw [fiberAug_fstX]
      _ = fiberAug f ≫
          (homotopyCofiber.fstX f 0 1 (by simp) ≫ a.f 1) := Category.assoc _ _ _
      _ = fiberAug f ≫
          (coneMapX f g a b 0 ≫ homotopyCofiber.fstX g 0 1 (by simp)) := by
        rw [coneMapX_fstX]
      _ = (fiberAug f ≫ coneMapX f g a b 0) ≫
          homotopyCofiber.fstX g 0 1 (by simp) := (Category.assoc _ _ _).symm
  ·
    have hzero := congrArg (fun q => q.f 0) h
    change f.f 0 ≫ b.f 0 = a.f 0 ≫ g.f 0 at hzero
    calc
      (a.f 0 ≫ fiberAug g) ≫ homotopyCofiber.sndX g 0 =
          a.f 0 ≫ (fiberAug g ≫ homotopyCofiber.sndX g 0) := Category.assoc _ _ _
      _ = a.f 0 ≫ (-g.f 0) := by rw [fiberAug_sndX]
      _ = -(f.f 0 ≫ b.f 0) := by rw [Preadditive.comp_neg, hzero]
      _ = (-f.f 0) ≫ b.f 0 := by rw [Preadditive.neg_comp]
      _ = (fiberAug f ≫ homotopyCofiber.sndX f 0) ≫ b.f 0 := by
        rw [fiberAug_sndX]
      _ = fiberAug f ≫ (homotopyCofiber.sndX f 0 ≫ b.f 0) := Category.assoc _ _ _
      _ = fiberAug f ≫ (coneMapX f g a b 0 ≫ homotopyCofiber.sndX g 0) := by
        rw [coneMapX_sndX]
      _ = (fiberAug f ≫ coneMapX f g a b 0) ≫ homotopyCofiber.sndX g 0 :=
        (Category.assoc _ _ _).symm

noncomputable def fullFiberMap
    {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (h : f ≫ b = a ≫ g) : fullFiber f ⟶ fullFiber g where
  f
    | 0 => a.f 0
    | n + 1 => coneMapX f g a b n
  comm' i j hij := by
    have hj : j = i + 1 := by simpa using hij.symm
    subst j
    cases i with
    | zero =>
        change a.f 0 ≫ fiberAug g = fiberAug f ≫ coneMapX f g a b 0
        exact fullFiberAug_naturality f g a b h
    | succ n =>
        change coneMapX f g a b n ≫ homotopyCofiber.d g n (n + 1) =
          homotopyCofiber.d f n (n + 1) ≫ coneMapX f g a b (n + 1)
        have hc := (coneMap f g a b h).comm n (n + 1)
        change coneMapX f g a b n ≫ homotopyCofiber.d g n (n + 1) =
          homotopyCofiber.d f n (n + 1) ≫ coneMapX f g a b (n + 1) at hc
        exact hc

lemma coneMapX_comp
    {K L K' L' K'' L'' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (k : K'' ⟶ L'')
    (a : K ⟶ K') (b : L ⟶ L') (a' : K' ⟶ K'') (b' : L' ⟶ L'')
    (n : ℕ) :
    coneMapX f g a b n ≫ coneMapX g k a' b' n =
      coneMapX f k (a ≫ a') (b ≫ b') n := by
  apply homotopyCofiber.ext_to_X k n (n + 1) (by simp)
  · rw [Category.assoc, coneMapX_fstX]
    rw [← Category.assoc, coneMapX_fstX]
    rw [Category.assoc, coneMapX_fstX]
    rfl
  · rw [Category.assoc, coneMapX_sndX]
    rw [← Category.assoc, coneMapX_sndX]
    rw [Category.assoc, coneMapX_sndX]
    rfl

lemma coneMapX_zero
    {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (n : ℕ) :
    coneMapX f g 0 0 n = 0 := by
  apply homotopyCofiber.ext_to_X g n (n + 1) (by simp)
  · simp only [coneMapX_fstX, HomologicalComplex.zero_f, comp_zero, zero_comp]
  · simp only [coneMapX_sndX, HomologicalComplex.zero_f, comp_zero, zero_comp]

lemma fullFiberMap_comp
    {K L K' L' K'' L'' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (k : K'' ⟶ L'')
    (a : K ⟶ K') (b : L ⟶ L') (a' : K' ⟶ K'') (b' : L' ⟶ L'')
    (h : f ≫ b = a ≫ g) (h' : g ≫ b' = a' ≫ k) :
    fullFiberMap f g a b h ≫ fullFiberMap g k a' b' h' =
      fullFiberMap f k (a ≫ a') (b ≫ b') (by
        calc
          f ≫ (b ≫ b') = (f ≫ b) ≫ b' := (Category.assoc _ _ _).symm
          _ = (a ≫ g) ≫ b' := by rw [h]
          _ = a ≫ (g ≫ b') := Category.assoc _ _ _
          _ = a ≫ (a' ≫ k) := by rw [h']
          _ = (a ≫ a') ≫ k := (Category.assoc _ _ _).symm) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      change coneMapX f g a b n ≫ coneMapX g k a' b' n =
        coneMapX f k (a ≫ a') (b ≫ b') n
      exact coneMapX_comp f g k a b a' b' n

lemma fullFiberMap_zero
    {K L K' L' : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (g : K' ⟶ L') (h : f ≫ 0 = 0 ≫ g) :
    fullFiberMap f g 0 0 h = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      change coneMapX f g 0 0 n = 0
      exact coneMapX_zero f g n

noncomputable def fullFiberBicomplex {K L : Bicomplex.{u}} (f : K ⟶ L) : Bicomplex.{u} where
  X p := fullFiber (f.f p)
  d p p' := if hp : (ComplexShape.up ℕ).Rel p p' then
      fullFiberMap (f.f p) (f.f p') (K.d p p') (L.d p p') (f.comm p p')
    else 0
  shape p p' hp := dif_neg hp
  d_comp_d' p p' p'' hp hp' := by
    simp only [dif_pos hp, dif_pos hp']
    rw [fullFiberMap_comp]
    have hK : K.d p p' ≫ K.d p' p'' = 0 := K.d_comp_d p p' p''
    have hL : L.d p p' ≫ L.d p' p'' = 0 := L.d_comp_d p p' p''
    have hz : f.f p ≫ 0 = 0 ≫ f.f p'' := by simp
    simpa only [hK, hL] using fullFiberMap_zero (f.f p) (f.f p'') hz

theorem fullFiberBicomplex_columns_acyclic_of_quasiIso
    {K L : Bicomplex.{u}} (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p)) (p : ℕ) :
    ((fullFiberBicomplex f).X p).Acyclic := by
  letI : QuasiIso (f.f p) := hf p
  exact fullFiber_acyclic_of_quasiIso (f.f p)

theorem fullFiberBicomplex_total_acyclic_of_quasiIso
    {K L : Bicomplex.{u}} (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p)) :
    ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).Acyclic :=
  total_acyclic_of_columns_acyclic (fullFiberBicomplex f)
    (fullFiberBicomplex_columns_acyclic_of_quasiIso f hf)

theorem shortComplex_quasiIso_of_element_conditions
    {S₁ S₂ : ShortComplex AddCommGrpCat.{u}} [S₁.HasHomology] [S₂.HasHomology]
    (φ : S₁ ⟶ S₂)
    (hsurj : ∀ (z₂ : S₂.X₂), S₂.g z₂ = 0 →
      ∃ z₁ : S₁.X₂, S₁.g z₁ = 0 ∧
        ∃ b₂ : S₂.X₁, φ.τ₂ z₁ - z₂ = S₂.f b₂)
    (hinj : ∀ (z₁ : S₁.X₂), S₁.g z₁ = 0 →
      ∀ (b₂ : S₂.X₁), φ.τ₂ z₁ = S₂.f b₂ →
        ∃ b₁ : S₁.X₁, S₁.f b₁ = z₁) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff]
  let H := ShortComplex.homologyMap φ
  have hHsurj : Function.Surjective H := by
    intro y
    obtain ⟨c₂, hc₂⟩ := homologyπ_surjective S₂ y
    let z₂ := S₂.iCycles c₂
    have hz₂ : S₂.g z₂ = 0 := by
      have h := ConcreteCategory.congr_hom S₂.iCycles_g c₂
      change S₂.g (S₂.iCycles c₂) = 0 at h
      exact h
    obtain ⟨z₁, hz₁, b₂, hb₂⟩ := hsurj z₂ hz₂
    let c₁ := cycleElement S₁ z₁ hz₁
    refine ⟨S₁.homologyπ c₁, ?_⟩
    have hnat := ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality φ) c₁
    change H (S₁.homologyπ c₁) =
      S₂.homologyπ (ShortComplex.cyclesMap φ c₁) at hnat
    rw [hnat, ← hc₂]
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hcycles : ShortComplex.cyclesMap φ c₁ - c₂ = S₂.toCycles b₂ := by
      apply (AddCommGrpCat.mono_iff_injective S₂.iCycles).1 inferInstance
      have hmap := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c₁
      have hboundary := ConcreteCategory.congr_hom S₂.toCycles_i b₂
      change S₂.iCycles (ShortComplex.cyclesMap φ c₁) =
        φ.τ₂ (S₁.iCycles c₁) at hmap
      change S₂.iCycles (S₂.toCycles b₂) = S₂.f b₂ at hboundary
      rw [map_sub, hmap, cycleElement_iCycles, hboundary]
      exact hb₂
    rw [hcycles]
    have hzero := ConcreteCategory.congr_hom S₂.toCycles_comp_homologyπ b₂
    change S₂.homologyπ (S₂.toCycles b₂) = 0 at hzero
    exact hzero
  have hHinj : Function.Injective H := by
    intro y y' hyy'
    apply sub_eq_zero.mp
    have hy : H (y - y') = 0 := by
      rw [map_sub, hyy', sub_self]
    obtain ⟨c₁, hc₁⟩ := homologyπ_surjective S₁ (y - y')
    have hnat := ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality φ) c₁
    change H (S₁.homologyπ c₁) =
      S₂.homologyπ (ShortComplex.cyclesMap φ c₁) at hnat
    have hmapzero : S₂.homologyπ (ShortComplex.cyclesMap φ c₁) = 0 := by
      rw [← hnat, hc₁, hy]
    obtain ⟨b₂, hb₂⟩ := exists_boundary_of_cycle_class_eq_zero S₂
      (ShortComplex.cyclesMap φ c₁) hmapzero
    let z₁ := S₁.iCycles c₁
    have hz₁ : S₁.g z₁ = 0 := by
      have h := ConcreteCategory.congr_hom S₁.iCycles_g c₁
      change S₁.g (S₁.iCycles c₁) = 0 at h
      exact h
    have hφ : φ.τ₂ z₁ = S₂.f b₂ := by
      have hmap := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c₁
      change S₂.iCycles (ShortComplex.cyclesMap φ c₁) =
        φ.τ₂ (S₁.iCycles c₁) at hmap
      exact hmap.symm.trans hb₂.symm
    obtain ⟨b₁, hb₁⟩ := hinj z₁ hz₁ b₂ hφ
    have hcycles : c₁ = S₁.toCycles b₁ := by
      apply (AddCommGrpCat.mono_iff_injective S₁.iCycles).1 inferInstance
      have hboundary := ConcreteCategory.congr_hom S₁.toCycles_i b₁
      change S₁.iCycles (S₁.toCycles b₁) = S₁.f b₁ at hboundary
      rw [hboundary, hb₁]
    rw [← hc₁, hcycles]
    have hzero := ConcreteCategory.congr_hom S₁.toCycles_comp_homologyπ b₁
    change S₁.homologyπ (S₁.toCycles b₁) = 0 at hzero
    exact hzero
  letI : Epi H := (AddCommGrpCat.epi_iff_surjective H).2 hHsurj
  letI : Mono H := (AddCommGrpCat.mono_iff_injective H).2 hHinj
  exact isIso_of_mono_of_epi H

theorem exists_cycle_preimage_zero_of_fullFiber_acyclic
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (hf : (fullFiber f).Acyclic) (z : L.X 0) (hz : L.d 0 1 z = 0) :
    ∃ x : K.X 0, K.d 0 1 x = 0 ∧ f.f 0 x = z := by
  let w : (fullFiber f).X 1 := homotopyCofiber.inrX f 0 z
  have hw : (fullFiber f).d 1 2 w = 0 := by
    change homotopyCofiber.d f 0 1 w = 0
    dsimp only [w]
    rw [← ConcreteCategory.comp_apply, homotopyCofiber.inrX_d]
    rw [ConcreteCategory.comp_apply, hz, map_zero]
  obtain ⟨v, hv⟩ :=
    (cochain_exactAt_succ_iff (fullFiber f) 0).1 (hf 1) w hw
  let vK : K.X 0 := v
  change fiberAug f vK = w at hv
  have hvfst := congrArg
    (fun y => homotopyCofiber.fstX f 0 1 (by simp) y) hv
  have hleftfst := ConcreteCategory.congr_hom (fiberAug_fstX f) vK
  have hrightfst := ConcreteCategory.congr_hom
    (homotopyCofiber.inrX_fstX f 0 1 (by simp)) z
  change homotopyCofiber.fstX f 0 1 (by simp) (fiberAug f vK) = K.d 0 1 vK
    at hleftfst
  change homotopyCofiber.fstX f 0 1 (by simp)
      (homotopyCofiber.inrX f 0 z) = 0 at hrightfst
  have hvcycle : K.d 0 1 vK = 0 :=
    hleftfst.symm.trans (hvfst.trans hrightfst)
  have hvsnd := congrArg (fun y => homotopyCofiber.sndX f 0 y) hv
  have hleftsnd := ConcreteCategory.congr_hom (fiberAug_sndX f) vK
  have hrightsnd := ConcreteCategory.congr_hom
    (homotopyCofiber.inrX_sndX f 0) z
  change homotopyCofiber.sndX f 0 (fiberAug f vK) = -f.f 0 vK at hleftsnd
  change homotopyCofiber.sndX f 0 (homotopyCofiber.inrX f 0 z) = z at hrightsnd
  have hvimage : -f.f 0 vK = z := hleftsnd.symm.trans (hvsnd.trans hrightsnd)
  refine ⟨-vK, ?_, ?_⟩
  · rw [map_neg, hvcycle, neg_zero]
  · simpa only [map_neg] using hvimage

theorem exists_cycle_preimage_succ_of_fullFiber_acyclic
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (hf : (fullFiber f).Acyclic) (n : ℕ)
    (z : L.X (n + 1)) (hz : L.d (n + 1) (n + 2) z = 0) :
    ∃ x : K.X (n + 1), K.d (n + 1) (n + 2) x = 0 ∧
      ∃ b : L.X n, f.f (n + 1) x - z = L.d n (n + 1) b := by
  let w : (fullFiber f).X (n + 2) := homotopyCofiber.inrX f (n + 1) z
  have hw : (fullFiber f).d (n + 2) (n + 3) w = 0 := by
    change homotopyCofiber.d f (n + 1) (n + 2) w = 0
    dsimp only [w]
    rw [← ConcreteCategory.comp_apply, homotopyCofiber.inrX_d]
    rw [ConcreteCategory.comp_apply, hz, map_zero]
  obtain ⟨v, hv⟩ :=
    (cochain_exactAt_succ_iff (fullFiber f) (n + 1)).1 (hf (n + 2)) w hw
  change homotopyCofiber.d f n (n + 1) v = w at hv
  let x : K.X (n + 1) := homotopyCofiber.fstX f n (n + 1) (by simp) v
  let b₀ : L.X n := homotopyCofiber.sndX f n v
  have hvfst := congrArg
    (fun y => homotopyCofiber.fstX f (n + 1) (n + 2) (by simp) y) hv
  have hdfst := ConcreteCategory.congr_hom
    (homotopyCofiber.d_fstX f n (n + 1) (n + 2) (by simp) (by simp)) v
  have hrightfst := ConcreteCategory.congr_hom
    (homotopyCofiber.inrX_fstX f (n + 1) (n + 2) (by simp)) z
  change homotopyCofiber.fstX f (n + 1) (n + 2) (by simp)
      (homotopyCofiber.d f n (n + 1) v) =
      -K.d (n + 1) (n + 2) x at hdfst
  change homotopyCofiber.fstX f (n + 1) (n + 2) (by simp)
      (homotopyCofiber.inrX f (n + 1) z) = 0 at hrightfst
  have hxneg : -K.d (n + 1) (n + 2) x = 0 :=
    hdfst.symm.trans (hvfst.trans hrightfst)
  have hx : K.d (n + 1) (n + 2) x = 0 := neg_eq_zero.mp hxneg
  have hvsnd := congrArg (fun y => homotopyCofiber.sndX f (n + 1) y) hv
  have hdsnd := ConcreteCategory.congr_hom
    (homotopyCofiber.d_sndX f n (n + 1) (by simp)) v
  have hrightsnd := ConcreteCategory.congr_hom
    (homotopyCofiber.inrX_sndX f (n + 1)) z
  change homotopyCofiber.sndX f (n + 1)
      (homotopyCofiber.d f n (n + 1) v) =
      f.f (n + 1) x + L.d n (n + 1) b₀ at hdsnd
  change homotopyCofiber.sndX f (n + 1)
      (homotopyCofiber.inrX f (n + 1) z) = z at hrightsnd
  have himage : f.f (n + 1) x + L.d n (n + 1) b₀ = z :=
    hdsnd.symm.trans (hvsnd.trans hrightsnd)
  refine ⟨x, hx, -b₀, ?_⟩
  rw [map_neg, ← himage]
  abel

theorem eq_zero_of_boundary_zero_of_fullFiber_acyclic
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (hf : (fullFiber f).Acyclic) (z : K.X 0)
    (hz : K.d 0 1 z = 0) (hmap : f.f 0 z = 0) : z = 0 := by
  have hw : (fullFiber f).d 0 1 z = 0 := by
    change fiberAug f z = 0
    apply homotopyCofiber_element_ext f 0 1 (by simp)
    · rw [← ConcreteCategory.comp_apply, fiberAug_fstX]
      simpa only [map_zero] using hz
    · have hleft := ConcreteCategory.congr_hom (fiberAug_sndX f) z
      change homotopyCofiber.sndX f 0 (fiberAug f z) = -f.f 0 z at hleft
      rw [hleft, hmap, neg_zero, map_zero]
  exact eq_zero_of_exactAt_zero (fullFiber f) (hf 0) z hw

theorem exists_boundary_succ_of_fullFiber_acyclic
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (hf : (fullFiber f).Acyclic) (n : ℕ)
    (z : K.X (n + 1)) (hz : K.d (n + 1) (n + 2) z = 0)
    (b : L.X n) (hb : f.f (n + 1) z = L.d n (n + 1) b) :
    ∃ a : K.X n, K.d n (n + 1) a = z := by
  let w : (fullFiber f).X (n + 1) :=
    homotopyCofiber.inlX f (n + 1) n (by simp) z +
      homotopyCofiber.inrX f n (-b)
  have hwfst : homotopyCofiber.fstX f n (n + 1) (by simp) w = z := by
    dsimp only [w]
    rw [map_add, map_neg]
    have hil := ConcreteCategory.congr_hom
      (homotopyCofiber.inlX_fstX f (n + 1) n (by simp)) z
    have hir := ConcreteCategory.congr_hom
      (homotopyCofiber.inrX_fstX f n (n + 1) (by simp)) b
    change homotopyCofiber.fstX f n (n + 1) (by simp)
      (homotopyCofiber.inlX f (n + 1) n (by simp) z) = z at hil
    change homotopyCofiber.fstX f n (n + 1) (by simp)
      (homotopyCofiber.inrX f n b) = 0 at hir
    rw [hil, map_neg, hir, neg_zero, add_zero]
  have hwsnd : homotopyCofiber.sndX f n w = -b := by
    dsimp only [w]
    rw [map_add, map_neg]
    have hil := ConcreteCategory.congr_hom
      (homotopyCofiber.inlX_sndX f (n + 1) n (by simp)) z
    have hir := ConcreteCategory.congr_hom
      (homotopyCofiber.inrX_sndX f n) b
    change homotopyCofiber.sndX f n
      (homotopyCofiber.inlX f (n + 1) n (by simp) z) = 0 at hil
    change homotopyCofiber.sndX f n (homotopyCofiber.inrX f n b) = b at hir
    rw [hil, map_neg, hir, zero_add]
  have hw : (fullFiber f).d (n + 1) (n + 2) w = 0 := by
    change homotopyCofiber.d f n (n + 1) w = 0
    apply homotopyCofiber_element_ext f (n + 1) (n + 2) (by simp)
    · have hd := ConcreteCategory.congr_hom
        (homotopyCofiber.d_fstX f n (n + 1) (n + 2) (by simp) (by simp)) w
      change homotopyCofiber.fstX f (n + 1) (n + 2) (by simp)
          (homotopyCofiber.d f n (n + 1) w) =
        -K.d (n + 1) (n + 2)
          (homotopyCofiber.fstX f n (n + 1) (by simp) w) at hd
      rw [hd, hwfst, hz, neg_zero, map_zero]
    · have hd := ConcreteCategory.congr_hom
        (homotopyCofiber.d_sndX f n (n + 1) (by simp)) w
      change homotopyCofiber.sndX f (n + 1)
          (homotopyCofiber.d f n (n + 1) w) =
        f.f (n + 1) (homotopyCofiber.fstX f n (n + 1) (by simp) w) +
          L.d n (n + 1) (homotopyCofiber.sndX f n w) at hd
      rw [hd, hwfst, hwsnd, map_neg, hb, add_neg_cancel, map_zero]
  obtain ⟨v, hv⟩ :=
    (cochain_exactAt_succ_iff (fullFiber f) n).1 (hf (n + 1)) w hw
  cases n with
  | zero =>
      let vK : K.X 0 := v
      change fiberAug f vK = w at hv
      have hvfst := congrArg
        (fun y => homotopyCofiber.fstX f 0 1 (by simp) y) hv
      have hleft := ConcreteCategory.congr_hom (fiberAug_fstX f) vK
      change homotopyCofiber.fstX f 0 1 (by simp) (fiberAug f vK) =
        K.d 0 1 vK at hleft
      refine ⟨vK, hleft.symm.trans (hvfst.trans hwfst)⟩
  | succ k =>
      change homotopyCofiber.d f k (k + 1) v = w at hv
      let a₀ : K.X (k + 1) := homotopyCofiber.fstX f k (k + 1) (by simp) v
      have hvfst := congrArg
        (fun y => homotopyCofiber.fstX f (k + 1) (k + 2) (by simp) y) hv
      have hleft := ConcreteCategory.congr_hom
        (homotopyCofiber.d_fstX f k (k + 1) (k + 2) (by simp) (by simp)) v
      change homotopyCofiber.fstX f (k + 1) (k + 2) (by simp)
          (homotopyCofiber.d f k (k + 1) v) =
        -K.d (k + 1) (k + 2) a₀ at hleft
      have ha : -K.d (k + 1) (k + 2) a₀ = z :=
        hleft.symm.trans (hvfst.trans hwfst)
      refine ⟨-a₀, ?_⟩
      rw [map_neg]
      exact ha

theorem quasiIso_of_fullFiber_acyclic
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (hf : (fullFiber f).Acyclic) : QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  cases i with
  | zero =>
      rw [quasiIsoAt_iff' f 0 0 1 (by simp) (by simp)]
      apply shortComplex_quasiIso_of_element_conditions
      · intro z hz
        let zL : L.X 0 := z
        change L.d 0 1 zL = 0 at hz
        obtain ⟨x, hx, hfx⟩ :=
          exists_cycle_preimage_zero_of_fullFiber_acyclic f hf zL hz
        refine ⟨x, hx, (0 : L.X 0), ?_⟩
        change f.f 0 x - zL = L.d 0 0 0
        rw [hfx, sub_self, map_zero]
      · intro z hz b hb
        let zK : K.X 0 := z
        let bL : L.X 0 := b
        change K.d 0 1 zK = 0 at hz
        change f.f 0 zK = L.d 0 0 bL at hb
        have hd : L.d 0 0 = 0 := L.shape 0 0 (by simp)
        rw [hd] at hb
        change f.f 0 zK = 0 at hb
        have hmap : f.f 0 zK = 0 := hb
        have hzzero := eq_zero_of_boundary_zero_of_fullFiber_acyclic f hf zK hz hmap
        refine ⟨(0 : K.X 0), ?_⟩
        change K.d 0 0 0 = zK
        rw [map_zero, hzzero]
  | succ n =>
      rw [quasiIsoAt_iff' f n (n + 1) (n + 2) (by simp) (by simp)]
      apply shortComplex_quasiIso_of_element_conditions
      · intro z hz
        let zL : L.X (n + 1) := z
        change L.d (n + 1) (n + 2) zL = 0 at hz
        obtain ⟨x, hx, b, hb⟩ :=
          exists_cycle_preimage_succ_of_fullFiber_acyclic f hf n zL hz
        exact ⟨x, hx, b, hb⟩
      · intro z hz b hb
        let zK : K.X (n + 1) := z
        let bL : L.X n := b
        change K.d (n + 1) (n + 2) zK = 0 at hz
        change f.f (n + 1) zK = L.d n (n + 1) bL at hb
        exact exists_boundary_succ_of_fullFiber_acyclic f hf n zK hz bL hb

theorem quasiIso_iff_fullFiber_acyclic
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) :
    QuasiIso f ↔ (fullFiber f).Acyclic := by
  constructor
  · intro hf
    letI : QuasiIso f := hf
    exact fullFiber_acyclic_of_quasiIso f
  · exact quasiIso_of_fullFiber_acyclic f

noncomputable def fullFiberTotalToX {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    ((fullFiberBicomplex f).X p).X q ⟶
      (fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))).X (p + q) := by
  cases q with
  | zero =>
      cases p with
      | zero =>
          exact K.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl
      | succ p =>
          exact ((-1 : ℤˣ) ^ p) •
            (K.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl ≫
              homotopyCofiber.inlX
                (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
                (p + 1) p (by simp))
  | succ q =>
      exact ((-1 : ℤˣ) ^ p) •
            (homotopyCofiber.fstX (f.f p) q (q + 1) (by simp) ≫
              K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl ≫
              homotopyCofiber.inlX
                (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
                (p + (q + 1)) (p + q) (by
                  change p + q + 1 = p + (q + 1)
                  omega)) +
          homotopyCofiber.sndX (f.f p) q ≫
            L.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
            homotopyCofiber.inrX
              (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) (p + q)

noncomputable def fullFiberTotalTo {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).X n ⟶
      (fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))).X n :=
  (fullFiberBicomplex f).totalDesc fun p q hpq =>
    fullFiberTotalToX f p q ≫
      ((fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))).XIsoOfEq
        (by simpa using hpq)).hom

@[reassoc]
lemma ιTotal_fullFiberTotalTo {K L : Bicomplex.{u}} (f : K ⟶ L)
    (p q n : ℕ) (hpq : p + q = n) :
    (fullFiberBicomplex f).ιTotal (ComplexShape.up ℕ) p q n hpq ≫
      fullFiberTotalTo f n =
        fullFiberTotalToX f p q ≫
          ((fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))).XIsoOfEq hpq).hom := by
  simp [fullFiberTotalTo]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ιTotal_fullFiberTotalTo_self {K L : Bicomplex.{u}} (f : K ⟶ L)
    (p q : ℕ) :
    (fullFiberBicomplex f).ιTotal
        (ComplexShape.up ℕ) p q (p + q) rfl ≫
      fullFiberTotalTo f (p + q) = fullFiberTotalToX f p q := by
  simpa using ιTotal_fullFiberTotalTo f p q (p + q) rfl

noncomputable def fullFiberTotalFromKX {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    (K.X p).X q ⟶
      ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).X (p + q) := by
  cases q with
  | zero =>
      cases p with
      | zero =>
          exact (fullFiberBicomplex f).ιTotal (ComplexShape.up ℕ) 0 0 0 rfl
      | succ p =>
          exact ((-1 : ℤˣ) ^ p) •
            (fullFiberBicomplex f).ιTotal
              (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl
  | succ q =>
      exact ((-1 : ℤˣ) ^ p) •
        (homotopyCofiber.inlX (f.f p) (q + 1) q (by simp) ≫
          (fullFiberBicomplex f).ιTotal
            (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl)

noncomputable def fullFiberTotalFromK {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    (K.total (ComplexShape.up ℕ)).X n ⟶
      ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).X n :=
  K.totalDesc fun p q hpq =>
    fullFiberTotalFromKX f p q ≫
      (((fullFiberBicomplex f).total (ComplexShape.up ℕ)).XIsoOfEq
        (by simpa using hpq)).hom

@[reassoc]
lemma ιTotal_fullFiberTotalFromK {K L : Bicomplex.{u}} (f : K ⟶ L)
    (p q n : ℕ) (hpq : p + q = n) :
    K.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ fullFiberTotalFromK f n =
      fullFiberTotalFromKX f p q ≫
        (((fullFiberBicomplex f).total (ComplexShape.up ℕ)).XIsoOfEq hpq).hom := by
  simp [fullFiberTotalFromK]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ιTotal_fullFiberTotalFromK_self {K L : Bicomplex.{u}} (f : K ⟶ L)
    (p q : ℕ) :
    K.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
      fullFiberTotalFromK f (p + q) = fullFiberTotalFromKX f p q := by
  simpa using ιTotal_fullFiberTotalFromK f p q (p + q) rfl

noncomputable def fullFiberTotalFromLX {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    (L.X p).X q ⟶
      ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).X (p + (q + 1)) :=
  homotopyCofiber.inrX (f.f p) q ≫
    (fullFiberBicomplex f).ιTotal
      (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl

noncomputable def fullFiberTotalFromL {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    (L.total (ComplexShape.up ℕ)).X n ⟶
      ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).X (n + 1) :=
  L.totalDesc fun p q hpq =>
    fullFiberTotalFromLX f p q ≫
      (((fullFiberBicomplex f).total (ComplexShape.up ℕ)).XIsoOfEq
        (by
          change p + q = n at hpq
          omega)).hom

@[reassoc]
lemma ιTotal_fullFiberTotalFromL {K L : Bicomplex.{u}} (f : K ⟶ L)
    (p q n : ℕ) (hpq : p + q = n) :
    L.ιTotal (ComplexShape.up ℕ) p q n hpq ≫ fullFiberTotalFromL f n =
      fullFiberTotalFromLX f p q ≫
        (((fullFiberBicomplex f).total (ComplexShape.up ℕ)).XIsoOfEq
          (by omega)).hom := by
  simp [fullFiberTotalFromL]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma ιTotal_fullFiberTotalFromL_self {K L : Bicomplex.{u}} (f : K ⟶ L)
    (p q : ℕ) :
    L.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
      fullFiberTotalFromL f (p + q) =
        fullFiberTotalFromLX f p q ≫
          (((fullFiberBicomplex f).total (ComplexShape.up ℕ)).XIsoOfEq
            (by omega)).hom := by
  simpa using ιTotal_fullFiberTotalFromL f p q (p + q) rfl

noncomputable def fullFiberTotalFrom {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    (fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))).X n ⟶
      ((fullFiberBicomplex f).total (ComplexShape.up ℕ)).X n := by
  cases n with
  | zero => exact fullFiberTotalFromK f 0
  | succ n =>
      exact homotopyCofiber.fstX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) n (n + 1) (by simp) ≫
            fullFiberTotalFromK f (n + 1) +
          homotopyCofiber.sndX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) n ≫
            fullFiberTotalFromL f n

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromKX_zero_zero {K L : Bicomplex.{u}} (f : K ⟶ L) :
    fullFiberTotalFromKX f 0 0 =
      (fullFiberBicomplex f).ιTotal (ComplexShape.up ℕ) 0 0 0 rfl := rfl

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromKX_succ_zero {K L : Bicomplex.{u}} (f : K ⟶ L) (p : ℕ) :
    fullFiberTotalFromKX f (p + 1) 0 =
      ((-1 : ℤˣ) ^ p) •
        (fullFiberBicomplex f).ιTotal
          (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl := rfl

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromKX_succ {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    fullFiberTotalFromKX f p (q + 1) =
      ((-1 : ℤˣ) ^ p) •
        (homotopyCofiber.inlX (f.f p) (q + 1) q (by simp) ≫
          (fullFiberBicomplex f).ιTotal
            (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromLX_eq {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    fullFiberTotalFromLX f p q =
      homotopyCofiber.inrX (f.f p) q ≫
        (fullFiberBicomplex f).ιTotal
          (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl := rfl

lemma negOnePow_mul_self_units (p : ℕ) :
    ((-1 : ℤˣ) ^ p) * ((-1 : ℤˣ) ^ p) = 1 :=
  Int.units_mul_self _

lemma upNat_epsilon (p : ℕ) :
    (ComplexShape.up ℕ).ε p = (-1 : ℤˣ) ^ p := rfl

lemma homotopyCofiber_fstX_inlX_add_sndX_inrX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    (n : ℕ) :
    homotopyCofiber.fstX f n (n + 1) (by simp) ≫
          homotopyCofiber.inlX f (n + 1) n (by simp) +
        homotopyCofiber.sndX f n ≫ homotopyCofiber.inrX f n =
      𝟙 (homotopyCofiber.X f n) := by
  apply homotopyCofiber.ext_to_X f n (n + 1) (by simp)
  · simp only [Preadditive.add_comp, Category.assoc,
      homotopyCofiber.inlX_fstX, homotopyCofiber.inrX_fstX,
      comp_zero, add_zero]
    simp
  · simp only [Preadditive.add_comp, Category.assoc,
      homotopyCofiber.inlX_sndX, homotopyCofiber.inrX_sndX,
      comp_zero, zero_add]
    simp

set_option backward.isDefEq.respectTransparency false in
lemma homotopyCofiber_reconstruct_assoc
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ)
    {Z : AddCommGrpCat.{u}} (h : homotopyCofiber.X f n ⟶ Z) :
    homotopyCofiber.fstX f n (n + 1) (by simp) ≫
          homotopyCofiber.inlX f (n + 1) n (by simp) ≫ h +
        homotopyCofiber.sndX f n ≫ homotopyCofiber.inrX f n ≫ h = h := by
  rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    homotopyCofiber_fstX_inlX_add_sndX_inrX]
  simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma fullFiberTotal_inlX_from_succ {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    homotopyCofiber.inlX
        (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
        (n + 1) n (by simp) ≫ fullFiberTotalFrom f (n + 1) =
      fullFiberTotalFromK f (n + 1) := by
  dsimp [fullFiberTotalFrom]
  rw [Preadditive.comp_add, homotopyCofiber.inlX_fstX_assoc,
    homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma fullFiberTotal_inrX_from_succ {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    homotopyCofiber.inrX
        (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) n ≫
      fullFiberTotalFrom f (n + 1) = fullFiberTotalFromL f n := by
  dsimp [fullFiberTotalFrom]
  rw [Preadditive.comp_add, homotopyCofiber.inrX_fstX_assoc,
    homotopyCofiber.inrX_sndX_assoc, zero_comp, zero_add]

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalTo_from {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    fullFiberTotalTo f n ≫ fullFiberTotalFrom f n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  subst n
  rw [ιTotal_fullFiberTotalTo_assoc]
  change fullFiberTotalToX f p q ≫ fullFiberTotalFrom f (p + q) =
    (fullFiberBicomplex f).ιTotal (ComplexShape.up ℕ) p q (p + q) (by rfl)
  cases q with
  | zero =>
      cases p with
      | zero =>
          dsimp [fullFiberTotalToX, fullFiberTotalFrom]
          rw [ιTotal_fullFiberTotalFromK]
          rw [fullFiberTotalFromKX_zero_zero]
          rfl
      | succ p =>
          dsimp [fullFiberTotalToX, fullFiberTotalFrom]
          simp only [Linear.units_smul_comp,
            Preadditive.comp_add, Category.assoc,
            homotopyCofiber.inlX_fstX_assoc,
            homotopyCofiber.inlX_sndX_assoc, zero_comp]
          rw [ιTotal_fullFiberTotalFromK_self]
          rw [fullFiberTotalFromKX_succ_zero]
          simp only [comp_zero, smul_zero, add_zero]
          change ((-1 : ℤˣ) ^ p) • (((-1 : ℤˣ) ^ p) •
              (fullFiberBicomplex f).ιTotal
                (ComplexShape.up ℕ) (p + 1) 0 (p + 1) (by rfl)) =
            (fullFiberBicomplex f).ιTotal
              (ComplexShape.up ℕ) (p + 1) 0 (p + 1) (by rfl)
          rw [smul_smul, Int.units_mul_self, one_smul]
  | succ q =>
      have hdeg : p + (q + 1) = p + q + 1 := by omega
      cases hdeg
      dsimp [fullFiberTotalToX]
      simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
      change ((-1 : ℤˣ) ^ p) •
            (homotopyCofiber.fstX (f.f p) q (q + 1) (by simp) ≫
              K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
                change p + (q + 1) = p + q + 1
                omega) ≫
              homotopyCofiber.inlX
                (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
                (p + q + 1) (p + q) (by simp) ≫
              fullFiberTotalFrom f (p + q + 1)) +
          homotopyCofiber.sndX (f.f p) q ≫
            L.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
            homotopyCofiber.inrX
              (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) (p + q) ≫
            fullFiberTotalFrom f (p + q + 1) =
        (fullFiberBicomplex f).ιTotal
          (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
            change p + (q + 1) = p + q + 1
            omega)
      rw [fullFiberTotal_inlX_from_succ, fullFiberTotal_inrX_from_succ]
      rw [ιTotal_fullFiberTotalFromK,
        ιTotal_fullFiberTotalFromL]
      rw [fullFiberTotalFromKX_succ, fullFiberTotalFromLX_eq]
      change ((-1 : ℤˣ) ^ p) • (((-1 : ℤˣ) ^ p) •
            (homotopyCofiber.fstX (f.f p) q (q + 1) (by simp) ≫
              homotopyCofiber.inlX (f.f p) (q + 1) q (by simp) ≫
              (fullFiberBicomplex f).ιTotal
                (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
                  change p + (q + 1) = p + q + 1
                  omega))) +
          homotopyCofiber.sndX (f.f p) q ≫
            homotopyCofiber.inrX (f.f p) q ≫
            (fullFiberBicomplex f).ιTotal
              (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
                change p + (q + 1) = p + q + 1
                omega) =
        (fullFiberBicomplex f).ιTotal
          (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
            change p + (q + 1) = p + q + 1
            omega)
      rw [smul_smul, Int.units_mul_self, one_smul]
      exact homotopyCofiber_reconstruct_assoc (f.f p) q
        ((fullFiberBicomplex f).ιTotal
          (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
            change p + (q + 1) = p + q + 1
            omega))

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromK_to_zero {K L : Bicomplex.{u}} (f : K ⟶ L) :
    fullFiberTotalFromK f 0 ≫ fullFiberTotalTo f 0 = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 0 at hpq
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst p
  subst q
  simpa only [Category.comp_id] using
    (show K.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl ≫
        fullFiberTotalFromK f 0 ≫ fullFiberTotalTo f 0 =
          K.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl by
      rw [← Category.assoc, ιTotal_fullFiberTotalFromK_self]
      rw [fullFiberTotalFromKX_zero_zero]
      rw [ιTotal_fullFiberTotalTo]
      rfl)

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalToX_succ_zero
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p : ℕ) :
    fullFiberTotalToX f (p + 1) 0 =
      ((-1 : ℤˣ) ^ p) •
        (K.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl ≫
          homotopyCofiber.inlX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
            (p + 1) p (by simp)) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalToX_succ
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    fullFiberTotalToX f p (q + 1) =
      ((-1 : ℤˣ) ^ p) •
            (homotopyCofiber.fstX (f.f p) q (q + 1) (by simp) ≫
              K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl ≫
              homotopyCofiber.inlX
                (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
                (p + (q + 1)) (p + q) (by
                  change p + q + 1 = p + (q + 1)
                  omega)) +
          homotopyCofiber.sndX (f.f p) q ≫
            L.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
            homotopyCofiber.inrX
              (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) (p + q) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma ιTotal_fullFiberTotalFromK_to_succ_zero
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p : ℕ) :
    K.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl ≫
        fullFiberTotalFromK f (p + 1) ≫ fullFiberTotalTo f (p + 1) =
      K.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl ≫
        homotopyCofiber.inlX
          (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
          (p + 1) p (by simp) := by
  rw [← Category.assoc, ιTotal_fullFiberTotalFromK_self]
  rw [fullFiberTotalFromKX_succ_zero]
  simp only [Linear.units_smul_comp]
  rw [ιTotal_fullFiberTotalTo_self]
  rw [fullFiberTotalToX_succ_zero]
  rw [smul_smul, Int.units_mul_self, one_smul]

set_option backward.isDefEq.respectTransparency false in
lemma ιTotal_fullFiberTotalFromK_to_succ
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl ≫
        fullFiberTotalFromK f (p + (q + 1)) ≫
        fullFiberTotalTo f (p + (q + 1)) =
      K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + (q + 1)) rfl ≫
        homotopyCofiber.inlX
          (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
          (p + (q + 1)) (p + q) (by
            change p + q + 1 = p + (q + 1)
            omega) := by
  rw [← Category.assoc, ιTotal_fullFiberTotalFromK_self]
  rw [fullFiberTotalFromKX_succ]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [ιTotal_fullFiberTotalTo_self]
  rw [fullFiberTotalToX_succ]
  simp only [Preadditive.comp_add, Linear.comp_units_smul,
    homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inlX_sndX_assoc,
    zero_comp, add_zero, smul_smul, Int.units_mul_self, one_smul]

set_option backward.isDefEq.respectTransparency false in
lemma ιTotal_fullFiberTotalFromK_to_succ'
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
          change p + (q + 1) = p + q + 1
          omega) ≫
        fullFiberTotalFromK f (p + q + 1) ≫
        fullFiberTotalTo f (p + q + 1) =
      K.ιTotal (ComplexShape.up ℕ) p (q + 1) (p + q + 1) (by
          change p + (q + 1) = p + q + 1
          omega) ≫
        homotopyCofiber.inlX
          (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
          (p + q + 1) (p + q) (by simp) := by
  simpa only [Nat.add_succ] using ιTotal_fullFiberTotalFromK_to_succ f p q

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromK_to_succ
    {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    fullFiberTotalFromK f (n + 1) ≫ fullFiberTotalTo f (n + 1) =
      homotopyCofiber.inlX
        (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
        (n + 1) n (by simp) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n + 1 at hpq
  cases q with
  | zero =>
      have hp : p = n + 1 := by omega
      subst p
      simpa using ιTotal_fullFiberTotalFromK_to_succ_zero f n
  | succ q =>
      have hn : n = p + q := by omega
      subst n
      exact ιTotal_fullFiberTotalFromK_to_succ' f p q

set_option backward.isDefEq.respectTransparency false in
lemma ιTotal_fullFiberTotalFromL_to
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    L.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
        fullFiberTotalFromL f (p + q) ≫
        fullFiberTotalTo f (p + q + 1) =
      L.ιTotal (ComplexShape.up ℕ) p q (p + q) rfl ≫
        homotopyCofiber.inrX
          (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) (p + q) := by
  rw [← Category.assoc, ιTotal_fullFiberTotalFromL_self]
  rw [fullFiberTotalFromLX_eq]
  simp only [Nat.add_succ, Nat.add_zero, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.comp_id, Category.assoc]
  rw [ιTotal_fullFiberTotalTo]
  rw [fullFiberTotalToX_succ]
  simp only [Nat.add_succ, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.comp_id]
  simp only [Preadditive.comp_add, Linear.comp_units_smul,
    homotopyCofiber.inrX_fstX_assoc, homotopyCofiber.inrX_sndX_assoc,
    zero_comp]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFromL_to
    {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    fullFiberTotalFromL f n ≫ fullFiberTotalTo f (n + 1) =
      homotopyCofiber.inrX
        (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) n := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = n at hpq
  subst n
  exact ιTotal_fullFiberTotalFromL_to f p q

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberTotalFrom_to {K L : Bicomplex.{u}} (f : K ⟶ L) (n : ℕ) :
    fullFiberTotalFrom f n ≫ fullFiberTotalTo f n = 𝟙 _ := by
  cases n with
  | zero => exact fullFiberTotalFromK_to_zero f
  | succ n =>
      apply homotopyCofiber.ext_from_X
        (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) (n + 1) n (by simp)
      · rw [← Category.assoc, fullFiberTotal_inlX_from_succ]
        rw [fullFiberTotalFromK_to_succ]
        change homotopyCofiber.inlX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
            (n + 1) n (by simp) =
          homotopyCofiber.inlX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
            (n + 1) n (by simp)
        rfl
      · rw [← Category.assoc, fullFiberTotal_inrX_from_succ]
        rw [fullFiberTotalFromL_to]
        change homotopyCofiber.inrX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) n =
          homotopyCofiber.inrX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) n
        rfl

set_option backward.isDefEq.respectTransparency false in
lemma fullFiber_XIsoOfEq_succ_fstX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    {a b : ℕ} (h : a = b) :
    ((fullFiber f).XIsoOfEq (congrArg Nat.succ h)).hom ≫
        homotopyCofiber.fstX f b (b + 1) (by simp) =
      homotopyCofiber.fstX f a (a + 1) (by simp) ≫
        (K.XIsoOfEq (congrArg Nat.succ h)).hom := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
lemma fullFiber_XIsoOfEq_succ_sndX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L)
    {a b : ℕ} (h : a = b) :
    ((fullFiber f).XIsoOfEq (congrArg Nat.succ h)).hom ≫
        homotopyCofiber.sndX f b =
      homotopyCofiber.sndX f a ≫ (L.XIsoOfEq h).hom := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
lemma ιTotal_XIsoOfEq {K : Bicomplex.{u}} (p q n m : ℕ)
    (hpq : p + q = n) (h : n = m) :
    K.ιTotal (ComplexShape.up ℕ) p q n hpq ≫
        ((K.total (ComplexShape.up ℕ)).XIsoOfEq h).hom =
      K.ιTotal (ComplexShape.up ℕ) p q m (hpq.trans h) := by
  subst m
  simp

set_option backward.isDefEq.respectTransparency false in
lemma fullFiber_d_succ_succ
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) :
    (fullFiber f).d n.succ n.succ.succ =
      homotopyCofiber.d f n n.succ := by
  simpa only [fullFiber, Nat.add_zero, homotopyCofiber_d] using
    CochainComplex.augment_d_succ_succ
      (homotopyCofiber f) (fiberAug f) (fiberAug_d f) n n.succ

set_option backward.isDefEq.respectTransparency false in
lemma fullFiber_d_succ_add_one
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) :
    (fullFiber f).d n.succ (n.succ + 1) =
      homotopyCofiber.d f n n.succ := by
  simpa only using fullFiber_d_succ_succ f n

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberBicomplex_d_f_succ
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    ((fullFiberBicomplex f).d p p.succ).f q.succ =
      coneMapX (f.f p) (f.f p.succ)
        (K.d p p.succ) (L.d p p.succ) q := by
  simp [fullFiberBicomplex, fullFiberMap]

set_option backward.isDefEq.respectTransparency false in
lemma fullFiberBicomplex_X_d_succ
    {K L : Bicomplex.{u}} (f : K ⟶ L) (p q : ℕ) :
    ((fullFiberBicomplex f).X p).d q.succ q.succ.succ =
      homotopyCofiber.d (f.f p) q q.succ := by
  exact fullFiber_d_succ_succ (f.f p) q

@[reassoc]
lemma homotopyCofiber_inlX_d_fstX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) :
    homotopyCofiber.inlX f (n + 1) n (by simp) ≫
        homotopyCofiber.d f n (n + 1) ≫
          homotopyCofiber.fstX f (n + 1) (n + 2) (by simp) =
      -K.d (n + 1) (n + 2) := by
  rw [← Category.assoc,
    homotopyCofiber.inlX_d f n (n + 1) (n + 2) (by simp) (by simp)]
  simp

@[reassoc]
lemma homotopyCofiber_inrX_d_fstX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) :
    homotopyCofiber.inrX f n ≫ homotopyCofiber.d f n (n + 1) ≫
        homotopyCofiber.fstX f (n + 1) (n + 2) (by simp) = 0 := by
  rw [← Category.assoc, homotopyCofiber.inrX_d]
  simp

@[reassoc]
lemma homotopyCofiber_inlX_d_sndX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) :
    homotopyCofiber.inlX f (n + 1) n (by simp) ≫
        homotopyCofiber.d f n (n + 1) ≫ homotopyCofiber.sndX f (n + 1) =
      f.f (n + 1) := by
  rw [← Category.assoc,
    homotopyCofiber.inlX_d f n (n + 1) (n + 2) (by simp) (by simp)]
  simp

@[reassoc]
lemma homotopyCofiber_inrX_d_sndX
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) :
    homotopyCofiber.inrX f n ≫ homotopyCofiber.d f n (n + 1) ≫
        homotopyCofiber.sndX f (n + 1) = L.d n (n + 1) := by
  rw [← Category.assoc, homotopyCofiber.inrX_d]
  simp

set_option backward.isDefEq.respectTransparency false in
noncomputable def fullFiberTotalHom {K L : Bicomplex.{u}} (f : K ⟶ L) :
    (fullFiberBicomplex f).total (ComplexShape.up ℕ) ⟶
      fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) where
  f := fullFiberTotalTo f
  comm' i j hij := by
    have hj : j = i + 1 := by simpa using hij.symm
    subst j
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    change p + q = i at hpq
    subst i
    rw [← Category.assoc, ιTotal_fullFiberTotalTo_self]
    rw [← Category.assoc, ιTotal_d, Preadditive.add_comp]
    rw [HomologicalComplex₂.d₁_eq (fullFiberBicomplex f) (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
      q (p + q + 1) (by
        change (p + 1) + q = p + q + 1
        omega)]
    rw [HomologicalComplex₂.d₂_eq (fullFiberBicomplex f) (ComplexShape.up ℕ) p
      (show (ComplexShape.up ℕ).Rel q (q + 1) by simp)
      (p + q + 1) (by
        change p + (q + 1) = p + q + 1
        omega)]
    simp only [Linear.units_smul_comp, Category.assoc]
    rw [ιTotal_fullFiberTotalTo, ιTotal_fullFiberTotalTo]
    simp only [Nat.add_succ, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_hom, Category.comp_id]
    cases q with
    | zero =>
        simp only [Nat.add_zero, ComplexShape.ε₁_def, Nat.succ_eq_add_one,
          one_smul, ComplexShape.ε₂_def]
        cases p with
        | zero =>
            dsimp [fullFiberTotalToX, fullFiberBicomplex, fullFiberMap, fullFiber]
            simp only [pow_zero, one_smul, Iso.refl_hom, Category.comp_id,
              ComplexShape.ε_zero, Preadditive.comp_add, smul_add]
            apply homotopyCofiber.ext_to_X
              (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) 0 1 (by simp)
            · simp only [Preadditive.add_comp, Category.assoc,
                fiberAug_fstX, homotopyCofiber.inlX_fstX_assoc,
                homotopyCofiber.inrX_fstX_assoc, comp_zero, add_zero]
              rw [ιTotal_d]
              rw [HomologicalComplex₂.d₁_eq K (ComplexShape.up ℕ)
                (show (ComplexShape.up ℕ).Rel 0 1 by simp) 0 1 rfl]
              rw [HomologicalComplex₂.d₂_eq K (ComplexShape.up ℕ) 0
                (show (ComplexShape.up ℕ).Rel 0 1 by simp) 1 rfl]
              simp
              rw [fiberAug_fstX_assoc]
            · simp only [Preadditive.add_comp, Category.assoc]
              simp
              rw [fiberAug_sndX, fiberAug_sndX_assoc]
              simp
        | succ p =>
            dsimp [fullFiberTotalToX, fullFiberBicomplex, fullFiberMap, fullFiber]
            simp only [homotopyCofiber_d, Linear.units_smul_comp,
              Category.assoc, ComplexShape.up_Rel, Nat.add_left_cancel_iff,
              ↓reduceIte, Iso.refl_hom, Category.comp_id,
              Linear.comp_units_smul, Preadditive.comp_add, smul_add]
            rw [homotopyCofiber.inlX_d
              (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
              p (p + 1) (p + 2) (by simp) (by simp)]
            simp only [Preadditive.comp_add, Preadditive.comp_neg,
              HomologicalComplex₂.ιTotal_map_assoc, smul_add, smul_neg]
            have hd := ιTotal_d K (p + 1) 0 (p + 1) rfl
            change K.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl ≫
                (K.total (ComplexShape.up ℕ)).d (p + 1) (p + 2) =
              K.d₁ (ComplexShape.up ℕ) (p + 1) 0 (p + 2) +
                K.d₂ (ComplexShape.up ℕ) (p + 1) 0 (p + 2) at hd
            simp only [← Category.assoc]
            rw [hd]
            rw [HomologicalComplex₂.d₁_eq K (ComplexShape.up ℕ)
              (show (ComplexShape.up ℕ).Rel (p + 1) (p + 2) by simp)
              0 (p + 2) rfl]
            rw [HomologicalComplex₂.d₂_eq K (ComplexShape.up ℕ) (p + 1)
              (show (ComplexShape.up ℕ).Rel 0 1 by simp)
              (p + 2) (by omega)]
            rw [fiberAug_fstX, fiberAug_sndX]
            simp only [ComplexShape.ε₁_def, ComplexShape.ε₂_def, one_smul,
              Preadditive.add_comp, Linear.units_smul_comp,
              Preadditive.neg_comp]
            let H := (K.d (p + 1) (p + 2)).f 0 ≫
              K.ιTotal (ComplexShape.up ℕ) (p + 2) 0 (p + 2) rfl ≫
                homotopyCofiber.inlX
                  (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
                  (p + 2) (p + 1) (by simp)
            let V := (K.X (p + 1)).d 0 1 ≫
              K.ιTotal (ComplexShape.up ℕ) (p + 1) 1 (p + 2) (by omega) ≫
                homotopyCofiber.inlX
                  (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
                  (p + 2) (p + 1) (by simp)
            let F := (f.f (p + 1)).f 0 ≫
              L.ιTotal (ComplexShape.up ℕ) (p + 1) 0 (p + 1) rfl ≫
                homotopyCofiber.inrX
                  (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) (p + 1)
            change -(((-1 : ℤˣ) ^ p) •
                  (H + (ComplexShape.up ℕ).ε (p + 1) • V)) +
                ((-1 : ℤˣ) ^ p) • F =
              ((-1 : ℤˣ) ^ (p + 1)) • H +
                ((ComplexShape.up ℕ).ε (p + 1) •
                    (((-1 : ℤˣ) ^ (p + 1)) • V) +
                  (ComplexShape.up ℕ).ε (p + 1) • (-F))
            rw [upNat_epsilon]
            have hs : ((-1 : ℤˣ) ^ (p + 1)) = -((-1 : ℤˣ) ^ p) := by
              rw [pow_succ]
              simp
            rw [hs]
            simp only [smul_add, Units.neg_smul, smul_neg, neg_neg,
              smul_smul, Int.units_mul_self, one_smul]
            simp only [neg_mul, Int.units_mul_self, Units.neg_smul,
              one_smul, neg_neg]
            abel
    | succ q =>
        simp only [Nat.add_zero, Nat.add_succ, Nat.succ_add]
        dsimp only [fullFiberTotalToX]
        simp only [Preadditive.add_comp, Linear.units_smul_comp,
          Category.assoc, ComplexShape.up_Rel, Nat.add_left_cancel_iff,
          ↓reduceIte, Preadditive.comp_add, Linear.comp_units_smul,
          smul_add, one_smul]
        rw [fullFiber_d_succ_add_one]
        apply homotopyCofiber.ext_to_X
          (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
          (p + q + 1) (p + q + 2) (by simp)
        · simp only [Preadditive.add_comp, Linear.units_smul_comp,
            Category.assoc]
          rw [fullFiber_XIsoOfEq_succ_fstX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
            (Nat.succ_add p q)]
          simp only [Nat.add_succ, Nat.add_zero]
          simp only [Category.assoc, homotopyCofiber_inlX_d_fstX,
            homotopyCofiber_inrX_d_fstX, comp_zero, add_zero,
            Preadditive.comp_neg]
          simp only [fullFiber_d_succ_succ,
            fullFiber_d_succ_add_one, fullFiberBicomplex_d_f_succ,
            fullFiberBicomplex_X_d_succ,
            homotopyCofiber.d_fstX_assoc,
            homotopyCofiber.inlX_fstX_assoc,
            homotopyCofiber.inrX_fstX_assoc, coneMapX_fstX_assoc,
            comp_zero, smul_zero, add_zero, zero_add,
            ComplexShape.ε₁_def, ComplexShape.ε₂_def,
            ComplexShape.up_Rel, Nat.add_left_cancel_iff, ↓reduceIte,
            one_smul]
          simp only [Nat.add_zero, Nat.add_succ, homotopyCofiber.d_fstX,
            homotopyCofiber.inlX_fstX_assoc,
            homotopyCofiber.inrX_fstX_assoc, ιTotal_XIsoOfEq,
            Preadditive.comp_neg, Preadditive.neg_comp, comp_zero,
            zero_comp, smul_zero, add_zero, zero_add]
          rw [ιTotal_d]
          simp only [Category.assoc, homotopyCofiber.d_fstX,
            homotopyCofiber.d_sndX, homotopyCofiber.inlX_fstX,
            homotopyCofiber.inrX_fstX, Preadditive.comp_add,
            Preadditive.add_comp, Preadditive.comp_neg,
            Preadditive.neg_comp, comp_zero, zero_comp, add_zero,
            zero_add, smul_zero]
          rw [HomologicalComplex₂.d₁_eq K (ComplexShape.up ℕ)
            (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
            (q + 1) (p + q + 2) (by
              change (p + 1) + (q + 1) = p + q + 2
              omega)]
          rw [HomologicalComplex₂.d₂_eq K (ComplexShape.up ℕ) p
            (show (ComplexShape.up ℕ).Rel (q + 1) (q + 2) by simp)
            (p + q + 2) (by
              change p + (q + 2) = p + q + 2
              omega)]
          rw [homotopyCofiber.d_fstX_assoc (f.f p) q (q + 1) (q + 2)
            (by simp) (by simp)]
          simp only [ComplexShape.ε₁_def, ComplexShape.ε₂_def,
            ComplexShape.up_Rel, ↓reduceIte, one_smul, Category.assoc,
            Linear.units_smul_comp, Linear.comp_units_smul,
            smul_add, smul_neg, Preadditive.comp_neg,
            Preadditive.neg_comp, Category.comp_id]
          rw [upNat_epsilon]
          have hs : ((-1 : ℤˣ) ^ (p + 1)) = -((-1 : ℤˣ) ^ p) := by
            rw [pow_succ]
            simp
          rw [hs]
          simp only [smul_add, smul_neg, Units.neg_smul, neg_neg,
            smul_smul, negOnePow_mul_self_units, one_smul]
          abel
        · simp only [Preadditive.add_comp, Linear.units_smul_comp,
            Category.assoc]
          rw [fullFiber_XIsoOfEq_succ_sndX
            (HomologicalComplex₂.total.map f (ComplexShape.up ℕ))
            (Nat.succ_add p q)]
          simp only [Nat.add_succ, Nat.add_zero]
          simp only [Category.assoc, homotopyCofiber_inlX_d_sndX,
            homotopyCofiber_inrX_d_sndX]
          simp only [fullFiber_d_succ_succ,
            fullFiber_d_succ_add_one, fullFiberBicomplex_d_f_succ,
            fullFiberBicomplex_X_d_succ,
            homotopyCofiber.d_sndX_assoc,
            homotopyCofiber.inlX_sndX_assoc,
            homotopyCofiber.inrX_sndX_assoc, coneMapX_sndX_assoc,
            comp_zero, smul_zero, add_zero, zero_add,
            ComplexShape.ε₁_def, ComplexShape.ε₂_def,
            ComplexShape.up_Rel, Nat.add_left_cancel_iff, ↓reduceIte,
            one_smul]
          simp only [Nat.add_zero, Nat.add_succ, homotopyCofiber.d_sndX,
            homotopyCofiber.inlX_sndX_assoc,
            homotopyCofiber.inrX_sndX_assoc, ιTotal_XIsoOfEq,
            Preadditive.comp_add, comp_zero, zero_comp, smul_zero,
            add_zero, zero_add]
          simp only [Category.assoc, HomologicalComplex₂.ιTotal_map_assoc,
            homotopyCofiber.d_fstX_assoc,
            homotopyCofiber.d_sndX_assoc,
            homotopyCofiber.inlX_sndX,
            homotopyCofiber.inrX_sndX, Preadditive.comp_add,
            Preadditive.add_comp, Preadditive.comp_neg,
            Preadditive.neg_comp, comp_zero, zero_comp, add_zero,
            zero_add, Category.comp_id]
          rw [ιTotal_d]
          rw [HomologicalComplex₂.ιTotal_map]
          rw [HomologicalComplex₂.d₁_eq L (ComplexShape.up ℕ)
            (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
            q (p + q + 1) (by
              change (p + 1) + q = p + q + 1
              omega)]
          rw [HomologicalComplex₂.d₂_eq L (ComplexShape.up ℕ) p
            (show (ComplexShape.up ℕ).Rel q (q + 1) by simp)
            (p + q + 1) (by
              change p + (q + 1) = p + q + 1
              omega)]
          rw [homotopyCofiber.d_sndX_assoc (f.f p) q (q + 1) (by simp)]
          simp only [ComplexShape.ε₁_def, ComplexShape.ε₂_def,
            ComplexShape.up_Rel, ↓reduceIte, one_smul, Category.assoc,
            Preadditive.comp_add, Preadditive.add_comp, smul_add,
            smul_zero, zero_add, Category.comp_id]
          rw [upNat_epsilon]
          abel

noncomputable def fullFiberTotalIso {K L : Bicomplex.{u}} (f : K ⟶ L) :
    (fullFiberBicomplex f).total (ComplexShape.up ℕ) ≅
      fullFiber (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := fullFiberTotalTo f n
        inv := fullFiberTotalFrom f n
        hom_inv_id := fullFiberTotalTo_from f n
        inv_hom_id := fullFiberTotalFrom_to f n })
    (fun i j _ => (fullFiberTotalHom f).comm i j)

theorem quasiIso_total_of_rowwise {K L : Bicomplex.{u}} (f : K ⟶ L)
    (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) := by
  apply (quasiIso_iff_fullFiber_acyclic _).2
  intro n
  exact (fullFiberBicomplex_total_acyclic_of_quasiIso f hf n).of_iso
    (fullFiberTotalIso f)

set_option backward.isDefEq.respectTransparency false in
lemma totalMap_eq_flipTotalMap {K L : Bicomplex.{u}} (f : K ⟶ L) :
    HomologicalComplex₂.total.map f (ComplexShape.up ℕ) =
      (K.totalFlipIso (ComplexShape.up ℕ)).inv ≫
        HomologicalComplex₂.total.map
          ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{u}
            (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map f)
          (ComplexShape.up ℕ) ≫
        (L.totalFlipIso (ComplexShape.up ℕ)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.comp_f,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc]
  rw [HomologicalComplex₂.ιTotal_map]
  rw [Linear.units_smul_comp]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  simp only [HomologicalComplex₂.flipFunctor_map_f_f]
  change (f.f p).f q ≫ L.ιTotal (ComplexShape.up ℕ) p q n hpq =
    (ComplexShape.σ (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) p q) •
      ((f.f p).f q ≫
        L.flip.ιTotal (ComplexShape.up ℕ) q p n (by
          rw [ComplexShape.π_symm, hpq]) ≫
        (L.totalFlipIso (ComplexShape.up ℕ)).hom.f n)
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  simp only [Linear.comp_units_smul, smul_smul]
  change _ = (((-1 : ℤˣ) ^ (p * q)) * ((-1 : ℤˣ) ^ (p * q))) • _
  rw [Int.units_mul_self, one_smul]

theorem quasiIso_total_of_columnwise {K L : Bicomplex.{u}} (f : K ⟶ L)
    (hf : ∀ q, QuasiIso
      (((HomologicalComplex₂.flipFunctor AddCommGrpCat.{u}
        (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map f).f q)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) := by
  letI : QuasiIso
      (HomologicalComplex₂.total.map
        ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{u}
          (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map f)
        (ComplexShape.up ℕ)) :=
    quasiIso_total_of_rowwise _ hf
  rw [totalMap_eq_flipTotalMap]
  let left := (K.totalFlipIso (ComplexShape.up ℕ)).inv
  let middle := HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{u}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map f)
    (ComplexShape.up ℕ)
  let right := (L.totalFlipIso (ComplexShape.up ℕ)).hom
  have hleft : QuasiIso left := by infer_instance
  have hmiddle : QuasiIso middle := by infer_instance
  have hright : QuasiIso right := by infer_instance
  have hleftmiddle : QuasiIso (left ≫ middle) :=
    quasiIso_comp (hφ := hleft) (hφ' := hmiddle) left middle
  change QuasiIso (left ≫ middle ≫ right)
  exact quasiIso_comp (hφ := hleftmiddle) (hφ' := hright)
    (left ≫ middle) right

end

end Submission.Cech.ProbeAssembly

namespace Submission.Cech

universe u

theorem quasiIso_total_of_rowwise {K L : ProbeAssembly.Bicomplex.{u}} (f : K ⟶ L)
    (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) :=
  ProbeAssembly.quasiIso_total_of_rowwise f hf

theorem quasiIso_total_of_columnwise {K L : ProbeAssembly.Bicomplex.{u}} (f : K ⟶ L)
    (hf : ∀ q, QuasiIso
      (((HomologicalComplex₂.flipFunctor AddCommGrpCat.{u}
        (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map f).f q)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℕ)) :=
  ProbeAssembly.quasiIso_total_of_columnwise f hf

end Submission.Cech
