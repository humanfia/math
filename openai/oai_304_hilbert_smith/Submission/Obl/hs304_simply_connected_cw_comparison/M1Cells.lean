import Submission.Obl.hs304_simply_connected_cw_comparison.M1Topology
import Submission.Obl.hs304_simply_connected_cw_comparison.CellPresentation
import LeanPool.WhiteheadTheorem.Shapes.Pushout

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison.M1

/-- Away from the gluing locus, a pushout embeds the disk side. -/
theorem pushout_inl_compl_isEmbedding {A B X : TopCat.{0}}
    (i : A ⟶ B) (f : A ⟶ X) (hi : IsClosed (range i)) :
    IsEmbedding ((pushout.inl i f).hom.restrict (range i)ᶜ) := by
  have he := (TopCat.homeoOfIso (pushoutSymmetry i f)).symm.isEmbedding.comp
    (TopCat.isOpenEmbedding_pushoutInr' f i hi).isEmbedding
  convert he using 1
  funext a
  exact (ConcreteCategory.congr_hom (inr_comp_pushoutSymmetry_inv i f) a.val).symm

theorem boundaryMap_mem_range_iff (n : ℕ) {Y : TopCat.{0}} (P : Stage Y)
    (p : LiftingProblem n P) (a : Disk n) :
    (⟨p, a⟩ : diskSource n P) ∈ range (boundaryMap n P) ↔
      a.val ∈ sphere (0 : Fin n → ℝ) 1 := by
  constructor
  · rintro ⟨⟨q, b⟩, h⟩
    cases h
    exact b.property
  · intro h
    exact ⟨⟨p, ⟨a.val, h⟩⟩, rfl⟩

theorem characteristicFamily_open_isEmbedding (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    IsEmbedding (fun a : Σ p : LiftingProblem n P, CellPresentation.OpenBall n ↦
      CellPresentation.openCharacteristic (characteristic n a.1).hom a.2) := by
  let j : CellPresentation.OpenBall n → Disk n :=
    fun a ↦ ⟨a.val, ball_subset_closedBall a.property⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.codRestrict _ _
  let q : (Σ _ : LiftingProblem n P, CellPresentation.OpenBall n) → diskSource n P :=
    fun a ↦ ⟨a.1, j a.2⟩
  have hq : IsEmbedding q := by
    change IsEmbedding (@Sigma.map (LiftingProblem n P) (LiftingProblem n P)
      (fun _ ↦ CellPresentation.OpenBall n) (fun _ ↦ Disk n) id (fun _ a ↦ j a))
    exact (Topology.isEmbedding_sigmaMap Function.injective_id).mpr (fun _ ↦ hj)
  have hn (a : Σ _ : LiftingProblem n P, CellPresentation.OpenBall n) :
      q a ∈ (range (boundaryMap n P))ᶜ := by
    rw [mem_compl_iff, boundaryMap_mem_range_iff]
    exact ne_of_lt a.2.property
  let q' := codRestrict q (range (boundaryMap n P))ᶜ hn
  have hq' : IsEmbedding q' := hq.codRestrict _ hn
  exact (pushout_inl_compl_isEmbedding (boundaryMap n P) (attachingMap n P)
    (boundaryMap_isClosedEmbedding n P).isClosed_range).comp hq'

theorem characteristic_open_isEmbedding (n : ℕ) {Y : TopCat.{0}} {P : Stage Y}
    (p : LiftingProblem n P) :
    IsEmbedding (CellPresentation.openCharacteristic (characteristic n p).hom) :=
  (characteristicFamily_open_isEmbedding n P).comp
    (IsEmbedding.sigmaMk (i := p))

theorem characteristic_open_ne_inclusion (n : ℕ) {Y : TopCat.{0}} {P : Stage Y}
    (p : LiftingProblem n P) (a : CellPresentation.OpenBall n) (x : P.space) :
    CellPresentation.openCharacteristic (characteristic n p).hom a ≠ inclusion n P x := by
  have hp := (IsPushout.of_hasPushout (boundaryMap n P) (attachingMap n P)).map
    (forget TopCat)
  intro he
  obtain ⟨b, hb, _⟩ :=
    (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hp.isColimit
      (boundaryMap_isClosedEmbedding n P).injective
      (⟨p, ⟨a.val, ball_subset_closedBall a.property⟩⟩ : diskSource n P) x).mp he
  have ha := (boundaryMap_mem_range_iff n P p
    ⟨a.val, ball_subset_closedBall a.property⟩).mp ⟨b, hb⟩
  exact (ne_of_lt a.property) ha

abbrev Cell (Y : TopCat.{0}) (n : ℕ) := LiftingProblem n (stage Y n)

abbrev StageCell (Y : TopCat.{0}) (k n : ℕ) := {p : Cell Y n // n < k}

def stageCharacteristic (Y : TopCat.{0}) (k n : ℕ) (p : StageCell Y k n) :
    TopCat.of (Disk n) ⟶ (stage Y k).space :=
  characteristic n p.val ≫ (stages Y).map (homOfLE p.property)

def modelCharacteristic (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n) :
    TopCat.of (Disk n) ⟶ model Y :=
  characteristic n p ≫ colimit.ι (stages Y) (n + 1)

theorem stageCharacteristic_comp (Y : TopCat.{0}) {k l n : ℕ} (hkl : k ≤ l)
    (p : StageCell Y k n) :
    stageCharacteristic Y k n p ≫ (stages Y).map (homOfLE hkl) =
      stageCharacteristic Y l n ⟨p.val, p.property.trans_le hkl⟩ := by
  dsimp only [stageCharacteristic]
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

theorem stageCharacteristic_succ (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n) :
    stageCharacteristic Y (n + 1) n ⟨p, n.lt_succ_self⟩ = characteristic n p := by
  dsimp only [stageCharacteristic]
  rw [show homOfLE (Nat.lt_succ_self n) = 𝟙 (n + 1) from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  change characteristic n p ≫ 𝟙 (nextStage n (stage Y n)).space = characteristic n p
  exact Category.comp_id _

theorem stageCharacteristic_inclusion (Y : TopCat.{0}) {k n : ℕ}
    (p : StageCell Y k n) :
    stageCharacteristic Y k n p ≫ inclusion k (stage Y k) =
      stageCharacteristic Y (k + 1) n ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
  simpa only [stages, Functor.ofSequence_map_homOfLE_succ] using
    stageCharacteristic_comp Y (Nat.le_succ k) p

theorem stageCharacteristic_model (Y : TopCat.{0}) {k n : ℕ}
    (p : StageCell Y k n) :
    stageCharacteristic Y k n p ≫ colimit.ι (stages Y) k =
      modelCharacteristic Y n p.val := by
  dsimp only [stageCharacteristic, modelCharacteristic]
  rw [Category.assoc, colimit.w]

theorem stageCharacteristic_isEmbedding (Y : TopCat.{0}) {k n : ℕ}
    (p : StageCell Y k n) :
    IsEmbedding (CellPresentation.openCharacteristic (stageCharacteristic Y k n p).hom) :=
  (stages_map_isClosedEmbedding Y _ _ _).isEmbedding.comp
    (characteristic_open_isEmbedding n p.val)

theorem modelCharacteristic_isEmbedding (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n) :
    IsEmbedding (CellPresentation.openCharacteristic (modelCharacteristic Y n p).hom) :=
  (stageInclusion_isClosedEmbedding Y (n + 1)).isEmbedding.comp
    (characteristic_open_isEmbedding n p)

theorem stageCharacteristic_cover (Y : TopCat.{0}) (k : ℕ) (x : (stage Y k).space) :
    ∃ (n : ℕ) (p : StageCell Y k n) (a : Disk n), stageCharacteristic Y k n p a = x := by
  induction k with
  | zero => exact PEmpty.elim x
  | succ k ih =>
    rcases TopCat.eq_inl_or_eq_inr_of_mem_pushout (boundaryMap k (stage Y k))
      (attachingMap k (stage Y k)) x with ⟨⟨p, a⟩, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨k, ⟨p, k.lt_succ_self⟩, a,
        ConcreteCategory.congr_hom (stageCharacteristic_succ Y k p) a⟩
    · obtain ⟨n, p, a, rfl⟩ := ih b
      exact ⟨n, ⟨p.val, Nat.lt_succ_of_lt p.property⟩, a,
        (ConcreteCategory.congr_hom (stageCharacteristic_inclusion Y p) a).symm⟩

theorem stageCharacteristic_isClosed_iff (Y : TopCat.{0}) (k : ℕ)
    (A : Set (stage Y k).space) :
    IsClosed A ↔ ∀ (n : ℕ) (p : StageCell Y k n),
      IsClosed ((stageCharacteristic Y k n p) ⁻¹' A) := by
  revert A
  induction k with
  | zero =>
    intro A
    have hA : A = ∅ := by
      ext x
      exact PEmpty.elim x
    simp only [hA, isClosed_empty, true_iff]
    intro n p
    exact (Nat.not_lt_zero n p.property).elim
  | succ k ih =>
    intro A
    constructor
    · intro h n p
      exact h.preimage (stageCharacteristic Y (k + 1) n p).hom.continuous
    ·
      intro h
      have hleft : IsClosed ((pushout.inl (boundaryMap k (stage Y k))
          (attachingMap k (stage Y k))) ⁻¹' A) := by
        apply isClosed_sigma_iff.mpr
        intro p
        convert h k ⟨p, k.lt_succ_self⟩ using 1
        rw [stageCharacteristic_succ]
        rfl
      have hright : IsClosed ((inclusion k (stage Y k)) ⁻¹' A) := by
        apply (ih _).mpr
        intro n p
        have he := ConcreteCategory.congr_hom (stageCharacteristic_inclusion Y p)
        convert h n ⟨p.val, Nat.lt_succ_of_lt p.property⟩ using 1
        ext a
        exact Iff.of_eq (congrArg (fun z ↦ z ∈ A) (he a))
      apply (TopCat.isClosed_iff_of_isColimit _
        (pushoutIsPushout (boundaryMap k (stage Y k)) (attachingMap k (stage Y k))) A).mpr
      intro j
      rcases j with _ | (_ | _)
      · exact hleft.preimage (boundaryMap k (stage Y k)).hom.continuous
      · exact hleft
      · exact hright

theorem modelCharacteristic_cover (Y : TopCat.{0}) (x : model Y) :
    ∃ (n : ℕ) (p : Cell Y n) (a : Disk n), modelCharacteristic Y n p a = x := by
  obtain ⟨k, b, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) (colimit.isColimit (stages Y))) x
  obtain ⟨n, p, a, rfl⟩ := stageCharacteristic_cover Y k b
  exact ⟨n, p.val, a, (ConcreteCategory.congr_hom (stageCharacteristic_model Y p) a).symm⟩

theorem modelCharacteristic_isClosed_iff (Y : TopCat.{0}) (A : Set (model Y)) :
    IsClosed A ↔ ∀ (n : ℕ) (p : Cell Y n),
      IsClosed ((modelCharacteristic Y n p) ⁻¹' A) := by
  constructor
  · intro h n p
    exact h.preimage (modelCharacteristic Y n p).hom.continuous
  · intro h
    apply (TopCat.isClosed_iff_of_isColimit _ (colimit.isColimit (stages Y)) A).mpr
    intro k
    apply (stageCharacteristic_isClosed_iff Y k _).mpr
    intro n p
    convert h n p.val using 1
    ext a
    exact Iff.of_eq (congrArg (fun z ↦ z ∈ A)
      (ConcreteCategory.congr_hom (stageCharacteristic_model Y p) a))

theorem inclusion_colimit (Y : TopCat.{0}) (n : ℕ) :
    inclusion n (stage Y n) ≫ colimit.ι (stages Y) (n + 1) = colimit.ι (stages Y) n := by
  simpa only [stages, Functor.ofSequence_map_homOfLE_succ] using
    colimit.w (stages Y) (homOfLE (Nat.le_succ n))

theorem modelCharacteristic_open_ne_of_lt (Y : TopCat.{0}) {n m : ℕ} (hnm : n < m)
    (p : Cell Y n) (q : Cell Y m)
    (a : CellPresentation.OpenBall n) (b : CellPresentation.OpenBall m) :
    CellPresentation.openCharacteristic (modelCharacteristic Y n p).hom a ≠
      CellPresentation.openCharacteristic (modelCharacteristic Y m q).hom b := by
  intro he
  let x := stageCharacteristic Y m n ⟨p, hnm⟩ ⟨a.val, ball_subset_closedBall a.property⟩
  apply characteristic_open_ne_inclusion m q b x
  apply (stageInclusion_isClosedEmbedding Y (m + 1)).injective
  have hp := ConcreteCategory.congr_hom (stageCharacteristic_model Y ⟨p, hnm⟩)
    ⟨a.val, ball_subset_closedBall a.property⟩
  have hx := ConcreteCategory.congr_hom (inclusion_colimit Y m) x
  exact he.symm.trans (hp.symm.trans hx.symm)

theorem modelCharacteristic_open_unique (Y : TopCat.{0}) {n m : ℕ}
    (p : Cell Y n) (q : Cell Y m)
    (a : CellPresentation.OpenBall n) (b : CellPresentation.OpenBall m)
    (he : CellPresentation.openCharacteristic (modelCharacteristic Y n p).hom a =
      CellPresentation.openCharacteristic (modelCharacteristic Y m q).hom b) :
    (⟨n, p⟩ : Σ n, Cell Y n) = ⟨m, q⟩ := by
  rcases lt_trichotomy n m with h | rfl | h
  · exact (modelCharacteristic_open_ne_of_lt Y h p q a b he).elim
  · have hstage := (stageInclusion_isClosedEmbedding Y (n + 1)).injective he
    have hpq : (⟨p, a⟩ : Σ _ : Cell Y n, CellPresentation.OpenBall n) = ⟨q, b⟩ :=
      (characteristicFamily_open_isEmbedding n (stage Y n)).injective hstage
    exact congrArg (Sigma.mk n) (congrArg Sigma.fst hpq)
  · exact (modelCharacteristic_open_ne_of_lt Y h q p b a he.symm).elim

theorem modelCharacteristic_pairwiseDisjoint (Y : TopCat.{0}) :
    (univ : Set (Σ n, Cell Y n)).PairwiseDisjoint (fun nc ↦
      range (CellPresentation.openCharacteristic (modelCharacteristic Y nc.1 nc.2).hom)) := by
  intro s _ t _ hst
  apply disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  exact hst (modelCharacteristic_open_unique Y s.2 t.2 a b hb.symm)

theorem stageCell_sigma_val_injective (Y : TopCat.{0}) (k : ℕ) :
    Function.Injective (fun s : Σ n, StageCell Y k n ↦ (⟨s.1, s.2.val⟩ : Σ n, Cell Y n)) := by
  rintro ⟨n, p⟩ ⟨m, q⟩ h
  have hnm : n = m := congrArg Sigma.fst h
  subst m
  have hpq : p.val = q.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact congrArg (Sigma.mk n) (Subtype.ext hpq)

theorem stageCharacteristic_pairwiseDisjoint (Y : TopCat.{0}) (k : ℕ) :
    (univ : Set (Σ n, StageCell Y k n)).PairwiseDisjoint (fun nc ↦
      range (CellPresentation.openCharacteristic (stageCharacteristic Y k nc.1 nc.2).hom)) := by
  intro s _ t _ hst
  apply disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  apply hst
  apply stageCell_sigma_val_injective Y k
  apply modelCharacteristic_open_unique Y s.2.val t.2.val a b
  have hs := ConcreteCategory.congr_hom (stageCharacteristic_model Y s.2)
    ⟨a.val, ball_subset_closedBall a.property⟩
  have ht := ConcreteCategory.congr_hom (stageCharacteristic_model Y t.2)
    ⟨b.val, ball_subset_closedBall b.property⟩
  exact hs.symm.trans ((congrArg (colimit.ι (stages Y) k) hb.symm).trans ht)

end Submission.Obl.hs304_simply_connected_cw_comparison.M1
