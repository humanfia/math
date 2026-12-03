import Submission.Lib.HS304RegularLocalWitt

/-! Zero differential complexes and cycle maps realizing their cohomology. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A graded family, regarded as a cochain complex with zero differential. -/
def gradedComplex (V : ℤ → C) : CochainComplex C ℤ where
  X := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- The cohomology of a zero differential complex is its graded family. -/
def gradedHomologyIso (V : ℤ → C) (r : ℤ) : (gradedComplex V).homology r ≅ V r :=
  (ShortComplex.LeftHomologyData.ofZeros ((gradedComplex V).sc r) rfl rfl).homologyIso

/-- The homology identification agrees with the actual cycle inclusion. -/
theorem gradedHomologyIso_π (V : ℤ → C) (r : ℤ) :
    (gradedComplex V).homologyπ r ≫ (gradedHomologyIso V r).hom =
      (gradedComplex V).iCycles r := by
  let h := ShortComplex.LeftHomologyData.ofZeros ((gradedComplex V).sc r) rfl rfl
  change ((gradedComplex V).sc r).homologyπ ≫ h.homologyIso.hom =
    ((gradedComplex V).sc r).iCycles
  exact (h.homologyπ_comp_homologyIso_hom).trans
    h.cyclesIso_hom_comp_i

/-- One chosen cohomology datum supplies cycles, cohomology classes, and their
exact quotient map. Its homology object is the actual cohomology of `K`. -/
abbrev cycleData (K : CochainComplex C ℤ) (r : ℤ) := (K.sc r).homologyData.left

/-- Cycle representatives have zero differential in every direction. -/
theorem cycleData_i_d (K : CochainComplex C ℤ) (r s : ℤ) :
    (cycleData K r).i ≫ K.d r s = 0 := by
  by_cases hrs : (ComplexShape.up ℤ).Rel r s
  · have h := (cycleData K r).wi
    change (cycleData K r).i ≫ K.d r ((ComplexShape.up ℤ).next r) = 0 at h
    rw [CochainComplex.next] at h
    have hrs' : r + 1 = s := hrs
    subst s
    exact h
  · rw [K.shape r s hrs, comp_zero]

/-- A quasi-isomorphism to a graded complex is surjective onto its terms
when restricted to actual cycle representatives. -/
theorem epi_cycleMap_to_graded (K : CochainComplex C ℤ) (V : ℤ → C)
    (q : K ⟶ gradedComplex V) [QuasiIso q] (r : ℤ) :
    Epi ((cycleData K r).i ≫ q.f r) := by
  let h := ShortComplex.LeftHomologyData.ofZeros ((gradedComplex V).sc r) rfl rfl
  let m := ShortComplex.leftHomologyMapData
    ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) r).map q)
    (cycleData K r) h
  have hm : IsIso m.φH := m.quasiIso_iff.mp (QuasiIsoAt.quasiIso (f := q) (i := r))
  have hepi : Epi ((cycleData K r).π ≫ m.φH) := inferInstance
  have heq : (cycleData K r).i ≫ q.f r = (cycleData K r).π ≫ m.φH := by
    have hi := m.commi
    have hp := m.commπ
    change m.φK ≫ 𝟙 (V r) = (cycleData K r).i ≫ q.f r at hi
    change (cycleData K r).π ≫ m.φH = m.φK ≫ 𝟙 (V r) at hp
    exact hi.symm.trans hp.symm
  rw [heq]
  infer_instance

/-- A quasi-isomorphism between complexes with zero differential is already
an actual isomorphism of complexes. -/
theorem isIso_of_quasiIso_zero_differentials {K L : CochainComplex C ℤ}
    (hK : ∀ r s, K.d r s = 0) (hL : ∀ r s, L.d r s = 0)
    (f : K ⟶ L) [QuasiIso f] : IsIso f := by
  have (r : ℤ) : IsIso (f.f r) := by
    let m := ShortComplex.HomologyMapData.ofZeros
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) r).map f)
      (hK _ _) (hK _ _) (hL _ _) (hL _ _)
    exact m.left.quasiIso_iff.mp (QuasiIsoAt.quasiIso (f := f) (i := r))
  exact HomologicalComplex.Hom.isIso_of_components f

/-- Cohomology is faithful on maps between zero-differential complexes. -/
theorem hom_ext_of_zero_differentials {K L : CochainComplex C ℤ} (hK : ∀ r s, K.d r s = 0) (hL : ∀ r s, L.d r s = 0)
 (f g : K ⟶ L) (h : ∀ r, HomologicalComplex.homologyMap f r = HomologicalComplex.homologyMap g r) : f = g := by
 apply HomologicalComplex.hom_ext
 intro r
 let m := ShortComplex.HomologyMapData.ofZeros
   ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) r).map f)
   (hK _ _) (hK _ _) (hL _ _) (hL _ _)
 let n := ShortComplex.HomologyMapData.ofZeros
   ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) r).map g)
   (hK _ _) (hK _ _) (hL _ _) (hL _ _)
 have hm := m.left.homologyMap_eq
 have hn := n.left.homologyMap_eq
 have hr := h r
 change ShortComplex.homologyMap _ = ShortComplex.homologyMap _ at hr
 rw [hm, hn] at hr
 exact (cancel_mono _).mp ((cancel_epi _).mp hr)

variable {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- A family of actual cycle maps gives an actual cochain map from a graded
complex to the degreewise image of `K`. -/
def fromGraded (K : CochainComplex C ℤ) (V : ℤ → D)
    (b : ∀ r, V r ⟶ F.obj (cycleData K r).K) :
    gradedComplex V ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f r := b r ≫ F.map (cycleData K r).i
  comm' r s hrs := by
    change (b r ≫ F.map (cycleData K r).i) ≫ F.map (K.d r s) =
      (0 : V r ⟶ V s) ≫ _
    rw [Category.assoc]
    rw [← F.map_comp, cycleData_i_d, F.map_zero, comp_zero, zero_comp]

/-- The induced cohomology map is represented by the chosen cycle maps followed
by the actual quotient maps, before and after applying the exact functor. -/
def fromGradedHomologyData (K : CochainComplex C ℤ) (V : ℤ → D)
    (b : ∀ r, V r ⟶ F.obj (cycleData K r).K) (r : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℤ) r).map
        (fromGraded F K V b))
      (ShortComplex.LeftHomologyData.ofZeros ((gradedComplex V).sc r) rfl rfl)
      ((cycleData K r).map F) where
  φK := b r
  φH := b r ≫ F.map (cycleData K r).π
  commi := by simp [fromGraded]
  commf' := by
    apply (cancel_mono (F.map (cycleData K r).i)).mp
    simp only [ShortComplex.LeftHomologyData.ofZeros_f',
      ShortComplex.LeftHomologyData.map_f', zero_comp, Category.assoc,
      ← F.map_comp, ShortComplex.LeftHomologyData.f'_i]
    change 0 = (b ((ComplexShape.up ℤ).prev r) ≫
      F.map (cycleData K ((ComplexShape.up ℤ).prev r)).i) ≫
        F.map (K.d ((ComplexShape.up ℤ).prev r) r)
    rw [Category.assoc, ← F.map_comp, cycleData_i_d, F.map_zero, comp_zero]
  commπ := by simp

/-- If the cycle maps realize cohomology isomorphisms degree by degree, the
assembled map is a quasi-isomorphism. -/
theorem fromGraded_quasiIso (K : CochainComplex C ℤ) (V : ℤ → D)
    (b : ∀ r, V r ⟶ F.obj (cycleData K r).K)
    (hb : ∀ r, IsIso (b r ≫ F.map (cycleData K r).π)) :
    QuasiIso (fromGraded F K V b) := by
  constructor
  intro r
  rw [quasiIsoAt_iff]
  exact (fromGradedHomologyData F K V b r).quasiIso_iff.mpr (hb r)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
