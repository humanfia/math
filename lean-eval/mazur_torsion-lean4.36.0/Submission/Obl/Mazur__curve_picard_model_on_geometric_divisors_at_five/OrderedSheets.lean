import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleSpace
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleEquality
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OrderedSheets
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace TupleSpace EtaleEquality
universe u
noncomputable section
variable {S : Scheme.{u}} (X : Over S) [IsFinite X.hom] [Etale X.hom]
def equalOpen (n : ℕ) (i j : Fin n) : (tuple X n).left.Opens :=
  locus X.hom (coord X n i).left (coord X n j).left ((coord X n i).w.trans (coord X n j).w.symm)
def distinctOpen (n : ℕ) : (tuple X n).left.Opens :=
  ⨅ p : {p : Fin n × Fin n // p.1 ≠ p.2}, ⟨(equalOpen X n p.val.1 p.val.2).1ᶜ,
    (EtaleEquality.isClosed ..).isOpen_compl⟩
theorem mem_distinct (n : ℕ) (z : (tuple X n).left) :
    z ∈ distinctOpen X n ↔ ∀ i j : Fin n, i ≠ j → z ∉ equalOpen X n i j := by
  classical
  let ι := {p : Fin n × Fin n // p.1 ≠ p.2}
  let U : ι → (tuple X n).left.Opens := fun p => ⟨(equalOpen X n p.val.1 p.val.2).1ᶜ,
    (EtaleEquality.isClosed ..).isOpen_compl⟩
  change z ∈ (↑(iInf U) : Set _) ↔ _
  rw [Opens.coe_iInf,Set.mem_iInter]
  exact ⟨fun h i j e => h ⟨⟨i,j⟩,e⟩,fun h p => h _ _ p.property⟩
theorem closed_distinct (n : ℕ) : IsClosed (distinctOpen X n).1 := by
  classical
  let ι := {p : Fin n × Fin n // p.1 ≠ p.2}
  have h : (distinctOpen X n).1 = ⋂ p : ι, (equalOpen X n p.val.1 p.val.2).1ᶜ := by
    ext z
    rw [Set.mem_iInter]
    exact (mem_distinct X n z).trans ⟨fun h p => h _ _ p.property,fun h i j e => h ⟨⟨i,j⟩,e⟩⟩
  rw [h]; exact isClosed_iInter fun p => (equalOpen X n p.val.1 p.val.2).isOpen.isClosed_compl
def space (n : ℕ) : Over S := Over.mk ((distinctOpen X n).ι ≫ (tuple X n).hom)
def inclusion (n : ℕ) : space X n ⟶ tuple X n := Over.homMk (distinctOpen X n).ι
def sheet (n : ℕ) (i : Fin n) : space X n ⟶ X := inclusion X n ≫ coord X n i
theorem finite (n : ℕ) : IsFinite (space X n).hom := by
  have : IsFinite (tuple X n).hom := property X (@IsFinite) inferInstance n
  have : IsClosedImmersion (distinctOpen X n).ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [Scheme.Opens.range_ι]; exact closed_distinct X n)
  exact inferInstanceAs (IsFinite ((distinctOpen X n).ι ≫ (tuple X n).hom))
theorem etale (n : ℕ) : Etale (space X n).hom := by
  have : Etale (tuple X n).hom := property X (@Etale) inferInstance n
  exact inferInstanceAs (Etale ((distinctOpen X n).ι ≫ (tuple X n).hom))
theorem hom_ext {n : ℕ} {V : Over S} {f h : V ⟶ space X n}
    (eq : ∀ i, f ≫ sheet X n i = h ≫ sheet X n i) : f = h := by
  have := TupleSpace.ext (f := f ≫ inclusion X n) (g := h ≫ inclusion X n)
    (fun i => (Category.assoc ..).trans ((eq i).trans (Category.assoc ..).symm))
  apply Over.OverMorphism.ext
  exact (cancel_mono (distinctOpen X n).ι).mp (congrArg Over.Hom.left this)
def lift {n : ℕ} {V : Over S} (f : V ⟶ tuple X n) (hf : Set.range f.left ⊆ (distinctOpen X n).1) :
    V ⟶ space X n :=
  let k := IsOpenImmersion.lift (distinctOpen X n).ι f.left (by rwa [Scheme.Opens.range_ι])
  Over.homMk k (by change k ≫ (distinctOpen X n).ι ≫ (tuple X n).hom = _; rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact f.w)
@[reassoc (attr := simp)]
theorem lift_inclusion {n : ℕ} {V : Over S} (f : V ⟶ tuple X n) (hf) :
    lift X f hf ≫ inclusion X n = f := Over.OverMorphism.ext <|
      IsOpenImmersion.lift_fac (distinctOpen X n).ι f.left (by rwa [Scheme.Opens.range_ι])
variable {K : Type u} [Field K]
theorem mem_distinct_field {n : ℕ} (b : Spec (.of K) ⟶ (tuple X n).left) :
    b (IsLocalRing.closedPoint K) ∈ distinctOpen X n ↔ Function.Injective (fun i => b ≫ (coord X n i).left) := by
  rw [mem_distinct]
  have h (i j : Fin n) : b (IsLocalRing.closedPoint K) ∈ equalOpen X n i j ↔
      b ≫ (coord X n i).left = b ≫ (coord X n j).left := by
    rw [← range_iff X.hom _ _ ((coord X n i).w.trans (coord X n j).w.symm) b]
    constructor
    · rintro w _ ⟨z,rfl⟩
      exact (Subsingleton.elim z (IsLocalRing.closedPoint K)) ▸ w
    · exact fun hi => hi ⟨_,rfl⟩
  constructor
  · intro d i j eq
    exact Classical.byContradiction fun e => d i j e ((h i j).mpr eq)
  · exact fun inj i j e z => e (inj ((h i j).mp z))
theorem injective_sheets {n : ℕ} (b : Spec (.of K) ⟶ (space X n).left) :
    Function.Injective (fun i => b ≫ (sheet X n i).left) := by
  have eq := (mem_distinct_field X (b ≫ (inclusion X n).left)).mp (b (IsLocalRing.closedPoint K)).property
  simpa only [sheet, Over.comp_left, Category.assoc] using eq
def ofEmbedding {t : Spec (.of K) ⟶ S} {n : ℕ} (a : Fin n ↪ (Over.mk t ⟶ X)) : Over.mk t ⟶ space X n :=
  lift X (assemble a) (by
    rintro _ ⟨z,rfl⟩
    have e : z = IsLocalRing.closedPoint K := @Subsingleton.elim (Spec (.of K)) inferInstance _ _
    rw [e]
    apply (mem_distinct_field X (assemble a).left).mpr
    intro i j h
    apply a.injective
    apply Over.OverMorphism.ext
    simpa only [← Over.comp_left, assemble_coord] using h)
@[reassoc (attr := simp)]
theorem ofEmbedding_sheet {t : Spec (.of K) ⟶ S} {n : ℕ} (a : Fin n ↪ (Over.mk t ⟶ X)) (i : Fin n) :
    ofEmbedding X a ≫ sheet X n i = a i := by
  change lift X (assemble a) _ ≫ inclusion X n ≫ coord X n i = _
  rw [← Category.assoc]
  apply Eq.trans _ (assemble_coord (⇑a) i)
  apply congrArg (· ≫ coord X n i)
  exact lift_inclusion X (assemble a) _
end
end OrderedSheets
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
