import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.CocycleModel
import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.FaceAlgebra
import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.Reduction

/-! The classifying map labels each face by its pointed simplex class.
The shell relation is precisely the cocycle equation needed to lift boundaries. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open Submission.Lib.SimplicialConnectedCover Submission.Lib.FiniteEMHomology

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
noncomputable section

variable {R : SSet.{0}} {A : Ab.{0}} {n : ℕ}
variable (z : R _⦋n+1⦌ → A)
    (hz : ∀ i : Fin (n+1), ∀ s, z (R.σ i s) = 0)
    (hc : ∀ s : R _⦋n+2⦌, ∑ i : Fin (n+3), (-1 : ℤ)^i.val • z (R.δ i s) = 0)

/-- Restrict a cocycle to each simplex. -/
def toCocycles : R ⟶ cocycleSet A (n+1) where
  app d := ↾fun s ↦ ⟨fun θ ↦ z (R.map θ.op s), fun θ h ↦ by
    obtain ⟨i,θ',rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ h
    simpa only [op_comp,Functor.map_comp_apply,SimplicialObject.σ_def] using hz i (R.map θ'.op s),
    fun θ ↦ by simpa only [op_comp,Functor.map_comp_apply,SimplicialObject.δ_def] using hc (R.map θ.op s)⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    funext θ
    change z (R.map _ (R.map f s)) = z (R.map _ s)
    rw [← Functor.map_comp_apply]
    rfl

theorem toCocycles_id (s : R _⦋n+1⦌) :
    ((toCocycles z hz hc).app _ s).val (𝟙 _) = z s := by
  change z (R.map _ _) = z s
  simp

theorem high_simplex_ext {A : Ab.{0}} {k m : ℕ} (h : k < m+1)
    {f g : Δ[m+1] ⟶ cocycleSet A k} (hb : (boundary (m+1)).ι ≫ f = (boundary (m+1)).ι ≫ g) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply cocycle_faces_ext A k h
  intro i
  change SimplicialObject.δ (cocycleSet A k) i (SSet.yonedaEquiv f) = SimplicialObject.δ (cocycleSet A k) i (SSet.yonedaEquiv g)
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg SSet.yonedaEquiv (by simpa only [boundary.ι_ι_assoc] using boundary.ι i ≫= hb)

theorem boundary_unique_small (red : ∀ m, m ≤ n → Subsingleton (R _⦋m⦌))
    {d : ℕ} (hd : d ≤ n+1) (f g : (boundary d).toSSet ⟶ R) : f = g := by
  cases d with
  | zero => exact boundary.hom_ext₀
  | succ d =>
    have := red d (by omega)
    exact boundary.hom_ext (fun _ ↦ SSet.yonedaEquiv.injective (Subsingleton.elim ..))

theorem cocycle_rlp (x : R _⦋0⦌) [KanComplex R] [R.IsConnected]
    (red : ∀ m, m ≤ n → Subsingleton (R _⦋m⦌))
    (hsurj : Function.Surjective z)
    (fill : ∀ t : (boundary (n+2)).toSSet ⟶ R,
      ∑ i : Fin (n+3), (-1 : ℤ)^i.val • z (SSet.yonedaEquiv (boundary.ι i ≫ t)) = 0 →
        Extends (boundary (n+2)).ι t)
    (ht : ∀ i, n+1 < i → Subsingleton (pointedClasses x i)) :
    (MorphismProperty.monomorphisms SSet).rlp (toCocycles z hz hc) := by
  let p := toCocycles z hz hc
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨d⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  rcases lt_trichotomy d (n+1) with hd|rfl|hd
  · have := cocycle_eq_small A (n+1) hd
    exact ⟨⟨{
      l := SSet.const x
      fac_left := boundary_unique_small red hd.le _ _
      fac_right := SSet.yonedaEquiv.injective (Subsingleton.elim (α := (cocycleGroup A (n+1)) _⦋d⦌) ..) }⟩⟩
  · obtain ⟨v,hv⟩ := hsurj ((SSet.yonedaEquiv b).val (𝟙 _))
    refine ⟨⟨{
      l := SSet.yonedaEquiv.symm v
      fac_left := boundary_unique_small red le_rfl _ _
      fac_right := ?_ }⟩⟩
    apply SSet.yonedaEquiv.injective
    apply cocycle_eval_injective A (n+1)
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, toCocycles_id] using hv
  · obtain _|d := d
    · omega
    suffices Extends (boundary (d+1)).ι t by
      obtain ⟨f,hf⟩ := this
      exact ⟨⟨{ l := f, fac_left := hf, fac_right := high_simplex_ext hd (by
        rw [← Category.assoc,hf,sq.w]) }⟩⟩
    by_cases he : d = n+1
    · subst d
      apply fill
      let c := SSet.yonedaEquiv b
      have hi (i : Fin (n+3)) :
          z (SSet.yonedaEquiv (boundary.ι i ≫ t)) = c.val (SimplexCategory.δ i) := by
        have eq := congrArg SSet.yonedaEquiv (show (boundary.ι i ≫ t) ≫ p =
            SSet.stdSimplex.δ i ≫ b by rw [Category.assoc,sq.w,boundary.ι_ι_assoc])
        rw [SSet.yonedaEquiv_comp,SSet.stdSimplex.yonedaEquiv_δ_comp] at eq
        have h := congrArg (fun v : (cocycleGroup A (n+1)) _⦋n+1⦌ ↦ v.val (𝟙 _)) eq
        change ((toCocycles z hz hc).app _ _).val (𝟙 _) = c.val (𝟙 _ ≫ SimplexCategory.δ i) at h
        simpa only [toCocycles_id,Category.id_comp] using h
      simpa only [hi,Category.comp_id] using c.property.2 (𝟙 _)
    · obtain _ | d := d
      · omega
      have := ht (d+1) (by omega)
      exact fill_of_trivial_class x d t

/-- A reduced Kan complex with a single nontrivial homotopy group has the
integral homology of the corresponding Dold–Kan object. -/
theorem reduced_comparison {n : ℕ} (hn : 3 ≤ n+1) (R : SSet.{0}) (x : R _⦋0⦌)
    [KanComplex R] [R.IsConnected] (red : ∀ m, m ≤ n → Subsingleton (R _⦋m⦌))
    [Finite (pointedClasses x (n+1))] (ht : ∀ i, n+1 < i → Subsingleton (pointedClasses x i)) :
    ∃ A : Ab.{0}, Finite A ∧ ∀ j : ℕ, Nonempty
      (((R.chainComplex (ModuleCat.of ℤ ℤ)).homology j) ≃+ ((chains (em A (n+1))).homology j)) := by
  have := red n le_rfl
  let L := kanFaceLaw (n := n) x
  let _ := L.commGroup hn
  let P := AddCommGrpCat.of (pointedClasses x (n+1))
  let z : R _⦋n+1⦌ → P := fun s ↦ label x (SSet.yonedaEquiv.symm s)
  have hsum (a : Fin (n+3) → R.PtSimplex (n+1) x) :
      Fills a ↔ ∑ i, (-1 : ℤ)^i.val • (a i).homotopyClass = (0 : P) :=
    (fills_labels x a).symm.trans (L.good_iff_sum rfl (fun _ _ ↦ rfl) _)
  have hz (i : Fin (n+1)) (s : R _⦋n⦌) : z (R.σ i s) = 0 := by
    change (asPointed x (SSet.yonedaEquiv.symm (R.σ i s))).homotopyClass =
      (RelativeMorphism.const : R.PtSimplex (n+1) x).homotopyClass
    apply congrArg RelativeMorphism.homotopyClass
    apply RelativeMorphism.ext
    change SSet.yonedaEquiv.symm (R.σ i s) = SSet.const x
    rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
      show SSet.yonedaEquiv.symm s = SSet.const x from SSet.yonedaEquiv.injective (Subsingleton.elim ..)]
    simp
  have hc (s : R _⦋n+2⦌) : ∑ i, (-1 : ℤ)^i.val • z (R.δ i s) = 0 :=
    (hsum (fun i ↦ asPointed x (SSet.yonedaEquiv.symm (R.δ i s)))).mp
      ⟨SSet.yonedaEquiv.symm s, fun i ↦ SSet.stdSimplex.δ_comp_yonedaEquiv_symm ..⟩
  have hsurj : Function.Surjective z := by
    intro t
    refine ⟨SSet.yonedaEquiv (faceRep x n t).map, ?_⟩
    simp only [z,Equiv.symm_apply_apply]
    exact faceRep_class x t
  have hfill (t : (boundary (n+2)).toSSet ⟶ R) :
      ∑ i, (-1 : ℤ)^i.val • z (SSet.yonedaEquiv (boundary.ι i ≫ t)) = 0 →
        Extends (boundary (n+2)).ι t := by
    intro h
    let a (i : Fin (n+3)) := asPointed x (boundary.ι i ≫ t)
    obtain ⟨f,hf⟩ := (hsum a).mpr (by simpa only [a,z,label,Equiv.symm_apply_apply] using h)
    exact ⟨f,boundary.hom_ext (fun i ↦ by simpa only [a, asPointed, boundary.ι_ι_assoc] using hf i)⟩
  let p := toCocycles z hz hc
  have hp := cocycle_rlp z hz hc x red hsurj hfill ht
  obtain ⟨e⟩ := cocycleModel_iso P (n+1)
  refine ⟨coefficient P (n+1), coefficient_finite P _, fun j ↦ ?_⟩
  have := homologyIso_of_rlp p hp j
  let α := asIso (SSet.homologyMap p (ModuleCat.of ℤ ℤ) j) ≪≫
    (SSet.homologyFunctor (ModuleCat.of ℤ ℤ) j).mapIso (Functor.isoWhiskerRight e (forget Ab))
  exact ⟨α.toLinearEquiv.toAddEquiv⟩

end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
