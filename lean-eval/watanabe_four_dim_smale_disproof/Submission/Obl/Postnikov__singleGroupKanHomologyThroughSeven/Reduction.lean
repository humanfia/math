import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.PointedShells

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.KanPostnikovSection Submission.Lib.SimplicialConnectedCover
open Submission.Lib.AnodynePointedClasses (ends)

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven

universe u
noncomputable section

variable {X : SSet.{u}}

theorem edge_of_connected [KanComplex X] [X.IsConnected] (a b : X _⦋0⦌) : Nonempty (X.Edge a b) := by
  let P (v : X _⦋0⦌) := Nonempty (X.Edge a v)
  have p (y z : X _⦋0⦌) (e : X.Edge y z) : P y ↔ P z := by
    constructor
    · rintro ⟨t⟩
      obtain ⟨h, h₂,h₀⟩ := horn₂₁.isPushout.exists_desc (yonedaEquiv.symm t.edge)
        (yonedaEquiv.symm e.edge) (by simp)
      obtain ⟨s,rfl⟩ := KanComplex.hornFilling h
      let d := SSet.stdSimplex.δ 1 ≫ s
      refine ⟨Edge.mk (yonedaEquiv d) (yonedaEquiv.symm.injective ?_)
        (yonedaEquiv.symm.injective ?_)⟩
      · rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
        have ht : SSet.stdSimplex.δ 2 ≫ s = yonedaEquiv.symm t.edge := by simpa using h₂
        simp [d, dsimp% SSet.stdSimplex.δ_comp_δ_self_assoc (i := (1 : Fin 2)), ht]
      · rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
        have ht : SSet.stdSimplex.δ 0 ≫ s = yonedaEquiv.symm e.edge := by simpa using h₀
        simp [d, dsimp% SSet.stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 0) (by simp), ht]
    · rintro ⟨t⟩
      obtain ⟨h,h₁,h₀⟩ := horn₂₂.isPushout.exists_desc (yonedaEquiv.symm t.edge)
        (yonedaEquiv.symm e.edge) (by simp)
      obtain ⟨s,rfl⟩ := KanComplex.hornFilling h
      have h₁' : SSet.stdSimplex.δ 1 ≫ s = yonedaEquiv.symm t.edge := by simpa using h₁
      have h₀' : SSet.stdSimplex.δ 0 ≫ s = yonedaEquiv.symm e.edge := by simpa using h₀
      refine ⟨Edge.mk (yonedaEquiv (SSet.stdSimplex.δ 2 ≫ s)) (yonedaEquiv.symm.injective ?_)
        (yonedaEquiv.symm.injective ?_)⟩
      · rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          ← dsimp% SSet.stdSimplex.δ_comp_δ_self_assoc (i := (1 : Fin 2)), h₁']
        simp
      · rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          dsimp% SSet.stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 1) (by decide), h₀']
        simp
  let q := π₀.lift P (fun {_ _} e ↦ propext (p _ _ e))
  have he : q (π₀.mk a) = q (π₀.mk b) := congrArg q (Subsingleton.elim ..)
  exact Eq.mp he (show P a from ⟨Edge.id a⟩)

def Extends {D T X : SSet.{u}} (i : D ⟶ T) (g : D ⟶ X) := ∃ f : T ⟶ X, i ≫ f = g

/-- Extendability of a boundary does not change under a homotopy. -/
theorem extends_end_iff {D T : SSet.{u}} (i : D ⟶ T) [Mono i] [KanComplex X]
    (h : D ⊗ Δ[1] ⟶ X) : Extends i (ι₀ ≫ h) ↔ Extends i (ι₁ ≫ h) := by
  constructor <;> rintro ⟨g,hg⟩
  · obtain ⟨H,_,hr,_⟩ := extendHomotopy i (terminal.from X) 0 g h (terminal.from _)
      hg (Subsingleton.elim ..) (Subsingleton.elim ..)
    exact ⟨ι₁ ≫ H, by rw [← ι₁_comp_assoc, hr]⟩
  · obtain ⟨H,_,hr,_⟩ := extendHomotopy i (terminal.from X) 1 g h (terminal.from _)
      hg (Subsingleton.elim ..) (Subsingleton.elim ..)
    exact ⟨ι₀ ≫ H, by rw [← ι₀_comp_assoc, hr]⟩

/-- Transport an extension problem by deforming the map on a smaller subobject. -/
theorem extends_after_deform {A D T : SSet.{u}} (l : A ⟶ D) [Mono l] (i : D ⟶ T)
    [Mono i] [KanComplex X] (g : D ⟶ X) (h : A ⊗ Δ[1] ⟶ X) (h₀ : l ≫ g = ι₀ ≫ h)
    (hh : ∀ f : D ⟶ X, l ≫ f = ι₁ ≫ h → Extends i f) : Extends i g := by
  obtain ⟨H,hg,hr,_⟩ := extendHomotopy l (terminal.from X) 0 g h (terminal.from _)
    h₀ (Subsingleton.elim ..) (Subsingleton.elim ..)
  rw [cylinderEnd_zero] at hg
  rw [← hg, extends_end_iff i H]
  exact hh _ (by rw [← ι₁_comp_assoc, hr])

/-- The horn opposite the last vertex contracts to that vertex. -/
private def contractHorn (n : ℕ) :
    (horn.{u} (n+1) (Fin.last _)).toSSet ⊗ Δ[1] ⟶ (horn (n+1) (Fin.last _)).toSSet where
  app | ⟨⟨m⟩⟩ => ↾fun ⟨s,t⟩ ↦ ⟨SSet.stdSimplex.objMk {
    toFun j := if t j = 0 then s.val j else Fin.last _
    monotone' := by
      intro a b hab
      have ht := (SSet.stdSimplex.asOrderHom t).monotone hab
      dsimp
      split_ifs with h₁ h₂ h₂
      · exact (SSet.stdSimplex.asOrderHom s.val).monotone hab
      · exact Fin.le_last _
      · exact False.elim (h₁ (le_antisymm (ht.trans_eq h₂) (Fin.zero_le _)))
      · rfl }, by
    obtain ⟨j,hj,hs⟩ := (mem_horn_iff_notMem_range s.val _).mp s.property
    refine (mem_horn_iff_notMem_range _ _).mpr ⟨j,hj,?_⟩
    rintro ⟨a,ha⟩
    change (if t a = 0 then s.val a else Fin.last _) = j at ha
    split_ifs at ha
    · exact hs ⟨a,ha⟩
    · exact hj ha.symm⟩
  naturality _ _ _ := rfl

private theorem contractHorn_zero (n : ℕ) : ι₀ ≫ contractHorn.{u} n = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ : 3
  funext s
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)

private theorem contractHorn_one (n : ℕ) :
    ι₁ ≫ contractHorn.{u} n = SSet.const (hornApex (Fin.last (n+1))) := by
  ext ⟨⟨m⟩⟩ : 3
  funext s
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)

theorem fill_of_trivial_class [KanComplex X] [X.IsConnected] (x : X _⦋0⦌)
    (n : ℕ) [Subsingleton (pointedClasses x (n+1))]
    (g : (boundary (n+2)).toSSet ⟶ X) : Extends (boundary (n+2)).ι g := by
  let last := Fin.last (n+2)
  let l := Subcomplex.homOfLE (hornInsideBoundary.{u} last)
  apply extends_after_deform l _ g (contractHorn (n+1) ≫ l ≫ g)
    (by rw [← Category.assoc, contractHorn_zero, Category.id_comp])
  intro f hf
  rw [← Category.assoc, contractHorn_one, const_comp] at hf
  let v := (l ≫ g).app _ (hornApex last)
  obtain ⟨e⟩ := edge_of_connected v x
  let h : (horn (n+2) last).toSSet ⊗ Δ[1] ⟶ X := snd _ _ ≫ yonedaEquiv.symm e.edge
  have eh₀ : ι₀ ≫ h = SSet.const v := by
    change SSet.const _ ≫ SSet.yonedaEquiv.symm e.edge = _
    rw [const_comp]
    exact congrArg SSet.const (by simpa only [SSet.stdSimplex.δ_one_eq_const, const_comp,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm)
  have eh₁ : ι₁ ≫ h = SSet.const x := by
    change SSet.const _ ≫ SSet.yonedaEquiv.symm e.edge = _
    rw [const_comp]
    exact congrArg SSet.const (by simpa only [SSet.stdSimplex.δ_zero_eq_const, const_comp,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm)
  apply extends_after_deform l _ f h (hf.trans eh₀.symm)
  intro t ht
  rw [eh₁] at ht
  have small (j : Fin (n+3)) : Subcomplex.range ((boundary (n+1)).ι ≫ SSet.stdSimplex.δ j) ≤
      horn (n+2) last := by
    by_cases hj : j = last
    · subst j
      exact missingFaceBoundary _
    · rw [← horn.ι_ι last j hj, ← Category.assoc]
      rintro _ _ ⟨a,rfl⟩
      exact ((horn.ι last j hj).app _ a.val).property
  let a (j : Fin (n+3)) : X.PtSimplex (n+1) x := {
    map := boundary.ι j ≫ t
    comm := by
      let r := Subcomplex.lift _ (small j)
      have hr : (boundary (n+1)).ι ≫ boundary.ι j = r ≫ l :=
        (cancel_mono (boundary (n+2)).ι).mp rfl
      rw [← Category.assoc, hr, Category.assoc, ht]
      simp }
  have ha : Fills a := (fills_congr (a := fun _ ↦ .const) (b := a)
    (fun _ ↦ Subsingleton.elim (α := pointedClasses x (n+1)) ..)).mp
      ⟨SSet.const x, fun _ ↦ comp_const ..⟩
  obtain ⟨u,hu⟩ := ha
  exact ⟨u, boundary.hom_ext (fun j ↦ by simpa only [boundary.ι_ι_assoc] using hu j)⟩

theorem rlp_of_trivial_classes [KanComplex X] [X.IsConnected] (x : X _⦋0⦌)
    (h : ∀ n, Subsingleton (pointedClasses x (n+1))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from X) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g b} sq ↦ ?_⟩
  suffices Extends (boundary n).ι g by
    obtain ⟨f,hf⟩ := this
    exact ⟨⟨{ l := f, fac_left := hf, fac_right := Subsingleton.elim .. }⟩⟩
  cases n with
  | zero => exact ⟨SSet.const x, boundary.hom_ext₀⟩
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨e⟩ := edge_of_connected (SSet.yonedaEquiv (boundary.ι 1 ≫ g))
        (SSet.yonedaEquiv (boundary.ι 0 ≫ g))
      exact ⟨SSet.yonedaEquiv.symm e.edge, boundary.hom_ext (fun i ↦ by
        fin_cases i <;> simp)⟩
    | succ n => exact fill_of_trivial_class x n g

def makeHomotopy {A X : SSet.{u}} {f g : A ⟶ X} (H : A ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) : SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by ext d ⟨⟨_,ha⟩,_⟩; exact ha.elim

theorem homologyIso_of_retract {F B : SSet.{0}} (i : F ⟶ B) (r : B ⟶ F) (hi : i ≫ r = 𝟙 _)
    (H : SSet.Homotopy (𝟙 B) (r ≫ i)) (j : ℕ) :
    IsIso (SSet.homologyMap i (ModuleCat.of ℤ ℤ) j) := by
  refine ⟨SSet.homologyMap r _ _, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, hi, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, ← H.congr_homologyMap, SSet.homologyMap_id]

theorem homologyIso_of_rlp {E B : SSet.{0}} (p : E ⟶ B)
    (hp : (MorphismProperty.monomorphisms SSet).rlp p) (j : ℕ) :
    IsIso (SSet.homologyMap p (ModuleCat.of ℤ ℤ) j) := by
  have := hp (initial.to B) inferInstance
  let sq : CommSq (initial.to E) (initial.to B) p (𝟙 B) := ⟨Subsingleton.elim ..⟩
  let s := sq.lift
  have hs : s ≫ p = 𝟙 B := sq.fac_right
  let l := E ◁ (boundary 1).ι
  have (d : SimplexCategoryᵒᵖ) : Mono (l.app d) := (mono_iff_injective _).mpr (fun a b h ↦
    Prod.ext (congrArg (fun z : (E ⊗ Δ[1]).obj d ↦ z.1) h) (Subtype.ext (congrArg (fun z : (E ⊗ Δ[1]).obj d ↦ z.2) h)))
  have : Mono l := NatTrans.mono_of_mono_app l
  have := hp l this
  let sq' : CommSq (ends (𝟙 E) (p ≫ s)) l p (fst _ _ ≫ p) := ⟨by
    apply ends_ext <;> simp only [l, ← Category.assoc, boundaryEnd_zero_pair, boundaryEnd_one_pair,
      boundaryEnd_comp, Category.id_comp, cylinderEnd_zero, cylinderEnd_one, ι₀_fst, ι₁_fst]
    rw [Category.assoc, hs, Category.comp_id]⟩
  let H : SSet.Homotopy (𝟙 E) (p ≫ s) := makeHomotopy sq'.lift
    (by simpa only [l, boundaryEnd_comp_assoc, cylinderEnd_zero, boundaryEnd_zero_pair] using
      boundaryEnd E 0 ≫= sq'.fac_left)
    (by simpa only [l, boundaryEnd_comp_assoc, cylinderEnd_one, boundaryEnd_one_pair] using
      boundaryEnd E 1 ≫= sq'.fac_left)
  refine ⟨SSet.homologyMap s _ _, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, ← H.congr_homologyMap, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, hs, SSet.homologyMap_id]

theorem cover_homology_iso {X : SSet.{0}} [KanComplex X] [X.IsConnected] (x : X _⦋0⦌) (k : ℕ)
    (hc : ∀ n, n+1 ≤ k → Subsingleton (pointedClasses x (n+1))) (j : ℕ) :
    IsIso (SSet.homologyMap (connectedCover x k).ι (ModuleCat.of ℤ ℤ) j) := by
  let Q := skeletonQuot X k
  let p := skeletonProj X k
  let b := p.app _ x
  let F := connectedCover x k
  have : KanComplex Q := skeletonQuot_kanComplex X k
  have : Q.IsConnected := skeletonQuot_isConnected X k
  have : Fibration p := skeletonProj_fibration X k
  have hb : ∀ n, Subsingleton (pointedClasses b (n+1)) := by
    intro n
    by_cases hn : n+1 ≤ k
    · have := hc n hn
      exact (skeletonQuot_pointedClassesEquiv X k x hn).surjective.subsingleton
    · exact skeletonQuot_classes_subsingleton X k (by omega) b
  have hp := rlp_of_trivial_classes b hb
  have hFp : F.ι ≫ p = SSet.const b := by
    ext d a
    exact (mem_cover_iff_skeletonProj_eq X k x a.val).mp a.property
  let s := Subcomplex.unionProd.pushoutObjObj F (boundary 1)
  obtain ⟨h,h₀,h₁,hF⟩ := extendWithEnds F.ι p (SSet.const b)
    (fst _ _ ≫ SSet.const b) (by simp [hFp]) (by simp) s (hp _ (by
      change Mono (F.unionProd (boundary 1)).ι
      infer_instance))
  obtain ⟨H,H₀,HF,Hp⟩ := extendHomotopy F.ι p 0 (𝟙 X) (fst _ _ ≫ F.ι) h (by simp)
    (by simpa only [Category.id_comp, cylinderEnd_zero] using h₀.symm)
    (by rw [Category.assoc,hFp,hF])
  let r : X ⟶ F.toSSet := Subcomplex.lift (ι₁ ≫ H) (by
    rintro d _ ⟨a,rfl⟩
    apply (mem_cover_iff_skeletonProj_eq X k x _).mpr
    exact congr($(show (ι₁ ≫ H) ≫ p = SSet.const b by rw [Category.assoc,Hp,h₁]).app d a))
  have hr : r ≫ F.ι = ι₁ ≫ H := rfl
  exact homologyIso_of_retract F.ι r ((cancel_mono F.ι).mp (by
    rw [Category.assoc,hr,← ι₁_comp_assoc,HF]; simp)) (makeHomotopy H H₀ hr.symm) j

end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
