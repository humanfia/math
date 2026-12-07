import Submission.ProjectiveCoherence

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission.SheafHomDescent

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u v
noncomputable section
variable {T : Type u} [TopologicalSpace T]
variable {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
variable {F G : SheafOfModules.{u} R}
variable {ι : Type v} (U : ι → Opens T)

/-- The component of a local morphism on a chosen subopen. -/
noncomputable def overApp {V W : Opens T}
    (f : F.over V ⟶ G.over V) (h : W ≤ V) :
    F.val.obj (op W) ⟶ G.val.obj (op W) :=
  f.val.app (op (Over.mk (homOfLE h)))

private noncomputable def overAppAdd {V W : Opens T}
    (f : F.over V ⟶ G.over V) (h : W ≤ V) :
    F.val.presheaf.obj (op W) ⟶ G.val.presheaf.obj (op W) :=
  ((PresheafOfModules.toPresheaf (R.over V).obj).map f.val).app
    (op (Over.mk (homOfLE h)))

private lemma overAppAdd_res {V W W' : Opens T}
    (f : F.over V ⟶ G.over V) (hW : W ≤ V) (hW' : W' ≤ V)
    (k : W' ⟶ W) (x : F.val.presheaf.obj (op W)) :
    G.val.presheaf.map k.op (overAppAdd f hW x) =
      overAppAdd f hW' (F.val.presheaf.map k.op x) := by
  have hnat := ((PresheafOfModules.toPresheaf (R.over V).obj).map f.val).naturality
    (Over.homMk (U := Over.mk (homOfLE hW'))
      (V := Over.mk (homOfLE hW)) k).op
  exact (ConcreteCategory.congr_hom hnat x).symm

private noncomputable def cover (V : Opens T) (i : ι) := V ⊓ U i

private noncomputable def localSection (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (V : Opens T) (x : F.val.presheaf.obj (op V)) (i : ι) :
    G.val.presheaf.obj (op (cover U V i)) :=
  overAppAdd (f i) inf_le_right (F.val.presheaf.map (homOfLE inf_le_left).op x)

private lemma localSection_compatible
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) (x : F.val.presheaf.obj (op V)) :
    TopCat.Presheaf.IsCompatible (X := TopCat.of T)
      (G.val.presheaf : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of T))
      (cover U V) (localSection U f V x) := by
  intro i j
  let P := (cover U V i) ⊓ (cover U V j)
  let kI : P ⟶ cover U V i := homOfLE inf_le_left
  let kJ : P ⟶ cover U V j := homOfLE inf_le_right
  let vI : cover U V i ⟶ V := homOfLE inf_le_left
  let vJ : cover U V j ⟶ V := homOfLE inf_le_left
  let hPI : P ≤ U i := le_trans inf_le_left inf_le_right
  let hPJ : P ≤ U j := le_trans inf_le_right inf_le_right
  change G.val.presheaf.map kI.op (localSection U f V x i) =
    G.val.presheaf.map kJ.op (localSection U f V x j)
  calc
    _ = overAppAdd (f i) hPI
          (F.val.presheaf.map kI.op (F.val.presheaf.map vI.op x)) :=
      overAppAdd_res (f i) inf_le_right hPI kI _
    _ = overAppAdd (f j) hPJ
          (F.val.presheaf.map kI.op (F.val.presheaf.map vI.op x)) :=
      ConcreteCategory.congr_hom (compat i j P hPI hPJ) _
    _ = overAppAdd (f j) hPJ
          (F.val.presheaf.map kJ.op (F.val.presheaf.map vJ.op x)) := by
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← F.val.presheaf.map_comp]
      congr 2
    _ = _ := (overAppAdd_res (f j) inf_le_right hPJ kJ _).symm

private lemma cover_le_iSup (hU : ⨆ i, U i = ⊤) (V : Opens T) :
    V ≤ ⨆ i, cover U V i := by
  intro x hx
  have hxU : x ∈ ⨆ i, U i := by
    rw [hU]
    trivial
  rw [Opens.mem_iSup] at hxU ⊢
  obtain ⟨i, hi⟩ := hxU
  exact ⟨i, hx, hi⟩

private noncomputable def glueSection
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) (x : F.val.presheaf.obj (op V)) :
    G.val.presheaf.obj (op V) :=
  (TopCat.Sheaf.existsUnique_gluing'
    (⟨G.val.presheaf, G.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of T))
    (cover U V) V (fun _ => homOfLE inf_le_left) (cover_le_iSup U hU V)
    (localSection U f V x) (localSection_compatible U f compat V x)).choose

private lemma glueSection_res
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) (x : F.val.presheaf.obj (op V)) (i : ι) :
    G.val.presheaf.map (homOfLE (inf_le_left : cover U V i ≤ V)).op
        (glueSection U hU f compat V x) =
      localSection U f V x i :=
  (TopCat.Sheaf.existsUnique_gluing'
    (⟨G.val.presheaf, G.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of T))
    (cover U V) V (fun _ => homOfLE inf_le_left) (cover_le_iSup U hU V)
    (localSection U f V x) (localSection_compatible U f compat V x)).choose_spec.1 i


private lemma glueSection_unique
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) (x : F.val.presheaf.obj (op V))
    (s : G.val.presheaf.obj (op V))
    (hs : ∀ i,
      G.val.presheaf.map (homOfLE (inf_le_left : cover U V i ≤ V)).op s =
        localSection U f V x i) :
    s = glueSection U hU f compat V x :=
  (TopCat.Sheaf.existsUnique_gluing'
    (⟨G.val.presheaf, G.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of T))
    (cover U V) V (fun _ => homOfLE inf_le_left) (cover_le_iSup U hU V)
    (localSection U f V x) (localSection_compatible U f compat V x)).choose_spec.2 s hs

private lemma glueSection_add
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) (x y : F.val.presheaf.obj (op V)) :
    glueSection U hU f compat V (x + y) =
      glueSection U hU f compat V x + glueSection U hU f compat V y := by
  symm
  apply glueSection_unique U hU f compat V (x + y)
  intro i
  rw [map_add, glueSection_res, glueSection_res]
  dsimp [localSection]
  let r := F.val.presheaf.map (homOfLE (inf_le_left : cover U V i ≤ V)).op
  let g := overAppAdd (f i) (inf_le_right : cover U V i ≤ U i)
  exact (AddMonoidHom.map_add g.hom (r x) (r y)).symm.trans
    (congrArg (ConcreteCategory.hom g) (AddMonoidHom.map_add r.hom x y).symm)


private lemma glueSection_smul
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) (r : R.obj.obj (op V))
    (x : F.val.obj (op V)) :
    glueSection U hU f compat V (r • x) =
      r • glueSection U hU f compat V x := by
  symm
  apply glueSection_unique U hU f compat V (r • x)
  intro i
  let k : cover U V i ⟶ V := homOfLE inf_le_left
  let h : cover U V i ≤ U i := inf_le_right
  let r' := R.obj.map k.op r
  let fi := overApp (f i) h
  have hres := glueSection_res U hU f compat V x i
  change G.val.map k.op (glueSection U hU f compat V x) =
    fi (F.val.map k.op x) at hres
  change G.val.map k.op (r • glueSection U hU f compat V x) =
    fi (F.val.map k.op (r • x))
  calc
    _ = r' • G.val.map k.op (glueSection U hU f compat V x) := by
      exact (G.val.map k.op).hom.map_smul r
        (glueSection U hU f compat V x)
    _ = r' • fi (F.val.map k.op x) := congrArg (fun z => r' • z) hres
    _ = fi (r' • F.val.map k.op x) := (fi.hom.map_smul r' _).symm
    _ = _ := by
      apply congrArg fi
      exact ((F.val.map k.op).hom.map_smul r x).symm


private lemma glueSection_map
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    {V W : Opens T} (k : V ⟶ W) (x : F.val.presheaf.obj (op W)) :
    G.val.presheaf.map k.op (glueSection U hU f compat W x) =
      glueSection U hU f compat V (F.val.presheaf.map k.op x) := by
  apply glueSection_unique U hU f compat V (F.val.presheaf.map k.op x)
  intro i
  let A := cover U W i
  let B := cover U V i
  let aW : A ⟶ W := homOfLE inf_le_left
  let bV : B ⟶ V := homOfLE inf_le_left
  let bA : B ⟶ A := homOfLE (inf_le_inf (leOfHom k) le_rfl)
  let hA : A ≤ U i := inf_le_right
  let hB : B ≤ U i := inf_le_right
  change G.val.presheaf.map bV.op
      (G.val.presheaf.map k.op (glueSection U hU f compat W x)) =
    localSection U f V (F.val.presheaf.map k.op x) i
  calc
    _ = G.val.presheaf.map bA.op
        (G.val.presheaf.map aW.op (glueSection U hU f compat W x)) := by
      simp only [← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp]
      congr 2
    _ = G.val.presheaf.map bA.op (localSection U f W x i) := by
      apply congrArg (G.val.presheaf.map bA.op)
      exact glueSection_res U hU f compat W x i
    _ = overAppAdd (f i) hB
        (F.val.presheaf.map bA.op (F.val.presheaf.map aW.op x)) := by
      exact overAppAdd_res (f i) hA hB bA _
    _ = overAppAdd (f i) hB
        (F.val.presheaf.map bV.op (F.val.presheaf.map k.op x)) := by
      apply congrArg (overAppAdd (f i) hB)
      rw [← ConcreteCategory.comp_apply, ← F.val.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← F.val.presheaf.map_comp]
      apply ConcreteCategory.congr_hom
      congr 1
    _ = localSection U f V (F.val.presheaf.map k.op x) i := rfl


private noncomputable def glueLinearMap
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (V : Opens T) :
    F.val.obj (op V) →ₗ[R.obj.obj (op V)] G.val.obj (op V) where
  toFun := glueSection U hU f compat V
  map_add' := glueSection_add U hU f compat V
  map_smul' := glueSection_smul U hU f compat V

private noncomputable def glueHom
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj) :
    F ⟶ G where
  val :=
    { app := fun V => ModuleCat.ofHom (glueLinearMap U hU f compat V.unop)
      naturality := by
        intro V W k
        ext x
        exact (glueSection_map U hU f compat k.unop x).symm }


private lemma glueSection_eq_overAppAdd
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
      overAppAdd (f i) hWi = overAppAdd (f j) hWj)
    (i : ι) {W : Opens T} (hWi : W ≤ U i)
    (x : F.val.presheaf.obj (op W)) :
    glueSection U hU f compat W x = overAppAdd (f i) hWi x := by
  symm
  apply glueSection_unique U hU f compat W x
  intro j
  let P := cover U W j
  let k : P ⟶ W := homOfLE inf_le_left
  let hPi : P ≤ U i := le_trans inf_le_left hWi
  let hPj : P ≤ U j := inf_le_right
  calc
    _ = overAppAdd (f i) hPi (F.val.presheaf.map k.op x) :=
      overAppAdd_res (f i) hWi hPi k x
    _ = overAppAdd (f j) hPj (F.val.presheaf.map k.op x) :=
      ConcreteCategory.congr_hom (compat i j P hPi hPj) _
    _ = localSection U f W x j := rfl

/-- Compatibility of local morphisms after restriction to every common subopen. -/
abbrev Compatible
    (f : ∀ i, F.over (U i) ⟶ G.over (U i)) : Prop :=
  ∀ (i j : ι) (W : Opens T) (hWi : W ≤ U i) (hWj : W ≤ U j),
    overApp (f i) hWi = overApp (f j) hWj

private lemma overAppAdd_eq_of_overApp_eq
    {i j : ι} {W : Opens T} (hWi : W ≤ U i) (hWj : W ≤ U j)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (h : overApp (f i) hWi = overApp (f j) hWj) :
    overAppAdd (f i) hWi = overAppAdd (f j) hWj := by
  change (forget₂ (ModuleCat (R.obj.obj (op W))) AddCommGrpCat).map
      (overApp (f i) hWi) =
    (forget₂ (ModuleCat (R.obj.obj (op W))) AddCommGrpCat).map
      (overApp (f j) hWj)
  rw [h]

/-- Glue compatible local morphisms over an open cover. -/
noncomputable def glue
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : Compatible U f) :
    F ⟶ G :=
  glueHom U hU f fun i j W hWi hWj =>
    overAppAdd_eq_of_overApp_eq U hWi hWj f (compat i j W hWi hWj)

/-- The glued morphism recovers every local component. -/
@[simp]
theorem glue_app
    (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, F.over (U i) ⟶ G.over (U i))
    (compat : Compatible U f)
    (i : ι) {W : Opens T} (hWi : W ≤ U i) :
    (glue U hU f compat).val.app (op W) =
      overApp (f i) hWi := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact glueSection_eq_overAppAdd U hU f
    (fun i j W hWi hWj =>
      overAppAdd_eq_of_overApp_eq U hWi hWj f (compat i j W hWi hWj))
    i hWi x

/-- A morphism is epi if it is epi after restriction to every member of an open cover. -/
theorem epi_of_over_epi
    (hU : ⨆ i, U i = ⊤) (f : F ⟶ G)
    (hf : ∀ i, Epi ((SheafOfModules.overFunctor R (U i)).map f)) :
    Epi f := by
  letI (i : ι) : Epi ((SheafOfModules.overFunctor R (U i)).map f) := hf i
  constructor
  intro Z g h hgh
  ext V x
  let Z' : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of T) :=
    ⟨Z.val.presheaf, Z.isSheaf⟩
  apply Z'.eq_of_locally_eq' (fun i => V.unop ⊓ U i) V.unop
    (fun _ => homOfLE inf_le_left) (by
      intro y hy
      have hyU : y ∈ ⨆ i, U i := by rw [hU]; trivial
      rw [Opens.mem_iSup] at hyU
      obtain ⟨i, hi⟩ := hyU
      rw [Opens.mem_iSup]
      exact ⟨i, hy, hi⟩)
  intro i
  let k : V.unop ⊓ U i ⟶ V.unop := homOfLE inf_le_left
  let W : Over (U i) := Over.mk (homOfLE
    (show V.unop ⊓ U i ≤ U i from inf_le_right))
  have hi : (SheafOfModules.overFunctor R (U i)).map g =
      (SheafOfModules.overFunctor R (U i)).map h := by
    apply (cancel_epi ((SheafOfModules.overFunctor R (U i)).map f)).mp
    rw [← Functor.map_comp, hgh, Functor.map_comp]
  have hiW :
      ((SheafOfModules.overFunctor R (U i)).map g).val.app (op W) =
        ((SheafOfModules.overFunctor R (U i)).map h).val.app (op W) :=
    congrArg (fun q => q.val.app (op W)) hi
  have hg := ConcreteCategory.congr_hom (g.val.naturality k.op) x
  have hh := ConcreteCategory.congr_hom (h.val.naturality k.op) x
  have hlocal := ConcreteCategory.congr_hom hiW (G.val.presheaf.map k.op x)
  exact hg.symm.trans (hlocal.trans hh)

end
end Submission.SheafHomDescent
