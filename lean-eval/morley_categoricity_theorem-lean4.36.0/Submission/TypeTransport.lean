import Mathlib.SetTheory.Cardinal.Continuum
import Submission.TypesOver

open Cardinal Set

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

universe u v u' v' w w' z q r

namespace Transport

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

@[reducible]
def reverse (e : L ≃ᴸ L') : L' ≃ᴸ L where
  toLHom := e.invLHom
  invLHom := e.toLHom
  left_inv := e.right_inv
  right_inv := e.left_inv

theorem toLHom_injective (e : L ≃ᴸ L') : e.toLHom.Injective where
  onFunction {n} a b hab := by
    have hab' := congrArg (fun f => e.invLHom.onFunction f) hab
    have ha : e.invLHom.onFunction (e.toLHom.onFunction a) = a := by
      simpa [LHom.comp] using congrArg (fun g : L →ᴸ L => g.onFunction a) e.left_inv
    have hb : e.invLHom.onFunction (e.toLHom.onFunction b) = b := by
      simpa [LHom.comp] using congrArg (fun g : L →ᴸ L => g.onFunction b) e.left_inv
    exact ha.symm.trans (hab'.trans hb)
  onRelation {n} a b hab := by
    have hab' := congrArg (fun r => e.invLHom.onRelation r) hab
    have ha : e.invLHom.onRelation (e.toLHom.onRelation a) = a := by
      simpa [LHom.comp] using congrArg (fun g : L →ᴸ L => g.onRelation a) e.left_inv
    have hb : e.invLHom.onRelation (e.toLHom.onRelation b) = b := by
      simpa [LHom.comp] using congrArg (fun g : L →ᴸ L => g.onRelation b) e.left_inv
    exact ha.symm.trans (hab'.trans hb)

/-- Extend a language equivalence while adding the same constants on both sides. -/
def addConstants (e : L ≃ᴸ L') (α : Type z) : L[[α]] ≃ᴸ L'[[α]] where
  toLHom := e.toLHom.addConstants α
  invLHom := e.invLHom.addConstants α
  left_inv := by
    apply LHom.funext
    · funext n f
      rcases f with f | f
      · have h := congrArg (fun g : L →ᴸ L => g.onFunction f) e.left_inv
        exact congrArg Sum.inl h
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim f
    · funext n r
      rcases r with r | r
      · have h := congrArg (fun g : L →ᴸ L => g.onRelation r) e.left_inv
        exact congrArg Sum.inl h
      · exact isEmptyElim r
  right_inv := by
    apply LHom.funext
    · funext n f
      rcases f with f | f
      · have h := congrArg (fun g : L' →ᴸ L' => g.onFunction f) e.right_inv
        exact congrArg Sum.inl h
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim f
    · funext n r
      rcases r with r | r
      · have h := congrArg (fun g : L' →ᴸ L' => g.onRelation r) e.right_inv
        exact congrArg Sum.inl h
      · exact isEmptyElim r

theorem addConstants_toLHom_eq_id (e : L ≃ᴸ L) (α : Type z)
    (h : e.toLHom = LHom.id L) :
    (addConstants e α).toLHom = LHom.id L[[α]] := by
  apply LHom.funext
  · funext n f
    rcases f with f | f
    · simp only [addConstants, LHom.addConstants, LHom.sumMap_onFunction, Sum.map_inl, LHom.id]
      exact congrArg Sum.inl (congrArg (fun g : L →ᴸ L => g.onFunction f) h)
    · cases n with
      | zero => rfl
      | succ n => exact isEmptyElim f
  · funext n r
    rcases r with r | r
    · simp only [addConstants, LHom.addConstants, LHom.sumMap_onRelation, Sum.map_inl, LHom.id]
      exact congrArg Sum.inl (congrArg (fun g : L →ᴸ L => g.onRelation r) h)
    · exact isEmptyElim r

theorem addConstants_toLHom_eq_comp {L'' : Language} (e : L ≃ᴸ L') (f : L' ≃ᴸ L'')
    (g : L ≃ᴸ L'') (α : Type z)
    (h : g.toLHom = f.toLHom.comp e.toLHom) :
    (addConstants g α).toLHom =
      (addConstants f α).toLHom.comp (addConstants e α).toLHom := by
  apply LHom.funext
  · funext n k
    rcases k with k | k
    · simp only [addConstants, LHom.addConstants, LHom.sumMap_onFunction, Sum.map_inl,
        LHom.comp_onFunction]
      exact congrArg Sum.inl (congrArg (fun lhom : L →ᴸ L'' => lhom.onFunction k) h)
    · cases n with
      | zero => rfl
      | succ n => exact isEmptyElim k
  · funext n r
    rcases r with r | r
    · simp only [addConstants, LHom.addConstants, LHom.sumMap_onRelation, Sum.map_inl,
        LHom.comp_onRelation]
      exact congrArg Sum.inl (congrArg (fun lhom : L →ᴸ L'' => lhom.onRelation r) h)
    · exact isEmptyElim r

theorem addConstants_comp_lhomWithConstants (e : L ≃ᴸ L') (α : Type z) :
    (addConstants e α).toLHom.comp (L.lhomWithConstants α) =
      (L'.lhomWithConstants α).comp e.toLHom := by
  simpa only [addConstants, LHom.addConstants, lhomWithConstants, withConstants] using
    (LHom.sumMap_comp_inl (ϕ := e.toLHom) (ψ := LHom.id (constantsOn α)))

/-- Rename a set of constants along an equivalence of their index types. -/
def constantsEquiv (L : Language.{u, v}) {α : Type w} {β : Type w'} (e : α ≃ β) :
    L[[α]] ≃ᴸ L[[β]] where
  toLHom := L.lhomWithConstantsMap e
  invLHom := L.lhomWithConstantsMap e.symm
  left_inv := by
    apply LHom.funext
    · funext n f
      rcases f with f | f
      · rfl
      · cases n with
        | zero => exact congrArg Sum.inr (e.symm_apply_apply f)
        | succ n => exact isEmptyElim f
    · funext n r
      rcases r with r | r
      · rfl
      · exact isEmptyElim r

  right_inv := by
    apply LHom.funext
    · funext n f
      rcases f with f | f
      · rfl
      · cases n with
        | zero => exact congrArg Sum.inr (e.apply_symm_apply f)
        | succ n => exact isEmptyElim f
    · funext n r
      rcases r with r | r
      · rfl
      · exact isEmptyElim r

theorem constantsEquiv_refl_toLHom {α : Type w} :
    (constantsEquiv L (Equiv.refl α)).toLHom = LHom.id L[[α]] := by
  apply LHom.funext
  · funext n f
    rcases f with f | f
    · rfl
    · cases n with
      | zero => rfl
      | succ n => exact isEmptyElim f
  · funext n r
    rcases r with r | r
    · rfl
    · exact isEmptyElim r

theorem constantsEquiv_trans_toLHom {α : Type w} {β : Type w'} {γ : Type z}
    (e : α ≃ β) (f : β ≃ γ) :
    (constantsEquiv L (e.trans f)).toLHom =
      (constantsEquiv L f).toLHom.comp (constantsEquiv L e).toLHom := by
  apply LHom.funext
  · funext n g
    rcases g with g | g
    · rfl
    · cases n with
      | zero => rfl
      | succ n => exact isEmptyElim g
  · funext n r
    rcases r with r | r
    · rfl
    · exact isEmptyElim r

/-- Flatten two successive blocks of constants into one sum-indexed block. -/
def mergeConstants (L : Language.{u, v}) (α : Type w) (β : Type w') :
    L[[α]][[β]] ≃ᴸ L[[α ⊕ β]] where
  toLHom :=
    { onFunction := fun {n} f =>
        match f with
        | Sum.inl (Sum.inl g) => Sum.inl g
        | Sum.inl (Sum.inr a) =>
          match n with
          | 0 => Sum.inr (Sum.inl a)
          | _ + 1 => isEmptyElim a
        | Sum.inr b =>
          match n with
          | 0 => Sum.inr (Sum.inr b)
          | _ + 1 => isEmptyElim b
      onRelation := fun {n} r =>
        match r with
        | Sum.inl (Sum.inl s) => Sum.inl s
        | Sum.inl (Sum.inr a) => isEmptyElim a
        | Sum.inr b => isEmptyElim b }
  invLHom :=
    { onFunction := fun {n} f =>
        match f with
        | Sum.inl g => Sum.inl (Sum.inl g)
        | Sum.inr ab =>
          match n with
          | 0 =>
            match ab with
            | Sum.inl a => Sum.inl (Sum.inr a)
            | Sum.inr b => Sum.inr b
          | _ + 1 => isEmptyElim ab
      onRelation := fun {n} r =>
        match r with
        | Sum.inl s => Sum.inl (Sum.inl s)
        | Sum.inr ab => isEmptyElim ab }
  left_inv := by
    apply LHom.funext
    · funext n f
      rcases f with f | b
      · rcases f with g | a
        · rfl
        · cases n with
          | zero => rfl
          | succ n => exact isEmptyElim a
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim b
    · funext n r
      rcases r with r | b
      · rcases r with s | a
        · rfl
        · exact isEmptyElim a
      · exact isEmptyElim b
  right_inv := by
    apply LHom.funext
    · funext n f
      rcases f with g | ab
      · rfl
      · cases n with
        | zero => rcases ab with a | b <;> rfl
        | succ n => exact isEmptyElim ab
    · funext n r
      rcases r with s | ab
      · rfl
      · exact isEmptyElim ab

theorem onTheory_mono {g : L →ᴸ L'} {T S : L.Theory} (h : T ⊆ S) :
    g.onTheory T ⊆ g.onTheory S :=
  Set.image_mono h

theorem comp_onSentence {L'' : Language} (g : L' →ᴸ L'') (f : L →ᴸ L')
    (φ : L.Sentence) :
    (g.comp f).onSentence φ = g.onSentence (f.onSentence φ) := by
  exact congrFun (LHom.comp_onBoundedFormula g f) φ

theorem id_onSentence (φ : L.Sentence) : (LHom.id L).onSentence φ = φ := by
  exact congrFun LHom.id_onBoundedFormula φ

theorem id_onTheory (T : L.Theory) : (LHom.id L).onTheory T = T := by
  ext φ
  simp only [LHom.mem_onTheory, id_onSentence]
  exact ⟨fun ⟨ψ, hψ, h⟩ => h ▸ hψ, fun hφ => ⟨φ, hφ, rfl⟩⟩

theorem onTheory_comp {L'' : Language} (g : L' →ᴸ L'') (f : L →ᴸ L')
    (T : L.Theory) :
    (g.comp f).onTheory T = g.onTheory (f.onTheory T) := by
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨f.onSentence φ, ⟨φ, hφ, rfl⟩, (comp_onSentence g f φ).symm⟩
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨φ, hφ, comp_onSentence g f φ⟩

theorem symm_onTheory (e : L ≃ᴸ L') (T : L.Theory) :
    e.invLHom.onTheory (e.toLHom.onTheory T) = T := by
  rw [← onTheory_comp, e.left_inv]
  ext φ
  simp only [LHom.mem_onTheory, id_onSentence]
  exact ⟨fun ⟨ψ, hψ, h⟩ => h ▸ hψ, fun hφ => ⟨φ, hφ, rfl⟩⟩

theorem onTheory_symm (e : L ≃ᴸ L') (T : L'.Theory) :
    e.toLHom.onTheory (e.invLHom.onTheory T) = T :=
  symm_onTheory (reverse e) T

theorem isMaximal_mapLEquiv {T : L.Theory} (h : T.IsMaximal) (e : L ≃ᴸ L') :
    (e.toLHom.onTheory T).IsMaximal := by
  constructor
  · exact (Theory.isSatisfiable_onTheory_iff (toLHom_injective e)).2 h.1
  · intro ψ
    let φ := e.onSentence.symm ψ
    rcases h.2 φ with hφ | hφ
    · left
      exact LHom.mem_onTheory.mpr ⟨φ, hφ, e.onSentence.apply_symm_apply ψ⟩
    · right
      refine LHom.mem_onTheory.mpr ⟨φ.not, hφ, ?_⟩
      change (e.onSentence φ).not = ψ.not
      exact congrArg (·.not) (e.onSentence.apply_symm_apply ψ)

@[reducible]
noncomputable def mapModel (e : L ≃ᴸ L') {T : L.Theory}
    (P : Theory.ModelType.{u, v, q} T) :
    Theory.ModelType.{u', v', q} (e.toLHom.onTheory T) := by
  classical
  letI : Inhabited P := Classical.inhabited_of_nonempty'
  exact Theory.ModelType.defaultExpansion (toLHom_injective e) P

@[simp]
theorem mapModel_carrier (e : L ≃ᴸ L') {T : L.Theory}
    (P : Theory.ModelType.{u, v, q} T) :
    (mapModel e P : Type q) = P := by
  rfl

theorem realize_onSentence {P : Type q} [L.Structure P] [L'.Structure P]
    (g : L →ᴸ L') [g.IsExpansionOn P] (φ : L.Sentence) :
    @Sentence.Realize L' P _ (g.onSentence φ) ↔ @Sentence.Realize L P _ φ := by
  change BoundedFormula.Realize (g.onBoundedFormula φ) default default ↔
    BoundedFormula.Realize φ default default
  exact LHom.realize_onBoundedFormula (M := P) g φ

theorem realize_mergeConstants (L : Language.{u, v}) (α : Type w) (β : Type w')
    {M : Type z} [L.Structure M] (a : α → M) (b : β → M)
    (φ : L[[α]][[β]].Sentence) :
    letI : (constantsOn α).Structure M := constantsOn.structure a
    letI : (constantsOn β).Structure M := constantsOn.structure b
    letI : (constantsOn (α ⊕ β)).Structure M := constantsOn.structure (Sum.elim a b)
    M ⊨ (mergeConstants L α β).toLHom.onSentence φ ↔ M ⊨ φ := by
  letI : (constantsOn α).Structure M := constantsOn.structure a
  letI : (constantsOn β).Structure M := constantsOn.structure b
  letI : (constantsOn (α ⊕ β)).Structure M := constantsOn.structure (Sum.elim a b)
  letI : (mergeConstants L α β).toLHom.IsExpansionOn M := by
    constructor
    · intro n f xs
      rcases f with f | b
      · rcases f with g | a
        · rfl
        · cases n with
          | zero => rfl
          | succ n => exact isEmptyElim a
      · cases n with
        | zero => rfl
        | succ n => exact isEmptyElim b
    · intro n r xs
      rcases r with r | b
      · rcases r with s | a
        · rfl
        · exact isEmptyElim a
      · exact isEmptyElim b
  exact realize_onSentence (mergeConstants L α β).toLHom φ

theorem realize_mergeConstants_inv (L : Language.{u, v}) (α : Type w) (β : Type w')
    {M : Type z} [L.Structure M] (a : α → M) (b : β → M)
    (φ : L[[α ⊕ β]].Sentence) :
    letI : (constantsOn α).Structure M := constantsOn.structure a
    letI : (constantsOn β).Structure M := constantsOn.structure b
    letI : (constantsOn (α ⊕ β)).Structure M := constantsOn.structure (Sum.elim a b)
    M ⊨ (mergeConstants L α β).invLHom.onSentence φ ↔ M ⊨ φ := by
  letI : (constantsOn α).Structure M := constantsOn.structure a
  letI : (constantsOn β).Structure M := constantsOn.structure b
  letI : (constantsOn (α ⊕ β)).Structure M := constantsOn.structure (Sum.elim a b)
  letI : (mergeConstants L α β).invLHom.IsExpansionOn M := by
    constructor
    · intro n f xs
      rcases f with g | ab
      · rfl
      · cases n with
        | zero => rcases ab with a | b <;> rfl
        | succ n => exact isEmptyElim ab
    · intro n r xs
      rcases r with s | ab
      · rfl
      · exact isEmptyElim ab
  exact realize_onSentence (mergeConstants L α β).invLHom φ

theorem structure_eq_of_equiv_expansions (e : L ≃ᴸ L') {P : Type q}
    (source : L.Structure P) (target₁ target₂ : L'.Structure P)
    (h₁ : @LHom.IsExpansionOn L L' e.toLHom P source target₁)
    (h₂ : @LHom.IsExpansionOn L L' e.toLHom P source target₂) :
    target₁ = target₂ := by
  apply Structure.ext
  · funext n f xs
    let g := e.invLHom.onFunction f
    have hgf : e.toLHom.onFunction g = f := by
      have h := congrArg (fun lhom : L' →ᴸ L' => lhom.onFunction f) e.right_inv
      change e.toLHom.onFunction (e.invLHom.onFunction f) = f at h
      exact h
    rw [← hgf]
    exact (@LHom.map_onFunction L L' e.toLHom P source target₁ h₁ n g xs).trans
      (@LHom.map_onFunction L L' e.toLHom P source target₂ h₂ n g xs).symm
  · funext n r xs
    let s := e.invLHom.onRelation r
    have hsr : e.toLHom.onRelation s = r := by
      have h := congrArg (fun lhom : L' →ᴸ L' => lhom.onRelation r) e.right_inv
      change e.toLHom.onRelation (e.invLHom.onRelation r) = r at h
      exact h
    rw [← hsr]
    exact (@LHom.map_onRelation L L' e.toLHom P source target₁ h₁ n s xs).trans
      (@LHom.map_onRelation L L' e.toLHom P source target₂ h₂ n s xs).symm

theorem isExpansionOn_comp {L'' : Language} {P : Type q} (e : L →ᴸ L') (f : L' →ᴸ L'')
    (source : L.Structure P) (middle : L'.Structure P) (target : L''.Structure P)
    (he : @LHom.IsExpansionOn L L' e P source middle)
    (hf : @LHom.IsExpansionOn L' L'' f P middle target) :
    @LHom.IsExpansionOn L L'' (f.comp e) P source target where
  map_onFunction g xs :=
    (@LHom.map_onFunction L' L'' f P middle target hf _ (e.onFunction g) xs).trans
      (@LHom.map_onFunction L L' e P source middle he _ g xs)
  map_onRelation r xs :=
    (@LHom.map_onRelation L' L'' f P middle target hf _ (e.onRelation r) xs).trans
      (@LHom.map_onRelation L L' e P source middle he _ r xs)

end Transport

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

namespace CompleteType

def mapLEquiv (e : L ≃ᴸ L') {T : L.Theory} {α : Type w}
    (p : T.CompleteType α) : (e.toLHom.onTheory T).CompleteType α where
  toTheory := (Transport.addConstants e α).toLHom.onTheory p
  subset' := by
    have hcommute :
        (Transport.addConstants e α).toLHom.onTheory
            ((L.lhomWithConstants α).onTheory T) =
          (L'.lhomWithConstants α).onTheory (e.toLHom.onTheory T) := by
      calc
        _ = ((Transport.addConstants e α).toLHom.comp
              (L.lhomWithConstants α)).onTheory T :=
            (Transport.onTheory_comp _ _ T).symm
        _ = ((L'.lhomWithConstants α).comp e.toLHom).onTheory T := by
            rw [Transport.addConstants_comp_lhomWithConstants]
        _ = _ := Transport.onTheory_comp _ _ T
    rw [← hcommute]
    exact Transport.onTheory_mono p.subset
  isMaximal' := Transport.isMaximal_mapLEquiv p.isMaximal (Transport.addConstants e α)

@[simp]
theorem mem_mapLEquiv (e : L ≃ᴸ L') {T : L.Theory} {α : Type w}
    (p : T.CompleteType α) (φ : L'[[α]].Sentence) :
    φ ∈ mapLEquiv e p ↔ (Transport.addConstants e α).onSentence.symm φ ∈ p := by
  change φ ∈ (Transport.addConstants e α).toLHom.onTheory (p : L[[α]].Theory) ↔ _
  rw [LHom.mem_onTheory]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    change (Transport.addConstants e α).onSentence.symm
        ((Transport.addConstants e α).onSentence ψ) ∈ p
    rw [Equiv.symm_apply_apply]
    exact hψ
  · intro hφ
    exact ⟨_, hφ, (Transport.addConstants e α).onSentence.apply_symm_apply φ⟩

@[simp]
theorem mem_cast {T S : L.Theory} (h : T = S) {α : Type w}
    (p : T.CompleteType α) (φ : L[[α]].Sentence) :
    φ ∈ h ▸ p ↔ φ ∈ p := by
  subst S
  rfl

@[simp]
theorem mem_equivCast {T S : L.Theory} (h : T = S) {α : Type w}
    (p : T.CompleteType α) (φ : L[[α]].Sentence) :
    φ ∈ (Equiv.cast (congrArg (fun U => U.CompleteType α) h)) p ↔ φ ∈ p := by
  subst S
  rfl

def equivLEquiv (e : L ≃ᴸ L') (T : L.Theory) (α : Type w) :
    T.CompleteType α ≃ (e.toLHom.onTheory T).CompleteType α where
  toFun := mapLEquiv e
  invFun p := (Transport.symm_onTheory e T) ▸ mapLEquiv (Transport.reverse e) p
  left_inv p := by
    apply SetLike.ext
    intro φ
    rw [mem_cast]
    rw [mem_mapLEquiv (Transport.reverse e) (mapLEquiv e p) φ]
    rw [mem_mapLEquiv e p]
    change (Transport.addConstants e α).onSentence.symm
        ((Transport.addConstants e α).onSentence φ) ∈ p ↔ φ ∈ p
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    apply SetLike.ext
    intro φ
    calc
      φ ∈ mapLEquiv e ((Transport.symm_onTheory e T) ▸
          mapLEquiv (Transport.reverse e) p) ↔
          (Transport.addConstants e α).onSentence.symm φ ∈
            ((Transport.symm_onTheory e T) ▸ mapLEquiv (Transport.reverse e) p) :=
        mem_mapLEquiv e _ φ
      _ ↔ (Transport.addConstants e α).onSentence.symm φ ∈
          mapLEquiv (Transport.reverse e) p :=
        mem_cast (Transport.symm_onTheory e T) _ _
      _ ↔ φ ∈ p := by
        rw [mem_mapLEquiv (Transport.reverse e)]
        change (Transport.addConstants e α).onSentence
            ((Transport.addConstants e α).onSentence.symm φ) ∈ p ↔ φ ∈ p
        rw [Equiv.apply_symm_apply]

theorem mapLEquiv_typeOf (e : L ≃ᴸ L') {T : L.Theory}
    (P : Theory.ModelType.{u, v, q} T) {α : Type w} (tuple : α → P) :
    mapLEquiv e (T.typeOf tuple) =
      (e.toLHom.onTheory T).typeOf
        (show α → Transport.mapModel e P from tuple) := by
  classical
  letI : Inhabited P := Classical.inhabited_of_nonempty'
  letI : (constantsOn α).Structure P := constantsOn.structure tuple
  letI : L'.Structure P := (Transport.mapModel e P).struc
  letI : e.toLHom.IsExpansionOn P :=
    (Transport.toLHom_injective e).isExpansionOn_default P
  letI : (Transport.addConstants e α).toLHom.IsExpansionOn P := by
    change (e.toLHom.addConstants α).IsExpansionOn P
    infer_instance
  letI : (constantsOn α).Structure (Transport.mapModel e P) := constantsOn.structure tuple
  apply SetLike.ext
  intro ψ
  rw [mem_mapLEquiv]
  change P ⊨ (Transport.addConstants e α).onSentence.symm ψ ↔ P ⊨ ψ
  calc
    _ ↔ P ⊨ (Transport.addConstants e α).onSentence
        ((Transport.addConstants e α).onSentence.symm ψ) :=
      (Transport.realize_onSentence (Transport.addConstants e α).toLHom _).symm
    _ ↔ P ⊨ ψ := by rw [Equiv.apply_symm_apply]

end CompleteType

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- A partial elementary equivalence between designated parameter sets. -/
structure ParameterEquiv (A : Set M) (B : Set N) where
  toEquiv : A ≃ B
  elementary :
    (Transport.constantsEquiv L toEquiv).toLHom.onTheory (TheoryOver (L := L) A) =
      TheoryOver (L := L) B

namespace ParameterEquiv

variable {A : Set M} {B : Set N}

@[ext]
theorem ext {e f : ParameterEquiv (L := L) A B} (h : e.toEquiv = f.toEquiv) : e = f := by
  cases e with
  | mk e he =>
    cases f with
    | mk f hf =>
      dsimp at h
      subst f
      rfl

abbrev languageEquiv (e : ParameterEquiv (L := L) A B) : L[[A]] ≃ᴸ L[[B]] :=
  Transport.constantsEquiv L e.toEquiv

protected def refl (A : Set M) : ParameterEquiv (L := L) A A where
  toEquiv := Equiv.refl A
  elementary := by
    rw [Transport.constantsEquiv_refl_toLHom, Transport.id_onTheory]

protected def trans {P : Type r} [L.Structure P] {C : Set P}
    (e : ParameterEquiv (L := L) A B) (f : ParameterEquiv (L := L) B C) :
    ParameterEquiv (L := L) A C where
  toEquiv := e.toEquiv.trans f.toEquiv
  elementary := by
    rw [Transport.constantsEquiv_trans_toLHom, Transport.onTheory_comp,
      e.elementary, f.elementary]

protected def symm (e : ParameterEquiv (L := L) A B) :
    ParameterEquiv (L := L) B A where
  toEquiv := e.toEquiv.symm
  elementary := by
    change e.languageEquiv.invLHom.onTheory (TheoryOver (L := L) B) =
      TheoryOver (L := L) A
    rw [← e.elementary]
    exact Transport.symm_onTheory e.languageEquiv _

@[simp]
theorem symm_symm (e : ParameterEquiv (L := L) A B) : e.symm.symm = e := by
  apply ParameterEquiv.ext
  exact Equiv.symm_symm e.toEquiv

@[simp]
theorem trans_symm (e : ParameterEquiv (L := L) A B) :
    e.trans e.symm = ParameterEquiv.refl (L := L) A := by
  apply ParameterEquiv.ext
  apply Equiv.ext
  exact e.toEquiv.left_inv

@[simp]
theorem symm_trans (e : ParameterEquiv (L := L) A B) :
    e.symm.trans e = ParameterEquiv.refl (L := L) B := by
  apply ParameterEquiv.ext
  apply Equiv.ext
  exact e.toEquiv.right_inv

abbrev formulaEquiv (e : ParameterEquiv (L := L) A B) (β : Type z) :
    L[[A]][[β]].Sentence ≃ L[[B]][[β]].Sentence :=
  (Transport.addConstants e.languageEquiv β).onSentence

@[simp]
theorem refl_formulaEquiv_apply (A : Set M) (β : Type z)
    (φ : L[[A]][[β]].Sentence) :
    (ParameterEquiv.refl (L := L) A).formulaEquiv β φ = φ := by
  change (Transport.addConstants
      (Transport.constantsEquiv L (Equiv.refl A)) β).toLHom.onSentence φ = φ
  rw [Transport.addConstants_toLHom_eq_id _ _
    Transport.constantsEquiv_refl_toLHom]
  exact Transport.id_onSentence φ

@[simp]
theorem trans_formulaEquiv_apply {P : Type r} [L.Structure P] {C : Set P}
    (e : ParameterEquiv (L := L) A B) (f : ParameterEquiv (L := L) B C)
    (β : Type z) (φ : L[[A]][[β]].Sentence) :
    (e.trans f).formulaEquiv β φ = f.formulaEquiv β (e.formulaEquiv β φ) := by
  change (Transport.addConstants
      (Transport.constantsEquiv L (e.toEquiv.trans f.toEquiv)) β).toLHom.onSentence φ =
    (Transport.addConstants f.languageEquiv β).toLHom.onSentence
      ((Transport.addConstants e.languageEquiv β).toLHom.onSentence φ)
  rw [← Transport.comp_onSentence]
  rw [Transport.addConstants_toLHom_eq_comp _ _ _ _
    (Transport.constantsEquiv_trans_toLHom e.toEquiv f.toEquiv)]

@[simp]
theorem symm_formulaEquiv (e : ParameterEquiv (L := L) A B) (β : Type z) :
    e.symm.formulaEquiv β = (e.formulaEquiv β).symm := by
  rfl

def typeEquiv (e : ParameterEquiv (L := L) A B) (β : Type z) :
    TypeOver (L := L) A β ≃ TypeOver (L := L) B β :=
  (CompleteType.equivLEquiv e.languageEquiv (TheoryOver (L := L) A) β).trans
    (Equiv.cast <| congrArg (fun T => T.CompleteType β) e.elementary)

@[simp]
theorem mem_typeEquiv (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) A β) (φ : L[[A]][[β]].Sentence) :
    e.formulaEquiv β φ ∈ e.typeEquiv β p ↔ φ ∈ p := by
  let h := congrArg (fun T : L[[B]].Theory => T.CompleteType β) e.elementary
  change e.formulaEquiv β φ ∈
      (Equiv.cast h) (CompleteType.mapLEquiv e.languageEquiv p) ↔ φ ∈ p
  refine (CompleteType.mem_equivCast e.elementary _ _).trans ?_
  rw [CompleteType.mem_mapLEquiv]
  change (e.formulaEquiv β).symm (e.formulaEquiv β φ) ∈ p ↔ φ ∈ p
  rw [Equiv.symm_apply_apply]

@[simp]
theorem refl_typeEquiv_apply (A : Set M) {β : Type z}
    (p : TypeOver (L := L) A β) :
    (ParameterEquiv.refl (L := L) A).typeEquiv β p = p := by
  apply SetLike.ext
  intro φ
  calc
    φ ∈ (ParameterEquiv.refl (L := L) A).typeEquiv β p ↔
        (ParameterEquiv.refl (L := L) A).formulaEquiv β φ ∈
          (ParameterEquiv.refl (L := L) A).typeEquiv β p := by
      rw [refl_formulaEquiv_apply]
    _ ↔ φ ∈ p := ParameterEquiv.mem_typeEquiv _ _ _

@[simp]
theorem trans_typeEquiv_apply {P : Type r} [L.Structure P] {C : Set P}
    (e : ParameterEquiv (L := L) A B) (f : ParameterEquiv (L := L) B C)
    {β : Type z} (p : TypeOver (L := L) A β) :
    (e.trans f).typeEquiv β p = f.typeEquiv β (e.typeEquiv β p) := by
  apply SetLike.ext
  intro ψ
  rw [← (e.trans f).formulaEquiv β |>.apply_symm_apply ψ]
  rw [(e.trans f).mem_typeEquiv]
  rw [trans_formulaEquiv_apply]
  rw [f.mem_typeEquiv, e.mem_typeEquiv]

@[simp]
theorem symm_typeEquiv_apply (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) B β) :
    e.symm.typeEquiv β p = (e.typeEquiv β).symm p := by
  apply (e.typeEquiv β).injective
  apply SetLike.ext
  intro ψ
  rw [← (e.formulaEquiv β).apply_symm_apply ψ]
  rw [e.mem_typeEquiv]
  simp only [Equiv.apply_symm_apply]
  change e.symm.formulaEquiv β ψ ∈ e.symm.typeEquiv β p ↔ ψ ∈ p
  rw [e.symm.mem_typeEquiv]

@[reducible]
noncomputable def mapModel (e : ParameterEquiv (L := L) A B)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B) := by
  classical
  let Q := Transport.mapModel e.languageEquiv P
  exact
    { Carrier := P
      struc := Q.struc
      nonempty' := P.nonempty'
      is_model := by
        rw [← e.elementary]
        exact Q.is_model }

@[simp]
theorem mapModel_carrier (e : ParameterEquiv (L := L) A B)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    (e.mapModel P : Type q) = P := by
  rfl

theorem refl_mapModel_struc (A : Set M)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    ((ParameterEquiv.refl (L := L) A).mapModel P).struc = P.struc := by
  classical
  letI : Inhabited P := Classical.inhabited_of_nonempty'
  let e := ParameterEquiv.refl (L := L) A
  let source : L[[A]].Structure P := P.struc
  let target : L[[A]].Structure P := (e.mapModel P).struc
  have htarget : @LHom.IsExpansionOn L[[A]] L[[A]] e.languageEquiv.toLHom P source target :=
    @LHom.Injective.isExpansionOn_default L[[A]] L[[A]] e.languageEquiv.toLHom _ _
      (Transport.toLHom_injective e.languageEquiv) P _ source
  have hid : e.languageEquiv.toLHom = LHom.id L[[A]] :=
    Transport.constantsEquiv_refl_toLHom
  have hsource : @LHom.IsExpansionOn L[[A]] L[[A]] e.languageEquiv.toLHom P source source := by
    rw [hid]
    infer_instance
  exact Transport.structure_eq_of_equiv_expansions e.languageEquiv source target source
    htarget hsource

theorem trans_mapModel_struc {Q : Type r} [L.Structure Q] {C : Set Q}
    (e : ParameterEquiv (L := L) A B) (f : ParameterEquiv (L := L) B C)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    ((e.trans f).mapModel P).struc = (f.mapModel (e.mapModel P)).struc := by
  classical
  letI : Inhabited P := Classical.inhabited_of_nonempty'
  let source : L[[A]].Structure P := P.struc
  let middle : L[[B]].Structure P := (e.mapModel P).struc
  let target₁ : L[[C]].Structure P := ((e.trans f).mapModel P).struc
  let target₂ : L[[C]].Structure P := (f.mapModel (e.mapModel P)).struc
  have he : @LHom.IsExpansionOn L[[A]] L[[B]] e.languageEquiv.toLHom P source middle :=
    @LHom.Injective.isExpansionOn_default L[[A]] L[[B]] e.languageEquiv.toLHom _ _
      (Transport.toLHom_injective e.languageEquiv) P _ source
  have hf : @LHom.IsExpansionOn L[[B]] L[[C]] f.languageEquiv.toLHom P middle target₂ :=
    @LHom.Injective.isExpansionOn_default L[[B]] L[[C]] f.languageEquiv.toLHom _ _
      (Transport.toLHom_injective f.languageEquiv) P _ middle
  have hlang : (e.trans f).languageEquiv.toLHom =
      f.languageEquiv.toLHom.comp e.languageEquiv.toLHom :=
    Transport.constantsEquiv_trans_toLHom e.toEquiv f.toEquiv
  have hnested : @LHom.IsExpansionOn L[[A]] L[[C]]
      (e.trans f).languageEquiv.toLHom P source target₂ := by
    rw [hlang]
    exact Transport.isExpansionOn_comp e.languageEquiv.toLHom f.languageEquiv.toLHom
      source middle target₂ he hf
  have hdirect : @LHom.IsExpansionOn L[[A]] L[[C]]
      (e.trans f).languageEquiv.toLHom P source target₁ :=
    @LHom.Injective.isExpansionOn_default L[[A]] L[[C]]
      (e.trans f).languageEquiv.toLHom _ _
      (Transport.toLHom_injective (e.trans f).languageEquiv) P _ source
  exact Transport.structure_eq_of_equiv_expansions (e.trans f).languageEquiv source
    target₁ target₂ hdirect hnested

@[reducible]
noncomputable def comapModel (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B)) :
    Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A) :=
  e.symm.mapModel Q

@[simp]
theorem comapModel_carrier (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B)) :
    (e.comapModel Q : Type q) = Q := by
  rfl

theorem comapModel_mapModel_struc (e : ParameterEquiv (L := L) A B)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    (e.comapModel (e.mapModel P)).struc = P.struc := by
  rw [← e.trans_mapModel_struc e.symm P, e.trans_symm]
  exact refl_mapModel_struc A P

theorem mapModel_comapModel_struc (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B)) :
    (e.mapModel (e.comapModel Q)).struc = Q.struc := by
  rw [← e.symm.trans_mapModel_struc e Q, e.symm_trans]
  exact refl_mapModel_struc B Q

theorem typeEquiv_typeOf (e : ParameterEquiv (L := L) A B)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A))
    {β : Type z} (tuple : β → P) :
    e.typeEquiv β ((TheoryOver (L := L) A).typeOf tuple) =
      (TheoryOver (L := L) B).typeOf
        (show β → e.mapModel P from tuple) := by
  classical
  letI : Inhabited P := Classical.inhabited_of_nonempty'
  letI : (constantsOn β).Structure P := constantsOn.structure tuple
  letI : L[[B]].Structure P := (e.mapModel P).struc
  letI : e.languageEquiv.toLHom.IsExpansionOn P :=
    (Transport.toLHom_injective e.languageEquiv).isExpansionOn_default P
  letI : (Transport.addConstants e.languageEquiv β).toLHom.IsExpansionOn P := by
    change (e.languageEquiv.toLHom.addConstants β).IsExpansionOn P
    infer_instance
  letI : (constantsOn β).Structure (e.mapModel P) := constantsOn.structure tuple
  apply SetLike.ext
  intro ψ
  rw [← (e.formulaEquiv β).apply_symm_apply ψ]
  rw [e.mem_typeEquiv]
  change P ⊨ (e.formulaEquiv β).symm ψ ↔
    P ⊨ e.formulaEquiv β ((e.formulaEquiv β).symm ψ)
  exact (Transport.realize_onSentence
    (Transport.addConstants e.languageEquiv β).toLHom _).symm

theorem isRealizedIn_mapModel (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) A β)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    IsRealizedIn (e.typeEquiv β p) (e.mapModel P) ↔ IsRealizedIn p P := by
  constructor
  · rintro ⟨tuple, htuple⟩
    refine ⟨tuple, ?_⟩
    apply (e.typeEquiv β).injective
    rw [e.typeEquiv_typeOf]
    exact htuple
  · rintro ⟨tuple, htuple⟩
    refine ⟨tuple, ?_⟩
    rw [← e.typeEquiv_typeOf, htuple]

theorem image_realizedTypes_mapModel (e : ParameterEquiv (L := L) A B)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A))
    (β : Type z) :
    e.typeEquiv β '' (TheoryOver (L := L) A).realizedTypes P β =
      (TheoryOver (L := L) B).realizedTypes (e.mapModel P) β := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (e.isRealizedIn_mapModel q P).mpr hq
  · intro hp
    refine ⟨(e.typeEquiv β).symm p, ?_, Equiv.apply_symm_apply _ _⟩
    apply (e.isRealizedIn_mapModel _ P).mp
    change e.typeEquiv β ((e.typeEquiv β).symm p) ∈
      (TheoryOver (L := L) B).realizedTypes (e.mapModel P) β
    rw [Equiv.apply_symm_apply]
    exact hp

theorem image_realizedTypes_comapModel (e : ParameterEquiv (L := L) A B)
    (Q : Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B))
    (β : Type z) :
    (e.typeEquiv β).symm '' (TheoryOver (L := L) B).realizedTypes Q β =
      (TheoryOver (L := L) A).realizedTypes (e.comapModel Q) β := by
  simpa only [comapModel, symm_typeEquiv_apply] using
    e.symm.image_realizedTypes_mapModel Q β

theorem realizedTypes_trans_mapModel {Q : Type r} [L.Structure Q] {C : Set Q}
    (e : ParameterEquiv (L := L) A B) (f : ParameterEquiv (L := L) B C)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) (β : Type z) :
    (TheoryOver (L := L) C).realizedTypes ((e.trans f).mapModel P) β =
      (TheoryOver (L := L) C).realizedTypes (f.mapModel (e.mapModel P)) β := by
  calc
    _ = (e.trans f).typeEquiv β ''
        (TheoryOver (L := L) A).realizedTypes P β :=
      ((e.trans f).image_realizedTypes_mapModel P β).symm
    _ = f.typeEquiv β ''
        (e.typeEquiv β '' (TheoryOver (L := L) A).realizedTypes P β) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨e.typeEquiv β q, ⟨q, hq, rfl⟩, (e.trans_typeEquiv_apply f q).symm⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, e.trans_typeEquiv_apply f q⟩
    _ = f.typeEquiv β ''
        (TheoryOver (L := L) B).realizedTypes (e.mapModel P) β := by
      rw [e.image_realizedTypes_mapModel]
    _ = _ := f.image_realizedTypes_mapModel (e.mapModel P) β

theorem isOmittedBy_mapModel (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) A β)
    (P : Theory.ModelType.{max u w, v, q} (TheoryOver (L := L) A)) :
    IsOmittedBy (e.typeEquiv β p) (e.mapModel P) ↔ IsOmittedBy p P := by
  exact not_congr (e.isRealizedIn_mapModel p P)

theorem isRealizedIn_comapModel (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) B β)
    (Q : Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B)) :
    IsRealizedIn ((e.typeEquiv β).symm p) (e.comapModel Q) ↔ IsRealizedIn p Q := by
  rw [← e.symm_typeEquiv_apply]
  exact e.symm.isRealizedIn_mapModel p Q

theorem isOmittedBy_comapModel (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) B β)
    (Q : Theory.ModelType.{max u w', v, q} (TheoryOver (L := L) B)) :
    IsOmittedBy ((e.typeEquiv β).symm p) (e.comapModel Q) ↔ IsOmittedBy p Q := by
  rw [← e.symm_typeEquiv_apply]
  exact e.symm.isOmittedBy_mapModel p Q

theorem isIsolated_typeEquiv (e : ParameterEquiv (L := L) A B) {β : Type z}
    (p : TypeOver (L := L) A β) :
    IsIsolated (e.typeEquiv β p) ↔ IsIsolated p := by
  constructor
  · rintro ⟨ψ, hψ, hunique⟩
    let φ := e.formulaEquiv β |>.symm ψ
    have hp : φ ∈ p := by
      apply (e.mem_typeEquiv p φ).mp
      rw [show e.formulaEquiv β φ = ψ from (e.formulaEquiv β).apply_symm_apply ψ]
      exact hψ
    refine ⟨φ, hp, fun q hq => ?_⟩
    apply (e.typeEquiv β).injective
    apply hunique
    rw [← e.formulaEquiv β |>.apply_symm_apply ψ]
    exact (e.mem_typeEquiv q φ).mpr hq
  · rintro ⟨φ, hp, hunique⟩
    refine ⟨e.formulaEquiv β φ, (e.mem_typeEquiv p φ).mpr hp, fun q hq => ?_⟩
    calc
      q = e.typeEquiv β ((e.typeEquiv β).symm q) :=
        ((e.typeEquiv β).apply_symm_apply q).symm
      _ = e.typeEquiv β p := by
        congr 1
        apply hunique
        apply (e.mem_typeEquiv ((e.typeEquiv β).symm q) φ).mp
        simpa using hq

end ParameterEquiv

theorem countable_symbols_of_card_le (hL : L.card ≤ ℵ₀) : Countable L.Symbols :=
  Cardinal.mk_le_aleph0_iff.mp (by simpa only [Language.card] using hL)

theorem countable_of_mk_le_aleph0 {α : Type w} (hα : #α ≤ ℵ₀) : Countable α :=
  Cardinal.mk_le_aleph0_iff.mp hα

theorem mk_typeOver_sentences_le_aleph0 {M : Type w} [L.Structure M] (A : Set M)
    (β : Type z) (hL : L.card ≤ ℵ₀) (hA : #A ≤ ℵ₀) (hβ : #β ≤ ℵ₀) :
    #(L[[A]][[β]].Sentence) ≤ ℵ₀ := by
  letI : Countable L.Symbols := countable_symbols_of_card_le hL
  letI : Countable A := countable_of_mk_le_aleph0 hA
  letI : Countable β := countable_of_mk_le_aleph0 hβ
  exact Cardinal.mk_le_aleph0

theorem mk_typeOver_le_continuum {M : Type w} [L.Structure M] (A : Set M)
    (β : Type z) (hL : L.card ≤ ℵ₀) (hA : #A ≤ ℵ₀) (hβ : #β ≤ ℵ₀) :
    #(TypeOver (L := L) A β) ≤ 𝔠 := by
  refine (mk_typeOver_le_powerset (L := L) A β).trans ?_
  rw [Cardinal.mk_set, Cardinal.continuum]
  exact Cardinal.power_le_power_left (two_ne_zero : (2 : Cardinal) ≠ 0)
    (mk_typeOver_sentences_le_aleph0 A β hL hA hβ)

end Submission.ModelTheory
